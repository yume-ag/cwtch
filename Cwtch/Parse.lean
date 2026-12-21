import Cwtch.Surface

/-!
# Reading CDDL text

A hand-written parser for the grammar of RFC 8610 (Appendix B), producing the
syntax tree of `Cwtch.Surface`. It works on the UTF-8 bytes of the source.

Each token parser skips the whitespace and comments after it. Choice is
Parsec-style: `p <|> q` tries `q` only if `p` failed without consuming input,
which keeps error positions at the point where the input stopped making sense.

Where the grammar is ambiguous, this parser decides as follows.

* `name = (a)`: a parenthesised group with a single plain entry is read as
  the type `(a)`. Whether the rule is a group is decided later, when names
  are resolved (see `Cwtch.Resolve`).
* `name = a`: the same; if `a` turns out to be a group rule, so is `name`.
* As in the ABNF, names may contain `.` and `-` (`a..b` is one name), so a
  range between two names needs spaces: `a .. b`.
-/

namespace Cwtch.Parse
open Surface

structure Src where
  bytes : ByteArray
  file : String
  /-- Where each line starts. -/
  lineStarts : Array Nat
  /-- The number of characters before byte `chunk * k`, for each `k`, so that
  finding a column doesn't count from the start of a long line. -/
  charsBefore : Array Nat

structure St where
  pos : Nat := 0
  /-- Where the last token ended, before the whitespace after it. -/
  lastEnd : Nat := 0
  /-- Comments read but not yet attached to anything: where each starts, and
  its text after the `;`. -/
  comments : Array (Nat × String) := #[]

structure Err where
  pos : Nat
  msg : String
  deriving Inhabited

abbrev P := StateT St (ReaderT Src (Except Err))

instance {α : Type} : Inhabited (P α) := ⟨fun _ _ => .error default⟩

/-- A parse error, with its position. -/
structure Error where
  pos : Pos
  msg : String
  deriving Repr

instance : ToString Error := ⟨fun e => s!"{e.pos}: {e.msg}"⟩

/-! ## Positions -/

def lineStartsOf (b : ByteArray) : Array Nat := Id.run do
  let mut out := #[0]
  for h : i in [0:b.size] do
    if b[i] == 10 then out := out.push (i + 1)
  return out

/-- The index of the last line starting at or before `pos`. -/
def Src.lineIdx (src : Src) (pos : Nat) : Nat :=
  go 0 src.lineStarts.size
where
  /-- The answer is in `[lo, hi)`. -/
  go (lo hi : Nat) : Nat :=
    if h : lo + 1 < hi then
      let mid := (lo + hi) / 2
      if src.lineStarts[mid]! ≤ pos then go mid hi else go lo mid
    else lo
  termination_by hi - lo

/-- The spacing of `Src.charsBefore`, in bytes. -/
def chunk : Nat := 64

/-- Whether a byte starts a character: UTF-8 continuation bytes are
0b10xxxxxx. (A position past the end counts as one character.) -/
def startsChar (b : ByteArray) (i : Nat) : Bool := ((b[i]?.getD 0) &&& 0xC0) != 0x80

/-- The number of characters in bytes `[i, j)`. -/
def countChars (b : ByteArray) (i j : Nat) : Nat := Id.run do
  let mut n := 0
  for k in [i:j] do
    if startsChar b k then n := n + 1
  return n

def charsBeforeOf (b : ByteArray) : Array Nat := Id.run do
  let mut out := #[0]
  let mut n := 0
  for k in [0:b.size / chunk] do
    n := n + countChars b (k * chunk) ((k + 1) * chunk)
    out := out.push n
  return out

/-- The number of characters before byte `pos`. -/
def Src.charsTo (src : Src) (pos : Nat) : Nat :=
  let k := min (pos / chunk) (src.charsBefore.size - 1)
  src.charsBefore[k]! + countChars src.bytes (k * chunk) pos

def Src.toPos (src : Src) (pos : Nat) : Pos :=
  let i := src.lineIdx pos
  let start := src.lineStarts[i]!
  -- Count characters, not bytes.
  let col := src.charsTo pos - src.charsTo start
  { file := src.file, line := i + 1, col := col + 1 }

/-- The line of `pos`. -/
def Src.lineOf (src : Src) (pos : Nat) : Nat := src.lineIdx pos + 1

/-! ## Primitives -/

def b (c : Char) : UInt8 := c.toNat.toUInt8

def peekAt (k : Nat) : P (Option UInt8) := do
  let s ← get
  let src ← read
  return src.bytes[s.pos + k]?

def peek? : P (Option UInt8) := peekAt 0

def isChar (c : Char) : P Bool := return (← peek?) == some (b c)

def bump (n : Nat := 1) : P Unit := modify fun s => { s with pos := s.pos + n }

/-- Whether the input continues with `s`, compared byte by byte in place. -/
def lookingAt (s : String) : P Bool := do
  let pos := (← get).pos
  let bytes := (← read).bytes
  return go bytes s.toByteArray pos 0
where
  go (bytes sb : ByteArray) (pos i : Nat) : Bool :=
    if h : i < sb.size then bytes[pos + i]? == some sb[i] && go bytes sb pos (i + 1)
    else true
  termination_by sb.size - i

def curPos : P Pos := do return (← read).toPos (← get).pos

def fail {α : Type} (msg : String) : P α := do throw { pos := (← get).pos, msg }

def failAt {α : Type} (pos : Nat) (msg : String) : P α := throw { pos, msg }

def slice (start stop : Nat) : P String := do
  let src ← read
  return (String.fromUTF8? (src.bytes.extract start stop)).getD ""

/-- `p`, or if it fails without consuming input, `q`. -/
def orElse {α : Type} (p : P α) (q : Unit → P α) : P α := fun s src =>
  match (p.run s).run src with
  | .error e => if e.pos == s.pos then ((q ()).run s).run src else .error e
  | ok => ok

instance : OrElse (P α) := ⟨orElse⟩

/-- `p`, but failing as if nothing had been consumed. -/
def attempt {α : Type} (p : P α) : P α := fun s src =>
  match (p.run s).run src with
  | .error e => .error { e with pos := s.pos }
  | ok => ok

def optional {α : Type} (p : P α) : P (Option α) := orElse (some <$> p) fun _ => pure none

def isEof : P Bool := return (← peek?).isNone

/-! ## Whitespace, comments and tokens -/

def isAlpha (c : UInt8) : Bool := (b 'a' ≤ c && c ≤ b 'z') || (b 'A' ≤ c && c ≤ b 'Z')
def isDigit (c : UInt8) : Bool := b '0' ≤ c && c ≤ b '9'
def isHexDigit (c : UInt8) : Bool := c.hexVal?.isSome
/-- `EALPHA` in RFC 8610. -/
def isEAlpha (c : UInt8) : Bool := isAlpha c || c == b '@' || c == b '_' || c == b '$'

/-- Whether the next character is a control character: C0 (below 0x20), DEL
or C1 (U+0080 to U+009F), which `PCHAR`, `SCHAR` and `BCHAR` leave out
(RFC 9682 §2.2). -/
def isControl : P Bool := do
  match ← peek? with
  | some c => return c < 0x20 || c == 0x7F || (c == 0xC2 && (← peekAt 1).any (fun d => 0x80 ≤ d && d ≤ 0x9F))
  | none => return false

/-- The length of the line end at the cursor (RFC 8610 `CRLF`): 1 for LF, 2 for
CR LF, and 0 if there is none. -/
def eolLen : P Nat := do
  if ← isChar '\n' then return 1
  if (← isChar '\r') && (← peekAt 1) == some (b '\n') then return 2
  return 0

/-- Skip whitespace and comments, keeping the comments. -/
partial def skipWs : P Unit := do
  match ← peek? with
  | some c =>
    let eol ← eolLen
    if c == b ' ' || eol > 0 then
      bump (max eol 1); skipWs
    else if c == b '\r' then
      fail "a carriage return must be followed by a line feed (RFC 8610, Appendix B)"
    else if c == b '\t' then
      fail "a tab isn't whitespace in CDDL (RFC 8610, Appendix B); use spaces"
    else if c == b ';' then
      let start := (← get).pos
      bump
      -- `COMMENT = ";" *PCHAR CRLF`
      let rec toEol : P Unit := do
        match ← peek? with
        | some _ =>
          if (← eolLen) > 0 then pure ()
          else
            if ← isControl then fail "a comment can't hold a control character (RFC 8610, Appendix B)"
            bump; toEol
        | none => failAt start "a comment must end with a newline (RFC 8610, Appendix B)"
      toEol
      let text ← slice (start + 1) (← get).pos
      modify fun s => { s with comments := s.comments.push (start, text) }
      skipWs
    else pure ()
  | none => pure ()

/-- End a token: note where it ended, then skip what follows it. -/
def endToken : P Unit := do
  modify fun s => { s with lastEnd := s.pos }
  skipWs

def token {α : Type} (p : P α) : P α := do
  let a ← p
  endToken
  return a

/-- Expect the text `s` as a token. -/
def sym (s : String) : P Unit := do
  if ← lookingAt s then token (bump s.utf8ByteSize)
  else fail s!"expected '{s}'"

/-- `p` between the tokens `o` and `c`, such as parentheses. -/
def between {α : Type} (o c : String) (p : P α) : P α := do
  sym o
  let a ← p
  sym c
  return a

/-- One or more `p`, separated by commas. -/
def sepBy1 {α : Type} (p : P α) : P (List α) := do
  let mut xs := #[← p]
  while ← isChar ',' do
    sym ","
    xs := xs.push (← p)
  return xs.toList

/-- A `/` for a type choice, which is not `//` or `/=`. -/
def isTypeSlash : P Bool := do
  return (← isChar '/') && (← peekAt 1) != some (b '/') && (← peekAt 1) != some (b '=')

/-! ## Comments -/

/-- Take all the comments not attached yet. -/
def takeComments : P (List String) := do
  let s ← get
  set { s with comments := #[] }
  return s.comments.toList.map (·.2)

/-- Take the comments, from the first, while they satisfy `f` (given their
position). -/
def takeCommentsWhile (f : Pos → Bool) : P (List String) := do
  let s ← get
  let src ← read
  let n := (s.comments.toList.takeWhile fun (p, _) => f (src.toPos p)).length
  set { s with comments := s.comments.extract n s.comments.size }
  return (s.comments.extract 0 n).toList.map (·.2)

/-- The line the last token ended on. -/
def lastLine : P Nat := do
  let s ← get
  return (← read).lineOf s.lastEnd

/-! ## Names and numbers -/

/-- `id` in RFC 8610: a name, possibly with `-` and `.` inside it. -/
partial def identRaw : P String := do
  let start := (← get).pos
  match ← peek? with
  | some c => if !isEAlpha c then fail "expected a name"
  | none => fail "expected a name"
  bump
  let rec loop : P Unit := do
    match ← peek? with
    | some c =>
      if isEAlpha c || isDigit c then bump; loop
      else if c == b '-' || c == b '.' then
        -- `-` and `.` only count if a letter or digit follows them.
        let rec run (k : Nat) : P Nat := do
          match ← peekAt k with
          | some c => if c == b '-' || c == b '.' then run (k + 1) else pure k
          | none => pure k
        let k ← run 0
        match ← peekAt k with
        | some c => if isEAlpha c || isDigit c then bump k; loop
        | none => pure ()
    | none => pure ()
  loop
  slice start (← get).pos

def name : P Name := do
  let pos ← curPos
  let s ← token identRaw
  return { str := s, pos }

partial def digitsWhile (f : UInt8 → Bool) (base : Nat) (acc : Nat := 0) (any := false) :
    P (Nat × Bool) := do
  match ← peek? with
  | some c =>
    if f c then
      bump
      digitsWhile f base (acc * base + c.hexVal?.getD 0) true
    else pure (acc, any)
  | none => pure (acc, any)

/-- `uint` in RFC 8610: decimal, `0x` hex or `0b` binary. The flag says
whether it was hex. -/
def uintRaw : P (Nat × Bool) := do
  -- The prefixes are case-insensitive, as ABNF quoted strings are.
  let pfx (c : Char) : P Bool := return (← isChar '0') && (← peekAt 1).any (fun d => d == b c || d == b c.toUpper)
  if ← pfx 'x' then
    bump 2
    let (n, any) ← digitsWhile isHexDigit 16
    unless any do fail "expected hex digits"
    return (n, true)
  else if (← pfx 'b') && (← peekAt 2).any fun c => c == b '0' || c == b '1' then
    bump 2
    return ((← digitsWhile (fun c => c == b '0' || c == b '1') 2).1, false)
  else
    let start := (← get).pos
    let (n, any) ← digitsWhile isDigit 10
    unless any do fail "expected a number"
    if (← get).pos > start + 1 && (← slice start (start + 1)) == "0" then
      failAt start "a number can't start with 0, unless it is 0 (RFC 8610, Appendix B)"
    return (n, false)

/-- A number literal: an integer or a float. -/
def number : P Value := do
  let start := (← get).pos
  let neg ← isChar '-'
  if neg then bump
  let (n, hex) ← uintRaw
  let digitAt (k : Nat) := return (← peekAt k).any isDigit
  let mut float := false
  if hex then
    -- A hex float: `0x1.8p3`.
    let mut frac := false
    if (← isChar '.') && (← peekAt 1).any isHexDigit then
      bump; discard <| digitsWhile isHexDigit 16; frac := true
    if (← isChar 'p') || (← isChar 'P') then
      bump
      if (← isChar '+') || (← isChar '-') then bump
      let (_, any) ← digitsWhile isDigit 10
      unless any do fail "expected the digits of the exponent"
      float := true
    else if frac then fail "a hex float needs an exponent: p and a power of two"
  else
    if (← isChar '.') && (← digitAt 1) then
      bump; discard <| digitsWhile isDigit 10; float := true
    if (← isChar 'e') || (← isChar 'E') then
      if (← digitAt 1) || (((← peekAt 1) == some (b '+') || (← peekAt 1) == some (b '-')) && (← digitAt 2)) then
        bump 2; discard <| digitsWhile isDigit 10; float := true
  let src ← slice start (← get).pos
  endToken
  if float then return .float src
  return .int (if neg then -(n : Int) else n) src

/-! ## Text and byte strings -/

/-- Hex digits, ignoring whitespace. -/
def decodeHex (s : String) : Option (List UInt8) := do
  let ds ← (s.toList.filter (!·.isWhitespace)).mapM Char.hexVal?
  pairs ds
where
  pairs : List Nat → Option (List UInt8)
    | [] => some []
    | [_] => none
    | hi :: lo :: ds => return (hi * 16 + lo).toUInt8 :: (← pairs ds)

/-- The text of a prefixed byte string without its comments, which, like
whitespace, it can hold (RFC 8610 §3.1, RFC 9682). -/
def dropComments (s : String) : String :=
  String.ofList (go s.toList false)
where
  go : List Char → Bool → List Char
    | '\n' :: cs, _ => '\n' :: go cs false
    | ';' :: cs, _ => go cs true
    | c :: cs, inComment => if inComment then go cs true else c :: go cs false
    | [], _ => []

/-- Base64, in either the standard or the URL-safe alphabet, ignoring
whitespace and padding. -/
def decodeBase64 (s : String) : Option (List UInt8) := do
  let val (c : Char) : Option Nat :=
    if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat)
    else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
    else if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat + 52)
    else if c == '+' || c == '-' then some 62
    else if c == '/' || c == '_' then some 63
    else none
  let ds ← (s.toList.filter fun c => !c.isWhitespace && c != '=').mapM val
  if ds.length % 4 == 1 then none
  return quads ds
where
  /-- Four digits are 24 bits, three bytes; a final group of two or three
  digits gives one or two bytes. -/
  quads : List Nat → List UInt8
    | a :: b :: c :: d :: ds =>
      let n := ((a * 64 + b) * 64 + c) * 64 + d
      (n / 65536).toUInt8 :: (n / 256 % 256).toUInt8 :: (n % 256).toUInt8 :: quads ds
    | [a, b, c] =>
      let n := (a * 64 + b) * 64 + c
      [(n / 1024).toUInt8, (n / 4 % 256).toUInt8]
    | [a, b] => [((a * 64 + b) / 16).toUInt8]
    | _ => []


/-- Whether the input continues with `s`, ignoring the case of ASCII letters. -/
def lookingAtCI (s : String) : P Bool := do
  let mut k := 0
  for c in s.toList do
    match ← peekAt k with
    | some d => unless d == b c.toLower || d == b c.toUpper do return false
    | none => return false
    k := k + 1
  return true

def pushChar (out : ByteArray) (c : Char) : ByteArray := out ++ c.toString.toUTF8

/-- Read up to the closing `quote`, decoding escapes. Gives the decoded
bytes and the source between the quotes. -/
partial def quoted (quote : Char) (multiline : Bool) : P (ByteArray × String) := do
  let open_ := (← get).pos
  bump
  let start := (← get).pos
  let hex4 : P Nat := do
    let mut n := 0
    for _ in [0:4] do
      match ← peek? with
      | some c =>
        match c.hexVal? with
        | some d => bump; n := n * 16 + d
        | none => fail "expected four hex digits after \\u"
      | none => fail "expected four hex digits after \\u"
    return n
  let rec loop (out : ByteArray) : P ByteArray := do
    match ← peek? with
    | none => failAt open_ "this string is not closed"
    | some c =>
      if c == b quote then return out
      else if (← eolLen) > 0 then
        -- `BCHAR` includes `CRLF`; `SCHAR` doesn't.
        if !multiline then failAt open_ "this string is not closed on its line"
        let eol ← eolLen
        bump eol
        loop (if eol == 2 then (out.push (b '\r')).push (b '\n') else out.push (b '\n'))
      else if ← isControl then
        fail "a control character must be escaped in a string, as \\t or \\u0009 (RFC 8610, Appendix B)"
      else if c == b '\\' then
        bump
        match ← peek? with
        | none => failAt open_ "this string is not closed"
        | some e =>
          bump
          let simple := [('"', '"'), ('\'', '\''), ('\\', '\\'), ('/', '/'),
            ('b', '\x08'), ('f', '\x0c'), ('n', '\n'), ('r', '\r'), ('t', '\t')]
          if let some (_, ch) := simple.find? (fun (k, _) => b k == e) then
            loop (pushChar out ch)
          else if e == b 'u' then
            let u ← hex4
            -- A surrogate pair: `😀`.
            if 0xD800 ≤ u && u < 0xDC00 && (← lookingAt "\\u") then
              bump 2
              let l ← hex4
              loop (pushChar out (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (l - 0xDC00))))
            else loop (pushChar out (Char.ofNat u))
          else fail s!"unknown escape \\{Char.ofNat e.toNat}"
      else
        bump
        loop (out.push c)
  let out ← loop .empty
  let src ← slice start (← get).pos
  bump
  endToken
  return (out, src)

def text : P Value := do
  let (bs, src) ← quoted '"' false
  match String.fromUTF8? bs with
  | some s => return .text s src
  | none => fail "a text string must be valid UTF-8"

def bytesLit : P Value := do
  let start := (← get).pos
  let enc ←
    if ← isChar '\'' then pure BytesEnc.utf8
    else if ← lookingAtCI "h'" then bump; pure BytesEnc.hex
    else if ← lookingAtCI "b64'" then bump 3; pure BytesEnc.base64
    else fail "expected a byte string"
  let (out, src) ← quoted '\'' true
  let bytes ← match enc with
    | .utf8 => pure out.toList
    | .hex => match decodeHex (dropComments src) with
      | some b => pure b
      | none => failAt start "a hex byte string needs an even number of hex digits"
    | .base64 => match decodeBase64 (dropComments src) with
      | some b => pure b
      | none => failAt start "this is not valid base64"
  return .bytes enc bytes src

def isValueStart : P Bool := do
  match ← peek? with
  | some c =>
    return isDigit c || c == b '-' || c == b '"' || c == b '\'' ||
      (← lookingAtCI "h'") || (← lookingAtCI "b64'")
  | none => return false

def value : P Value := do
  match ← peek? with
  | some c =>
    if c == b '"' then text
    else if isDigit c || c == b '-' then number
    else bytesLit
  | none => fail "expected a value"

/-! ## Occurrence indicators -/

def occur? : P (Option Occ) := do
  if ← isChar '?' then token (bump); return some .opt
  if ← isChar '+' then token (bump); return some .plus
  let upper : P (Option Nat) := do
    if (← peek?).any isDigit then return some (← uintRaw).1 else return none
  if ← isChar '*' then
    bump
    let hi ← upper
    endToken
    return some (.star none hi)
  if (← peek?).any isDigit then
    -- `n*` or `n*m`; anything else starting with a digit is a value.
    optional <| attempt do
      let (lo, _) ← uintRaw
      unless ← isChar '*' do fail "not an occurrence indicator"
      bump
      let hi ← upper
      endToken
      return .star (some lo) hi
  else return none

/-! ## Types and groups -/

/-- `<a, b>` right after a name, for generic arguments. -/
def genericOpen : P Bool := do
  if ← isChar '<' then token (bump); return true else return false

/-- If a parenthesised group is just a type, that type: `(t)`, or `((t))` and
so on, which is the parenthesised type `(t)`. -/
def Group0.asType? : Group0 → Option Type0
  | .choice [[.mk _ (.member none none t) _]] => some t
  | .choice [[.mk _ (.group none g _) _]] => (asType? g).map (.ofType2 ∘ .paren)
  | _ => none

mutual

partial def type0 : P Type0 := do type0From (← type1)

/-- The rest of a type choice that starts with `t`. -/
partial def type0From (t : Type1) : P Type0 := do
  let mut alts := #[t]
  while ← isTypeSlash do
    sym "/"
    alts := alts.push (← type1)
  return .choice alts.toList

partial def type1 : P Type1 := do type1Rest (← type2)

/-- A `type2` may be followed by a range or a control operator. -/
partial def type1Rest (t : Type2) : P Type1 := do
  if ← lookingAt "..." then
    sym "..."
    return .range t false (← type2)
  if ← lookingAt ".." then
    sym ".."
    return .range t true (← type2)
  if (← isChar '.') && (← peekAt 1).any isEAlpha then
    bump
    let op ← name
    return .ctrl t op (← type2)
  return .plain t

/-- A name with optional generic arguments, which must follow it directly. -/
partial def nameArgs : P (Name × List Type1) := do
  let pos ← curPos
  let s ← identRaw
  let n : Name := { str := s, pos }
  if ← isChar '<' then
    return (n, ← between "<" ">" (sepBy1 type1))
  endToken
  return (n, [])

partial def type2 : P Type2 := do
  let pos ← curPos
  if ← isValueStart then return .value (← value) pos
  match ← peek? with
  | none => fail "expected a type, but the file ends here"
  | some c =>
    if c == b '(' then
      return .paren (← between "(" ")" type0)
    else if c == b '{' then
      return .map (← between "{" "}" group0)
    else if c == b '[' then
      return .array (← between "[" "]" group0)
    else if c == b '~' then
      sym "~"
      let (n, args) ← nameArgs
      return .unwrap n args
    else if c == b '&' then
      sym "&"
      if ← isChar '(' then
        return .enum (← between "(" ")" group0) pos
      let (n, args) ← nameArgs
      return .enumRef n args
    else if c == b '#' then
      bump
      match ← peek? with
      | some d =>
        if isDigit d then
          bump
          let mt := d.toNat - '0'.toNat
          if mt == 6 && (← isChar '.') && (← peekAt 1) == some (b '<') then
            bump
            let num ← between "<" ">" type0
            return .tagOf num (← between "(" ")" type0) pos
          let ai ← if (← isChar '.') && (← peekAt 1).any isDigit then
              bump; pure (some (← uintRaw).1)
            else pure none
          if mt == 6 && (← isChar '(') then
            return .tag ai (← between "(" ")" type0) pos
          endToken
          return .major mt ai pos
      | none => pure ()
      endToken
      return .any pos
    else if isEAlpha c then
      let (n, args) ← nameArgs
      return .ref n args
    else fail s!"expected a type"

/-- `group`: entries separated by optional commas, and choices by `//`. -/
partial def group0 : P Group0 := do
  let mut alts : Array (List Item) := #[]
  repeat
    alts := alts.push (← grpchoice)
    if ← lookingAt "//" then sym "//" else break
  return .choice alts.toList

partial def grpchoice : P (List Item) := do
  let mut items : Array Item := #[]
  repeat
    let done ← match ← peek? with
      | none => pure true
      | some c => pure (c == b ')' || c == b ']' || c == b '}' || (← lookingAt "//"))
    if done then break
    let before ← takeComments
    let e ← grpent
    -- A comment on the entry's line, or on the line of the comma after it,
    -- belongs to the entry (commas may come first on the next line).
    let line ← lastLine
    if ← isChar ',' then sym ","
    let commaLine ← lastLine
    let after ← takeCommentsWhile fun p => p.line == line || p.line == commaLine
    items := items.push (.mk before e after)
  -- Comments on their own lines after the last entry stay with it.
  if let some (.mk before e after) := items.back? then
    let rest ← takeComments
    items := items.pop.push (.mk before e (after ++ rest))
  return items.toList

partial def grpent : P Entry := do
  let occ ← occur?
  if ← isChar '(' then
    let pos ← curPos
    let g ← between "(" ")" group0
    -- `(a / b) => c` and `(a) / b` use a parenthesised type, not a group.
    let typeFollows ← (do
      return (← lookingAt "=>") || (← isChar '^') || (← isTypeSlash) || (← lookingAt "..") ||
        ((← isChar '.') && (← peekAt 1).any isEAlpha))
    if typeFollows then
      let some t := Group0.asType? g
        | fail "a parenthesised group can't be used as a type here"
      return ← memberAfter occ (← type1Rest (.paren t))
    return .group occ g pos
  memberAfter occ (← type1)

/-- An entry whose first `type1` is `t1`: a key, or the start of the type. -/
partial def memberAfter (occ : Option Occ) (t1 : Type1) : P Entry := do
  if ← isChar '^' then
    sym "^"
    sym "=>"
    return .member occ (some (.type t1 true)) (← type0)
  if ← lookingAt "=>" then
    sym "=>"
    return .member occ (some (.type t1 false)) (← type0)
  if ← isChar ':' then
    let key ← match t1 with
      | .plain (.ref n []) => pure (MemberKey.bare n)
      | .plain (.value v pos) => pure (MemberKey.value v pos)
      | _ => fail "only a name or a value can come before ':'; use '=>' for other keys"
    sym ":"
    return .member occ (some key) (← type0)
  return .member occ none (← type0From t1)

end

/-! ## Rules and files -/

def rule : P Rule := do
  let before ← takeComments
  let pos ← curPos
  let s ← identRaw
  let n : Name := { str := s, pos }
  let params ← if ← isChar '<' then between "<" ">" (sepBy1 name)
    else endToken; pure []
  let assign ←
    if ← lookingAt "//=" then sym "//="; pure Assign.groupAlt
    else if ← lookingAt "/=" then sym "/="; pure Assign.typeAlt
    else if ← isChar '=' then sym "="; pure Assign.eq
    else fail s!"expected '=', '/=' or '//=' after the rule name {s}"
  let body ← match assign with
    | .typeAlt => Body.type <$> type0
    | .groupAlt => Body.group <$> grpent
    | .eq => do
      match ← grpent with
      | .member none none t => pure (Body.type t)
      | .group none g _ =>
        match Group0.asType? g with
        | some t => pure (Body.type (.ofType2 (.paren t)))
        | none => pure (Body.group (.group none g pos))
      | e => pure (Body.group e)
  -- Comments on the rule's last line, and indented ones after it, are its own.
  let line ← lastLine
  let afterSameLine ← match (← get).comments[0]? with
    | some (p, _) => pure ((← read).lineOf p == line)
    | none => pure true
  let after ← takeCommentsWhile fun p => p.line == line || p.col > 1
  return { name := n, params, assign, body, before, after, afterSameLine }

def file : P File := do
  skipWs
  let mut rules := #[]
  while !(← isEof) do
    rules := rules.push (← rule)
  if rules.isEmpty then fail "a CDDL file needs at least one rule (RFC 8610, Appendix B)"
  return { rules := rules.toList, trailing := ← takeComments }

/-- Run a parser on the whole of `contents`. -/
def run {α : Type} (p : P α) (contents : String) (fileName : String := "") : Except Error α :=
  let bytes := contents.toUTF8
  let src : Src :=
    { bytes, file := fileName, lineStarts := lineStartsOf bytes,
      charsBefore := charsBeforeOf bytes }
  match (p.run {}).run src with
  | .ok (a, _) => .ok a
  | .error e => .error { pos := src.toPos e.pos, msg := e.msg }

/-- Parse a CDDL file. `fileName` is only used in positions. -/
def parseFile (contents : String) (fileName : String := "") : Except Error File :=
  run file contents fileName

end Cwtch.Parse
