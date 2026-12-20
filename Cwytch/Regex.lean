import Cwytch.Unicode

/-!
# Regular expressions for `.regexp`

RFC 8610 §3.8.3 uses the regular expressions of XML Schema (XSD, Appendix F of
its Part 2): a pattern matches a text string when it matches the *whole*
string, and there are no anchors (`^` and `$` are ordinary characters).

`Regex.parse` reads a pattern; the resolver does this once, and the core
keeps the parsed `Regex`. `Regex.matches` is what `.regexp` means: it compiles
the pattern to a Thompson NFA and runs it over the text, keeping the set of
states it can be in, so it takes time linear in the text (times the size of
the pattern), whatever the pattern. It recurses structurally, so the kernel
can evaluate it.

Supported: characters and escapes (`\n \r \t` and escaped metacharacters),
`.`, character classes (`[a-z]`, `[^0-9]`, and subtraction, `[a-z-[aeiou]]`),
`\s \S \d \D \w \W \i \I \c \C`, Unicode categories and blocks (`\p{Lu}`,
`\p{L}`, `\P{IsBasicLatin}`), groups, `|`, and `? * + {n} {n,} {n,m}`
(bounds up to 1000). Categories come from `Cwytch.Unicode`, which is generated
from the Unicode Character Database. `\i` and `\c` are the name characters of
XML 1.0 (fifth edition), as XSD 1.1 allows.
-/


namespace Cwytch

namespace Unicode

/-- The runs of `runsText`: the first code point and the category of each. -/
def runs : Array (Nat × Nat) :=
  let cs := runsText.toList.toArray
  let hexDigit (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  (Array.range (cs.size / 7)).map fun i =>
    ((List.range 6).foldl (fun n j => n * 16 + hexDigit cs[7 * i + j]!) 0, let c := cs[7 * i + 6]!
     if c ≥ 'a' then c.toNat - 'a'.toNat + 26 else c.toNat - 'A'.toNat)

/-- The run holding code point `n`, between runs `lo` and `hi`: the last one
that starts at or before `n`. -/
def findRun (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if runs[mid]!.1 ≤ n then findRun n fuel mid hi else findRun n fuel lo mid

/-- The general category of a character, such as `Lu`. -/
def category (c : Char) : String :=
  categories[runs[findRun c.toNat 32 0 runs.size]!.2]!

end Unicode

/-- A set of characters. -/
inductive CharClass where
  | ranges (rs : List (Char × Char))
  /-- A general category, such as `Lu`, or a whole major one, such as `L`. -/
  | cat (name : String)
  | not (c : CharClass)
  | union (a b : CharClass)
  /-- `a` without `b`: class subtraction. -/
  | diff (a b : CharClass)
  deriving Repr, DecidableEq, Inhabited

def CharClass.matches : CharClass → Char → Bool
  | .ranges rs, ch => rs.any fun (lo, hi) => decide (lo ≤ ch) && decide (ch ≤ hi)
  | .cat n, ch =>
    let c := Unicode.category ch
    if n.length == 1 then c.toList.head? == n.toList.head? else c == n
  | .not c, ch => !c.matches ch
  | .union a b, ch => a.matches ch || b.matches ch
  | .diff a b, ch => a.matches ch && !b.matches ch

inductive Regex where
  /-- Matches the empty string. -/
  | empty
  | chars (c : CharClass)
  | seq (a b : Regex)
  | alt (a b : Regex)
  | star (r : Regex)
  deriving Repr, DecidableEq, Inhabited

/-! ## Matching -/

/-- A state of the NFA. State 0 accepts. -/
inductive Regex.Node where
  | accept
  /-- Read a character in the class, then go to `next`. -/
  | char (c : CharClass) (next : Nat)
  /-- Go to either state, reading nothing. -/
  | split (a b : Nat)
  deriving Inhabited

/-- Thompson's construction: the states for `r`, numbered from `base`, which
go on to state `next` once `r` has matched; and `r`'s first state. -/
def Regex.compile : Regex → Nat → Nat → List Regex.Node × Nat
  | .empty, next, _ => ([], next)
  | .chars c, next, base => ([.char c next], base)
  | .seq a b, next, base =>
    let (nb, sb) := b.compile next base
    let (na, sa) := a.compile sb (base + nb.length)
    (nb ++ na, sa)
  | .alt a b, next, base =>
    let (na, sa) := a.compile next (base + 1)
    let (nb, sb) := b.compile next (base + 1 + na.length)
    (.split sa sb :: (na ++ nb), base)
  | .star r, next, base =>
    -- The split at `base` either goes round `r` again or leaves.
    let (nr, sr) := r.compile base (base + 1)
    (.split sr next :: nr, base)

/-- The states reachable from `todo` without reading, added to `seen`.
`fuel` bounds the steps; each state is expanded once, so twice the number of
states, plus `todo`, is enough. -/
def Regex.closure (nodes : Array Regex.Node) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, s :: todo, seen =>
    if seen.contains s then closure nodes fuel todo seen
    else match (nodes[s]? : Option Regex.Node) with
      | some (.split a b) => closure nodes fuel (a :: b :: todo) (s :: seen)
      | _ => closure nodes fuel todo (s :: seen)

/-- Whether the whole of `s` matches `r`. -/
def Regex.matches (r : Regex) (s : String) : Bool :=
  let (ns, start) := r.compile 0 1
  let nodes : Array Regex.Node := (Regex.Node.accept :: ns).toArray
  let fuel := 2 * nodes.size + 2
  let close (states : List Nat) := closure nodes (fuel + states.length) states []
  let step (states : List Nat) (ch : Char) : List Nat :=
    close (states.filterMap fun st => match (nodes[st]? : Option Regex.Node) with
      | some (.char c next) => if c.matches ch then some next else none
      | _ => none)
  (s.toList.foldl step (close [start])).contains 0

/-! ## Parsing -/

namespace Regex

def ofChar (c : Char) : CharClass := .ranges [(c, c)]

/-- `\d`: the decimal digits of every script. -/
def digit : CharClass := .cat "Nd"
def space : CharClass := .ranges [(' ', ' '), ('\t', '\t'), ('\n', '\n'), ('\r', '\r')]
/-- `\W`: punctuation, separators and other characters (XSD's
`[\p{P}\p{Z}\p{C}]`). -/
def nonWord : CharClass := .union (.cat "P") (.union (.cat "Z") (.cat "C"))
def neg (c : CharClass) : CharClass := .not c

def codeRanges (rs : List (Nat × Nat)) : CharClass :=
  .ranges (rs.map fun (a, b) => (Char.ofNat a, Char.ofNat b))

/-- `\i`: the characters that can start an XML name (XML 1.0, fifth edition). -/
def nameStart : CharClass := codeRanges [(0x3A, 0x3A), (0x41, 0x5A), (0x5F, 0x5F), (0x61, 0x7A),
  (0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0x2FF), (0x370, 0x37D), (0x37F, 0x1FFF), (0x200C, 0x200D),
  (0x2070, 0x218F), (0x2C00, 0x2FEF), (0x3001, 0xD7FF), (0xF900, 0xFDCF), (0xFDF0, 0xFFFD),
  (0x10000, 0xEFFFF)]
/-- `\c`: the characters of an XML name. -/
def nameChar : CharClass := .union nameStart (codeRanges [(0x2D, 0x2E), (0x30, 0x39), (0xB7, 0xB7),
  (0x300, 0x36F), (0x203F, 0x2040)])

/-- `\p{name}`: a general category (`Lu`), a major one (`L`), or a block
(`IsBasicLatin`). -/
def property (name : String) : Except String CharClass :=
  match Unicode.blocks.find? (fun (b, _, _) => "Is" ++ b == name) with
  | some (_, lo, hi) =>
    -- Surrogates (D800 to DFFF) are not characters.
    if 0xD800 ≤ lo && hi ≤ 0xDFFF then .ok (.ranges []) else .ok (codeRanges [(lo, hi)])
  | none =>
    if ["L", "M", "N", "P", "Z", "S", "C"].contains name || Unicode.categories.contains name then
      .ok (.cat name)
    else .error s!"unknown Unicode category or block \\p\{{name}}"

/-- `r` repeated `n` times. -/
def times (r : Regex) : Nat → Regex
  | 0 => .empty
  | n + 1 => .seq r (times r n)

def opt (r : Regex) : Regex := .alt r .empty

/-- The parser's state: the characters left. -/
abbrev P := StateT (List Char) (Except String)

def peek : P (Option Char) := return (← get).head?
def next : P Char := do
  match ← get with
  | c :: cs => set cs; return c
  | [] => throw "the pattern ends too early"

/-- After `\`: a class of characters. -/
def escape : P CharClass := do
  let c ← next
  match c with
  | 'n' => return ofChar '\n'
  | 'r' => return ofChar '\r'
  | 't' => return ofChar '\t'
  | 's' => return space
  | 'S' => return neg space
  | 'd' => return digit
  | 'D' => return neg digit
  | 'w' => return neg nonWord
  | 'W' => return nonWord
  | 'p' | 'P' =>
    unless (← next) == '{' do throw s!"expected \{ after \\{c}"
    let mut name := ""
    repeat
      match ← next with
      | '}' => break
      | ch => name := name.push ch
    let set ← liftM (m := Except String) (property name)
    return if c == 'p' then set else .not set
  | 'i' => return nameStart
  | 'I' => return .not nameStart
  | 'c' => return nameChar
  | 'C' => return .not nameChar
  | c =>
    if "\\|.-^?*+{}()[]$".contains c then return ofChar c
    else throw s!"unknown escape \\{c}"

/-- A character in a class, as a single character when it is one. -/
def classChar : P (Option Char ⊕ CharClass) := do
  let c ← next
  if c == '\\' then
    let e ← escape
    match e with
    | .ranges [(a, b)] => if a == b then return .inl (some a) else return .inr e
    | _ => return .inr e
  else if c == '[' then throw "[ inside a class must be escaped, or follow - for subtraction"
  else return .inl (some c)

/-- After `[`: the class, up to `]`. A class can end with a subtraction,
`-[…]`, which takes the characters of another class away. -/
partial def charClass : P CharClass := do
  let neg ← if (← peek) == some '^' then do discard next; pure true else pure false
  let build (parts : List CharClass) : CharClass :=
    let u := match parts.reverse with
      | [] => .ranges []
      | p :: ps => ps.foldl (fun acc q => .union q acc) p
    if neg then .not u else u
  let rec items (acc : List CharClass) (first : Bool) : P CharClass := do
    match ← get with
    | [] => throw "a character class is not closed"
    | ']' :: _ => if first then throw "an empty character class" else discard next; return build acc
    | '-' :: '[' :: _ =>
      if first then throw "a class subtraction needs something to subtract from"
      discard next; discard next
      let sub ← charClass
      unless (← next) == ']' do throw "a class subtraction must come last in the class"
      return .diff (build acc) sub
    | _ =>
      match ← classChar with
      | .inr c => items (acc ++ [c]) false
      | .inl none => items acc false
      | .inl (some a) =>
        -- `a-b`, unless `-` is last or starts a subtraction.
        if (← peek) == some '-' then
          match (← get) with
          | _ :: ']' :: _ | _ :: '[' :: _ => items (acc ++ [ofChar a]) false
          | _ :: _ :: _ =>
            discard next
            match ← classChar with
            | .inl (some b) =>
              if b < a then throw s!"the range {a}-{b} is backwards"
              items (acc ++ [.ranges [(a, b)]]) false
            | _ => throw "a range must end with a single character"
          | _ => throw "a character class is not closed"
        else items (acc ++ [ofChar a]) false
  items [] true

def number : P Nat := do
  let mut n := 0
  let mut any := false
  repeat
    match ← peek with
    | some c => if c.isDigit then discard next; n := n * 10 + (c.toNat - '0'.toNat); any := true else break
    | none => break
  unless any do throw "expected a number in {…}"
  return n

mutual
partial def regExp : P Regex := do
  let mut r ← branch
  while (← peek) == some '|' do
    discard next
    r := .alt r (← branch)
  return r

partial def branch : P Regex := do
  let mut r := Regex.empty
  repeat
    match ← peek with
    | none | some '|' | some ')' => break
    | some _ =>
      let p ← piece
      r := if r matches .empty then p else .seq r p
  return r

partial def piece : P Regex := do
  let a ← atom
  match ← peek with
  | some '?' => discard next; return opt a
  | some '*' => discard next; return .star a
  | some '+' => discard next; return .seq a (.star a)
  | some '{' =>
    discard next
    let lo ← number
    let hi : Option Nat ← match ← next with
      | '}' => pure (some lo)
      | ',' =>
        if (← peek) == some '}' then discard next; pure none
        else
          let hi ← number
          unless (← next) == '}' do throw "expected } after {n,m"
          pure (some hi)
      | _ => throw "expected } or , in {…}"
    if lo > 1000 || hi.any (· > 1000) then throw "a repetition count above 1000 is not supported yet"
    match hi with
    | none => return .seq (times a lo) (.star a)
    | some hi =>
      if hi < lo then throw s!"in \{{lo},{hi}} the upper bound is below the lower one"
      return .seq (times a lo) (times (opt a) (hi - lo))
  | _ => return a

partial def atom : P Regex := do
  match ← next with
  | '(' =>
    let r ← regExp
    unless (← next) == ')' do throw "a group is not closed"
    return r
  | '[' => return .chars (← charClass)
  | '.' => return .chars (neg (.ranges [('\n', '\n'), ('\r', '\r')]))
  | '\\' => return .chars (← escape)
  | c =>
    if "?*+{}])".contains c then throw s!"{c} has nothing to apply to; escape it as \\{c}"
    return .chars (ofChar c)
end

end Regex

/-- Read an XSD regular expression. -/
def Regex.parse (pattern : String) : Except String Regex := do
  let (r, rest) ← Regex.regExp.run pattern.toList
  unless rest.isEmpty do throw s!"unexpected {rest.head!} in the pattern"
  return r

end Cwytch
