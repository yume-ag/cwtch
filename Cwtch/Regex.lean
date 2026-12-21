import Cwtch.Unicode
import Cwtch.Util

/-!
# Regular expressions for `.regexp`

RFC 8610 §3.8.3 uses the regular expressions of XML Schema (XSD, Appendix F of
its Part 2): a pattern matches a text string when it matches the *whole*
string, and there are no anchors (`^` and `$` are ordinary characters).

`Regex.parse` reads a pattern, which the resolver does once. `Regex.matches`
is what `.regexp` means: it compiles the pattern to a Thompson NFA and runs it
over the text, keeping the set of states it can be in, so it takes time linear
in the text (times the size of the pattern), whatever the pattern. It recurses
structurally, so the kernel can evaluate it.

The core keeps a `Regex.Compiled`: the `Regex` with its NFA, which the resolver
builds once. Its `matches` is `Regex.matches`; compiled code runs the stored NFA
instead (`@[csimp]`, ADR 0003), so a schema checked against many strings
compiles each pattern once. A pattern may compile to at most
`Regex.maxStates` states: nested repetitions multiply.

Supported: characters and escapes (`\n \r \t` and escaped metacharacters),
`.`, character classes (`[a-z]`, `[^0-9]`, and subtraction, `[a-z-[aeiou]]`),
`\s \S \d \D \w \W \i \I \c \C`, Unicode categories and blocks (`\p{Lu}`,
`\p{L}`, `\P{IsBasicLatin}`), groups, `|`, and `? * + {n} {n,} {n,m}`
(bounds up to 1000). Categories come from `Cwtch.Unicode`, which is generated
from the Unicode Character Database. `\i` and `\c` are the name characters of
XML 1.0 (fifth edition), as XSD 1.1 allows.
-/


namespace Cwtch

namespace Unicode

/-- The runs of `runsText`: the first code point and the category of each. -/
def runs : Array (Nat × Nat) :=
  let cs := runsText.toList.toArray
  (Array.range (cs.size / 7)).map fun i =>
    ((List.range 6).foldl (fun n j => n * 16 + cs[7 * i + j]!.hexVal?.getD 0) 0, let c := cs[7 * i + 6]!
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

/-- Thompson's construction: the states for `r` added to `nodes`, numbered from
`nodes.size`, which go on to state `next` once `r` has matched; and `r`'s first
state. Each state is added once, so this takes time linear in the result. -/
def Regex.compile : Regex → Nat → Array Regex.Node → Array Regex.Node × Nat
  | .empty, next, nodes => (nodes, next)
  | .chars c, next, nodes =>
    -- The size first: taken after the push, it would share `nodes`, and the
    -- push would copy it.
    let i := nodes.size
    (nodes.push (.char c next), i)
  | .seq a b, next, nodes =>
    let (nodes, sb) := b.compile next nodes
    a.compile sb nodes
  | .alt a b, next, nodes =>
    -- The split at `base` is filled in once both branches have their states.
    let base := nodes.size
    let (nodes, sa) := a.compile next (nodes.push .accept)
    let (nodes, sb) := b.compile next nodes
    (nodes.set! base (.split sa sb), base)
  | .star r, next, nodes =>
    -- The split at `base` either goes round `r` again or leaves.
    let base := nodes.size
    let (nodes, sr) := r.compile base (nodes.push .accept)
    (nodes.set! base (.split sr next), base)

/-- An NFA: its states (state 0 accepts) and the state it starts in. -/
structure Regex.NFA where
  nodes : Array Regex.Node
  start : Nat
  deriving Inhabited

/-- The NFA for `r`. -/
def Regex.toNFA (r : Regex) : Regex.NFA :=
  let (nodes, start) := r.compile 0 #[.accept]
  { nodes, start }

/-- The states reachable from `todo` without reading, added to `active`. The
states in `active` are those whose mark in `marks` is `gen`, so a new step
starts with no state active just by using a new `gen`. `fuel` bounds the
steps; each state is expanded once, so twice the number of states, plus
`todo`, is enough. -/
def Regex.NFA.closure (nodes : Array Regex.Node) (gen : Nat) :
    Nat → List Nat → Array Nat × Array Nat → Array Nat × Array Nat
  | 0, _, st => st
  | _ + 1, [], st => st
  | fuel + 1, s :: todo, (marks, active) =>
    -- A state out of range counts as already reached, so it is never added.
    if marks.getD s gen == gen then closure nodes gen fuel todo (marks, active)
    else
      let st := (marks.set! s gen, active.push s)
      match (nodes[s]? : Option Regex.Node) with
      | some (.split a b) => closure nodes gen fuel (a :: b :: todo) st
      | _ => closure nodes gen fuel todo st

/-- Whether the NFA, run over the whole of `s`, ends in its accepting state.
It keeps the states it can be in (`active`), and each step looks only at
those, so it takes time linear in `s` times the number of states at most. -/
def Regex.NFA.run (m : Regex.NFA) (s : String) : Bool :=
  let close (gen : Nat) (todo : List Nat) (marks : Array Nat) :=
    closure m.nodes gen (2 * m.nodes.size + todo.length + 2) todo (marks, #[])
  let step (st : Nat × Array Nat × Array Nat) (ch : Char) :=
    let (gen, marks, active) := st
    let todo := active.foldr (init := []) fun i todo =>
      match (m.nodes[i]? : Option Regex.Node) with
      | some (.char c next) => if c.matches ch then next :: todo else todo
      | _ => todo
    (gen + 1, close (gen + 1) todo marks)
  let (gen, marks, _) := s.toList.foldl step (1, close 1 [m.start] (Array.replicate m.nodes.size 0))
  marks.getD 0 0 == gen

/-- Whether the whole of `s` matches `r`. -/
def Regex.matches (r : Regex) (s : String) : Bool :=
  r.toNFA.run s

/-- A regular expression with its NFA, built once: what `.regexp` keeps, so
checking many strings against it compiles it only once. -/
structure Regex.Compiled where
  regex : Regex
  nfa : Regex.NFA
  nfa_eq : nfa = regex.toNFA

def Regex.Compiled.ofRegex (r : Regex) : Regex.Compiled := ⟨r, r.toNFA, rfl⟩

instance : Inhabited Regex.Compiled := ⟨.ofRegex default⟩

instance : Repr Regex.Compiled where
  reprPrec c p := Repr.addAppParen ("Regex.Compiled.ofRegex " ++ reprArg c.regex) p

/-- Whether the whole of `s` matches the expression: `Regex.matches`, which
compiled code replaces by running the NFA already built (`matches_eq`). -/
def Regex.Compiled.matches (c : Regex.Compiled) (s : String) : Bool :=
  c.regex.matches s

/-- `matches`, with the NFA already built. -/
def Regex.Compiled.matchesFast (c : Regex.Compiled) (s : String) : Bool :=
  c.nfa.run s

@[csimp] theorem Regex.Compiled.matches_eq : @Regex.Compiled.matches = @matchesFast := by
  funext c s
  simp only [Regex.Compiled.matches, matchesFast, Regex.matches, c.nfa_eq]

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

/-- `r` up to `n` times, as nested options: `(r(r(r)?)?)?`. This matches what `n`
copies of `r?` do, but after reading some copies only the next one is open, so
the NFA has a few states active rather than `n`. -/
def upTo (r : Regex) : Nat → Regex
  | 0 => .empty
  | 1 => opt r
  | n + 1 => opt (.seq r (upTo r n))

/-- Why a pattern can't be read. `unsupported` when it is a pattern XSD allows
but cwtch doesn't support yet; then `msg` says what, as a noun phrase. -/
structure Error where
  msg : String
  unsupported : Bool := false
  deriving Repr, BEq

/-- The parser's state: the characters left. -/
abbrev P := StateT (List Char) (Except Error)

/-- Stop at a pattern that is not one. -/
def fail {α : Type} (msg : String) : P α := throw { msg }

def peek : P (Option Char) := return (← get).head?
def next : P Char := do
  match ← get with
  | c :: cs => set cs; return c
  | [] => fail "the pattern ends too early"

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
    unless (← next) == '{' do fail s!"expected \{ after \\{c}"
    let mut name := ""
    repeat
      match ← next with
      | '}' => break
      | ch => name := name.push ch
    let set ← liftM (m := Except Error) ((property name).mapError fun msg => { msg })
    return if c == 'p' then set else .not set
  | 'i' => return nameStart
  | 'I' => return .not nameStart
  | 'c' => return nameChar
  | 'C' => return .not nameChar
  | c =>
    if "\\|.-^?*+{}()[]$".contains c then return ofChar c
    else fail s!"unknown escape \\{c}"

/-- A character in a class, as a single character when it is one. -/
def classChar : P (Option Char ⊕ CharClass) := do
  let c ← next
  if c == '\\' then
    let e ← escape
    match e with
    | .ranges [(a, b)] => if a == b then return .inl (some a) else return .inr e
    | _ => return .inr e
  else if c == '[' then fail "[ inside a class must be escaped, or follow - for subtraction"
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
    | [] => fail "a character class is not closed"
    | ']' :: _ => if first then fail "an empty character class" else discard next; return build acc
    | '-' :: '[' :: _ =>
      if first then fail "a class subtraction needs something to subtract from"
      discard next; discard next
      let sub ← charClass
      unless (← next) == ']' do fail "a class subtraction must come last in the class"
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
              if b < a then fail s!"the range {a}-{b} is backwards"
              items (acc ++ [.ranges [(a, b)]]) false
            | _ => fail "a range must end with a single character"
          | _ => fail "a character class is not closed"
        else items (acc ++ [ofChar a]) false
  items [] true

def number : P Nat := do
  let mut n := 0
  let mut any := false
  repeat
    match ← peek with
    | some c => if c.isDigit then discard next; n := n * 10 + (c.toNat - '0'.toNat); any := true else break
    | none => break
  unless any do fail "expected a number in {…}"
  return n

mutual
/-- These return the expression and the number of NFA states it compiles to
(`Regex.compile`), counted as the expression is read: the expression shares
the repeated parts of `{n,m}`, but the NFA has a copy of each. -/
partial def regExp : P (Regex × Nat) := do
  let mut (r, n) ← branch
  while (← peek) == some '|' do
    discard next
    let (b, m) ← branch
    (r, n) := (.alt r b, n + 1 + m)
  return (r, n)

partial def branch : P (Regex × Nat) := do
  let mut r := Regex.empty
  let mut n := 0
  repeat
    match ← peek with
    | none | some '|' | some ')' => break
    | some _ =>
      let (p, m) ← piece
      r := if r matches .empty then p else .seq r p
      n := n + m
  return (r, n)

partial def piece : P (Regex × Nat) := do
  let (a, n) ← atom
  match ← peek with
  | some '?' => discard next; return (opt a, n + 1)
  | some '*' => discard next; return (.star a, n + 1)
  | some '+' => discard next; return (.seq a (.star a), 2 * n + 1)
  | some '{' =>
    discard next
    let lo ← number
    let hi : Option Nat ← match ← next with
      | '}' => pure (some lo)
      | ',' =>
        if (← peek) == some '}' then discard next; pure none
        else
          let hi ← number
          unless (← next) == '}' do fail "expected } after {n,m"
          pure (some hi)
      | _ => fail "expected } or , in {…}"
    if lo > 1000 || hi.any (· > 1000) then
      throw { msg := "a repetition count above 1000", unsupported := true }
    match hi with
    | none => return (.seq (times a lo) (.star a), lo * n + n + 1)
    | some hi =>
      if hi < lo then fail s!"in \{{lo},{hi}} the upper bound is below the lower one"
      return (.seq (times a lo) (upTo a (hi - lo)), lo * n + (hi - lo) * (n + 1))
  | _ => return (a, n)

partial def atom : P (Regex × Nat) := do
  match ← next with
  | '(' =>
    let r ← regExp
    unless (← next) == ')' do fail "a group is not closed"
    return r
  | '[' => return (.chars (← charClass), 1)
  | '.' => return (.chars (neg (.ranges [('\n', '\n'), ('\r', '\r')])), 1)
  | '\\' => return (.chars (← escape), 1)
  | c =>
    if "?*+{}])".contains c then fail s!"{c} has nothing to apply to; escape it as \\{c}"
    return (.chars (ofChar c), 1)
end

end Regex

/-- The most NFA states a pattern may compile to. A repetition copies what it
repeats, so nested ones multiply: `(a{1000}){1000}` would need a million. -/
def Regex.maxStates : Nat := 10000

/-- Read an XSD regular expression. -/
def Regex.parse (pattern : String) : Except Regex.Error Regex := do
  let ((r, n), rest) ← Regex.regExp.run pattern.toList
  unless rest.isEmpty do throw { msg := s!"unexpected {rest.head!} in the pattern" }
  -- With its accepting state.
  if n + 1 > maxStates then
    throw { msg := s!"a pattern that compiles to {n + 1} states, more than {maxStates}",
            unsupported := true }
  return r

end Cwtch
