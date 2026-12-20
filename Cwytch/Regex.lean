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
`.`, character classes (`[a-z]`, `[^0-9]`), `\s \S \d \D \w \W`, groups,
`|`, and `? * + {n} {n,} {n,m}` (bounds up to 1000). Approximations: `\d` is
the ASCII digits (XSD: all Unicode digits), and `\w` is everything but ASCII
punctuation, separators and controls (XSD also excludes non-ASCII ones).
Not supported yet: `\p{…}` and `\P{…}`, `\i \I \c \C`, and class subtraction
(`[a-z-[aeiou]]`).
-/

namespace Cwytch

/-- A set of characters: those in the ranges, or (`neg`) those not in them. -/
structure CharClass where
  neg : Bool := false
  ranges : List (Char × Char)
  deriving Repr, DecidableEq, Inhabited

def CharClass.matches (c : CharClass) (ch : Char) : Bool :=
  (c.ranges.any fun (lo, hi) => decide (lo ≤ ch) && decide (ch ≤ hi)) != c.neg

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

def ofChar (c : Char) : CharClass := { ranges := [(c, c)] }

def digit : CharClass := { ranges := [('0', '9')] }
def space : CharClass := { ranges := [(' ', ' '), ('\t', '\t'), ('\n', '\n'), ('\r', '\r')] }
/-- Not a word character: ASCII punctuation, separators and controls. -/
def nonWord : CharClass :=
  { ranges := [(Char.ofNat 0, '/'), (':', '@'), ('[', '`'), ('{', Char.ofNat 0x7f)] }
def neg (c : CharClass) : CharClass := { c with neg := !c.neg }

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
  | 'p' | 'P' => throw s!"\\{c}\{…} (Unicode categories) is not supported yet"
  | 'i' | 'I' | 'c' | 'C' => throw s!"\\{c} (XML name characters) is not supported yet"
  | c =>
    if "\\|.-^?*+{}()[]$".contains c then return ofChar c
    else throw s!"unknown escape \\{c}"

/-- A character in a class, as a single character when it is one. -/
def classChar : P (Option Char ⊕ CharClass) := do
  let c ← next
  if c == '\\' then
    let e ← escape
    match e.neg, e.ranges with
    | false, [(a, b)] => if a == b then return .inl (some a) else return .inr e
    | _, _ => return .inr e
  else if c == '[' then throw "class subtraction ([a-[b]]) is not supported yet"
  else return .inl (some c)

/-- After `[`: the class, up to `]`. -/
partial def charClass : P CharClass := do
  let neg ← if (← peek) == some '^' then do discard next; pure true else pure false
  let rec items (acc : List (Char × Char)) (first : Bool) : P (List (Char × Char)) := do
    match ← peek with
    | none => throw "a character class is not closed"
    | some ']' => if first then throw "an empty character class" else discard next; return acc
    | some _ =>
      match ← classChar with
      | .inr c =>
        if c.neg then throw "a negated escape inside a class is not supported yet"
        items (acc ++ c.ranges) false
      | .inl none => items acc false
      | .inl (some a) =>
        -- `a-b`, unless `-` is last.
        if (← peek) == some '-' then
          match (← get) with
          | _ :: ']' :: _ => items (acc ++ [(a, a)]) false
          | _ :: _ :: _ =>
            discard next
            match ← classChar with
            | .inl (some b) =>
              if b < a then throw s!"the range {a}-{b} is backwards"
              items (acc ++ [(a, b)]) false
            | _ => throw "a range must end with a single character"
          | _ => throw "a character class is not closed"
        else items (acc ++ [(a, a)]) false
  return { neg, ranges := ← items [] true }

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
  | '.' => return .chars (neg { ranges := [('\n', '\n'), ('\r', '\r')] })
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
