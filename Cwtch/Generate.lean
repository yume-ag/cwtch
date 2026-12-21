import Std.Data.HashSet
import Std.Data.HashMap
import Cwtch.Soundness
import Cwtch.CBOR.Encode
import Cwtch.CBOR.RoundTrip

/-!
# Generating valid data

Values for a rule, at random from a seed. A value is built by walking the
rule's type the generative way: pick one alternative of a choice, a number of
repetitions for an occurrence, then each part. That only proposes a candidate.
Under the PEG semantics a value can be built that way and still not match:
`[* uint, uint]` builds `[1, 2]`, but the greedy `*` takes both numbers and
leaves the last `uint` nothing. So every candidate is then checked by the
validator, and only those it accepts are kept; by `sound` each comes with a
derivation that it matches (`Generated.derivation`).

The candidates the validator refuses are kept apart: they are exactly the
data on which the generative reading and the PEG reading of the schema differ.

Building is bounded twice: by a depth, which each step down the type uses up,
so a recursive rule ends in its non-recursive alternatives; and by a number of
steps for the whole value, so that trying alternatives one after another
can't take long. Choices are flattened first, so that each alternative of
`a / b / c` is as likely as the others, and they are tried in a random order:
if the first fails to build (out of depth, say), the next is tried.

Numbers favour the edges: the ends of a range, 0, and the points where CBOR's
encoding of an integer gets longer (23 and 24, 255 and 256, ...).

Controls are built directly where that is easy: a `.size` as the kind of item
the type it restricts is (bytes for `bytes .size 32`), strings for `.regexp`
from the expression, bits for `.bits` from its control. Otherwise `a .and b`
builds one side and keeps the value if the other accepts it. A map key built
twice is dropped, and the validator decides whether the map still matches.
-/

namespace Cwtch.Gen

/-! ## Randomness -/

/-- SplitMix64 (Steele, Lea and Flood, 2014): a small generator with good
statistics, whose state is one word. Draws go through core's `RandomGen`
(`randNat`), but the generator is our own rather than `StdGen`, so that a seed
gives the same values whatever core does, and another implementation of
SplitMix64 can reproduce them. -/
structure SplitMix where
  s : UInt64

/-- The next word, and the next state. -/
def SplitMix.step (g : SplitMix) : UInt64 × SplitMix :=
  let s := g.s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

instance : RandomGen SplitMix where
  range _ := (0, 2 ^ 64 - 1)
  next g := let (w, g) := g.step; (w.toNat, g)
  split g := let (w, g) := g.step; (g, ⟨w⟩)

structure St where
  rng : SplitMix
  /-- Steps left for building this value. -/
  steps : Nat
  /-- Whether some part ran out of depth: what to blame, if nothing builds
  and steps are left. -/
  outOfDepth : Bool := false

/-- Building a value: it can fail (an empty choice, or out of depth or steps),
and the state carries on past a failure, so the steps a failed attempt used
stay used. -/
abbrev Gen := OptionT (StateM St)

/-- Out of depth: fail, and say so. -/
def outOfDepth {α : Type} : Gen α := do
  modify fun st => { st with outOfDepth := true }
  failure

/-- A number in `[0, n)`, or 0 if `n` is 0. -/
def below (n : Nat) : Gen Nat :=
  if n = 0 then return 0
  else modifyGet fun st => let (x, g) := randNat st.rng 0 (n - 1); (x, { st with rng := g })

/-- True one time in `n`. -/
def oneIn (n : Nat) : Gen Bool := return (← below n) == 0

def oneOf {α : Type} [Inhabited α] (xs : List α) : Gen α := do
  if xs.isEmpty then failure
  return xs[← below xs.length]!

def shuffle {α : Type} (xs : List α) : Gen (List α) := do
  let mut a := xs.toArray
  for i in [0:a.size] do
    let j := i + (← below (a.size - i))
    a := a.swapIfInBounds i j
  return a.toList

/-- The first of `gs` that builds. -/
def firstOk {α : Type} (gs : List (Gen α)) : Gen α :=
  gs.foldr (· <|> ·) failure

/-- `g`, tried up to `n` times. -/
def retry {α : Type} : Nat → Gen α → Gen α
  | 0, _ => failure
  | n + 1, g => g <|> retry n g

def tick : Gen Unit := do
  let st ← get
  if st.steps = 0 then failure
  set { st with steps := st.steps - 1 }

/-! ## Primitive values -/

/-- Where CBOR's encoding of an integer changes length, and other edges. -/
def edges : List Int :=
  [0, 1, 23, 24, 255, 256, 65535, 65536, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 64 - 1,
   -1, -24, -25, -256, -257, -65536, -65537, -2 ^ 32, -2 ^ 32 - 1, -2 ^ 64]

/-- An integer in `[lo, hi]`: half the time an edge (an end of the range, one
in from an end, or one of `edges` inside it); otherwise near `lo`, or anywhere. -/
def intIn (lo hi : Int) : Gen Int := do
  if hi < lo then failure
  let pool := [lo, hi, lo + 1, hi - 1] ++ edges |>.filter fun i => lo ≤ i && i ≤ hi
  if ← oneIn 2 then oneOf pool
  else if ← oneIn 2 then return lo + (← below ((hi - lo).toNat.min 1000 + 1))
  else return lo + (← below ((hi - lo).toNat + 1))

def maxUint : Int := 2 ^ 64 - 1

/-- A CBOR integer of either major type. -/
def anyInt : Gen CBOR := CBOR.ofInt <$> intIn (-2 ^ 64) maxUint

def textChars : List Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789 -_.".toList

/-- A string of `n` characters, mostly ASCII; now and then one from further out. -/
def textOf (n : Nat) : Gen String := do
  let mut s := ""
  for _ in [0:n] do
    s := s.push (← if ← oneIn 16 then oneOf ['é', 'ß', 'Ω', '中', '😀'] else oneOf textChars)
  return s

/-- A short length: usually under 8, sometimes up to 32. -/
def shortLen : Gen Nat := do
  if ← oneIn 4 then below 33 else below 8

def bytesOf (n : Nat) : Gen (List UInt8) := do
  let mut b := []
  for _ in [0:n] do
    b := (← below 256).toUInt8 :: b
  return b

/-- The simple value numbered `n`. -/
def simpleOf : Nat → CBOR
  | 20 => .bool false
  | 21 => .bool true
  | 22 => .null
  | 23 => .undefined
  | n => .simple n

/-- A float of width `w`, as any bit pattern of that width. -/
def floatOf (w : FloatWidth) : Gen CBOR := do
  return .float w (← below (2 ^ (8 * w.bytes)))

/-- A small value of any kind, for `any` and as a candidate for `.ne`. -/
def anyScalar : Gen CBOR := do
  match ← below 8 with
  | 0 => .uint <$> (Int.toNat <$> intIn 0 maxUint)
  | 1 => .nint <$> (Int.toNat <$> intIn 0 maxUint)
  | 2 => do return .text (← textOf (← shortLen))
  | 3 => do return .bytes (← bytesOf (← shortLen))
  | 4 => .bool <$> oneIn 2
  | 5 => return .null
  | 6 => floatOf .double
  | _ => return .undefined

/-- Characters to try for a class that isn't a range: printable ASCII, and a few
from further out (a letter, a digit, a symbol, an emoji). -/
def charPool : List Char :=
  (List.range 95).map (fun i => Char.ofNat (i + 32)) ++ ['é', 'ß', 'Ω', '中', '١', 'Ⅻ', '€', '😀']

/-- A character that may be in class `c`: one from a range of it, or from
`charPool`. -/
def charCandidate : CharClass → Gen Char
  | .ranges rs => do
    if rs.isEmpty then failure
    let (lo, hi) := rs[← below rs.length]!
    return Char.ofNat (lo.toNat + (← below (hi.toNat - lo.toNat + 1)))
  | .union a b => do if ← oneIn 2 then charCandidate a else charCandidate b
  | .diff a _ => charCandidate a
  | _ => oneOf charPool

/-- A character in class `c`. -/
def charIn (c : CharClass) : Gen Char :=
  retry 16 do
    let ch ← charCandidate c
    if c.matches ch then return ch else failure

/-- A string `r` matches: each repetition 0 to 3 times. -/
def regexText : Regex → Gen String
  | .empty => return ""
  | .chars c => (·.toString) <$> charIn c
  | .seq a b => return (← regexText a) ++ (← regexText b)
  | .alt a b => do if ← oneIn 2 then regexText a <|> regexText b else regexText b <|> regexText a
  | .star r => do
    let mut s := ""
    for _ in [0:← below 4] do s := s ++ (← regexText r)
    return s

/-- The greatest integer at most `n`. -/
def numFloor (n : Num) : Int :=
  let up := n.s * 2 ^ n.p.toNat * 5 ^ n.q.toNat
  up / (2 ^ (-n.p).toNat * 5 ^ (-n.q).toNat)

/-- A double near `[lo, hi]`: an end, or an integer or a half in between. -/
def floatNear (lo hi : Num) : Gen CBOR := do
  let x ← match ← below 3 with
    | 0 => oneOf [lo, hi]
    | 1 => Num.ofInt <$> intIn (numFloor lo) (numFloor hi + 1)
    | _ => do pure { s := 2 * (← intIn (numFloor lo) (numFloor hi)) + 1, p := -1 : Num }
  return .float .double x.toDoubleBits

/-- The kinds of item `.size` applies to. -/
inductive SizeKind where
  | text
  | bytes
  | uint
  deriving Inhabited, BEq

/-- The longest string generated, in bytes (64 KiB): a `.size` that asks for
more is cut down to it, or builds nothing if it asks for at least more. -/
def maxLen : Nat := 65536

/-- An item of kind `k` whose size is between `lo` and `hi` bytes: a string
of at most `maxLen` bytes, and an integer of at most 8 bytes, since a wider
one can't be written. -/
def sized (k : SizeKind) (lo hi : Nat) : Gen CBOR :=
  match k with
  -- ASCII text, so that characters are bytes.
  | .text => do
    let n := (← intIn lo (min hi maxLen)).toNat
    return .text (String.ofList (← (List.range n).mapM fun _ => oneOf textChars))
  | .bytes => do return .bytes (← bytesOf (← intIn lo (min hi maxLen)).toNat)
  | .uint => do return .uint (← intIn 0 (2 ^ (8 * min hi 8) - 1)).toNat

/-- A candidate for a primitive type: not always one it matches (`.ne`, say),
so `prim` checks it. -/
def primCandidate : Ty → Gen CBOR
  | .any => anyScalar
  | .eqVal c => return c
  | .simpleIn lo hi => do
    let n := (← intIn lo hi).toNat
    if 24 ≤ n && n ≤ 31 then failure
    return simpleOf n
  | .uint => .uint <$> (Int.toNat <$> intIn 0 maxUint)
  | .nint => .nint <$> (Int.toNat <$> intIn 0 maxUint)
  | .tstr => do return .text (← textOf (← shortLen))
  | .bstr => do return .bytes (← bytesOf (← shortLen))
  | .bool => .bool <$> oneIn 2
  | .null => return .null
  | .undefined => return .undefined
  | .intLit i => return CBOR.ofInt i
  | .textLit s => return .text s
  | .bytesLit b => return .bytes b
  | .boolLit b => return .bool b
  | .range lo hi => CBOR.ofInt <$> intIn lo hi
  | .rangeOf (.intLit lo) (.intLit hi) incl => CBOR.ofInt <$> intIn lo (if incl then hi else hi - 1)
  | .sizeIn lo hi => do sized (← oneOf [.text, .bytes, .uint]) lo hi
  -- From the side of `n` the comparison allows.
  | .cmp op n => match n.toInt?, op with
    | some k, .lt => CBOR.ofInt <$> intIn (k - 65536) (k - 1)
    | some k, .le => CBOR.ofInt <$> intIn (k - 65536) k
    | some k, .gt => CBOR.ofInt <$> intIn (k + 1) (k + 65536)
    | some k, .ge => CBOR.ofInt <$> intIn k (k + 65536)
    | none, _ => floatNear { n with s := n.s - 2 ^ 20 } { n with s := n.s + 2 ^ 20 }
  | .neVal _ => anyScalar
  | .regexp _ r => .text <$> regexText r.regex
  | .floatW w => floatOf w
  | .floatLit n => return .float .double n.toDoubleBits
  | .rangeF lo hi _ => floatNear lo hi
  | _ => failure

/-- A value of a primitive type: candidates until one matches. -/
def prim (t : Ty) : Gen CBOR :=
  retry 8 do
    let v ← primCandidate t
    if primMatch t v then return v else failure

/-! ## Structure -/

/-- The alternatives of a type choice, flattened. -/
def tyAlts : Ty → List Ty
  | .alt a b => tyAlts a ++ tyAlts b
  | t => [t]

/-- The alternatives of a group choice, flattened. -/
def groupAlts : Group → List Group
  | .alt a b => groupAlts a ++ groupAlts b
  | g => [g]

/-- The members of a map, each key kept only the first time, as keys compare
(`CBOR.dupKey?`). -/
def distinctKeys (kvs : List (CBOR × CBOR)) : List (CBOR × CBOR) :=
  let fuel := CBOR.depthPairs kvs + 1
  kvs.foldl (fun acc (k, v) =>
    if acc.any (fun (k', _) => CBOR.eqNested fuel k k') then acc else acc ++ [(k, v)]) []

/-- What building needs besides the schema. -/
structure Config where
  /-- How deep a value may be, counting each step down the schema. -/
  depth : Nat := 48
  /-- Fuel for the validator, which checks candidates and conditions. -/
  fuel : Nat := defaultFuel
  /-- Steps for building one value. -/
  steps : Nat := 20000
  /-- From this much depth left, occurrences take their least count, so that
  values close up. -/
  shallow : Nat := 12
  deriving Inhabited

variable (S : Schema) (cfg : Config)

/-- The kind of item every value of `t` is, if `.size` applies to it, looking
through references and the left of `.and`, `d` steps deep. -/
def sizeKind : Nat → Ty → Option SizeKind
  | 0, _ => none
  | d + 1, t => match t with
    | .tstr | .textLit _ | .regexp _ _ => some .text
    | .bstr | .bytesLit _ => some .bytes
    | .uint => some .uint
    | .range lo _ => if 0 ≤ lo then some .uint else none
    | .ref n args => (S.type? n args).bind (sizeKind d)
    | .and a _ => sizeKind d a
    | .alt a b => match sizeKind d a, sizeKind d b with
      | some x, some y => if x == y then some x else none
      | _, _ => none
    | _ => none

/-- Whether the validator accepts `v` as a `t`. -/
def accepts (t : Ty) (v : CBOR) : Bool := checkTy S cfg.fuel t v == some true

/-- How many times an occurrence `o` repeats, with `d` depth left: its least
count when shallow; otherwise a quarter of the time the least, a quarter of
the time the most (if that is near), and otherwise up to three more than the
least. -/
def count (o : Occ) (d : Nat) : Gen Nat := do
  if d ≤ cfg.shallow then return o.lo
  let room := match o.hi with | some h => h - o.lo | none => 3
  if ← oneIn 4 then return o.lo
  if room ≤ 3 then if ← oneIn 3 then return o.lo + room
  return o.lo + (← below (room.min 3 + 1))

mutual
/-- A value of type `t`, with `d` depth left. -/
def ty : Nat → Ty → Gen CBOR
  | 0, _ => outOfDepth
  | d + 1, t => do
    tick
    match t with
    | .ref n args => match S.type? n args with
      | some t' => ty d t'
      | none => failure
    | .alt .. => firstOk ((← shuffle (tyAlts t)).map (ty d))
    | .array g => .array <$> arr d g
    -- A key built twice is dropped the second time: the map may then have
    -- too few members, but the validator will say so.
    | .map g => do return .map (distinctKeys (← map d g))
    | .tagIn num t => do
      let .uint n ← prim num | failure
      .tag n <$> ty d t
    -- Bits numbered by values of `ctl`, set in a uint or in a byte string
    -- (bit `n` is bit `n % 8` of byte `n / 8`, from the low end).
    | .bitsOf ctl => do
      let mut ns : List Nat := []
      for _ in [0:← below 4] do
        let .uint n ← ty d ctl | failure
        if n < 4096 then ns := n :: ns
      if ← oneIn 2 then return .uint (ns.eraseDups.foldl (fun acc n => acc + 2 ^ n) 0)
      let len := ns.foldl (fun m n => max m (n / 8 + 1)) 0 + (← below 2)
      return .bytes ((List.range len).map fun i =>
        (ns.eraseDups.filter (· / 8 == i)).foldl (fun b n => b ||| (1 <<< (n % 8)).toUInt8) 0)
    | .cborOf inner seq => do
      let v ← ty d inner
      if seq then
        let .array xs := v | failure
        return .bytes (CBOR.encodeList xs)
      else return .bytes (CBOR.encode v)
    -- Build either side and keep a value the other side accepts too: a
    -- control such as `.size` builds better than the type it restricts.
    -- `t .size (lo .. hi)`, where `t` is one kind of item: an item of that
    -- kind and size, which `t` must accept.
    | .and a (.sizeIn lo hi) =>
      match sizeKind S 16 a with
      | some k => retry 8 do
        let v ← sized k lo hi
        if accepts S cfg a v then return v else failure
      | none => both d a (.sizeIn lo hi)
    | .and a b => both d a b
    | t => if t.isPrim then prim t else failure

/-- A value of both `a` and `b`: build either and keep it if the other accepts
it too. -/
def both : Nat → Ty → Ty → Gen CBOR
  | 0, _, _ => outOfDepth
  | d + 1, a, b => retry 4 do firstOk ((← shuffle [(a, b), (b, a)]).map fun (x, y) => do
      let v ← ty d x
      if accepts S cfg y v then return v else failure)

/-- The items of an array matching group `g`. -/
def arr : Nat → Group → Gen (List CBOR)
  | 0, _ => outOfDepth
  | d + 1, g => do
    tick
    match g with
    | .empty => return []
    | .entry o t | .kv o _ t _ => do
      (List.range (← count cfg o d)).flatMapM fun _ => (fun v => [v]) <$> ty d t
    | .seq a b => return (← arr d a) ++ (← arr d b)
    | .alt .. => firstOk ((← shuffle (groupAlts g)).map (arr d))
    | .ref n args => match S.group? n args with
      | some g' => arr d g'
      | none => failure
    | .rep o g' => (List.range (← count cfg o d)).flatMapM fun _ => arr d g'

/-- The members of a map matching group `g`. -/
def map : Nat → Group → Gen (List (CBOR × CBOR))
  | 0, _ => outOfDepth
  | d + 1, g => do
    tick
    match g with
    | .empty => return []
    -- A text key with a cut, such as a bareword, can be there at most once.
    | .kv o (.textLit l) t true =>
      if (← count cfg o d) = 0 then return [] else return [(.text l, ← ty d t)]
    | .entry _ _ => failure
    | .kv o k v _ =>
      (List.range (← count cfg o d)).flatMapM fun _ => do return [(← ty d k, ← ty d v)]
    | .seq a b => return (← map d a) ++ (← map d b)
    | .alt .. => firstOk ((← shuffle (groupAlts g)).map (map d))
    | .ref n args => match S.group? n args with
      | some g' => map d g'
      | none => failure
    | .rep o g' => (List.range (← count cfg o d)).flatMapM fun _ => map d g'
end

/-! ## Candidates, checked -/

/-- Whether `v` can be written as CBOR and read back as itself: every
integer, length and tag number in it below 2^64, and nested no deeper than
the decoder reads. A value can be valid without being writable (`uint` has
no upper bound), so generating keeps only writable ones. -/
def writable (v : CBOR) : Bool := CBOR.encodable v && decide (CBOR.depth v ≤ CBOR.maxDepth)

theorem decode_of_writable {v : CBOR} (h : writable v = true) :
    CBOR.decode (CBOR.encodeBytes v) = .ok v := by
  simp only [writable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact CBOR.decode_encodeBytes v h.1 h.2

/-- A value kept: valid, as the validator says, and writable. -/
abbrev Kept (S : Schema) (fuel : Nat) :=
  { v : CBOR // checkRoot S fuel v = some true ∧ writable v = true }

/-- What generating gave: the values the validator accepts, each with that
fact; the candidates it refuses, which the generative reading of the schema
allows but the PEG reading doesn't; those it ran out of fuel on; and how many
attempts built nothing. -/
structure Generated (S : Schema) (fuel : Nat) where
  valid : Array (Kept S fuel) := #[]
  refused : Array CBOR := #[]
  unknown : Array CBOR := #[]
  failed : Nat := 0
  /-- Of the attempts that built nothing, those that ran out of steps. -/
  outOfSteps : Nat := 0
  /-- Of the others, those in which some part ran out of depth. -/
  outOfDepth : Nat := 0

/-- A value kept, with its derivation. -/
def Generated.derivation {S : Schema} {fuel : Nat} (v : Kept S fuel) : Matches S (.ref S.root []) v.1 true :=
  (sound S fuel).1 _ _ _ (checkRoot_eq_true.1 v.2.1).2

/-- Every value kept is valid. -/
theorem Generated.valid_of_kept {S : Schema} {fuel : Nat} (v : Kept S fuel) : Valid S v.1 :=
  valid_of_checkRoot v.2.1

/-- Every value kept, written as CBOR, reads back as itself. -/
theorem Generated.decode_of_kept {S : Schema} {fuel : Nat} (v : Kept S fuel) :
    CBOR.decode (CBOR.encodeBytes v.1) = .ok v.1 := decode_of_writable v.2.2

/-- Up to `count` different values for the root of `S`, from `seed`: at most
`10 * count + 10` attempts. A candidate that repeats one already found isn't
counted again. -/
def generate (S : Schema) (cfg : Config) (seed count : Nat) : Generated S cfg.fuel := Id.run do
  let mut out : Generated S cfg.fuel := {}
  let mut seen : Std.HashSet (List UInt8) := {}
  let mut rng : SplitMix := ⟨seed.toUInt64⟩
  for _ in [0:10 * count + 10] do
    if out.valid.size ≥ count then break
    let (v?, st) := ((ty S cfg cfg.depth (.ref S.root [])).run.run { rng, steps := cfg.steps })
    rng := st.rng
    match v? with
    | none =>
      out := { out with failed := out.failed + 1,
                        outOfSteps := out.outOfSteps + (if st.steps = 0 then 1 else 0),
                        outOfDepth := out.outOfDepth + (if st.steps ≠ 0 && st.outOfDepth then 1 else 0) }
    | some v =>
      let bytes := CBOR.encode v
      if seen.contains bytes then continue
      seen := seen.insert bytes
      -- Not data: an integer of 2^64, say, for a `uint .size 9`.
      if hw : writable v = true then
        match h : checkRoot S cfg.fuel v with
        | some true => out := { out with valid := out.valid.push ⟨v, h, hw⟩ }
        | some false => out := { out with refused := out.refused.push v }
        | none => out := { out with unknown := out.unknown.push v }
      else out := { out with failed := out.failed + 1 }
  return out

/-! ## Taking turns -/

/-- Candidates made from several values, tried in turns until `enough`: on
each turn, a value tries its candidates, of the kinds kept least often so far
first, until one is kept (`attempt` says whether it was). A candidate with the
same bytes as one tried before isn't tried again: `repeated` counts it. -/
def takeTurns {α σ : Type} (queues : Array (List α)) (kind : α → String) (bytes : α → List UInt8)
    (enough : σ → Bool) (repeated : σ → σ) (attempt : σ → α → σ × Bool) (init : σ) : σ := Id.run do
  let mut s := init
  let mut queues := queues
  let mut seen : Std.HashSet (List UInt8) := {}
  let mut byKind : Std.HashMap String Nat := {}
  while !enough s && queues.any (!·.isEmpty) do
    for i in [0:queues.size] do
      let mut xs := queues[i]!.mergeSort fun a b => byKind.getD (kind a) 0 ≤ byKind.getD (kind b) 0
      while !enough s do
        match xs with
        | [] => break
        | x :: rest =>
          xs := rest
          let b := bytes x
          if seen.contains b then
            s := repeated s
            continue
          seen := seen.insert b
          let (s', kept) := attempt s x
          s := s'
          if kept then
            byKind := byKind.insert (kind x) (byKind.getD (kind x) 0 + 1)
            break
      queues := queues.set! i xs
  return s

end Cwtch.Gen
