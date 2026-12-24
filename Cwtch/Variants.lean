import Cwtch.Generate
import Cwtch.CBOR.Variant
import Cwtch.Strict

/-!
# Encoding variants

Valid data written in other ways (ADR 0010): a valid value, written as
preferred serialization or in a profile, with one change to how one item is
written (`Cwtch.CBOR.Variant`). Each variant is labelled with the named
profiles it meets.

With a profile `P`, the variants are *encoding near misses*: the value is
written in `P` and then changed so that it breaks exactly one rule of `P`.
Strict decoders should refuse them, and lenient ones accept them.

A change that keeps the data item keeps the verdict, with no check
(`Change.forget_at`). A wider float or swapped map entries can change the
verdict (ADR 0004), so these are checked again, and dropped if the value no
longer matches. Every case comes with the validator's `true` for what it
decodes to.
-/

namespace Cwtch.Variants

open CBOR Gen

/-- The named profiles that `e` meets. -/
def meetsNamed (e : Encoded) : List String :=
  (Profile.named.filter fun (_, P) => meets P e).map (·.1)

/-- A valid value written another way. -/
structure Case where
  /-- The value: as generated, or as decoded from data given. -/
  value : CBOR
  /-- Which base it was made from, counting from 0 in the order of the bases. -/
  source : Nat
  variant : Variant
  /-- The named profiles it meets. -/
  meets : List String
  /-- With a profile: the rule it breaks, and where. -/
  broken : Option (String × Violation)
  /-- Whether the change keeps the data item, so that the verdict needed no
  check. -/
  keeps : Bool
  deriving Inhabited

/-- What happened to the variants tried. -/
structure Tally where
  /-- Valid values (bases) the variants were made from. -/
  values : Nat := 0
  /-- Values that, written in the profile, don't keep its rules (a key twice)
  or the verdict (sorted keys). -/
  unwritable : Nat := 0
  tried : Nat := 0
  /-- No longer valid: entries swapped or a float widened changed a map's
  picks. -/
  verdict : Nat := 0
  /-- With a profile: broke no rule of it, or more than one. -/
  rules : Nat := 0
  /-- The same bytes as a variant tried before. -/
  repeated : Nat := 0
  deriving Inhabited, Repr

structure Variants (S : Schema) (fuel : Nat) where
  cases : Array { c : Case // checkRoot S fuel c.variant.encoded.forget = some true } := #[]
  tally : Tally := {}

/-- A value written as the start for its variants, with the validator's
`true` for it. -/
structure Base (S : Schema) (fuel : Nat) where
  value : CBOR
  encoded : Encoded
  valid : checkRoot S fuel encoded.forget = some true
  /-- Its place among the bases, counting from 0. -/
  source : Nat := 0

/-- The profile with only the rule `r`. -/
def ruleOnly : CBOR.Rule → Profile
  | .definite => { definite := true }
  | .shortestArgs => { shortestArgs := true }
  | .shortestFloats => { shortestFloats := true }
  | .keyOrder o => { keyOrder := o }
  | .distinctKeys => { distinctKeys := true }

/-- Whether the part `v` names breaks a rule of `P` that its first violation
hides: a key twice in a map whose keys are out of order, or a chunk's
length longer than it need be in an indefinite-length string. -/
def hidesAnother (P : Profile) (e : Encoded) (v : Violation) : Bool :=
  match v.rule, e.at? v.path with
  | .keyOrder _, some (.map _ kvs) => P.distinctKeys && !CBOR.keysDistinct (Encoded.forgetPairs kvs)
  | .definite, some (.bytes s) => !({ shortestArgs := P.shortestArgs } : Profile).strOk List.length s
  | .definite, some (.text s) => !({ shortestArgs := P.shortestArgs } : Profile).strOk utf8Size s
  | _, _ => false

/-- The rule of `P` that `e` breaks, by its name in `Profile.rules`, and the
first part that breaks it, if `e` breaks exactly one. -/
def brokenRule (P : Profile) (e : Encoded) : Option (String × Violation) :=
  match P.violations e with
  | [] => none
  | vs@(v :: _) =>
    if vs.any fun w => w.rule != v.rule || hidesAnother P e w then none
    else (P.rulesOf.find? (·.2 == ruleOnly v.rule)).map (·.1, v)

/-- A variant of a base. -/
abbrev Variants.Item (S : Schema) (fuel : Nat) := (b : Base S fuel) × { v : Variant // v ∈ b.encoded.variants }

/-- Try a variant of a base: whether it was kept. -/
def Variants.try {S : Schema} {fuel : Nat} (P? : Option Profile) (r : Variants S fuel) (x : Variants.Item S fuel) :
    Variants S fuel × Bool :=
  let ⟨b, v⟩ := x
  let r := { r with tally.tried := r.tally.tried + 1 }
  let broken := P?.map (brokenRule · v.1.encoded)
  match broken with
  | some none => ({ r with tally.rules := r.tally.rules + 1 }, false)
  | _ =>
    let keep (h : checkRoot S fuel v.1.encoded.forget = some true) :=
      let c : Case := { value := b.value, source := b.source, variant := v.1, meets := meetsNamed v.1.encoded, broken := broken.join,
                        keeps := v.1.change.keeps }
      ({ r with cases := r.cases.push ⟨c, h⟩ }, true)
    if hk : v.1.change.keeps = true then
      keep (by rw [Variant.forget_of_mem v.2 hk]; exact b.valid)
    else match h : checkRoot S fuel v.1.encoded.forget with
      | some true => keep h
      | _ => ({ r with tally.verdict := r.tally.verdict + 1 }, false)

/-- `v` written as the start for variants: in `P`, if it keeps `P`'s rules
and its verdict, or as preferred serialization. -/
def base {S : Schema} {fuel : Nat} (P? : Option Profile) (v : Kept S fuel) : Option (Base S fuel) :=
  match P? with
  | none => some { value := v.1, encoded := preferred v.1, valid := by rw [forget_preferred]; exact v.2.1 }
  | some P =>
    let e := P.write v.1
    if hm : meets P e = true then
      match h : checkRoot S fuel e.forget with
      | some true => some { value := v.1, encoded := e, valid := h }
      | _ => none
    else none

/-- `count` encoding variants of `bases` (with a profile, encoding near
misses), from a seed. The bases take turns (`takeTurns`): on each turn, a
base tries its variants, of the kinds kept least often so far first, until
one is kept. `r` holds the tally so far. -/
def ofBases {S : Schema} {fuel : Nat} (P? : Option Profile) (steps seed count : Nat)
    (bases : Array (Base S fuel)) (r : Variants S fuel := {}) : Variants S fuel := Id.run do
  let mut rng : SplitMix := ⟨seed.toUInt64 + 2⟩
  let mut queues : Array (List (Variants.Item S fuel)) := #[]
  for b in bases do
    let (vs, st) := (shuffle b.encoded.variants.attach).run.run { rng, steps }
    rng := st.rng
    queues := queues.push ((vs.getD []).map (⟨b, ·⟩))
  return takeTurns queues (·.2.1.change.name) (·.2.1.encoded.serialize) (count ≤ ·.cases.size)
    (fun r => { r with tally.repeated := r.tally.repeated + 1 }) (Variants.try P?) r

/-- `count` encoding variants of valid values of `S`, from a seed (with a
profile, encoding near misses). They are made from `count` valid values (or
as many as there are), written as `base` writes them. -/
def variants (S : Schema) (cfg : Config) (P? : Option Profile) (seed count : Nat) :
    Variants S cfg.fuel := Id.run do
  let valid := (Gen.generate S cfg seed count).valid
  let mut bases : Array (Base S cfg.fuel) := #[]
  let mut unwritable := 0
  for v in valid do
    match base P? v with
    | none => unwritable := unwritable + 1
    | some b => bases := bases.push { b with source := bases.size }
  return ofBases P? cfg.steps seed count bases { tally.values := valid.size, tally.unwritable := unwritable }

/-- Why data given can't be a base. -/
inductive Unusable where
  /-- The validator rejects it. -/
  | invalid
  /-- It isn't written as the profile requires. -/
  | unwritten
  /-- The validator ran out of fuel: there is no verdict. -/
  | unknown

/-- Data given, as written, as the start for variants: if the validator
accepts it and, with a profile, it keeps the profile's rules, in the CBOR its
byte strings hold too (as `validate --encoding` checks), so that its variants
are one change away from the bytes given. -/
def given {S : Schema} {fuel : Nat} (P? : Option Profile) (e : Encoded) (source : Nat) :
    Except Unusable (Base S fuel) :=
  match h : checkRoot S fuel e.forget with
  | some true =>
    if P?.all fun P => (Strict.failuresOf P S e false fun _ => ⟨some true, h⟩).isEmpty then
      .ok { value := e.forget, encoded := e, valid := h, source }
    else .error .unwritten
  | some false => .error .invalid
  | none => .error .unknown

/-- Every variant decodes to a value the validator accepts. -/
theorem Variants.valid {S : Schema} {fuel : Nat} (r : Variants S fuel) (i : Fin r.cases.size) :
    Valid S r.cases[i].1.variant.encoded.forget :=
  valid_of_checkRoot r.cases[i].2

end Cwtch.Variants
