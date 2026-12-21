import Cwytch.Generate
import Cwytch.CBOR.Variant

/-!
# Encoding variants

Valid data written in other ways (ADR 0010): a valid value, written as
preferred serialization or in a profile, with one change to how one item is
written (`Cwytch.CBOR.Variant`). Each variant is labelled with the named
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

namespace Cwytch.Variants

open CBOR Gen

/-- The rules of `P`, each as a profile with only that rule. -/
def rulesOf (P : Profile) : List (String × Profile) :=
  Profile.rules.filter fun (_, Q) => (Profile.union P Q).toOption == some P

/-- The named profiles that `e` meets. -/
def meetsNamed (e : Encoded) : List String :=
  (Profile.named.filter fun (_, P) => meets P e).map (·.1)

/-- A valid value written another way. -/
structure Case where
  /-- The value as generated. -/
  value : CBOR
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
  /-- Valid values the variants were made from. -/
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
  cases : Array { c : Case // checkTy S fuel (.ref S.root []) c.variant.encoded.forget = some true } := #[]
  tally : Tally := {}
  byKind : Std.HashMap String Nat := {}

/-- A value written as the start for its variants, with the validator's
`true` for it. -/
structure Base (S : Schema) (fuel : Nat) where
  value : CBOR
  encoded : Encoded
  valid : checkTy S fuel (.ref S.root []) encoded.forget = some true

/-- Try a variant of `b`: whether it was kept. -/
def Variants.try {S : Schema} {fuel : Nat} (r : Variants S fuel) (seen : Std.HashSet (List UInt8))
    (P? : Option Profile) (b : Base S fuel) (v : { v : Variant // v ∈ b.encoded.variants }) :
    Variants S fuel × Std.HashSet (List UInt8) × Bool :=
  let bytes := v.1.encoded.serialize
  if seen.contains bytes then ({ r with tally.repeated := r.tally.repeated + 1 }, seen, false) else
  let seen := seen.insert bytes
  let r := { r with tally.tried := r.tally.tried + 1 }
  let broken := P?.map fun P => (rulesOf P).filter fun (_, Q) => !meets Q v.1.encoded
  match broken with
  | some [] | some (_ :: _ :: _) => ({ r with tally.rules := r.tally.rules + 1 }, seen, false)
  | _ =>
    let broken := broken.bind (·.head?) |>.bind fun (n, Q) => (Q.firstViolation v.1.encoded).map (n, ·)
    let keep (h : checkTy S fuel (.ref S.root []) v.1.encoded.forget = some true) :=
      let c : Case := { value := b.value, variant := v.1, meets := meetsNamed v.1.encoded, broken,
                        keeps := v.1.change.keeps }
      let kind := v.1.change.name
      ({ r with cases := r.cases.push ⟨c, h⟩, byKind := r.byKind.insert kind (r.byKind.getD kind 0 + 1) },
        seen, true)
    if hk : v.1.change.keeps = true then
      keep (by rw [Variant.forget_of_mem v.2 hk]; exact b.valid)
    else match h : checkTy S fuel (.ref S.root []) v.1.encoded.forget with
      | some true => keep h
      | _ => ({ r with tally.verdict := r.tally.verdict + 1 }, seen, false)

/-- `v` written as the start for variants: in `P`, if it keeps `P`'s rules
and its verdict, or as preferred serialization. -/
def base {S : Schema} {fuel : Nat} (P? : Option Profile) (v : Kept S fuel) : Option (Base S fuel) :=
  match P? with
  | none => some ⟨v.1, preferred v.1, by rw [forget_preferred]; exact v.2.1⟩
  | some P =>
    let e := P.write v.1
    if hm : meets P e = true then
      match h : checkTy S fuel (.ref S.root []) e.forget with
      | some true => some ⟨v.1, e, h⟩
      | _ => none
    else none

/-- `count` encoding variants of valid values of `S`, from a seed (with a
profile, encoding near misses). They are made from `count` valid values (or
as many as there are), taking turns: on each turn, a value tries its
variants, of the kinds kept least often so far first, until one is kept. -/
def variants (S : Schema) (cfg : Config) (P? : Option Profile) (seed count : Nat) :
    Variants S cfg.fuel := Id.run do
  let valid := (Gen.generate S cfg seed count).valid
  let mut rng : SplitMix := ⟨seed.toUInt64 + 2⟩
  let mut r : Variants S cfg.fuel := { tally.values := valid.size }
  let mut queues : Array ((b : Base S cfg.fuel) × List { v : Variant // v ∈ b.encoded.variants }) := #[]
  for v in valid do
    match base P? v with
    | none => r := { r with tally.unwritable := r.tally.unwritable + 1 }
    | some b =>
      let (vs, st) := (shuffle b.encoded.variants.attach).run.run { rng, steps := cfg.steps }
      rng := st.rng
      queues := queues.push ⟨b, vs.getD []⟩
  let mut seen : Std.HashSet (List UInt8) := {}
  while r.cases.size < count && queues.any (!·.2.isEmpty) do
    for i in [0:queues.size] do
      let some ⟨b, vs⟩ := queues[i]? | continue
      let mut vs := vs.mergeSort fun x y =>
        r.byKind.getD x.1.change.name 0 ≤ r.byKind.getD y.1.change.name 0
      while r.cases.size < count do
        match vs with
        | [] => break
        | v :: rest =>
          vs := rest
          let (r', seen', kept) := r.try seen P? b v
          r := r'
          seen := seen'
          if kept then break
      queues := queues.set! i ⟨b, vs⟩
  return r

/-- Every variant decodes to a value the validator accepts. -/
theorem Variants.valid {S : Schema} {fuel : Nat} (r : Variants S fuel) (i : Fin r.cases.size) :
    Valid S r.cases[i].1.variant.encoded.forget :=
  ⟨(sound S fuel).1 _ _ _ r.cases[i].2⟩

end Cwytch.Variants
