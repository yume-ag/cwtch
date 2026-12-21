import Cwtch.CBOR.Profile
import Cwtch.Derivation

/-!
# Strict decoding

Checking data against an encoding profile (ADR 0010) as well as a schema:
the encoding of the data, and of the CBOR that the schema says some of its
byte strings hold (`.cbor` and `.cborseq`), which one producer wrote with
the rest. Which byte strings those are comes from the validator's derivation
for valid data, so embedded content is checked only for valid data.
-/

namespace Cwtch.Strict

open CBOR Derivation

/-- A step of the path of a violation, as a step into the value. -/
def _root_.Cwtch.Derivation.Step.ofPathStep : PathStep → Step
  | .item i => .item i
  | .key i k => .key i k
  | .value i k => .member i k
  | .tagged n => .tagged n

/-- A part whose encoding breaks a rule of the profile. -/
structure EncodingFailure where
  /-- The path of the byte string whose content (under `.cbor` or
  `.cborseq`) the part is in, if it is in one. Offsets are then from the
  start of that content. -/
  embedded : Option Path := none
  /-- Where the part is in the data: through the byte string it is in, if it
  is in one. -/
  path : Path
  violation : Violation
  /-- The part, in diagnostic notation with encoding indicators: worked out
  only when shown. -/
  part : Thunk (Option String)
  deriving Inhabited

/-- Where the part is, with keys in full: `$["a"]<cbor>[0]`. -/
def EncodingFailure.location (f : EncodingFailure) : String := f.path.label (full := true)

/-- The path of the byte string the part is in, if it is in one, with keys in
full. -/
def EncodingFailure.embeddedLabel? (f : EncodingFailure) : Option String :=
  f.embedded.map (·.label (full := true))

/-- A violation in `e`, with the part it is about. -/
def failureOf (e : Encoded) (v : Violation) : EncodingFailure :=
  { path := v.path.map .ofPathStep, violation := v, part := Thunk.mk fun _ => (e.at? v.path).map (·.toDiag) }

/-- Every part of `e` that breaks a rule of `P`, in order. -/
def topLevel (P : Profile) (e : Encoded) : List EncodingFailure :=
  (P.violations e).map (failureOf e)

/-- Every part of the content `b` of a byte string under `.cbor` (or
`.cborseq`, a sequence of items) that breaks a rule of `P`. -/
def contentFailures (P : Profile) (seq : Bool) (b : List UInt8) : List EncodingFailure :=
  if seq then
    -- Read as `decodeContent` does, in an indefinite-length array that isn't
    -- part of the content: its items start at offset 0.
    match decodeEncodedList (0x9f :: (b ++ [0xff])) with
    | .ok (e@(.array .indefinite xs)) => (collectList P [] 0 0 xs).1.map (failureOf e)
    | _ => []
  else
    match decodeEncodedList b with
    | .ok e => topLevel P e
    | .error _ => []

/-! ## The byte strings that hold CBOR

Only byte strings that matched `.cbor` or `.cborseq` hold CBOR, so a schema
with no such control reachable from its root has none, and its derivations
need not be built. Otherwise the derivation is walked once, down to those
byte strings only: each one's content is checked as it is reached, with the
bytes the derivation has, and its path worked out only if it breaks a rule.
-/

mutual
/-- The rules `t` refers to, added to `acc`, or `none` if `t` has a `.cbor`
or `.cborseq` control of its own. -/
def _root_.Cwtch.Ty.cborFree (acc : List String) : Ty → Option (List String)
  | .cborOf .. => none
  | .ref n args => Ty.cborFreeList (n :: acc) args
  | .alt a b | .and a b | .tagIn a b | .rangeOf a b _ => do Ty.cborFree (← Ty.cborFree acc a) b
  | .array g | .map g => Group.cborFree acc g
  | .bitsOf c => Ty.cborFree acc c
  | _ => some acc

def _root_.Cwtch.Ty.cborFreeList (acc : List String) : List Ty → Option (List String)
  | [] => some acc
  | t :: ts => do Ty.cborFreeList (← Ty.cborFree acc t) ts

def _root_.Cwtch.Group.cborFree (acc : List String) : Group → Option (List String)
  | .entry _ t => Ty.cborFree acc t
  | .kv _ k v _ => do Ty.cborFree (← Ty.cborFree acc k) v
  | .seq a b | .alt a b => do Group.cborFree (← Group.cborFree acc a) b
  | .ref n args => Ty.cborFreeList (n :: acc) args
  | .rep _ g => Group.cborFree acc g
  | .empty => some acc
end

/-- Whether a `.cbor` or `.cborseq` control can be reached from the rules
`next` (`seen` are those looked at already): rule by rule, at most once
each, through the rules each refers to. Running out of `fuel` says it can. -/
def cborReachable (S : Schema) : Nat → List String → List String → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | fuel + 1, next, seen =>
    let new := (next.filter (!seen.contains ·)).eraseDups
    let refs := new.foldlM (init := []) fun acc n =>
      match S.lookup n with
      | some (.type _ t) => t.cborFree acc
      | some (.group _ g) => g.cborFree acc
      | none => some acc
    match refs with
    | none => true
    | some refs => cborReachable S fuel refs (new ++ seen)

/-- Whether data valid for `S` can have byte strings that hold CBOR. -/
def mayEmbed (S : Schema) : Bool := cborReachable S (S.rules.length + 2) [S.root] []

/-- A step of the path to a byte string, as the walk keeps it: where a
member is among the map's members is worked out only when the path is. -/
inductive Hop where
  | step (s : Step)
  | member (all : List (CBOR × CBOR)) (k : CBOR)

def Hop.get : Hop → Step
  | .step s => s
  | .member all k => .member (memberIdx all k) k

/-- The parts of the content `b` of a byte string under `.cbor` (`.cborseq`
with `seq`), at `path` (in reverse), that break a rule of `P`. -/
def atSite (P : Profile) (seq : Bool) (b : List UInt8) (path : List Hop) : List EncodingFailure :=
  match contentFailures P seq b with
  | [] => []
  | fs =>
    let p := path.reverse.map Hop.get
    fs.map fun f => { f with embedded := some p, path := p ++ .embedded seq :: f.path }

mutual
/-- The parts of the CBOR held by the byte strings in a derivation of `v`
(at `path`, in reverse) that break a rule of `P`, in the order of `sites`. -/
partial def _root_.Cwtch.Matches.embedded {S : Schema} {t : Ty} {v : CBOR} {b : Bool} (P : Profile)
    (path : List Hop) (d : Matches S t v b) : List EncodingFailure :=
  match t, v, d with
  | .cborOf _ seq, _, .cbor (b := bs) _ _ dw => atSite P seq bs path ++ dw.embedded P (.step (.embedded seq) :: path)
  | .ref _ _, _, .ref _ d' => d'.embedded P path
  | _, _, .altL d' => d'.embedded P path
  | _, _, .altR _ d2 => d2.embedded P path
  | _, .array _, .array da => (da.embedded P path 0).1
  | _, .map kvs, .map dm => dm.embedded P path kvs
  | .tagIn _ _, .tag n _, .tagIn _ dw => dw.embedded P (.step (.tagged n) :: path)
  | .and _ c, _, .and d1 d2 => d1.embedded P path ++ if c.isPrim then [] else d2.embedded P path
  | _, _, _ => []

/-- For an array group, `offset` items in: also how many items it took. -/
partial def _root_.Cwtch.ArrMatch.embedded {S : Schema} {g : Group} {xs : List CBOR} {o : Option (List CBOR)}
    (P : Profile) (path : List Hop) (offset : Nat) (d : ArrMatch S g xs o) : List EncodingFailure × Nat :=
  match g, d with
  | .entry _ _, .entry dr | .kv _ _ _ _, .kv dr => dr.embedded P path offset
  | _, .seq d1 d2 =>
    let (f1, n1) := d1.embedded P path offset
    let (f2, n2) := d2.embedded P path (offset + n1)
    (f1 ++ f2, n1 + n2)
  | _, .altL d' | _, .altR _ d' => d'.embedded P path offset
  | .ref _ _, .ref _ d' => d'.embedded P path offset
  | .rep _ _, .rep dg => dg.embedded P path offset
  | _, _ => ([], taken xs o)

/-- For the items a repeated entry took, from `offset`: also how many. -/
partial def _root_.Cwtch.ArrReps.embedded {S : Schema} {t : Ty} {allow : Option Nat} {xs : List CBOR}
    {k : Nat} {rest : List CBOR} (P : Profile) (path : List Hop) (offset : Nat) :
    ArrReps S t allow xs k rest → List EncodingFailure × Nat
  | .step _ dx d =>
    let fx := dx.embedded P (.step (.item offset) :: path)
    let (fs, n) := d.embedded P path (offset + 1)
    (fx ++ fs, n + 1)
  | _ => ([], 0)

/-- For the repetitions of an array group, from `offset`: also how many items
the repetitions that took some took. -/
partial def _root_.Cwtch.ArrGReps.embedded {S : Schema} {g : Group} {lo : Nat} {allow : Option Nat}
    {xs : List CBOR} {r : Option (List CBOR)} (P : Profile) (path : List Hop) (offset : Nat) :
    ArrGReps S g lo allow xs r → List EncodingFailure × Nat
  | .step _ dg _ dnext =>
    let (f1, n) := dg.embedded P path offset
    let (f2, m) := dnext.embedded P path (offset + n)
    (f1 ++ f2, n + m)
  | .empty _ dg _ => ((dg.embedded P path offset).1, 0)
  | _ => ([], 0)

/-- For a map group, in the map whose members are `all`. -/
partial def _root_.Cwtch.MapMatch.embedded {S : Schema} {g : Group} {kvs : List (CBOR × CBOR)} {r : MapOut}
    (P : Profile) (path : List Hop) (all : List (CBOR × CBOR)) (d : MapMatch S g kvs r) :
    List EncodingFailure :=
  match g, d with
  | .kv _ _ _ _, .kv dr => dr.embedded P path all
  | _, .seq d1 d2 => d1.embedded P path all ++ d2.embedded P path all
  | _, .altL d' | _, .altR _ d' => d'.embedded P path all
  | .ref _ _, .ref _ d' => d'.embedded P path all
  | _, .rep dg => dg.embedded P path all
  | _, _ => []

/-- For the members a map entry picked. -/
partial def _root_.Cwtch.MapReps.embedded {S : Schema} {k v : Ty} {cut : Bool} {allow : Option Nat}
    {kvs : List (CBOR × CBOR)} {r : Option (Nat × List (CBOR × CBOR))} (P : Profile) (path : List Hop)
    (all : List (CBOR × CBOR)) : MapReps S k v cut allow kvs r → List EncodingFailure
  | .step _ dp dnext =>
    match dp.hit? with
    | some m => m.d.embedded P (.member all m.key :: path) ++ dnext.embedded P path all
    | none => dnext.embedded P path all
  | _ => []

/-- For the repetitions of a map group. -/
partial def _root_.Cwtch.MapGReps.embedded {S : Schema} {g : Group} {lo : Nat} {allow : Option Nat}
    {kvs : List (CBOR × CBOR)} {r : MapOut} (P : Profile) (path : List Hop) (all : List (CBOR × CBOR)) :
    MapGReps S g lo allow kvs r → List EncodingFailure
  | .step _ dg _ dnext => dg.embedded P path all ++ dnext.embedded P path all
  | .empty _ dg _ => dg.embedded P path all
  | _ => []
end

/-- Every part of the CBOR embedded in `v` that breaks a rule of `P`, byte
string by byte string, from the derivation `d` that `v` is valid. -/
def embeddedFailures {S : Schema} {v : CBOR} (P : Profile) (d : Matches S (.ref S.root []) v true) :
    List EncodingFailure :=
  d.embedded P []

/-- The parts of the data `e` that break a rule of `P`, then of the CBOR its
byte strings hold, which is checked only if `S` accepts the data `v` (which is
`e.forget`), as `verdict` says: all of them, or only the first (`all = false`),
for which embedded CBOR is looked at only if the data itself keeps the rules.
`verdict` is asked for only if `S` may embed CBOR. -/
def failuresOf (P : Profile) (S : Schema) (e : Encoded) (all : Bool) {fuel : Nat} {v : CBOR}
    (verdict : Unit → {r // checkRoot S fuel v = r}) : List EncodingFailure :=
  let top := topLevel P e
  if !all && !top.isEmpty then top.take 1
  else
    let embedded := if !mayEmbed S then [] else match verdict () with
      | ⟨some true, h⟩ => embeddedFailures P (ofAccepted h)
      | _ => []
    let fs := top ++ embedded
    if all then fs else fs.take 1

/-- `failuresOf`, validating `e` itself. -/
def failures (P : Profile) (S : Schema) (e : Encoded) (all : Bool) (fuel : Nat) :
    List EncodingFailure :=
  failuresOf P S e all fun _ => ⟨checkRoot S fuel e.forget, rfl⟩

end Cwtch.Strict
