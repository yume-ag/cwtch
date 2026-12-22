/-!
# Inputs for benchmarks

`lake exe bench-gen KIND N OUT` writes one input of size `N` to `OUT`: CBOR data
or CDDL text, for the cases in `bench/README.md`. It doesn't use cwtch itself,
so it builds quickly and can't hide a bug in cwtch's encoder.
-/

namespace BenchGen

/-! ## CBOR -/

/-- The head of a data item of major type `mt` with argument `n` (RFC 8949 §3). -/
def head (mt : UInt8) (n : Nat) : ByteArray :=
  let m := mt <<< 5
  if n < 24 then .mk #[m ||| n.toUInt8]
  else if n < 0x100 then .mk #[m ||| 24, n.toUInt8]
  else if n < 0x10000 then .mk #[m ||| 25, (n >>> 8).toUInt8, n.toUInt8]
  else if n < 0x100000000 then
    .mk #[m ||| 26, (n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]
  else .mk #[m ||| 27, (n >>> 56).toUInt8, (n >>> 48).toUInt8, (n >>> 40).toUInt8,
    (n >>> 32).toUInt8, (n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]

/-- `n` copies of the byte `b`. -/
def fill (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

/-- `n` copies of `bs`. -/
def rep (n : Nat) (bs : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (n * bs.size)
  for _ in [0:n] do out := out ++ bs
  return out

/-- A map with the keys `0 … n-1` (or `n-1 … 0`), each with the value 0. -/
def intMap (n : Nat) (rev : Bool) : ByteArray := Id.run do
  let mut out := head 5 n
  for i in [0:n] do
    out := out ++ head 0 (if rev then n - 1 - i else i) |>.push 0
  return out

/-- `5`, wrapped `n` times in a byte string holding the one before. -/
def cborNest (n : Nat) : ByteArray := Id.run do
  let mut out : ByteArray := .mk #[5]
  for _ in [0:n] do out := head 2 out.size ++ out
  return out

/-- The CBOR inputs, by kind. -/
def cbor (kind : String) (n : Nat) : Option ByteArray :=
  match kind with
  -- An array of `n` 1s, with a definite length, then an indefinite one.
  | "arr" => some (head 4 n ++ fill n 1)
  | "iarr" => some (.mk #[0x9f] ++ fill n 1 |>.push 0xff)
  -- `n` arrays or tags (#6.1) nested around a 1.
  | "nest" => some (fill n 0x81 |>.push 1)
  | "tags" => some (fill n 0xc1 |>.push 1)
  -- A byte or text string of `n` bytes, and an indefinite byte string of `n`
  -- one-byte chunks.
  | "bstr" => some (head 2 n ++ fill n 0x41)
  | "tstr" => some (head 3 n ++ fill n 0x61)
  | "chunks" => some (.mk #[0x5f] ++ rep n (.mk #[0x41, 0x41]) |>.push 0xff)
  -- A map from `0 … n-1` to 1.
  | "map" => some <| Id.run do
      let mut out := head 5 n
      for i in [0:n] do out := out ++ head 0 i |>.push 1
      return out
  -- A map with two keys that are maps of `n` entries, equal but for order.
  | "mapkeys" => some (.mk #[0xa2] ++ intMap n false |>.push 0 |> (· ++ intMap n true) |>.push 1)
  -- `5` embedded `n` times, each in a byte string (`t = bstr .cbor t / int`).
  | "cbornest" => some (cborNest n)
  -- An array of `n` "abc", and of `n` byte strings holding the CBOR `5`.
  | "strs" => some (head 4 n ++ rep n (.mk #[0x63, 0x61, 0x62, 0x63]))
  | "cbors" => some (head 4 n ++ rep n (.mk #[0x41, 0x05]))
  -- `[[…[5, 1]…, 1], 1]`, `n` deep: against `pegdata.cddl` or `tyalt.cddl`.
  | "pegnest" => some (fill n 0x82 |>.push 5 |> (· ++ fill n 1))
  -- `[[…[[5], 1]…, 1], 1]`, `n` deep: against `peg-inline.cddl`.
  | "peginline" => some (fill n 0x82 ++ .mk #[0x81, 5] ++ fill n 1)
  -- `[h'…', 1]` where each byte string holds the level below, `n` deep:
  -- against `peg-embedded.cddl`.
  | "pegembed" => some <| Id.run do
      let mut v : ByteArray := .mk #[5]
      for _ in [0:n] do v := (.mk #[0x82] ++ head 2 v.size ++ v).push 1
      return v
  -- A byte string holding `[<the level below>, 1]`, `n` deep: against
  -- `peg-embedded-alts.cddl`, which stays exponential (ADR 0012).
  | "pegembedalts" => some <| Id.run do
      let mut v : ByteArray := .mk #[5]
      for _ in [0:n] do
        let w := (ByteArray.mk #[0x82] ++ v).push 1
        v := head 2 w.size ++ w
      return v
  -- `[5, 1, …, 1]` with `n` 1s: against `bench-gen pegchain n`.
  | "pegflat" => some (head 4 (n + 1) |>.push 5 |> (· ++ fill n 1))
  -- An array of 10 items, each `n` arrays nested around a 1.
  | "wide" => some (head 4 10 ++ rep 10 (fill n 0x81 |>.push 1))
  | _ => none

/-! ## CDDL -/

/-- `f 0 ++ sep ++ f 1 ++ … ++ f (n-1)`. -/
def joinMap (n : Nat) (sep : String) (f : Nat → String) : String := Id.run do
  let mut out := ""
  for i in [0:n] do
    if i > 0 then out := out ++ sep
    out := out ++ f i
  return out

/-- The lines `f 0`, …, `f (n-1)`. -/
def lines (n : Nat) (f : Nat → String) : String := joinMap n "" (fun i => f i ++ "\n")

/-- The CDDL inputs, by kind. -/
def cddl (kind : String) (n : Nat) : Option String :=
  match kind with
  -- `n` entries on one line, and on `n` lines.
  | "long" => some s!"a = [{joinMap n ", " fun _ => "int"}]\n"
  | "multiline" => some s!"a = [\n{joinMap n ",\n" fun _ => "  int"}\n]\n"
  -- `n` nested parentheses or brackets around `int`.
  | "parens" => some s!"a = {"".pushn '(' n}int{"".pushn ')' n}\n"
  | "brackets" => some s!"a = {"".pushn '[' n}int{"".pushn ']' n}\n"
  -- `n` rules, each an alias of the next, or an array of it, or a choice
  -- with null.
  | "chain" => some (lines n (fun i => s!"r{i} = r{i+1}") ++ s!"r{n} = int\n")
  | "nchain" => some (lines n (fun i => s!"r{i} = [r{i+1}]") ++ s!"r{n} = int\n")
  | "many" => some (lines n (fun i => s!"r{i} = [int, tstr, r{i+1}] / null") ++ s!"r{n} = int\n")
  -- A choice that names `n` rules before (or after) the one that matches an
  -- array of ints: rule lookup.
  | "lookup" | "lookup-after" =>
    let ds := s!"[{joinMap n "," fun i => s!"d{i}"}]"
    let r := if kind == "lookup" then s!"{ds} / [* x]" else s!"[* x] / {ds}"
    some (s!"r = {r}\nx = int\n" ++ lines n (fun i => s!"d{i} = tstr"))
  -- A chain of `n` group rules whose alternatives share a prefix (ADR 0012:
  -- exponential in `n`, by the schema's design).
  | "pegchain" => some (s!"r = [g{n}]\ng0 = (int)\n" ++
      lines n (fun i => s!"g{i+1} = (g{i}, 0 // g{i}, 1)"))
  -- Generic arguments `n` deep, as types and as groups.
  | "generics" => some ("r = t0\n" ++ lines n (fun i => s!"t{i} = g<t{i+1}>") ++
      s!"t{n} = int\ng<a> = [a, a] / a\n")
  | "group-generics" => some ("r = [h0]\n" ++ lines n (fun i => s!"h{i} = (g<h{i+1}>)") ++
      s!"h{n} = (a: int)\ng<x> = (x, x)\n")
  -- Each rule passes the next as a generic argument twice: resolving was
  -- exponential in `n`.
  | "generic-args" => some ("g<t> = [t]\n" ++
      lines n (fun i => s!"r{i} = [g<r{i+1}>, g<r{i+1}>]") ++ s!"r{n} = int\n")
  | _ => none

def usage : String :=
  "usage: bench-gen KIND N OUT\n" ++
  "CBOR: arr iarr nest tags bstr tstr chunks map mapkeys cbornest strs cbors pegnest\n      peginline pegembed pegembedalts pegflat wide\n" ++
  "CDDL: long multiline parens brackets chain nchain many lookup lookup-after pegchain generics\n" ++
  "      group-generics generic-args\n"

end BenchGen

open BenchGen in
def main : List String → IO UInt32
  | [kind, n, out] => do
    let some n := n.toNat? | IO.eprint usage; return 2
    if let some bs := cbor kind n then IO.FS.writeBinFile out bs; return 0
    if let some s := cddl kind n then IO.FS.writeFile out s; return 0
    IO.eprint usage; return 2
  | _ => do IO.eprint usage; return 2
