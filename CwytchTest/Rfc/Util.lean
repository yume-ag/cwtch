import Cwytch

/-!
# Helpers for the RFC conformance tests

The modules under `CwytchTest/Rfc/` check Cwytch against the CDDL
specification, one area of it per module. The baseline is **RFC 8610 as
updated by RFC 9682**; each section cites what it tracks.

* `Syntax`: the grammar (Appendix B) and the lexical rules of §3.1.
* `Values`: literal values and ranges (§2.2.1, §2.2.2.1).
* `Rules`: rule definitions, extensions, sockets, generics and precedence
  (§3.1, §3.9, §3.10, §3.11, Appendix C).
* `Matching`: arrays, maps, occurrence and cuts (§3.2–§3.5, Appendices A and C).
* `Unwrap`: `~` and `&` (§3.7, §2.2.2.2).
* `Representation`: `#`, `#mt.ai` and tags (§2.2.3, §3.6).
* `Prelude`: the predefined names (§3.3, Appendix D).
* `Controls`: `.size`, `.bits`, `.regexp`, `.cbor`, `.cborseq`, `.and`,
  `.within` (§3.8.1–§3.8.5).
* `Compare`: `.lt` … `.ne` and `.default` (§3.8.6).

Where Cwytch doesn't yet do what the specification says, the check is an
`#xfail`: it states what the RFC requires, and holds while Cwytch disagrees.
Each group of them names the Bismuth task that fixes it.
-/

open Cwytch

namespace Rfc

/-- `#xfail e`: a known gap, where Cwytch doesn't yet do what the RFC says.
It succeeds while `e` is false, and fails as soon as `e` holds, so that a fix
is noticed: the check should then become a `#guard`. -/
macro "#xfail " e:term : command => `(#guard ¬ ($e))

/-- Resolve `s` and check `v` against its first rule. -/
def check (s : String) (v : CBOR) : Except String Bool := do
  let f ← (Parse.parseFile s).mapError toString
  let r := Resolve.resolve f.rules
  let S ← (r.schema (r.firstRule?.getD "")).mapError fun ds => toString ds.toList
  return validate S v

/-- Decode the CBOR item in hex `h`, then check it against `s`'s first rule. -/
def checkEncoded (s : String) (h : String) : Except String Bool := do
  let some b := Resolve.decodeHex h | throw s!"{h} is not hex"
  let v ← (CBOR.decode (ByteArray.mk b.toArray)).mapError toString
  check s v

/-- Whether `s` parses as a CDDL file. -/
def parses (s : String) : Bool := (Parse.parseFile s).isOk

/-- The problems the resolver finds in `s`. -/
def problems (s : String) : List String :=
  match Parse.parseFile s with
  | .ok f => (Resolve.resolve f.rules).problems.toList.map toString
  | .error e => [s!"parse error: {e}"]

/-- Parse and format, or the parse error. -/
def fmt (s : String) : String :=
  match Parse.parseFile s with
  | .ok f => Format.file f
  | .error e => s!"error: {e}"

/-- Floats by width and bit pattern. -/
def half (bits : Nat) : CBOR := .float .half bits
def single (bits : Nat) : CBOR := .float .single bits
def double (bits : Nat) : CBOR := .float .double bits

end Rfc
