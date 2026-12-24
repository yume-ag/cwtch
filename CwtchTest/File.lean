import CwtchTest.Util

/-!
# Reading `.cddl` files

`cddl_file` reads a schema written in plain RFC 8610 syntax while Lean
compiles, and the result behaves like a `cddl` block.
-/

open Cwtch CwtchTest

namespace FileTest

cddl_file Example "cddl/example.cddl"

/-! The root is `message`. -/
#guard validate Example (.map [("kind", "ping")])
#guard validate Example (.map [("kind", "pong"), ("sent-at", .tag 0 "2026-12-19T00:00:00Z")])
#guard !validate Example (.map [("kind", "pang")])
-- A `:` key implies a cut (RFC 8610 §3.5.4): a `sent-at` that is not a `tdate`
-- fails the whole map, rather than falling through to `* tstr => any`.
#guard !validate Example (.map [("kind", "ping"), ("sent-at", "2026-12-19T00:00:00Z")])
-- Unknown text keys are allowed by `* tstr => any`, other keys are not.
#guard validate Example (.map [("kind", "ping"), ("extra", 1)])
#guard !validate Example (.map [("kind", "ping"), (7, 1)])

/-! Both definitions of the socket `$address` count. -/
#guard validateAt Example "$address" (.array [4, bytesN 16])
#guard validateAt Example "$address" (.bytes [0, 255])
#guard !validateAt Example "$address" (.bytes [0, 254])
-- `max-version` bounds the range.
#guard validateAt Example "$address" (.array [6, bytesN 16])
#guard !validateAt Example "$address" (.array [7, bytesN 16])

/-! A group rule spliced into an array, `.le` on `uint`, and `1*3`. -/
#guard validateAt Example "packet" (.array [65535, 255, bytesN 3, 1])
#guard validateAt Example "packet" (.array [1, 2, bytesN 3, 1, 2, 3])
#guard !validateAt Example "packet" (.array [65536, 255, bytesN 3, 1])
#guard !validateAt Example "packet" (.array [1, 256, bytesN 3, 1])
#guard !validateAt Example "packet" (.array [1, 2, bytesN 3])
#guard !validateAt Example "packet" (.array [1, 2, bytesN 3, 1, 2, 3, 4])

/-! A group socket extended twice with `//=`. -/
#guard validateAt Example "extended" (.array [0, "a"])
#guard validateAt Example "extended" (.array [1, 2])
#guard !validateAt Example "extended" (.array [1, "a"])

/-! The prelude, and generics. -/
#guard validateAt Example "bigs" (.tag 3 (.bytes [1]))
#guard validateAt Example "named" (.array ["a", .nint 4])
#guard !validateAt Example "named" (.array [1, 1])

/-! Rules from a file are Lean constants, so `cddl` blocks can use them. -/
open Example in
cddl wrapped where
  envelope = [packet, header_count : ip_count]
  ip_count = uint

#guard validate wrapped (.array [.array [1, 2, bytesN 0, 9], 3])

/-! A file can also refer to rules Lean knows about, by their Lean names. -/
cddl_file Uses "cddl/uses-lean.cddl"
#guard validate Uses (.array [.array [1, 2, bytesN 0, 9], 3])
#guard (Uses.rules.lookup "packet").isSome

/-- `cddl_schema` collects just what a rule needs. -/
cddl_schema packetSchema := Example.packet
#guard (packetSchema.rules.lookup "message").isNone
#guard (packetSchema.rules.lookup "header").isSome

/-! A check run in the kernel is a proof against the semantics. -/
theorem ping_valid : Valid Example (.map [("kind", "ping")]) :=
  validate_sound (fuel := 16) (by decide +kernel)

/-! The kernel can also decode embedded CBOR, so a schema that reaches `.cbor`
or `.cborseq` can be checked this way too. -/
cddl Embedded where
  envelope = { payload: bytes .cbor message, ? trailer: bytes .cborseq [* uint] }
  message = [kind: uint, args: [* uint], opts: { * uint => bool }, note: tstr, at: #6.1(uint)]

/-- `[1, [_ 2, 3], {4: true}, (_ "a", "b"), 1(1)]`: definite and indefinite
lengths, a map, a text string in chunks and a tag. -/
def payload : List UInt8 :=
  [0x85, 0x01, 0x9f, 0x02, 0x03, 0xff, 0xa1, 0x04, 0xf5, 0x7f, 0x61, 0x61, 0x61, 0x62, 0xff, 0xc1, 0x01]

theorem envelope_valid :
    Valid Embedded (.map [("payload", .bytes payload), ("trailer", .bytes [0x01, 0x18, 0x64])]) :=
  validate_sound (fuel := 16) (by decide +kernel)

/-! A failed check is decided too: a sequence of two items, taken as an
array, isn't one `uint`, and an array cut short doesn't decode. -/
cddl Seq where
  one = bytes .cborseq uint

example : validate Seq (.bytes [0x01, 0x18, 0x64]) 16 = false := by decide +kernel
example : CBOR.decodeContent false [0x83, 0x01] = none := by decide +kernel

/-! ## What isn't supported yet is left out, with a warning -/

/--
warning: cddl/unsupported.cddl:3:12: not supported yet: #2.31: indefinite lengths, which validation can't see
---
warning: left out, as they use rules that can't be used: top
---
warning: no schema Partial is defined, since its first rule top can't be used; use cddl_schema to make one from another rule
-/
#guard_msgs in
cddl_file Partial "cddl/unsupported.cddl"

-- The rules that don't depend on unsupported ones are still there.
cddl_schema innerSchema := Partial.inner
#guard validate innerSchema 3

/-! ## Errors in the file are errors -/

/--
error: cddl/broken.cddl:3:1: error: a is defined twice (first at cddl/broken.cddl, line 1)
---
error: cddl/broken.cddl:4:5: error: pair takes 2 argument(s), but is given 1
---
warning: left out, as they use rules that can't be used: a
---
warning: no schema Broken is defined, since its first rule a can't be used; use cddl_schema to make one from another rule
-/
#guard_msgs in
cddl_file Broken "cddl/broken.cddl"

end FileTest
