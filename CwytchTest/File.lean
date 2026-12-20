import Cwytch

/-!
# Reading `.cddl` files

`cddl_file` reads a schema written in plain RFC 8610 syntax while Lean
compiles, and the result behaves like a `cddl` block.
-/

open Cwytch

namespace FileTest

cddl_file Example "cddl/example.cddl"

def bytesN (n : Nat) (b : UInt8 := 0) : CBOR := .bytes (List.replicate n b)

def validateAt (S : Schema) (rule : String) (v : CBOR) : Bool :=
  validate { S with root := rule } v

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

/-! ## What isn't supported yet is left out, with a warning -/

/--
warning: cddl/unsupported.cddl:3:25: not supported yet: .regexp with \p{…} (Unicode categories)
---
warning: cddl/unsupported.cddl:5:10: not supported yet: float32: floats aren't in the data model yet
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
