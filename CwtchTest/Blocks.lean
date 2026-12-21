import Cwtch

/-!
# `cddl` blocks hold RFC 8610 text

A block is read by the same parser and resolver as a `.cddl` file, so the
whole syntax works inside Lean.
-/

open Cwtch

namespace BlocksTest

/-- Sockets, names with `-` and `$`, optional commas, and `;` comments. -/
cddl Net where
  ; An address, of either version.
  $address /= [4, bytes .size 4]
  $address /= [6, bytes .size 16]

  packet = {
    src: $address      ; commas are optional
    dst: $address
    ? time-to-live: 0 .. max-ttl
  }
  max-ttl = 255

  $$option //= (0, tstr)
  $$option //= (1, uint)
  options = [$$option]

def ip4 : CBOR := .array [4, .bytes [10, 0, 0, 1]]
def ip6 : CBOR := .array [6, .bytes (List.replicate 16 0)]

-- The root is the first rule, `$address`.
#guard validate Net ip4
#guard validate Net ip6
#guard !validate Net (.array [6, .bytes [10, 0, 0, 1]])

#guard validate { Net with root := "options" } (.array [1, 2])
#guard !validate { Net with root := "options" } (.array [1, "x"])

def packetSchema : Schema := { Net with root := "packet" }
#guard validate packetSchema (.map [("src", ip4), ("dst", ip6), ("time-to-live", 64)])
#guard !validate packetSchema (.map [("src", ip4), ("dst", ip6), ("time-to-live", 256)])

-- A comment just before a rule becomes the docstring of its constant.
open Lean in
#guard_msgs (drop info) in
#eval show MetaM Unit from do
  guard ((← findDocString? (← getEnv) `BlocksTest.Net.«$address») == some "An address, of either version.")

/-! Rules of a block are Lean constants, whatever their names, and later
blocks can use them through `open` or by their full names. -/
open Net in
cddl Uses where
  route = [max-ttl, Net.packet]

#guard validate Uses (.array [255, .map [("src", ip4), ("dst", ip4)]])
#guard (Uses.rules.lookup "max-ttl").isSome

/-! An integer rule can bound a range in a later block, also when it is a name
for another integer rule, here or in a block before. -/
cddl Limits where
  ttl-limit = max-limit
  max-limit = 10
  hops = Net.max-ttl

cddl Bounded where
  b = [0 .. Limits.ttl-limit, 0 .. Limits.hops]

#guard validate Bounded (.array [10, 255])
#guard !validate Bounded (.array [11, 255])
#guard !validate Bounded (.array [10, 256])

/-! ## The end of a block

A block ends at the first line that starts in column 0, so it can be
followed by any command. -/
cddl Short where
  a = uint
#guard validate Short 3

cddl OneLine where a = tstr
#guard validate OneLine "x"

/-! ## Problems are errors at the offending token -/

/-- error: expected ']' -/
#guard_msgs in
cddl Unclosed where
  a = [uint, tstr

/-- error: not supported yet: #2.31: indefinite lengths, which validation can't see -/
#guard_msgs in
cddl Embedded where
  a = #2.31

end BlocksTest
