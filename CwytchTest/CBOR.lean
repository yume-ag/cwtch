import Cwytch

/-!
# Encoding CBOR

Examples from RFC 8949 Appendix A, for the items the data model has.
-/

open Cwytch CBOR

namespace CBORTest

def hexOf (bs : List UInt8) : String := String.join (bs.map hexByte)

/-- `v` encodes to the hex string `h`. -/
def enc (v : CBOR) (h : String) : Bool := hexOf (encode v) == h

#guard enc 0 "00"
#guard enc 1 "01"
#guard enc 10 "0a"
#guard enc 23 "17"
#guard enc 24 "1818"
#guard enc 25 "1819"
#guard enc 100 "1864"
#guard enc 1000 "1903e8"
#guard enc 1000000 "1a000f4240"
#guard enc 1000000000000 "1b000000e8d4a51000"
#guard enc 18446744073709551615 "1bffffffffffffffff"
#guard enc (.ofInt (-1)) "20"
#guard enc (.ofInt (-10)) "29"
#guard enc (.ofInt (-100)) "3863"
#guard enc (.ofInt (-1000)) "3903e7"
#guard enc (.ofInt (-18446744073709551616)) "3bffffffffffffffff"
#guard enc (.bool false) "f4"
#guard enc (.bool true) "f5"
#guard enc .null "f6"
#guard enc .undefined "f7"
#guard enc (.bytes []) "40"
#guard enc (.bytes [1, 2, 3, 4]) "4401020304"
#guard enc "" "60"
#guard enc "a" "6161"
#guard enc "IETF" "6449455446"
#guard enc "\"\\" "62225c"
#guard enc "ü" "62c3bc"
#guard enc "水" "63e6b0b4"
#guard enc (.array []) "80"
#guard enc (.array [1, 2, 3]) "83010203"
#guard enc (.array [1, .array [2, 3], .array [4, 5]]) "8301820203820405"
#guard enc (.array ((List.range 25).map (fun i => .uint (i + 1))))
  "98190102030405060708090a0b0c0d0e0f101112131415161718181819"
#guard enc (.map []) "a0"
#guard enc (.map [(1, 2), (3, 4)]) "a201020304"
#guard enc (.map [("a", 1), ("b", .array [2, 3])]) "a26161016162820203"
#guard enc (.array ["a", .map [("b", "c")]]) "826161a161626163"
#guard enc (.tag 1 1363896240) "c11a514b67b0"
#guard enc (.tag 23 (.bytes [1, 2, 3, 4])) "d74401020304"
#guard enc (.tag 24 (.bytes [0x64, 0x49, 0x45, 0x54, 0x46])) "d818456449455446"
#guard enc (.tag 32 "http://www.example.com")
  "d82076687474703a2f2f7777772e6578616d706c652e636f6d"

/-! Arguments from 2^64 up can't be written. -/
#guard encodable 18446744073709551615
#guard !encodable 18446744073709551616
#guard !encodable (.array [.tag 18446744073709551616 0])
#guard depth (.array [.tag 1 0, 2]) == 3

/-! What the decoder reads back. -/
#guard (decode (encodeBytes (.map [("a", 1), ("b", .array [2, .tag 3 (.bytes [7])])]))).toOption.map toDiag ==
  some "{\"a\": 1, \"b\": [2, 3(h'07')]}"

end CBORTest

/-! The round trip is a theorem, not just these examples. -/
example (e : Encoded) (hw : e.wellFormed = true) (hd : depth e.forget ≤ maxDepth) :
    decodeEncodedList e.serialize = .ok e := decodeEncodedList_serialize e hw hd
example (bs : List UInt8) (e : Encoded) (h : decodeEncodedList bs = .ok e) :
    e.wellFormed = true ∧ e.serialize = bs := serialize_decodeEncodedList h
example (v : CBOR) (he : encodable v = true) (hd : depth v ≤ maxDepth) :
    decode (encodeBytes v) = .ok v := decode_encodeBytes v he hd

/--
info: 'Cwytch.CBOR.decode_encodeBytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decode_encodeBytes

/--
info: 'Cwytch.CBOR.serialize_decodeEncodedList' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms serialize_decodeEncodedList

namespace CBORTest

/-! ## Floats, from RFC 8949 Appendix A

Floats keep their width and bit pattern; diagnostic notation gives their
value (as RFC 8949 Appendix A writes it) and the width (`_1` half, `_2` single, `_3` double). -/

def diagOf (h : String) : Option String :=
  (decode ⟨((Parse.decodeHex h).getD []).toArray⟩).toOption.map toDiag

#guard diagOf "f90000" == some "0.0_1"
#guard diagOf "f98000" == some "-0.0_1"
#guard diagOf "f93c00" == some "1.0_1"
#guard diagOf "f93e00" == some "1.5_1"
#guard diagOf "f97bff" == some "65504.0_1"
#guard diagOf "fa47c35000" == some "100000.0_2"
#guard diagOf "f90001" == some "5.960464477539063e-8_1"
#guard diagOf "f90400" == some "0.00006103515625_1"
#guard diagOf "fa7f7fffff" == some "3.4028234663852886e+38_2"
#guard diagOf "fb7e37e43c8800759c" == some "1.0e+300_3"
#guard diagOf "f9c400" == some "-4.0_1"
#guard diagOf "f97c00" == some "Infinity_1"
#guard diagOf "f9fc00" == some "-Infinity_1"
-- Values print as the shortest decimal that rounds back to them as a double: the
-- double nearest 1.1 is `1.1`, the single nearest 1.1 is not.
#guard diagOf "fb3ff199999999999a" == some "1.1_3"
#guard diagOf "fa3f8ccccd" == some "1.100000023841858_2"
#guard diagOf "f93c66" == some "1.099609375_1"
-- Encoding writes the same bytes back.
#guard enc (.float .half 0x3e00) "f93e00"
#guard enc (.float .double 0x3ff199999999999a) "fb3ff199999999999a"
#guard !encodable (.float .half 0x10000)

/-! ## Other encodings of the same items

RFC 8949 Appendix A's indefinite-length examples, and arguments written
longer than needed. Each is written as given, and the decoder reads it as
its `forget`. -/

open Encoded in
/-- `e` serializes to `h` and decodes to `forget e`. -/
def ser (e : Encoded) (h : String) : Bool :=
  hexOf e.serialize == h &&
    (decode ⟨e.serialize.toArray⟩).toOption.map CBOR.toDiag == some (CBOR.toDiag e.forget)

#guard ser (.uint .w1 0) "1800"
#guard ser (.uint .w8 1) "1b0000000000000001"
#guard ser (.nint .w2 9) "390009"
#guard ser (.tag .w4 1 (.uint .imm 0)) "da0000000100"
#guard ser (.array .indefinite []) "9fff"
open Encoded in
#guard ser (.array .indefinite [uint .imm 1, array (.definite .imm) [uint .imm 2, uint .imm 3],
    array .indefinite [uint .imm 4, uint .imm 5]]) "9f018202039f0405ffff"
#guard ser (.array (.definite .w1) [.uint .imm 1]) "980101"
#guard ser (.bytes (.indefinite [⟨.imm, [1, 2]⟩, ⟨.imm, [3, 4, 5]⟩])) "5f42010243030405ff"
#guard ser (.bytes (.indefinite [])) "5fff"
#guard ser (.text (.indefinite [⟨.imm, "strea"⟩, ⟨.imm, "ming"⟩])) "7f657374726561646d696e67ff"
#guard ser (.text (.definite ⟨.w1, "a"⟩)) "780161"
open Encoded in
#guard ser (.map .indefinite [(text (.definite ⟨.imm, "a"⟩), uint .imm 1),
    (text (.definite ⟨.imm, "b"⟩), array .indefinite [uint .imm 2, uint .imm 3])])
  "bf61610161629f0203ffff"

#guard (Encoded.uint .w1 255).wellFormed
#guard !(Encoded.uint .imm 24).wellFormed
#guard !(Encoded.uint .w1 256).wellFormed
#guard !(Encoded.bytes (.indefinite [⟨.imm, List.replicate 24 0⟩])).wellFormed
#guard !(Encoded.array (.definite .imm) [.simple 24]).wellFormed

/-! Decoding keeps how an item was written, and writes it back as it came. -/

def bytesOf (h : String) : ByteArray := ⟨((Parse.decodeHex h).getD []).toArray⟩

/-- `h` decodes, and serializes back to `h`. -/
def same (h : String) : Bool :=
  match decodeEncoded (bytesOf h) with
  | .ok e => hexOf e.serialize == h
  | .error _ => false

#guard same "1800"
#guard same "1b0000000000000001"
#guard same "9f018202039f0405ffff"
#guard same "5f42010243030405ff"
#guard same "7f657374726561646d696e67ff"
#guard same "bf61610161629f0203ffff"
#guard same "d9000100"
#guard same "980101"
#guard match decodeEncoded (bytesOf "1800") with
  | .ok (.uint .w1 0) => true
  | _ => false
#guard match decodeEncoded (bytesOf "9fff") with
  | .ok (.array .indefinite []) => true
  | _ => false

/-! A text string can't be split inside a code point (RFC 8949 §3.2.3): "ü" is
`c3 bc`, and here its two bytes are in different chunks. -/
#guard (decode (bytesOf "7f61c361bcff")).toOption.isNone
#guard match decode (bytesOf "7f61c361bcff") with
  | .error e => toString e == "byte 1: a text string must be valid UTF-8"
  | .ok _ => false
#guard (decode (bytesOf "7f6261c362bcffff")).toOption.isNone
#guard (decode (bytesOf "7f62c3bcff")).toOption.map toDiag == some "\"ü\""

/-! Preferred serialization is what `encode` writes. -/
example (v : CBOR) : (preferred v).serialize = encode v := serialize_preferred v
example (v : CBOR) : (preferred v).forget = v := forget_preferred v

end CBORTest

namespace CBORTest

/-! ## Encoding profiles -/

/-- The first part of the item `h` that breaks a rule of `p`, as a message. -/
def viol (p : Profile) (h : String) : Option String :=
  match decodeEncoded (bytesOf h) with
  | .ok e => (p.firstViolation e).map toString
  | .error _ => some "doesn't decode"

/-- `h` meets the named profiles in `yes`, and not the others. -/
def meetsOnly (h : String) (yes : List String) : Bool :=
  Profile.named.all fun (n, p) => (viol p h).isNone == yes.contains n

#guard meetsOnly "01" ["well-formed", "preferred", "deterministic", "canonical-7049"]
#guard viol .preferred "1800" ==
  some "byte 0, at $: the integer 0 is written in 2 bytes, where 1 byte would do (shortest arguments)"
#guard meetsOnly "1800" ["well-formed"]
#guard viol .preferred "9f01ff" ==
  some "byte 0, at $: an array has an indefinite length (definite lengths)"
#guard meetsOnly "9f01ff" ["well-formed"]
-- {"a": [1, 0]}, the 0 written in two bytes.
#guard viol .preferred "a1616182011800" ==
  some "byte 5, at $[\"a\"][1]: the integer 0 is written in 2 bytes, where 1 byte would do (shortest arguments)"
-- The second chunk's length is written in two bytes.
#guard viol { shortestArgs := true } "5f4101580102ff" ==
  some "byte 3, at $: the length of chunk 1 of a byte string (1) is written in 2 bytes, where 1 byte would do (shortest arguments)"
#guard viol { shortestArgs := true } "d81800" == none
#guard viol { shortestArgs := true } "d9001800" ==
  some "byte 0, at $: the tag number 24 is written in 3 bytes, where 2 bytes would do (shortest arguments)"

/-! Key order: {"b": 1, "a": 2} isn't sorted either way. -/
#guard meetsOnly "a2616201616102" ["well-formed", "preferred"]
#guard viol .deterministic "a2616201616102" ==
  some "byte 0, at $: the key \"a\" (entry 1) comes after \"b\", but sorts before it (bytewise key order)"
/-! {100: 0, -1: 0}: `18 64` sorts before `20` bytewise, but is longer. -/
#guard meetsOnly "a21864002000" ["well-formed", "preferred", "deterministic"]
#guard meetsOnly "a22000186400" ["well-formed", "preferred", "canonical-7049"]
/-! A key twice: in order, but not distinct. -/
#guard viol .deterministic "a201000100" ==
  some "byte 0, at $: the key 1 appears more than once (distinct keys)"
#guard viol .canonical7049 "a201000100" ==
  some "byte 0, at $: the key 1 appears more than once (distinct keys)"
/-! A key that breaks a rule itself: its path says so. -/
#guard viol .preferred "a1180100" ==
  some "byte 1, at $<key 1>: the integer 1 is written in 2 bytes, where 1 byte would do (shortest arguments)"

/-! Floats: 1.5 fits a half. RFC 7049's canonical form leaves floats alone. -/
#guard meetsOnly "f93e00" ["well-formed", "preferred", "deterministic", "canonical-7049"]
#guard meetsOnly "fb3ff8000000000000" ["well-formed", "canonical-7049"]
#guard viol .preferred "fb3ff8000000000000" ==
  some "byte 0, at $: the float 1.5_3 is written as float64, but float16 holds it exactly (shortest floats)"
-- 100000 is beyond a half.
#guard (viol .preferred "fa47c35000").isNone
#guard (viol .preferred "fb3ff199999999999a").isNone
-- A NaN is narrowed only if its payload survives.
#guard (viol .preferred "fb7ff8000000000000").isSome
#guard (viol .preferred "fb7ff8000000000001").isNone
#guard (viol .preferred "fa7fc00000").isSome

/-! What `encode` writes meets preferred serialization's rules for lengths
and arguments. -/
example (v : CBOR) : meets { definite := true, shortestArgs := true } (preferred v) = true :=
  meets_preferred v
example (P : Profile) (e : Encoded) : P.firstViolation e = none ↔ meets P e = true :=
  firstViolation_eq_none P e

end CBORTest

namespace CBORTest

/-! ## Diagnostic notation with encoding indicators (RFC 8949 §8.1) -/

def ediag (h : String) : String :=
  match decodeEncoded (bytesOf h) with
  | .ok e => e.toDiag
  | .error e => toString e

#guard ediag "00" == "0"
#guard ediag "1800" == "0_0"
#guard ediag "1b0000000000000001" == "1_3"
#guard ediag "390009" == "-10_1"
#guard ediag "9fff" == "[_ ]"
#guard ediag "9f018202039f0405ffff" == "[_ 1, [2, 3], [_ 4, 5]]"
#guard ediag "980101" == "[_0 1]"
#guard ediag "9800" == "[_0]"
#guard ediag "5f42010243030405ff" == "(_ h'0102', h'030405')"
#guard ediag "5f5801aaff" == "(_ h'aa'_0)"
#guard ediag "5fff" == "''_"
#guard ediag "7fff" == "\"\"_"
#guard ediag "780161" == "\"a\"_0"
#guard ediag "bf61610161629f0203ffff" == "{_ \"a\": 1, \"b\": [_ 2, 3]}"
#guard ediag "b9000100f6" == "{_1 0: null}"
#guard ediag "d9001800" == "24_1(0)"
#guard ediag "fb3ff8000000000000" == "1.5_3"
#guard ediag "f5" == "true"

/-! ## Profiles on the command line -/

#guard (Profile.parse "deterministic").toOption == some .deterministic
#guard (Profile.parse "preferred, bytewise-keys,distinct-keys").toOption == some .deterministic
#guard (Profile.parse "preferred,bytewise-keys,distinct-keys").toOption.map (·.describe) ==
  some "deterministic"
#guard (Profile.parse "definite-lengths,distinct-keys").toOption.map (·.describe) ==
  some "definite-lengths, distinct-keys"
#guard (match Profile.parse "bytewise-keys,length-first-keys" with
  | .error e => e == "a profile can't ask for two key orders"
  | .ok _ => false)
#guard (Profile.parse "deterministic,canonical-7049").toOption.isNone
#guard (Profile.parse "strict").toOption.isNone
#guard Profile.wellFormed.describe == "well-formed"

end CBORTest

namespace CBORTest

/-! ## Writing in a profile -/

def written (P : Profile) (v : CBOR) : String := hexOf (P.write v).serialize

-- Keys sorted bytewise, or shorter first.
#guard written .deterministic (.map [("b", 1), ("a", 2)]) == "a2616102616201"
#guard written .preferred (.map [("b", 1), ("a", 2)]) == "a2616201616102"
#guard written .deterministic (.map [(.ofInt (-1), 0), (100, 0)]) == "a21864002000"
#guard written .canonical7049 (.map [(100, 0), (.ofInt (-1), 0)]) == "a22000186400"
-- Nested maps are sorted too, and keys are sorted by their own sorted encodings.
#guard written .deterministic (.array [.map [(2, 0), (1, .map [("z", 0), ("y", 0)])]]) ==
  "81a201a2617900617a000200"
-- Floats narrowed to the narrowest width that holds them.
#guard written .preferred (.array [.float .double 0x3ff8000000000000, .float .double 0x40f86a0000000000,
  .float .double 0x3ff199999999999a]) == "83f93e00fa47c35000fb3ff199999999999a"
#guard written { shortestArgs := true } (.float .double 0x3ff8000000000000) == "fb3ff8000000000000"
-- What is written keeps the profile's rules.
#guard [Profile.preferred, .deterministic, .canonical7049].all fun P =>
  meets P (P.write (.map [("b", .float .double 0x3ff8000000000000), ("a", .array [24, "x"])]))
-- A key twice is still twice: distinct keys depend on the data.
#guard !meets .deterministic (Profile.deterministic.write (.map [(1, 0), (1, 1)]))

/-! Narrowing a float keeps its value: every half, widened and narrowed back. -/
#guard (List.range 65536).all fun h =>
  FloatWidth.double.narrowed (FloatWidth.double.convert .half h) == (.half, h) &&
    FloatWidth.single.narrowed (FloatWidth.single.convert .half h) == (.half, h)
-- Singles that a half can't hold stay singles, through a double.
#guard (List.range 2000).all fun i =>
  let s := (i * 2654435761 + 12345) % 2 ^ 32
  FloatWidth.double.narrowed (FloatWidth.double.convert .single s) == FloatWidth.single.narrowed s
#guard FloatWidth.double.narrowed 0x7ff8000000000000 == (.half, 0x7e00)
#guard FloatWidth.double.narrowed 0x7ff8000000000001 == (.double, 0x7ff8000000000001)
#guard FloatWidth.double.narrowed 0x8000000000000000 == (.half, 0x8000)
#guard FloatWidth.double.narrowed 0xfff0000000000000 == (.half, 0xfc00)
#guard FloatWidth.double.narrowed 0x3e70000000000000 == (.half, 0x0001)

example (P : Profile) (v : CBOR) :
    meets { P with distinctKeys := false, shortestFloats := false } (P.write v) = true :=
  meets_write P v

end CBORTest

namespace CBORTest

/-! ## Encoding variants -/

def variantsOf (v : CBOR) : List String :=
  (preferred v).variants.map fun x => s!"{pathLabel x.path} {x.change.name}: {x.encoded.toDiag}"

#guard variantsOf (.array [1, "ab"]) ==
  ["$ longer argument: [_0 1, \"ab\"]", "$ indefinite length: [_ 1, \"ab\"]",
   "$[0] longer argument: [1_0, \"ab\"]",
   "$[1] longer argument: [1, \"ab\"_0]", "$[1] indefinite length: [1, (_ \"ab\")]",
   "$[1] split into chunks: [1, (_ \"\", \"ab\")]", "$[1] split into chunks: [1, (_ \"a\", \"b\")]"]
-- Text is split between characters, not bytes.
#guard variantsOf (.text "é中") |>.contains "$ split into chunks: (_ \"é\", \"中\")"
-- No longer argument past 8 bytes, no wider float past a double.
#guard variantsOf (.uint (2 ^ 64 - 1)) == []
#guard variantsOf (.float .double 0) == []
#guard variantsOf (.float .half 0x3e00) == ["$ wider float: 1.5_2"]
#guard variantsOf (.map [(1, 2), (3, 4)]) |>.contains "$ entries swapped: {3: 4, 1: 2}"
-- Every variant is well-formed, reads back as itself, and those whose change
-- keeps the data item forget to the value.
#guard
  let v : CBOR := .map [("a", .array [1, .bytes [1, 2, 3]]), (.tag 1 300, .float .single 0x3fc00000)]
  (preferred v).variants.all fun x =>
    x.encoded.wellFormed && (decodeEncoded ⟨x.encoded.serialize.toArray⟩).toOption.map Encoded.serialize ==
      some x.encoded.serialize &&
    (!x.change.keeps || encode x.encoded.forget == encode v)

example {e : Encoded} {x : Variant} (h : x ∈ e.variants) (hk : x.change.keeps = true) :
    x.encoded.forget = e.forget := Variant.forget_of_mem h hk

end CBORTest

namespace CBORTest

/-! ## Every violation -/

def allViol (P : Profile) (hex : String) : List String :=
  match decodeEncoded (bytesOf hex) with
  | .ok e => (P.violations e).map toString
  | .error _ => ["not CBOR"]

#guard allViol .preferred "bf646e616d657f6141626461ff6361676519002aff" ==
  ["byte 0, at $: a map has an indefinite length (definite lengths)",
   "byte 6, at $[\"name\"]: a text string has an indefinite length (definite lengths)",
   "byte 17, at $[\"age\"]: the integer 42 is written in 3 bytes, where 2 bytes would do (shortest arguments)"]
#guard allViol .canonical7049 "a2186400201801" ==
  ["byte 0, at $: the key -1 (entry 1) comes after 100, but sorts before it (length-first key order)",
   "byte 5, at $[-1]: the integer 1 is written in 2 bytes, where 1 byte would do (shortest arguments)"]
#guard allViol .preferred "83010203" == []
-- The first is `firstViolation`'s, on every variant of a value.
#guard
  let v : CBOR := .map [("a", .array [1, .bytes [1, 2, 3]]), (.tag 1 300, .float .single 0x3fc00000)]
  (preferred v).variants.all fun x => [Profile.preferred, .deterministic, .canonical7049].all fun P =>
    (P.violations x.encoded).head?.map toString == (P.firstViolation x.encoded).map toString

end CBORTest
