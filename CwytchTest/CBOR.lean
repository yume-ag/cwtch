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
    (decode ⟨e.serialize.toArray⟩).toOption.map toDiag == some (toDiag e.forget)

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
