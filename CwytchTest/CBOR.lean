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
example (v : CBOR) (he : encodable v = true) (hd : depth v ≤ maxDepth) :
    decode (encodeBytes v) = .ok v := decode_encodeBytes v he hd

/--
info: 'Cwytch.CBOR.decode_encodeBytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decode_encodeBytes
