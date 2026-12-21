import Cwtch.CBOR.Encoded

/-!
# Encoding CBOR

Writes data items in the binary encoding of RFC 8949, always with definite
lengths and the shortest form of each argument (the "preferred
serialization" of RFC 8949 §4.2.1, without sorting map keys): the bytes of
the encoding `preferred` chooses (ADR 0010).

An argument (an integer, a length or a tag number) must be below 2^64 to be
written; `encodable` checks that for a whole item. `Cwtch.CBOR.RoundTrip`
proves that decoding what this writes gives back the item.
-/

namespace Cwtch.CBOR

/-- The encoding of a data item. -/
def encode (v : CBOR) : List UInt8 := (preferred v).serialize

/-- The encodings of the items, one after another (a CBOR sequence). -/
def encodeList (xs : List CBOR) : List UInt8 := xs.flatMap encode

/-- The encoding of a data item, as bytes. -/
def encodeBytes (v : CBOR) : ByteArray := ⟨(encode v).toArray⟩

/-- Whether every argument in the item (integers, lengths, tag numbers) is
below 2^64, so that it can be written. -/
def encodable (v : CBOR) : Bool := (preferred v).wellFormed

end Cwtch.CBOR
