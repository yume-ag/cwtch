import Cwtch.CBOR.DecodeBytes

/-!
# Decoding CBOR

What the rest of Cwtch decodes with. `decodeEncodedList` (Cwtch.CBOR.DecodeList)
is the definition, which `Cwtch.CBOR.RoundTrip` reasons about; compiled code
runs `decodeEncodedBytes` (Cwtch.CBOR.DecodeBytes), proved equal to it, in its
place (ADR 0003). The `@[csimp]` theorems here make the functions on byte
arrays call it directly, without making a list of the input first.
-/

namespace Cwtch.CBOR

/-- Decode exactly one data item from `b`, with how it was written. -/
def decodeEncoded (b : ByteArray) : Except DecodeError Encoded := decodeEncodedList b.data.toList

@[csimp] theorem decodeEncoded_eq_bytes : @decodeEncoded = @decodeEncodedBytes := by
  funext b
  rw [decodeEncoded, decodeEncodedBytes_eq]

/-- Decode exactly one data item from `bs`. -/
def decodeList (bs : List UInt8) : Except DecodeError CBOR := Encoded.forget <$> decodeEncodedList bs

/-- Decode exactly one data item from `b`. -/
def decode (b : ByteArray) : Except DecodeError CBOR := decodeList b.data.toList

/-- `decode`, without making a list of the input. -/
def decodeBytes (b : ByteArray) : Except DecodeError CBOR := Encoded.forget <$> decodeEncodedBytes b

@[csimp] theorem decode_eq_bytes : @decode = @decodeBytes := by
  funext b
  rw [decode, decodeList, decodeBytes, decodeEncodedBytes_eq]

/-- The content of a byte string under `.cbor` (one data item) or `.cborseq`
(a sequence of items, taken as an array). As RFC 8610 §3.8.4 suggests, a
sequence is read by wrapping it as an indefinite-length array. -/
def decodeContent (seq : Bool) (b : List UInt8) : Option CBOR :=
  (decodeList (if seq then 0x9f :: (b ++ [0xff]) else b)).toOption

end Cwtch.CBOR
