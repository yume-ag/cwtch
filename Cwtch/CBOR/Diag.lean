import Cwtch.CBOR.Encoded

/-!
# Diagnostic notation

Data items (`toDiag`) and encoded items (`Encoded.toDiag`) in the diagnostic
notation of RFC 8949 §8, for messages. An encoded item shows how it is
written with the encoding indicators of RFC 8949 §8.1 (RFC 8610 Appendix G).
-/

namespace Cwtch.CBOR

def hexByte (b : UInt8) : String :=
  let d (n : Nat) := "0123456789abcdef".toList[n]!
  String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

/-- A data item in the diagnostic notation of RFC 8949 §8, for messages. -/
partial def toDiag : CBOR → String
  | .uint n => toString n
  | .nint n => s!"-{n + 1}"
  | .bytes b => "h'" ++ String.join (b.map hexByte) ++ "'"
  | .text s => s.quote
  | .array xs => "[" ++ ", ".intercalate (xs.map toDiag) ++ "]"
  | .map kvs => "{" ++ ", ".intercalate (kvs.map fun (k, v) => toDiag k ++ ": " ++ toDiag v) ++ "}"
  | .tag t v => s!"{t}({toDiag v})"
  | .float w bits => CBOR.floatDiag w bits
  | .bool b => toString b
  | .null => "null"
  | .undefined => "undefined"
  | .simple n => s!"simple({n})"

/-- The encoding indicator for an argument `n` written with width `w` (RFC
8949 §8.1): none for the shortest form, else `_0` to `_3` for 1 to 8 bytes
after the initial byte. -/
def ArgWidth.indicator (w : ArgWidth) (n : Nat) : String :=
  if w == ArgWidth.shortest n then ""
  else match w with
    | .imm => ""
    | .w1 => "_0"
    | .w2 => "_1"
    | .w4 => "_2"
    | .w8 => "_3"

/-- A string in diagnostic notation: a definite one with its length's
indicator; an indefinite one as `(_ chunk, ...)`, or `''_` / `""_` with no
chunks. -/
def Str.toDiag {α : Type} (show_ : α → String) (size : α → Nat) (empty : String) : Str α → String
  | .definite c => show_ c.val ++ c.w.indicator (size c.val)
  | .indefinite [] => empty ++ "_"
  | .indefinite cs =>
    "(_ " ++ ", ".intercalate (cs.map fun c => show_ c.val ++ c.w.indicator (size c.val)) ++ ")"

/-- The opening of an array or map of `n` entries: `_` for an indefinite
length, the indicator of a definite one. -/
def Length.indicator (n : Nat) : Length → String
  | .definite w => w.indicator n
  | .indefinite => "_"

/-- An encoded item in diagnostic notation, with the encoding indicators of
RFC 8949 §8.1 (RFC 8610 Appendix G) where it isn't written the preferred way:
`_` for an indefinite length (`[_ 1, 2]`, `(_ "a", "b")`), and `_0` to `_3` for
an argument written in 1 to 8 bytes after the initial byte (`1_0`, `[_1 1]`,
`24_0(h'00')`). Floats always show their width, as `toDiag` writes them. -/
partial def Encoded.toDiag : Encoded → String
  | .uint w n => s!"{n}{w.indicator n}"
  | .nint w n => s!"-{n + 1}{w.indicator n}"
  | .bytes s => s.toDiag (fun b => CBOR.toDiag (.bytes b)) List.length "''"
  | .text s => s.toDiag (fun t => CBOR.toDiag (.text t)) String.utf8ByteSize "\"\""
  | .array len xs =>
    let ind := len.indicator xs.length
    "[" ++ ind ++ (if ind.isEmpty || xs.isEmpty then "" else " ") ++
      ", ".intercalate (xs.map Encoded.toDiag) ++ (if ind == "_" && xs.isEmpty then " " else "") ++ "]"
  | .map len kvs =>
    let ind := len.indicator kvs.length
    "{" ++ ind ++ (if ind.isEmpty || kvs.isEmpty then "" else " ") ++
      ", ".intercalate (kvs.map fun (k, v) => Encoded.toDiag k ++ ": " ++ Encoded.toDiag v) ++
      (if ind == "_" && kvs.isEmpty then " " else "") ++ "}"
  | .tag w t v => s!"{t}{w.indicator t}({Encoded.toDiag v})"
  | e => CBOR.toDiag e.forget

end Cwtch.CBOR

namespace Cwtch

/-- `s`, cut to `n` characters with an ellipsis if it is longer. -/
def shorten (s : String) (n : Nat := 60) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ "…"

/-- A map key in a message. -/
def keyText (k : CBOR) : String := shorten (CBOR.toDiag k) 30

end Cwtch
