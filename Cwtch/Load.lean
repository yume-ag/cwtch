import Cwtch.Parse
import Cwtch.Resolve

/-!
# From text to a schema, and from bytes to data

The steps every user of the library takes first: parse and resolve a CDDL
file and take one of its rules as the root; read CBOR given as bytes or as
hex.
-/

namespace Cwtch

/-- The schema of the CDDL text `src`, rooted at rule `root` (by default its
first rule), or what stops it from being one. `file` names `src` in messages. -/
def schemaOfText (src : String) (file := "") (root : Option String := none) :
    Except String Schema := do
  let f ← (Parse.parseFile src file).mapError toString
  let r := Resolve.resolve f.rules
  let some n := root <|> r.firstRule? | throw "the schema has no rules"
  (r.schema n).mapError fun ds => "\n".intercalate (ds.toList.map toString)

/-- The bytes that the hex digits in `s` spell, ignoring whitespace between
them, or why they don't: which character isn't a hex digit, and at which
byte of `s`, or that there is an odd number of digits. -/
def readHex (s : String) : Except String (List UInt8) :=
  go s.toList 0 none []
where
  /-- `pos` is the byte offset of the next character, `hi` the first digit of
  a byte whose second is still to come, and `acc` the bytes so far, in
  reverse. -/
  go : List Char → Nat → Option Nat → List UInt8 → Except String (List UInt8)
    | [], _, none, acc => .ok acc.reverse
    | [], _, some _, acc => .error s!"there is an odd number of hex digits ({2 * acc.length + 1})"
    | c :: cs, pos, hi, acc =>
      if c.isWhitespace then go cs (pos + c.utf8Size) hi acc
      else match c.hexVal?, hi with
        | none, _ => .error s!"{c.quote} at byte {pos} is not a hex digit"
        | some d, none => go cs (pos + c.utf8Size) (some d) acc
        | some d, some h => go cs (pos + c.utf8Size) none ((h * 16 + d).toUInt8 :: acc)

/-- The bytes of CBOR data: `raw` itself, or, with `hex`, the bytes its text
spells in hex (whitespace between the digits is ignored), or why it isn't
hex. -/
def cborBytes (raw : ByteArray) (hex : Bool) : Except String ByteArray :=
  if hex then
    match String.fromUTF8? raw with
    | none => .error "it is not hex: it isn't UTF-8 text"
    | some s => (readHex s).map (ByteArray.mk ·.toArray) |>.mapError (s!"it is not hex: {·}")
  else .ok raw

end Cwtch
