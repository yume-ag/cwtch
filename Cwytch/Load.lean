import Cwytch.Parse
import Cwytch.Resolve

/-!
# From text to a schema, and from bytes to data

The steps every user of the library takes first: parse and resolve a CDDL
file and take one of its rules as the root; read CBOR given as bytes or as
hex.
-/

namespace Cwytch

/-- The schema of the CDDL text `src`, rooted at rule `root` (by default its
first rule), or what stops it from being one. `file` names `src` in messages. -/
def schemaOfText (src : String) (file := "") (root : Option String := none) :
    Except String Schema := do
  let f ← (Parse.parseFile src file).mapError toString
  let r := Resolve.resolve f.rules
  let some n := root <|> r.firstRule? | throw "the schema has no rules"
  (r.schema n).mapError fun ds => "\n".intercalate (ds.toList.map toString)

/-- The bytes of CBOR data: `raw` itself, or, with `hex`, the bytes its text
spells in hex (whitespace between the digits is ignored). -/
def cborBytes (raw : ByteArray) (hex : Bool) : Option ByteArray :=
  if hex then (String.fromUTF8? raw).bind fun s => (Parse.decodeHex s).map (ByteArray.mk ·.toArray)
  else some raw

end Cwytch
