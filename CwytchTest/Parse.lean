import Cwytch

/-!
# Parsing, formatting and resolving CDDL text
-/

open Cwytch

/-- Parse and format, or the parse error. -/
def fmt (s : String) : String :=
  match Parse.parseFile s with
  | .ok f => Format.file f
  | .error e => s!"error: {e}"

/-- Resolve `s` and check `v` against its first rule. -/
def check (s : String) (v : CBOR) : Except String Bool := do
  let f ← (Parse.parseFile s).mapError toString
  let r := Resolve.resolve f.rules
  let S ← (r.schema (r.firstRule?.getD "")).mapError fun ds => toString ds.toList
  return validate S v

/-- The problems found in `s`. -/
def problems (s : String) : List String :=
  match Parse.parseFile s with
  | .ok f => (Resolve.resolve f.rules).problems.toList.map toString
  | .error e => [s!"parse error: {e}"]

/-! ## Layout -/

#guard fmt "a=[1,2]" == "a = [1, 2]\n"
#guard fmt "a = { ? b: uint, * tstr => any }" == "a = {? b: uint, * tstr => any}\n"
-- Commas are optional.
#guard fmt "a = [uint tstr]" == "a = [uint, tstr]\n"
#guard fmt "a = [* 0x10 \"x\\n\" h'00 ff' 1.5]" == "a = [* 0x10, \"x\\n\", h'00 ff', 1.5]\n"
#guard fmt "a<x> = x .size (1..2)  b = 1...2" == "a<x> = x .size (1 .. 2)\n\nb = 1 ... 2\n"
#guard fmt "$s /= 1\n$$g //= (1)" == "$s /= 1\n\n$$g //= (1)\n"
#guard fmt "a = #6.24(bstr) / #6(any) / #7.20 / #" == "a = #6.24(bstr) / #6(any) / #7.20 / #\n"
#guard fmt "a = ~b / &c / &(x: 1, y: 2)" == "a = ~b / &c / &(x: 1, y: 2)\n"
#guard fmt "a = [0, b // 1, c]" == "a = [0, b // 1, c]\n"
#guard fmt "a = { (x) ^ => uint }" == "a = {(x) ^ => uint}\n"
-- Names may hold `-`, `.`, `$` and `@`.
#guard fmt "kes-period.x = @a$" == "kes-period.x = @a$\n"

/-! Comments stay with rules and entries; a group holding a comment is
broken over lines. -/
#guard fmt "; about a\na = { x: uint, ; the x\n y: tstr }  ; after\nb = 1\n; the end" ==
"; about a
a = {
  x: uint, ; the x
  y: tstr
} ; after

b = 1

; the end
"

/-! Formatting is stable. -/
#guard let s := fmt "a = [ 0 : uint ; zero\n , 1 : tstr ; one\n ] b = [ c // d ]"; fmt s == s

/-! ## Parse errors -/

#guard fmt "a = [uint" == "error: 1:10: expected ']'"
#guard fmt "a = \"text" == "error: 1:5: this string is not closed"
#guard fmt "a = \"text\nb = 1" == "error: 1:5: this string is not closed on its line"
#guard fmt "a == 1" == "error: 1:4: expected a type"
#guard fmt "a = [(b, c) => d]" == "error: 1:13: a parenthesised group can't be used as a type here"
#guard fmt "a = [b c: d]" == "a = [b, c: d]\n"
#guard fmt "a = [[b]: d]" == "error: 1:9: only a name or a value can come before ':'; use '=>' for other keys"

/-! ## Resolving -/

#guard check "a = [b, c]  b = uint  c = tstr" (.array [1, "x"]) matches .ok true
-- `name = other` is a group when `other` is.
#guard check "a = [b]  b = c  c = (uint, tstr)" (.array [1, "x"]) matches .ok true
#guard check "a = [b]  b = (c)  c = (uint, tstr)" (.array [1, "x"]) matches .ok true
-- Exclusive ranges.
#guard check "a = 0 ... 10" 9 matches .ok true
#guard check "a = 0 ... 10" 10 matches .ok false
-- `.default` permits nondefault values; its implied `.ne` rejects the default
-- itself, as covered in Rfc8610Compare.
#guard check "a = uint .default 3" 4 matches .ok true
-- Byte strings in all three spellings.
#guard check "a = h'6869'" (.bytes [0x68, 0x69]) matches .ok true
#guard check "a = 'hi'" (.bytes [0x68, 0x69]) matches .ok true
#guard check "a = b64'aGk'" (.bytes [0x68, 0x69]) matches .ok true
#guard check "a = b64'aGVsbG8'" (.bytes "hello".toUTF8.toList) matches .ok true
#guard check "a = b64'aGVsbG8h'" (.bytes "hello!".toUTF8.toList) matches .ok true
#guard check "a = b64'aGVs bG8_'" (.bytes [0x68, 0x65, 0x6c, 0x6c, 0x6f, 0x3f]) matches .ok true
-- Major types.
#guard check "a = [#0, #3, #7.22]" (.array [1, "x", .null]) matches .ok true
-- `.size` (RFC 8610 §3.8.1): exactly `n` bytes for strings...
#guard check "a = bstr .size 2" (.bytes [1, 2]) matches .ok true
#guard check "a = bstr .size 2" (.bytes [1]) matches .ok false
#guard check "a = bstr .size 2" (.bytes [1, 2, 3]) matches .ok false
#guard check "a = tstr .size n  n = 3" "abc" matches .ok true
#guard check "a = tstr .size n  n = 3" "ab" matches .ok false
#guard check "a = bstr .size (1 .. 2)" (.bytes [1]) matches .ok true
#guard check "a = bstr .size (1 .. 2)" (.bytes []) matches .ok false
#guard check "a = bstr .size (1 ... 3)" (.bytes [1, 2, 3]) matches .ok false
-- ...and at most `n` bytes for a `uint`: `uint .size 1` is `0 ... 256`.
#guard check "a = uint .size 1" 0 matches .ok true
#guard check "a = uint .size 1" 255 matches .ok true
#guard check "a = uint .size 1" 256 matches .ok false
#guard check "a = uint .size 0" 0 matches .ok true
#guard check "a = uint .size 0" 1 matches .ok false
-- With a range, a `uint` may fit in any size in it, so the upper bound counts.
#guard check "a = uint .size (2 .. 3)" 1 matches .ok true
#guard check "a = uint .size (2 .. 3)" 16777216 matches .ok false
-- `.cbor`: a byte string holding an encoded item (RFC 8610 §3.8.4).
#guard check "a = bytes .cbor uint" (.bytes [0x18, 0x64]) matches .ok true
#guard check "a = bytes .cbor uint" (.bytes [0x61, 0x61]) matches .ok false
#guard check "a = bytes .cbor uint" (.bytes [0xff]) matches .ok false
#guard check "a = bytes .cbor uint" (.bytes [0x01, 0x02]) matches .ok false
#guard check "a = bytes .cbor uint" (.text "x") matches .ok false
#guard check "a = #6.24(bytes .cbor [uint, tstr])"
  (.tag 24 (.bytes (CBOR.encode (.array [1, "x"])))) matches .ok true
-- The byte string must also match the type `.cbor` is applied to.
#guard check "a = two .cbor uint  two = bytes .size 2" (.bytes [0x18, 0x64]) matches .ok true
#guard check "a = two .cbor uint  two = bytes .size 2" (.bytes [0x01]) matches .ok false
-- `.cborseq`: a sequence of items, matched as an array.
#guard check "a = bytes .cborseq [uint, tstr]" (.bytes (CBOR.encode 1 ++ CBOR.encode "x")) matches .ok true
#guard check "a = bytes .cborseq [uint, tstr]" (.bytes (CBOR.encode 1)) matches .ok false
#guard check "a = bytes .cborseq [* uint]" (.bytes []) matches .ok true

#guard problems "a = b" == ["1:5: error: unknown rule b"]
-- An undefined socket is an empty choice, not an unknown-name error (§3.9).
#guard problems "a = [b]  b = $s" == []
#guard problems "a = tstr / b  b = (uint, tstr)" ==
  ["1:12: error: b is a group, but a type is expected here; wrap it as [b] or {b}"]
#guard problems "a = uint  a /= tstr  a //= (x)" ==
  ["1:22: error: a is defined as a type at line 1, but extended here as a group"]
#guard problems "a = b<uint>  b = uint" == ["1:5: error: b is not generic, but is given 1 argument(s)"]
#guard problems "a = 1 .. b  b = tstr" == ["1:10: error: b is not defined as an integer, so it can't bound a range"]
#guard problems "a = tstr .regexp \"\\\\p{L}\"" == ["1:18: not supported yet: .regexp with \\p{…} (Unicode categories)"]
#guard problems "a = [* (uint, tstr)]" == []
#guard problems "a = h'abc'" == ["1:5: error: a hex byte string needs an even number of hex digits"]

/-! ## CBOR -/

def hex (s : String) : ByteArray := ByteArray.mk ((Resolve.decodeHex s).getD []).toArray

def decodeErr (s : String) : String :=
  match CBOR.decode (hex s) with
  | .error e => toString e
  | .ok _ => "decoded"

#guard (CBOR.decode (hex "8301820203a1616101")).toOption.map CBOR.toDiag ==
  some "[1, [2, 3], {\"a\": 1}]"
-- Indefinite lengths.
#guard (CBOR.decode (hex "9f01ff7f61616162ff")).isOk == false  -- two items
#guard (CBOR.decode (hex "9f019f02ffff")).toOption.map CBOR.toDiag == some "[1, [2]]"
#guard (CBOR.decode (hex "7f61616162ff")).toOption.map CBOR.toDiag == some "\"ab\""
#guard (CBOR.decode (hex "c24101")).toOption.map CBOR.toDiag == some "2(h'01')"
#guard (CBOR.decode (hex "3903e7")).toOption.map CBOR.toDiag == some "-1000"
#guard (CBOR.decode (hex "f97e00")).toOption.map CBOR.toDiag == some "NaN_1"
#guard decodeErr "5a00000010" ==
  "byte 5: a string of 16 bytes runs past the end of the input"

/-! ## Rules defined elsewhere

`cddl` blocks refer to rules of other blocks; the resolver is told about
them as external rules. -/

def ext : Std.HashMap String Resolve.Extern := Std.HashMap.ofList
  [ ("Ext.h", { cddlName := "h", kind := .type, arity := 0 })
  , ("Ext.g", { cddlName := "g", kind := .group, arity := 0 })
  , ("Ext.p", { cddlName := "p", kind := .type, arity := 2 })
  , ("Ext.max", { cddlName := "max", kind := .type, arity := 0, int? := some 10 }) ]

def resolveExt (s : String) : Resolve.Resolved :=
  match Parse.parseFile s with
  | .ok f => Resolve.resolve f.rules ext
  | .error _ => Resolve.resolve [] ext

def ruleOf (s : String) (n : String := "a") : Option Rule :=
  match (resolveExt s).rule? n with
  | some (.ok (r, _)) => some r
  | _ => none

def problemsExt (s : String) : List String := (resolveExt s).problems.toList.map toString

-- References use the external rule's CDDL name, and count as dependencies.
#guard ruleOf "a = [Ext.h]" matches some (.type 0 (.array (.entry _ none (.ref "h" []))))
#guard ((resolveExt "a = [Ext.h]").rule? "a").map (·.toOption.map (·.2)) == some (some #["Ext.h"])
-- An external group is spliced in, and a rule that is just its name is a group.
#guard ruleOf "a = [Ext.g]" matches some (.type 0 (.array (.ref "g" [])))
#guard ruleOf "a = Ext.g" matches some (.group 0 (.ref "g" []))
-- Arity, kind and range bounds come from the external rule.
#guard ruleOf "a = Ext.p<uint, tstr>" matches some (.type 0 (.ref "p" [.uint, .tstr]))
#guard problemsExt "a = Ext.p<uint>" == ["1:5: error: Ext.p takes 2 argument(s), but is given 1"]
#guard problemsExt "a = tstr / Ext.g" ==
  ["1:12: error: Ext.g is a group, but a type is expected here; wrap it as [Ext.g] or {Ext.g}"]
#guard ruleOf "a = 0 .. Ext.max" matches some (.type 0 (.range 0 10))
-- Rules that use external rules can be used.
#guard (resolveExt "a = [Ext.h]").usable.contains "a"
-- A rule being resolved takes precedence over an external one.
#guard ruleOf "a = [Ext.h]  Ext.h = uint" matches some (.type 0 (.array (.entry _ none (.ref "Ext.h" []))))

/-! ## Unwrapping and choices from groups: problems -/

#guard problems "a = [~b]  b = uint" == ["1:7: error: b is not an array or a map, so it can't be unwrapped"]
#guard problems "a = [~a]" == ["1:7: error: ~a refers to itself"]
#guard problems "a = &b  b = uint" == ["1:6: error: b is not a group, so & can't make a choice from it"]
#guard problems "a = ~b  b = [uint]  c = [a]" == []
#guard problems "x = [* ~b]  b = [uint]" == []

/-! ## Group arguments: problems -/

#guard problems "a = w<pair>  w<g> = g  pair = (uint, uint)" ==
  ["1:21: error: g is bound to a group, so it can't be used as a type"]
#guard problems "a = tstr .regexp \"a{\"" == ["1:18: error: this is not a regular expression .regexp accepts: expected a number in {…}"]
#guard problems "a = 0 .. 1.5" == ["1:10: error: a range can't mix an integer and a float bound"]
