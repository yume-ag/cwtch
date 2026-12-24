import CwtchTest.Util

/-!
# Parsing, formatting and resolving CDDL text
-/

open Cwtch CwtchTest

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
#guard fmt "; about a\na = { x: uint, ; the x\n y: tstr }  ; after\nb = 1\n; the end\n" ==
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

/-! ## Resolving: problems

What each check means for data is in `Rfc/`; here, the diagnostics. -/

#guard problems "a = b" == ["1:5: error: unknown rule b"]
#guard problems "a = tstr / b  b = (uint, tstr)" ==
  ["1:12: error: b is a group, but a type is expected here; wrap it as [b] or {b}"]
#guard problems "a = uint  a /= tstr  a //= (x)" ==
  ["1:22: error: a is defined as a type at line 1, but extended here as a group"]
#guard problems "a = b<uint>  b = uint" == ["1:5: error: b is not generic, but is given 1 argument(s)"]
#guard problems "a = 1 .. b  b = tstr" == ["1:10: error: b is not defined as an integer, so it can't bound a range"]
#guard problems "a = #2.31" == ["1:5: not supported yet: #2.31: indefinite lengths, which validation can't see"]
#guard problems "a = [* (uint, tstr)]" == []
#guard problems "a = h'abc'" == ["parse error: 1:5: a hex byte string needs an even number of hex digits"]
#guard problems "a = b64'!!'" == ["parse error: 1:5: this is not valid base64"]

/-! ## CBOR -/

def decodeErr (s : String) : String :=
  match CBOR.decode (bytesOf s) with
  | .error e => toString e
  | .ok _ => "decoded"

#guard (CBOR.decode (bytesOf "8301820203a1616101")).toOption.map CBOR.toDiag ==
  some "[1, [2, 3], {\"a\": 1}]"
-- Indefinite lengths.
#guard (CBOR.decode (bytesOf "9f01ff7f61616162ff")).isOk == false  -- two items
#guard (CBOR.decode (bytesOf "9f019f02ffff")).toOption.map CBOR.toDiag == some "[1, [2]]"
#guard (CBOR.decode (bytesOf "7f61616162ff")).toOption.map CBOR.toDiag == some "\"ab\""
#guard (CBOR.decode (bytesOf "c24101")).toOption.map CBOR.toDiag == some "2(h'01')"
#guard (CBOR.decode (bytesOf "3903e7")).toOption.map CBOR.toDiag == some "-1000"
#guard (CBOR.decode (bytesOf "f97e00")).toOption.map CBOR.toDiag == some "NaN_1"
#guard decodeErr "5a00000010" ==
  "byte 5: a string of 16 bytes runs past the end of the input"
-- A break where a value should be: the map ends after a key with no value.
#guard decodeErr "bf01ff" == "byte 2: the last key of an indefinite-length map has no value"
#guard decodeErr "a201ff" == "byte 2: a break with no indefinite-length item to end"

/-! Hex input says what is wrong with it, and where. -/
def hexErr (s : String) : String :=
  match readHex s with
  | .ok _ => "hex"
  | .error e => e

#guard (readHex "83 01 02 03").toOption == some [0x83, 1, 2, 3]
#guard hexErr "830" == "there is an odd number of hex digits (3)"
#guard hexErr "83 0x" == "'x' at byte 4 is not a hex digit"
#guard hexErr "é0" == "'é' at byte 0 is not a hex digit"
#guard hexErr "00é" == "'é' at byte 2 is not a hex digit"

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
#guard ruleOf "a = [Ext.h]" matches some (.type 0 (.array (.entry _ (.ref "h" []))))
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
#guard ruleOf "a = [Ext.h]  Ext.h = uint" matches some (.type 0 (.array (.entry _ (.ref "Ext.h" []))))

/-! ## Dependencies

A generic argument that names a rule is looked into, to see whether it is an
integer; what that rule refers to is not a dependency of the rule using it. -/

def depsOf (s : String) (n : String := "a") : Option (Array String) :=
  ((resolveExt s).rule? n).bind (·.toOption.map (·.2))

#guard depsOf "r0 = [g<r1>]  r1 = [r2]  r2 = int  g<t> = [t]" "r0" == some #["r1", "g"]
#guard depsOf "r0 = [g<r1>]  r1 = r2  r2 = 5  g<t> = [t]" "r0" == some #["r1", "g"]
#guard depsOf "a = 0 .. b  b = c  c = 3" == some #[]
-- Integer rules are found through chains of names, and generic rules.
#guard ruleOf "a = [g<b>, g<b>]  b = c  c = 3  g<t> = [0 .. t]" matches
  some (.type 0 (.array (.seq (.entry _ (.ref "g" [.intLit 3])) (.entry _ (.ref "g" [.intLit 3])))))
-- A rule whose value depends on itself is not an integer.
#guard problemsExt "a = 0 .. b  b = c  c = b" ==
  ["1:10: error: b is not defined as an integer, so it can't bound a range"]

/-! ## Unwrapping and choices from groups: problems -/

#guard problems "a = [~b]  b = uint" == ["1:7: error: b is not an array, a map or a tag, so it can't be unwrapped"]
#guard problems "a = [~a]" == ["1:7: error: ~a refers to itself"]
#guard problems "a = &b  b = uint" == ["1:6: error: b is not a group, so & can't make a choice from it"]
#guard problems "a = ~b  b = [uint]  c = [a]" == []
#guard problems "x = [* ~b]  b = [uint]" == []

/-! ## Group arguments: problems -/

#guard problems "a = w<pair>  w<g> = g  pair = (uint, uint)" ==
  ["1:21: error: g is bound to a group, so it can't be used as a type"]
#guard problems "a = tstr .regexp \"a{\"" == ["1:18: error: this is not a regular expression .regexp accepts: expected a number in {…}"]
#guard problems "a = 0 .. 1.5" == ["1:10: error: a range can't mix an integer and a float bound"]
