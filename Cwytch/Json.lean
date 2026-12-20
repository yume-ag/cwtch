import Cwytch.Explain

/-!
# JSON output

Just enough JSON to write results for other programs: values and their
rendering, with no parsing. It doesn't use `Lean.Json`, so that the
executable doesn't need the `Lean` package.
-/

namespace Cwytch

inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  /-- An object, with its fields in this order. -/
  | obj (fields : List (String × Json))
  deriving Inhabited

namespace Json

/-- `s` as a JSON string literal (RFC 8259 §7). -/
def quote (s : String) : String :=
  let hex (n : Nat) : String :=
    let d := Nat.toDigits 16 n
    String.ofList (List.replicate (4 - d.length) '0' ++ d)
  "\"" ++ s.foldl (fun acc c =>
    acc ++ match c with
      | '"' => "\\\""
      | '\\' => "\\\\"
      | '\n' => "\\n"
      | '\r' => "\\r"
      | '\t' => "\\t"
      | c => if c.toNat < 0x20 then "\\u" ++ hex c.toNat else c.toString) "" ++ "\""

/-- The value on one line, with no spaces: one line of JSON Lines. -/
partial def render : Json → String
  | .null => "null"
  | .bool b => toString b
  | .num n => toString n
  | .str s => quote s
  | .arr xs => "[" ++ ",".intercalate (xs.map render) ++ "]"
  | .obj fs => "{" ++ ",".intercalate (fs.map fun (k, v) => quote k ++ ":" ++ render v) ++ "}"

/-- An object without the fields whose value is `none`. -/
def objOpt (fields : List (String × Option Json)) : Json :=
  .obj (fields.filterMap fun (k, v) => v.map (k, ·))

end Json

/-- An annotated tree as JSON: each node's `label`, `value`, `key` (for a map
member), `rules`, `ty`, `status` (`ok`, `fail` or `unchecked`), `reason` (for
a failure) and `children`. -/
partial def Annot.toJson (a : Annot) : Json :=
  let (status, reason) := match a.status with
    | .ok => ("ok", none)
    | .fail m => ("fail", some m)
    | .unchecked => ("unchecked", none)
  Json.objOpt
    [ ("label", some (.str a.label)), ("value", some (.str a.value)),
      ("key", a.key.map .str), ("rules", some (.arr (a.rules.map .str))),
      ("ty", a.ty.map .str), ("status", some (.str status)), ("reason", reason.map .str),
      ("children", some (.arr (a.children.map Annot.toJson))) ]

end Cwytch
