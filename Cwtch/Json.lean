/-!
# JSON output

Just enough JSON to write results for other programs: values and their
rendering, with no parsing. It doesn't use `Lean.Json`, so that the
executable doesn't need the `Lean` package.
-/

namespace Cwtch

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

end Cwtch
