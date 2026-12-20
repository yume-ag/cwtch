import Cwytch.Surface

/-!
# Printing CDDL

Prints the syntax tree of `Cwytch.Surface` as CDDL text, in one layout:
a node goes on one line if it fits within `width` columns and holds no
comments, and is broken over several lines otherwise. Literals are printed as
they were written.

Comments come back before and after each rule and each group entry (see
`Cwytch.Surface` for where they end up).
-/

namespace Cwytch.Format
open Surface

def width : Nat := 80

def spaces (n : Nat) : String := "".pushn ' ' n

def comment (c : String) : String := ";" ++ c

def occ : Occ → String
  | .opt => "?"
  | .plus => "+"
  | .star lo hi => (lo.map toString).getD "" ++ "*" ++ (hi.map toString).getD ""

def value : Value → String
  | .int _ src | .float src => src
  | .text _ src => "\"" ++ src ++ "\""
  | .bytes .utf8 _ src => "'" ++ src ++ "'"
  | .bytes .hex _ src => "h'" ++ src ++ "'"
  | .bytes .base64 _ src => "b64'" ++ src ++ "'"

/-! ## On one line, if that's possible -/

mutual
partial def flatT0 : Type0 → Option String
  | .choice alts => return " / ".intercalate (← alts.mapM flatT1)

partial def flatT1 : Type1 → Option String
  | .plain t => flatT2 t
  | .range lo incl hi => return s!"{← flatT2 lo} {if incl then ".." else "..."} {← flatT2 hi}"
  | .ctrl t op arg => return s!"{← flatT2 t} .{op.str} {← flatT2 arg}"

partial def flatArgs (args : List Type1) : Option String :=
  if args.isEmpty then some "" else return "<" ++ ", ".intercalate (← args.mapM flatT1) ++ ">"

partial def flatT2 : Type2 → Option String
  | .value v _ => value v
  | .ref n args => return n.str ++ (← flatArgs args)
  | .paren t => return "(" ++ (← flatT0 t) ++ ")"
  | .map g => return "{" ++ (← flatG g) ++ "}"
  | .array g => return "[" ++ (← flatG g) ++ "]"
  | .unwrap n args => return "~" ++ n.str ++ (← flatArgs args)
  | .enum g _ => return "&(" ++ (← flatG g) ++ ")"
  | .enumRef n args => return "&" ++ n.str ++ (← flatArgs args)
  | .tag n t _ => return s!"#6{(n.map (s!".{·}")).getD ""}({← flatT0 t})"
  | .tagOf n t _ => return s!"#6.<{← flatT0 n}>({← flatT0 t})"
  | .major mt ai _ => s!"#{mt}{(ai.map (s!".{·}")).getD ""}"
  | .any _ => "#"

partial def flatG : Group0 → Option String
  | .choice alts => return " // ".intercalate (← alts.mapM fun items =>
      return ", ".intercalate (← items.mapM flatItem))

partial def flatItem : Item → Option String
  | .mk [] e [] => flatEntry e
  | _ => none

partial def keyStr (k : MemberKey) : Option String :=
  match k with
  | .type t cut => return (← flatT1 t) ++ (if cut then " ^ => " else " => ")
  | .bare n => n.str ++ ": "
  | .value v _ => value v ++ ": "

partial def entryPrefix (o : Option Occ) (k : Option MemberKey) : Option String := do
  let o := (o.map (occ · ++ " ")).getD ""
  match k with
  | some k => return o ++ (← keyStr k)
  | none => o

partial def flatEntry : Entry → Option String
  | .member o k t => return (← entryPrefix o k) ++ (← flatT0 t)
  | .group o g _ => return (o.map (occ · ++ " ")).getD "" ++ "(" ++ (← flatG g) ++ ")"
end

/-! ## Over several lines where needed

`ind` is the indentation of the current line, `col` the column the node
starts at. -/

def fits (col : Nat) (s : String) : Bool := col + s.length ≤ width

mutual
partial def t0 (ind col : Nat) (t : Type0) : String :=
  match flatT0 t with
  | some s => if fits col s then s else broken
  | none => broken
where
  broken := match t with
    | .choice [] => ""
    | .choice (a :: rest) =>
      rest.foldl (fun acc x => acc ++ "\n" ++ spaces (ind + 2) ++ "/ " ++ t1 (ind + 2) (ind + 4) x)
        (t1 ind col a)

partial def t1 (ind col : Nat) : Type1 → String
  | .plain t => t2 ind col t
  | .range lo incl hi =>
    let l := t2 ind col lo
    l ++ (if incl then " .. " else " ... ") ++ t2 ind (col + l.length + 4) hi
  | .ctrl t op arg =>
    let l := t2 ind col t
    l ++ s!" .{op.str} " ++ t2 ind (col + l.length + op.str.length + 3) arg

partial def args (ind col : Nat) (as : List Type1) : String :=
  match flatArgs as with
  | some s => s
  | none => "<" ++ ", ".intercalate (as.map (t1 ind col)) ++ ">"

partial def t2 (ind col : Nat) (t : Type2) : String :=
  match flatT2 t with
  | some s => if fits col s then s else broken
  | none => broken
where
  broken := match t with
    | .paren t => "(" ++ t0 ind (col + 1) t ++ ")"
    | .map g => bracket "{" "}" ind g
    | .array g => bracket "[" "]" ind g
    | .enum g _ => "&" ++ bracket "(" ")" ind g
    | .tag n t _ =>
      let pre := s!"#6{(n.map (s!".{·}")).getD ""}("
      pre ++ t0 ind (col + pre.length) t ++ ")"
    | .ref n as => n.str ++ args ind col as
    | .unwrap n as => "~" ++ n.str ++ args ind col as
    | .enumRef n as => "&" ++ n.str ++ args ind col as
    | t => (flatT2 t).getD ""

/-- A group between brackets, one entry per line. -/
partial def bracket (o c : String) (ind : Nat) (g : Group0) : String :=
  let ind' := ind + 2
  let .choice alts := g
  let lines := alts.zipIdx.flatMap fun (items, ci) =>
    items.zipIdx.flatMap fun (.mk before e after, ii) =>
      let pre := if ci > 0 && ii == 0 then "// " else ""
      let comma := if ii + 1 < items.length then "," else ""
      let body := entry ind' (ind' + pre.length) e
      let afterStr := match after with
        | [] => ""
        | c :: cs => " " ++ comment c ++ String.join (cs.map fun c => "\n" ++ spaces ind' ++ comment c)
      before.map (spaces ind' ++ comment ·) ++ [spaces ind' ++ pre ++ body ++ comma ++ afterStr]
  if lines.isEmpty then o ++ c
  else o ++ "\n" ++ "\n".intercalate lines ++ "\n" ++ spaces ind ++ c

partial def entry (ind col : Nat) (e : Entry) : String :=
  match flatEntry e with
  | some s => if fits col s then s else broken
  | none => broken
where
  broken := match e with
    | .member o k t =>
      let pre := (entryPrefix o k).getD ""
      pre ++ t0 ind (col + pre.length) t
    | .group o g _ => (o.map (occ · ++ " ")).getD "" ++ bracket "(" ")" ind g
end

/-! ## Rules and files -/

def assign : Assign → String
  | .eq => "="
  | .typeAlt => "/="
  | .groupAlt => "//="

def rule (r : Rule) : String :=
  let params := if r.params.isEmpty then ""
    else "<" ++ ", ".intercalate (r.params.map (·.str)) ++ ">"
  let lhs := s!"{r.name.str}{params} {assign r.assign} "
  let body := match r.body with
    | .type t => t0 0 lhs.length t
    | .group e => entry 0 lhs.length e
  let after := match r.after with
    | [] => ""
    | c :: cs =>
      (if r.afterSameLine then " " else "\n  ") ++ comment c ++
        String.join (cs.map fun c => "\n  " ++ comment c)
  String.join (r.before.map (comment · ++ "\n")) ++ lhs ++ body ++ after

def file (f : File) : String :=
  let rules := "\n\n".intercalate (f.rules.map rule)
  let trailing := String.join (f.trailing.map fun c => "\n" ++ comment c)
  rules ++ (if f.trailing.isEmpty then "" else "\n") ++ trailing ++ "\n"

end Cwytch.Format
