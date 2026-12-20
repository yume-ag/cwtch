import Cwytch

/-! Mistakes in a schema are compile errors, reported at the offending name. -/

/-- error: unknown rule transaction_inptu -/
#guard_msgs in
cddl typo where
  tx = [* transaction_inptu]
  transaction_input = [bytes, uint]

/-- error: pair is a group, but a type is expected here; wrap it as [pair] or {pair} -/
#guard_msgs in
cddl group_as_type where
  x = {1 : pair}
  pair = (uint, uint)

/-- error: x is defined twice (first at line 20) -/
#guard_msgs in
cddl dup where
  x = uint
  x = tstr

/-- error: .regexp needs a text string, the regular expression -/
#guard_msgs in
cddl ctl where
  x = tstr .regexp 3

/-- error: top is not defined as an integer, so it can't bound a range -/
#guard_msgs in
cddl bad_bound where
  x = 0..top
  top = uint

/-! ## Generics and imports -/

cddl Helpers where
  pair<a, b> = [a, b]
  hash32 = bytes .size 32

/-- error: Helpers.pair takes 2 argument(s), but is given 1 -/
#guard_msgs in
cddl arity where
  x = Helpers.pair<uint>

/-- error: hash32 is not generic, but is given 1 argument(s) -/
#guard_msgs in
open Helpers in
cddl not_generic where
  x = hash32<uint>

/-- error: a is a generic parameter, so it takes no arguments -/
#guard_msgs in
cddl param_args where
  f<a> = [a<uint>]

/-- error: unknown rule pair -/
#guard_msgs in
cddl not_opened where
  x = pair<uint, uint>

cddl Other where
  hash32 = bytes .size 28

/-- error: two different rules are both called hash32 in CDDL: Helpers.hash32 and Other.hash32 -/
#guard_msgs in
cddl clash where
  x = [Helpers.hash32, Other.hash32]

-- A generic rule keeps its parameter in the AST.
#guard match Helpers.pair.rule with
  | .type 2 (.array (.seq (.entry _ none (.param 0)) (.entry _ none (.param 1)))) => true
  | _ => false
