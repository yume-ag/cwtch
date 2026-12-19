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

/-- error: rule x is defined twice -/
#guard_msgs in
cddl dup where
  x = uint
  x = tstr

/-- error: unsupported control operator .regexp -/
#guard_msgs in
cddl ctl where
  x = tstr .regexp 3

/-- error: top is not a rule defined as an integer, so it can't bound a range -/
#guard_msgs in
cddl bad_bound where
  x = 0..top
  top = uint
