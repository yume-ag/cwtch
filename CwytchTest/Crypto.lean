import Cwytch

/-!
# Shared rules: crypto and helpers

The first part of `conway.cddl` (crypto.cddl and extra.cddl), as its own
module. `CwytchTest.Conway` imports it and refers to these rules by name.
-/

/-- Crypto primitives (crypto.cddl, without the `$` on socket names). -/
cddl Crypto where
  hash28 = bytes .size 28
  hash32 = bytes .size 32
  vkey = bytes .size 32
  vrf_vkey = bytes .size 32
  vrf_cert = [bytes, bytes .size 80]
  kes_vkey = bytes .size 32
  kes_signature = bytes .size 448
  signature = bytes .size 64

/-- Generic helpers (extra.cddl). -/
cddl Extra where
  set<a> = #6.258([* a]) / [* a]
  nonempty_set<a> = #6.258([+ a]) / [+ a]
  distinct<a> = a .size 8 / a .size 16 / a .size 20 / a .size 24 / a .size 30 / a .size 32
  positive_int = 1 .. 18446744073709551615
  unit_interval = #6.30([1, 2])
  nonnegative_interval = #6.30([uint, positive_int])
