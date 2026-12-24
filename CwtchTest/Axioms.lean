import CwtchTest.Util

/-!
# The main theorems are proved

A `sorry` in a proof only warns, so the tests check that the main theorems
depend on no axioms but Lean's standard ones.
-/

open Cwtch CBOR

-- Validation: sound, complete, and the explanation and derivation agree with it.
#check_axioms validate_sound valid_iff_validate matches_deterministic explain_eq_none derive_outcome
  deriveTy_fst

-- CBOR: the decoder reads back what is written, the decoder that runs is the
-- one proved, and what a profile writes meets it.
#check_axioms decode_encodeBytes decodeEncodedList_serialize serialize_decodeEncodedList
  decodeEncodedBytes_eq meets_write
