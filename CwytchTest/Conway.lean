import Cwytch

/-!
# A slice of the Conway ledger CDDL

Taken from `cddl/conway.cddl` in cuddle, with three edits: `$hash32` and
friends lose their `$`, generics such as `set<transaction_input>` are written
out, and addresses are any byte string rather than a list of fixed values.
-/

open Cwytch

/-- Part of the Conway block and transaction body. -/
cddl conway where
  header = [header_body, body_signature : kes_signature]

  header_body =
    [ block_number : uint,
      slot : uint,
      prev_hash : hash32 / null,
      issuer_vkey : vkey,
      vrf_vkey : vrf_vkey,
      vrf_result : vrf_cert,
      block_body_size : uint,
      block_body_hash : hash32,
      operational_cert,
      [protocol_version] ]

  operational_cert =
    [ hot_vkey : kes_vkey,
      sequence_number : uint,
      kes_period : uint,
      sigma : signature ]

  next_major_protocol_version = 10
  major_protocol_version = 1..next_major_protocol_version
  protocol_version = (major_protocol_version, uint)

  hash28 = bytes .size 28
  hash32 = bytes .size 32
  vkey = bytes .size 32
  vrf_vkey = bytes .size 32
  vrf_cert = [bytes, bytes .size 80]
  kes_vkey = bytes .size 32
  kes_signature = bytes .size 448
  signature = bytes .size 64

  transaction_index = uint .size 2
  coin = uint
  address = bytes
  url = tstr .size (0..128)

  transaction_input = [transaction_id : hash32, index : uint]
  transaction_inputs = #6.258([* transaction_input]) / [* transaction_input]

  transaction_output = legacy_transaction_output / post_alonzo_transaction_output
  legacy_transaction_output = [address, amount : coin, ? datum_hash : hash32]
  post_alonzo_transaction_output = {0 : address, 1 : coin}

  transaction_body =
    { 0 : transaction_inputs,
      1 : [* transaction_output],
      2 : coin,
      ? 3 : uint,
      ? 8 : uint,
      ? 19 : voting_procedures,
      ? 21 : coin }

  voting_procedures = { + voter => { + gov_action_id => voting_procedure } }
  voting_procedure = [vote, anchor / null]
  voter = [0, hash28 // 1, hash28 // 2, hash28 // 3, hash28 // 4, hash28]
  vote = 0 .. 2
  anchor = [anchor_url : url, anchor_data_hash : hash32]
  gov_action_id = [transaction_id : hash32, gov_action_index : uint]

/-! ## Some data -/

def bytesN (n : Nat) (b : UInt8 := 0) : CBOR := .bytes (List.replicate n b)

/-- Check `v` against the rule `rule` of `S` rather than its root. -/
def validateAt (S : Schema) (rule : String) (v : CBOR) : Bool :=
  validate { S with root := rule } v

def header : CBOR := .array
  [ .array [ 42, 1000, bytesN 32, bytesN 32, bytesN 32
           , .array [bytesN 4, bytesN 80], 1234, bytesN 32
           , .array [bytesN 32, 7, 300, bytesN 64]
           , .array [9, 0] ]
  , bytesN 448 ]

def input : CBOR := .array [bytesN 32, 0]

def txBody : CBOR := .map
  [ (0, .tag 258 (.array [input, input]))
  , (1, .array [ .array [bytesN 57, 2000000]
               , .map [(0, bytesN 29), (1, 5)] ])
  , (2, 170000)
  , (19, .map [ (.array [2, bytesN 28],
                 .map [(.array [bytesN 32, 0], .array [1, .null])]) ]) ]

-- The root is `header`.
#guard validate conway header
-- Protocol major version 11 is out of range.
#guard !validate conway (.array
  [ .array [ 42, 1000, .null, bytesN 32, bytesN 32
           , .array [bytesN 4, bytesN 80], 1234, bytesN 32
           , .array [bytesN 32, 7, 300, bytesN 64]
           , .array [11, 0] ]
  , bytesN 448 ])
-- A signature of the wrong length.
#guard !validate conway (.array [.array [], bytesN 447])

#guard validateAt conway "transaction_body" txBody
-- Map entries may come in any order.
#guard validateAt conway "transaction_body" (.map [(2, 1), (1, .array []), (0, .array [])])
-- Missing the fee.
#guard !validateAt conway "transaction_body" (.map [(0, .array []), (1, .array [])])
-- An unknown key.
#guard !validateAt conway "transaction_body" (.map [(0, .array []), (1, .array []), (2, 1), (99, 1)])
-- `uint .size 2` is at most 65535.
#guard validateAt conway "transaction_index" 65535
#guard !validateAt conway "transaction_index" 65536
-- Voter kinds 0 to 4 only.
#guard validateAt conway "voter" (.array [4, bytesN 28])
#guard !validateAt conway "voter" (.array [5, bytesN 28])

/-! ## From a run of the validator to a proof

`validate_sound` turns a successful check into a proof against the semantics
in `Cwytch.Semantics`, so this theorem does not trust the validator's code.
`decide +kernel` runs the check in Lean's kernel, so nothing beyond the kernel
is trusted.
-/

theorem header_valid : Valid conway header :=
  validate_sound (fuel := 32) (by decide +kernel)
