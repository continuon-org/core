import RulesAeneas.Emission
import RulesAeneas.DivRem
import RulesAeneas.NBits
import RulesAeneas.Codec
import RulesAeneas.Merkle
import RulesAeneas.Timestamps
import RulesAeneas.Work
import RulesAeneas.Asert
import RulesAeneas.Signing
import RulesAeneas.Header
import RulesAeneas.Weight
import RulesAeneas.Spend
import RulesAeneas.WholeBlock

/-! The proofs of the statements in `RustSpec.lean`. -/

namespace RulesAeneas

theorem scheduled_supply_matches : ScheduledSupplyMatchesStmt :=
  fun h => returns (scheduled_supply_after_spec h)

theorem subsidy_matches : SubsidyMatchesStmt := fun h => returns (subsidy_at_height_spec h)

theorem div_rem_matches : DivRemMatchesStmt := fun n d => returns (div_rem_spec n d)

theorem mul_wide_matches : MulWideMatchesStmt := fun a b => returns (mul_wide_spec a b)

theorem next_target_matches : NextTargetMatchesStmt :=
  fun anchor height time => returns (next_target_spec anchor height time)

theorem compress_matches : CompressMatchesStmt := fun t => returns (compress_spec t)

theorem expand_matches : ExpandMatchesStmt := fun n => returns (expand_spec n)

theorem timestamp_valid_matches : TimestampValidMatchesStmt := fun ts t => by
  obtain ⟨_, h, rfl⟩ := returns (timestamp_valid_spec ts t)
  exact h

theorem template_timestamp_matches : TemplateTimestampMatchesStmt :=
  fun ts clock => returns (template_timestamp_spec ts clock)

theorem block_work_matches : BlockWorkMatchesStmt := fun t => returns (block_work_spec t)

theorem add_work_matches : AddWorkMatchesStmt := fun a w => returns (add_work_spec a w)

theorem compare_work_matches : CompareWorkMatchesStmt := fun a b => by
  obtain ⟨_, h, rfl⟩ := returns (compare_work_spec a b)
  exact h

theorem partial_compare_work_matches : PartialCompareWorkMatchesStmt := fun a b => by
  obtain ⟨_, h, rfl⟩ := returns (partial_compare_work_spec a b)
  exact h

theorem header_read_matches : HeaderReadMatchesStmt := fun r => returns (header_read_spec r)

theorem merkle_root_matches : MerkleRootMatchesStmt :=
  fun _ _ _ _ _ hh hr leaves => returns (merkle_root_spec hh hr leaves)

theorem read_block_matches : ReadBlockMatchesStmt :=
  fun _ _ _ hh s => returns (read_block_spec hh s)

theorem write_block_matches : WriteBlockMatchesStmt :=
  fun b v out hv hl => returns (block_writes b v hv out hl)

theorem verify_proof_matches : VerifyProofMatchesStmt :=
  fun _ _ _ hh leaf index count proof root => by
    obtain ⟨_, h, rfl⟩ := returns (verify_proof_spec hh leaf index count proof root)
    exact h

theorem block_id_matches : BlockIdMatchesStmt := fun _ _ _ hh _ _ hv => returns (block_id_spec hh hv)

theorem pow_hash_matches : PowHashMatchesStmt := fun _ _ _ _ _ _ hh hb _ _ hv =>
  returns (pow_hash_spec hh hb hv)

theorem txid_matches : TxidMatchesStmt :=
  fun _ _ _ hh b _ hv => returns (txid_spec hh hv ((base_tx_length_le b).trans (le_max (by decide))))

theorem wtxid_matches : WtxidMatchesStmt :=
  fun _ _ _ hh t _ hv => returns (wtxid_spec hh hv (le_max (transaction_length_le t)))

theorem tx_root_matches : TxRootMatchesStmt := fun _ _ M hh ids v hv => by
  unfold core_types.codec.tx_merkle_root core_types.codec.tag.TX_ROOT
  exact returns (commitment_spec hh 3#u8 (WireCodec.txMerkleRoot M) (fun _ => rfl) ids v hv)

theorem witness_root_matches : WitnessRootMatchesStmt := fun _ _ M hh ids v hv => by
  unfold core_types.codec.witness_commitment_root core_types.codec.tag.WITNESS_ROOT
  exact returns (commitment_spec hh 4#u8 (WireCodec.witnessCommitmentRoot M) (fun _ => rfl) ids v hv)

theorem locking_digest_matches : LockingDigestMatchesStmt :=
  fun _ _ _ hh _ _ _ _ hs hk => returns (locking_digest_spec hh hs hk)

theorem spend_digests_matches : SpendDigestsMatchesStmt :=
  fun _ _ _ hh _ _ _ _ hs hw => returns (spend_digests_spec hh hs hw)

theorem sighash_matches : SighashMatchesStmt := fun _ _ _ hh _ _ hv => returns (message_spec hh hv)

theorem check_unmined_matches : CheckUnminedMatchesStmt := fun c _ _ hv => by
  obtain ⟨_, h, rfl⟩ := returns (check_unmined_spec c hv)
  exact h

theorem check_header_matches : CheckHeaderMatchesStmt :=
  fun _ _ _ _ _ _ hh hb c _ _ hv => returns (check_header_spec hh hb c hv)

theorem genesis_header_matches : GenesisHeaderMatchesStmt := fun _ _ _ hh id _ _ hv => by
  obtain ⟨_, h, rfl⟩ := returns (genesis_header_spec hh id hv)
  exact h

theorem genesis_body_matches : GenesisBodyMatchesStmt := fun _ _ hs => by
  obtain ⟨_, h, rfl⟩ := returns (genesis_body_spec hs)
  exact h

theorem body_weight_matches : BodyWeightMatchesStmt := fun e _ _ hs => by
  obtain ⟨_, h, rfl⟩ := returns (body_weight_spec e hs)
  exact h

theorem apply_spend_matches : ApplySpendMatchesStmt := fun _ _ _ _ _ _ _ henv hc h _ _ _ _ hu hv => by
  obtain ⟨⟨r, c⟩, he, hr⟩ := returns (apply_spend_spec henv hc h hu hv)
  refine ⟨r, c, he, ?_⟩
  cases r with
  | Ok fee => exact hr
  | Err e => cases e <;> exact hr

theorem connect_block_matches : ConnectBlockMatchesStmt :=
  fun _ _ _ _ _ _ _ henv hc h _ _ _ _ hu hs hn => by
  obtain ⟨⟨r, c⟩, he, hr⟩ := returns (connect_block_spec henv hc h hu hs hn)
  refine ⟨r, c, he, ?_⟩
  cases r with
  | Ok _ => exact hr
  | Err e => cases e <;> exact hr

theorem link_matches : LinkMatchesStmt := fun _ _ _ hh s => returns (link_spec hh s)

theorem unmined_header_matches : UnminedHeaderMatchesStmt := fun _ _ _ ha s => by
  obtain ⟨_, h, rfl⟩ := returns (unmined_header_spec ha s)
  exact h

theorem chain_work_matches : ChainWorkMatchesStmt := fun _ _ _ _ _ hh hb _ hid _ _ ha s =>
  returns (chain_work_spec hh hb hid ha s)

theorem outworks_matches : OutworksMatchesStmt := fun a b _ _ ha hb => by
  obtain ⟨_, h, rfl⟩ := returns (outworks_spec a b)
  rw [ConsensusRules.outworks, ← ha, ← hb]
  exact h

theorem connect_matches : ConnectMatchesStmt := fun _ _ _ _ _ _ _ henv hc _ hx h _ _ hu s => by
  obtain ⟨⟨r, c⟩, he, hr⟩ := returns (connect_spec henv hc hx h hu s)
  exact ⟨r, c, he, hr⟩

theorem whole_block_matches : WholeBlockMatchesStmt := whole_block

end RulesAeneas
