import RulesAeneas.ChainRules
import ConsensusRules.ValidBlockProofs

/-! `link`, `chain_work` and `connect` together are the locked rule for a whole block. -/

open Aeneas Aeneas.Std Result ControlFlow
open core_types

namespace RulesAeneas

open ConsensusRules.ValidBlock (Network headerValid validBlock validGenesis genesisBody zeroHash
  nBitsOf txMeasure decodeAll_iff)
open ConsensusRules.Spend (connectBlock lookup)
open ConsensusRules.Weight (W_MAX weightValid)

/-- The header at the start of a block is the one of the block. -/
theorem decode_header {s : WireCodec.Bytes} {b : WireCodec.Block}
    (h : WireCodec.blockCodec.decodeAll s = some b) :
    ∃ rest, WireCodec.headerCodec.decode s = some (b.header, rest) := by
  rw [decodeAll_iff.mp h]
  exact ⟨_, WireCodec.lawful_stmt.2.1.decode_encode b.header _⟩

/-- A genesis block is far below the largest size, so its rules have no limit. -/
theorem genesis_length {b : WireCodec.Block} (h : genesisBody b.txs.1 = true) :
    (WireCodec.blockCodec.encode b).length ≤ W_MAX := by
  obtain ⟨t, c, ht, hc, hw, -, ho⟩ := (ConsensusRules.ValidBlock.genesisBody_iff _).mp h
  obtain ⟨-, -, -, -, hbase, -, -, hwit, -⟩ := WireCodec.lengths_stmt
  have h1 := hbase c
  have h2 := hwit t.witness
  have h3 := c.minerTag.2.2
  rw [ho, ← hc] at h1
  rw [hw] at h2
  have he : WireCodec.blockCodec.encode b = WireCodec.headerCodec.encode b.header ++
    (WireCodec.compactSizeBytes b.txs.1.length ++ b.txs.1.flatMap fun t =>
      WireCodec.baseTxCodec.encode t.base ++ WireCodec.txWitnessCodec.encode t.witness) := rfl
  simp only [WireCodec.compactSizeLength, WireCodec.MAX_MINER_TAG,
    List.length_nil, List.map_nil, List.sum_nil] at h1 h2 h3
  rw [he, ht, List.length_append, List.length_append, WireCodec.header_length,
    WireCodec.compactSizeBytes_length]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    List.length_singleton, WireCodec.compactSizeLength, h1, h2, W_MAX]
  simp only [Nat.reduceLT, ite_true] at *
  omega

theorem whole_block : WholeBlockMatchesStmt := by
  intro H F V C E hash blake3 verify coins view Fails net env f extra henv hb hx hc chain a h c hst s
  have hrel : Option.Rel (IsChain net.env.hash) (chain.map (·.headers)) a := by
    cases chain with
    | none => rw [hst.1]; exact .none
    | some st => obtain ⟨⟨k, rfl, hk⟩, -⟩ := hst; exact .some hk
  have hview : ∃ u, view c = lookup u ∧ match chain with
      | none => h.val = 0 ∧ u = []
      | some st => h.val = st.headers.length ∧ u = st.utxo := by
    cases chain with
    | none => exact ⟨_, hst.2.2, hst.2.1, rfl⟩
    | some st => exact ⟨_, hst.2.2, hst.2.1, rfl⟩
  obtain ⟨u, hu, hch⟩ := hview
  obtain ⟨l, hl, hl'⟩ := returns (link_spec henv.hash s)
  obtain ⟨w, hw, hw'⟩ := returns (chain_work_spec henv.hash hb henv.genesisId hrel s)
  obtain ⟨⟨r, c'⟩, hr, hr'⟩ := returns (connect_spec henv hc hx h hu s)
  refine ⟨l, w, r, c', hl, hw, hr, ?_⟩
  simp only at hr'
  cases r with
  | Err e => simp only at hr' ⊢; exact hr'
  | Ok valid =>
  cases hd : WireCodec.blockCodec.decodeAll (bytes s.val) with
  | none =>
    rw [hd] at hl'
    cases chain <;> simp only [validGenesis, validBlock, hd] <;> exact .inl hl'
  | some b =>
  obtain ⟨rest, hh⟩ := decode_header hd
  have hlen : (WireCodec.blockCodec.encode b).length = s.val.length := by
    rw [← decodeAll_iff.mp hd, bytes, List.length_map]
  rw [hd] at hl' hr'
  rw [hh] at hw'
  simp only [Option.bind_some] at hl' hw' hr'
  cases chain with
  | none =>
    obtain ⟨h0, rfl⟩ := hch
    simp only [Option.map_none, chainWorkAfter] at hw'
    simp only [coinsAfter, h0, ite_true] at hr'
    simp only [validGenesis, hd]
    by_cases hv : b.header.nonce = zeroHash ∧ b.header.prevHash = zeroHash ∧
        WireCodec.blockId net.env.hash b.header = net.env.genesisId ∧
        b.rootsMatch net.env.hash = true ∧ genesisBody b.txs.1 = true
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hv
      rw [ite_eq_left ⟨by rw [← hlen]; exact genesis_length h5, h4⟩] at hl'
      rw [ite_eq_left ⟨h1, h2, h3⟩] at hw'
      rw [ite_eq_left h5] at hr'
      simp only [h1, h2, h3, h4, h5, decide_true, Bool.and_true, ite_true]
      obtain ⟨k, hk, hk'⟩ := hl'
      cases valid with
      | false => cases hr'
      | true =>
        obtain ⟨u', hu', hv'⟩ := hr'
        obtain rfl := Option.some.inj hu'
        exact ⟨⟨k, _, hk, rfl, hk'⟩, hw', rfl, hv'⟩
    · rw [ite_eq_right (by simpa [and_assoc] using hv)]
      simp only
      by_cases h1 : s.val.length ≤ W_MAX ∧ b.rootsMatch net.env.hash = true
      · by_cases h2 : b.header.nonce = zeroHash ∧ b.header.prevHash = zeroHash ∧
          WireCodec.blockId net.env.hash b.header = net.env.genesisId
        · cases valid with
          | false => exact .inr (.inr rfl)
          | true =>
            obtain ⟨u', hu', -⟩ := hr'
            by_cases h5 : genesisBody b.txs.1 = true
            · exact absurd ⟨h2.1, h2.2.1, h2.2.2, h1.2, h5⟩ hv
            · rw [ite_eq_right h5] at hu'; cases hu'
        · rw [ite_eq_right h2] at hw'
          exact .inr (.inl (Option.map_eq_none_iff.mp hw'))
      · rw [ite_eq_right h1] at hl'
        exact .inl hl'
  | some st =>
    obtain ⟨h0, rfl⟩ := hch
    obtain ⟨⟨_, -, hk⟩, -⟩ := hst
    have hpos : h.val ≠ 0 := by
      obtain ⟨g, hg, -⟩ := hk.genesis
      rw [h0]
      rintro h'
      rw [List.length_eq_zero_iff.mp h'] at hg
      cases hg
    simp only [Option.map_some, chainWorkAfter] at hw'
    simp only [coinsAfter, hpos, ite_false] at hr'
    simp only
    cases he : validBlock net st (bytes s.val) with
    | some st' =>
      have hs := decodeAll_iff.mp hd
      have hle := (ConsensusRules.ValidBlock.block_limits net st b st' (hs ▸ he)).1
      simp only [validBlock, hd] at he
      split at he
      · rename_i hv
        simp only [Bool.and_eq_true] at hv
        obtain ⟨⟨h1, h2⟩, h3⟩ := hv
        rw [ite_eq_left ⟨by rw [← hlen]; exact hle, h2⟩] at hl'
        rw [ite_eq_left h1] at hw'
        rw [ite_eq_left h3, h0] at hr'
        cases hcb : connectBlock net.env st.headers.length st.utxo b.txs.1 with
        | none => rw [hcb] at he; cases he
        | some u₁ =>
          rw [hcb] at he hr'
          obtain rfl := Option.some.inj he
          obtain ⟨k, hk, hk'⟩ := hl'
          cases valid with
          | false => cases hr'
          | true =>
            obtain ⟨u', hu', hv'⟩ := hr'
            obtain rfl := Option.some.inj hu'
            exact ⟨⟨k, _, hk, List.getLast?_concat .., hk'⟩, hw', rfl, hv'⟩
      · cases he
    | none =>
      simp only
      by_cases h1 : s.val.length ≤ W_MAX ∧ b.rootsMatch net.env.hash = true
      · by_cases h2 : headerValid net st.headers b.header = true
        · cases valid with
          | false => exact .inr (.inr rfl)
          | true =>
            obtain ⟨u', hu', -⟩ := hr'
            split at hu'
            · rename_i h3
              rw [h0] at hu'
              simp only [validBlock, hd, h1.2, h2, h3, Bool.and_self, ite_true, hu'] at he
              cases he
            · cases hu'
        · rw [ite_eq_right h2] at hw'
          exact .inr (.inl (Option.map_eq_none_iff.mp hw'))
      · rw [ite_eq_right h1] at hl'
        exact .inl hl'

end RulesAeneas
