import Fips205Agree.Basic

namespace Fips205Agree

section
variable {hash : Fips205.HashFunctions} {f : Spec.HashFamily} (hs : Same hash f)
include hs

theorem chain_eq (X s A : Fips205.Bytes) (x) (i c : Nat) (h : Rep A x) :
    v (Fips205.chain hash X i c s A) = Spec.chain (P f) (v X) i c (v s) x := by
  rw [Fips205.chain, Spec.chain, List.range'_eq_map_range, List.foldl_map]
  refine (foldl_rel (fun (a : Fips205.Bytes × Fips205.Bytes) b =>
    (∃ w, Rep a.1 { x with word3 := w }) ∧ v a.2 = b) _ _ _ ?_ (A, X) (v X) ⟨⟨x.word3, h⟩, rfl⟩).2
  rintro j - ⟨B, t⟩ b ⟨⟨w, r⟩, rfl⟩
  have r' := rep_word3 (i + j) _ _ r
  exact ⟨⟨_, r'⟩, hs.F _ _ _ _ r'⟩

omit hs in
theorem digits_eq (M : Fips205.Bytes) : Fips205.wots_msg M = Spec.wotsDigits (P f) (v M) := by
  simp only [Fips205.wots_msg, Spec.wotsDigits, base_2b_eq, v_toByte]
  nums

omit hs in
theorem slice_block (X : Fips205.Bytes) (i j : Nat) (e : j = (i + 1) * 16) :
    v (Fips205.slice X (i * 16) j) = Spec.block (P f) (v X) i := by
  rw [v_slice, Spec.block, P_n, show j - i * 16 = 16 by omega]

theorem wots_eq (sig M s A : Fips205.Bytes) (x) (h : Rep A x) (b : x.keypair < 2 ^ 32) :
    v (Fips205.wots_pkFromSig hash sig M s A) =
      Spec.wotsPkFromSig (P f) (v sig) (v M) (v s) x := by
  simp only [Fips205.wots_pkFromSig, Spec.wotsPkFromSig, ← digits_eq (f := f)]
  generalize Fips205.wots_msg M = D
  nums
  have key := foldl_rel (fun (a : Fips205.Bytes × Fips205.Bytes) b =>
    (∃ w, Rep a.1 { x with word2 := w }) ∧ v a.2 = b)
    (fun (a : Fips205.Bytes × Fips205.Bytes) i => (Fips205.setChainAddress a.1 i,
      a.2 ++ Fips205.chain hash (Fips205.slice sig (i * 16) ((i + 1) * 16)) D[i]!
        (15 - D[i]!) s (Fips205.setChainAddress a.1 i)))
    (fun t i => t ++ Spec.chain (P f) (Spec.block (P f) (v sig) i) D[i]!
      (15 - D[i]!) (v s) { x with word2 := i }) (List.range 35)
    (by
      rintro i - ⟨B, t⟩ _ ⟨⟨w, r⟩, rfl⟩
      have r' := rep_word2 i _ _ r
      refine ⟨⟨_, r'⟩, ?_⟩
      simp only [v_append, chain_eq hs _ _ _ _ _ _ r', slice_block (f := f) _ _ _ rfl])
    (A, []) [] ⟨⟨x.word2, h⟩, rfl⟩
  rw [flatMap_foldl, List.nil_append] at key
  revert key
  generalize List.foldl _ (A, []) _ = st
  generalize List.flatMap _ _ = th
  rintro ⟨⟨w, r⟩, rfl⟩
  rw [hs.Tl _ _ _ _ (rep_keypair _ _ _ (rep_type Fips205.WOTS_PK _ _ r)), get_keypair r b]
  rfl

theorem climb_eq (idx ti height : Nat) (node auth s A : Fips205.Bytes) (x) (w2 : Nat)
    (h : Rep A { x with word2 := w2, word3 := ti }) (b : ti < 2 ^ 32) :
    (∃ w2 w3, Rep (Fips205.climb hash idx node auth height s A).1 { x with word2 := w2, word3 := w3 }) ∧
    v (Fips205.climb hash idx node auth height s A).2 =
      Spec.climb (P f) (v node) idx ti (v auth) height (v s) x := by
  rw [Fips205.climb, Spec.climb]
  nums
  suffices hh : ∀ (a : Fips205.Bytes × Fips205.Bytes) (b : Spec.Bytes × Nat),
      ((∃ w, Rep a.1 { x with word2 := w, word3 := b.2 }) ∧ v a.2 = b.1 ∧ b.2 < 2 ^ 32) →
      ((∃ w2 w3, Rep a.1 { x with word2 := w2, word3 := w3 }) ∧ v a.2 = b.1) from
    hh _ _ (foldl_rel (fun (a : Fips205.Bytes × Fips205.Bytes) (b : Spec.Bytes × Nat) =>
      (∃ w, Rep a.1 { x with word2 := w, word3 := b.2 }) ∧ v a.2 = b.1 ∧ b.2 < 2 ^ 32) _ _ _ (by
      rintro j - ⟨B, t⟩ ⟨_, ti⟩ ⟨⟨w, r⟩, rfl, lt⟩
      have r1 : Rep (Fips205.setTreeHeight B (j + 1)) _ := rep_word2 (j + 1) _ _ r
      have g : Fips205.getTreeIndex (Fips205.setTreeHeight B (j + 1)) = ti := get_word3 r1 lt
      dsimp only at lt ⊢
      rw [g]
      split
      · have r2 : Rep (Fips205.setTreeIndex _ _) _ := rep_word3 (ti / 2) _ _ r1
        exact ⟨⟨_, r2⟩, by rw [hs.H _ _ _ _ r2, v_append, slice_block (f := f) _ _ _ rfl],
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) lt⟩
      · have r2 : Rep (Fips205.setTreeIndex _ _) _ := rep_word3 ((ti - 1) / 2) _ _ r1
        exact ⟨⟨_, r2⟩, by rw [hs.H _ _ _ _ r2, v_append, slice_block (f := f) _ _ _ rfl],
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)) lt⟩)
      (A, node) (v node, ti) ⟨⟨w2, h⟩, rfl, b⟩)
  rintro a b ⟨⟨w, r⟩, e, -⟩
  exact ⟨⟨w, _, r⟩, e⟩

theorem xmss_eq (idx : Nat) (sig M s A : Fips205.Bytes) (x) (h : Rep A x) (b : idx < 2 ^ 32) :
    v (Fips205.xmss_pkFromSig hash idx sig M s A) =
      Spec.xmssPkFromSig (P f) idx (v sig) (v M) (v s) x := by
  have r1 := rep_keypair idx _ _ (rep_type Fips205.WOTS_HASH _ _ h)
  have r2 := rep_word3 idx _ _ (rep_type Fips205.TREE _ _ r1)
  rw [Fips205.xmss_pkFromSig, Spec.xmssPkFromSig]
  nums
  have c := (climb_eq hs idx idx 9 (Fips205.wots_pkFromSig hash (Fips205.slice sig 0 560) M s
      (Fips205.setKeyPairAddress (Fips205.setTypeAndClear A Fips205.WOTS_HASH) idx))
    (Fips205.slice sig 560 704) s _ (x.setTypeAndClear Spec.TREE) 0 r2 b).2
  rw [wots_eq hs _ _ _ _ _ r1 b, v_slice, v_slice] at c
  exact c

omit hs in
theorem base2bGo_lt (X : Spec.Bytes) (b l : Nat) :
    ∀ i bits total, ∀ y ∈ Spec.base2bGo X b l i bits total, y < 2 ^ b := by
  induction l with
  | zero => intro i bits total y hy; simp [Spec.base2bGo] at hy
  | succ l ih =>
    intro i bits total y hy
    simp only [Spec.base2bGo, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Nat.mod_lt _ (Nat.two_pow_pos b)
    · exact ih _ _ _ _ hy

omit hs in
theorem index_lt (X : Spec.Bytes) (b l i : Nat) : (Spec.base2b X b l)[i]! < 2 ^ b := by
  rw [List.getElem!_eq_getElem?_getD]
  cases h : (Spec.base2b X b l)[i]? with
  | none => exact Nat.two_pow_pos b
  | some y => exact base2bGo_lt _ _ _ _ _ _ _ (List.mem_of_getElem? h)

theorem fors_eq (sig md s A : Fips205.Bytes) (x) (h : Rep A x) (b : x.keypair < 2 ^ 32) :
    v (Fips205.fors_pkFromSig hash sig md s A) =
      Spec.forsPkFromSig (P f) (v sig) (v md) (v s) x := by
  simp only [Fips205.fors_pkFromSig, Spec.forsPkFromSig, base_2b_eq]
  nums
  have lt := index_lt (v md) 12 14
  generalize Spec.base2b (v md) 12 14 = D at lt ⊢
  have key := foldl_rel (fun (a : Fips205.Bytes × Fips205.Bytes) b =>
      (∃ w2 w3, Rep a.1 { x with word2 := w2, word3 := w3 }) ∧ v a.2 = b)
    (fun (a : Fips205.Bytes × Fips205.Bytes) i =>
      ((Fips205.climb hash D[i]! (hash.F s (Fips205.setTreeIndex (Fips205.setTreeHeight a.1 0) (i * 4096 + D[i]!))
          (Fips205.slice sig (i * 13 * 16) ((i * 13 + 1) * 16)))
        (Fips205.slice sig ((i * 13 + 1) * 16) ((i + 1) * 13 * 16)) 12 s
          (Fips205.setTreeIndex (Fips205.setTreeHeight a.1 0) (i * 4096 + D[i]!))).1,
       a.2 ++ (Fips205.climb hash D[i]! (hash.F s (Fips205.setTreeIndex (Fips205.setTreeHeight a.1 0) (i * 4096 + D[i]!))
          (Fips205.slice sig (i * 13 * 16) ((i * 13 + 1) * 16)))
        (Fips205.slice sig ((i * 13 + 1) * 16) ((i + 1) * 13 * 16)) 12 s
          (Fips205.setTreeIndex (Fips205.setTreeHeight a.1 0) (i * 4096 + D[i]!))).2))
    (fun t i => t ++ Spec.climb (P f)
      (Spec.F (P f) (v s) { x with word2 := 0, word3 := i * 4096 + D[i]! }
        (Spec.block (P f) (v sig) (i * 13))) D[i]! (i * 4096 + D[i]!)
      (((v sig).drop ((i * 13 + 1) * 16)).take 192) 12 (v s) x)
    (List.range 14)
    (by
      rintro i hi ⟨B, t⟩ _ ⟨⟨w2, w3, r⟩, rfl⟩
      have hi : i < 14 := List.mem_range.mp hi
      have li := lt i
      have r' : Rep (Fips205.setTreeIndex (Fips205.setTreeHeight B 0) (i * 4096 + D[i]!)) _ :=
        rep_word3 (i * 4096 + D[i]!) _ _ (rep_word2 0 _ _ r)
      have c := climb_eq hs D[i]! (i * 4096 + D[i]!) 12 (hash.F s
          (Fips205.setTreeIndex (Fips205.setTreeHeight B 0) (i * 4096 + D[i]!))
          (Fips205.slice sig (i * 13 * 16) ((i * 13 + 1) * 16)))
        (Fips205.slice sig ((i * 13 + 1) * 16) ((i + 1) * 13 * 16)) s _ x 0 r' (by omega)
      refine ⟨c.1, ?_⟩
      have e := c.2
      rw [hs.F _ _ _ _ r', slice_block (f := f) _ _ _ rfl, v_slice,
        show (i + 1) * 13 * 16 - (i * 13 + 1) * 16 = 192 by omega] at e
      simp only [v_append]
      exact congrArg _ e)
    (A, []) [] ⟨⟨x.word2, x.word3, h⟩, rfl⟩
  rw [flatMap_foldl, List.nil_append] at key
  revert key
  generalize List.foldl _ (A, []) _ = st
  generalize List.flatMap _ _ = th
  rintro ⟨⟨w2, w3, r⟩, rfl⟩
  rw [hs.Tl _ _ _ _ (rep_keypair _ _ _ (rep_type Fips205.FORS_ROOTS _ _ r)), get_keypair r b]
  rfl

omit hs in
theorem beq_v (X Y) : (X == Y) = (v X == v Y) := by
  rw [Bool.eq_iff_iff]; simp [v_inj]

theorem ht_eq (M sig s root : Fips205.Bytes) (tree leaf : Nat) (b : leaf < 512) :
    Fips205.ht_verify hash M sig s tree leaf root =
      Spec.htVerify (P f) (v M) (v sig) (v s) tree leaf (v root) := by
  have sl : ∀ j, v (Fips205.getXMSSSignature sig j) = ((v sig).drop (j * 704)).take 704 := by
    intro j
    rw [Fips205.getXMSSSignature, v_slice]
    nums
    rw [show j * 44 * 16 = j * 704 by omega, show (j + 1) * 44 * 16 - j * 704 = 704 by omega]
  have r0 := rep_tree tree _ _ rep_zero
  have e0 := xmss_eq hs leaf (Fips205.getXMSSSignature sig 0) M s _ _ r0 (by omega)
  rw [sl] at e0
  rw [Fips205.ht_verify, Spec.htVerify]
  nums
  have key := foldl_rel (fun (a : Fips205.Bytes × Nat × Fips205.Bytes) (b : Spec.Bytes × Nat × Nat) =>
      (∃ y, Rep a.1 y) ∧ b = (v a.2.2, a.2.1 >>> 9, a.2.1 % 512))
    (fun (a : Fips205.Bytes × Nat × Fips205.Bytes) j =>
      (Fips205.setTreeAddress (Fips205.setLayerAddress a.1 j) (a.2.1 >>> 9), a.2.1 >>> 9,
        Fips205.xmss_pkFromSig hash (a.2.1 % 512) (Fips205.getXMSSSignature sig j) a.2.2 s
          (Fips205.setTreeAddress (Fips205.setLayerAddress a.1 j) (a.2.1 >>> 9))))
    (fun (st : Spec.Bytes × Nat × Nat) j =>
      (Spec.xmssPkFromSig (P f) st.2.2 (((v sig).drop (j * 704)).take 704)
        st.1 (v s) { Spec.Adrs.zero with layer := j, tree := st.2.1 }, st.2.1 >>> 9, st.2.1 % 512))
    (List.range' 1 6)
    (by
      rintro j - ⟨B, t, nd⟩ _ ⟨⟨y, r⟩, rfl⟩
      have r' := rep_tree (t >>> 9) _ _ (rep_layer j _ _ r)
      have e := xmss_eq hs (t % 512) (Fips205.getXMSSSignature sig j) nd s _ _ r' (by omega)
      refine ⟨⟨_, r'⟩, ?_⟩
      rw [sl] at e
      dsimp only
      rw [e]
      rfl)
    (Fips205.setTreeAddress (Fips205.toByte 0 32) tree, tree,
      Fips205.xmss_pkFromSig hash leaf (Fips205.getXMSSSignature sig 0) M s
        (Fips205.setTreeAddress (Fips205.toByte 0 32) tree))
    (_, _, _) ⟨⟨_, r0⟩, rfl⟩
  dsimp only at key
  rw [e0] at key
  rw [show List.range 7 = 0 :: List.range' 1 6 from rfl, List.foldl_cons]
  exact (beq_v _ root).trans (congrArg (· == v root) (congrArg (·.1) key.2).symm)

theorem verify_internal_eq (M SIG PK : Fips205.Bytes) :
    Fips205.slh_verify_internal hash M SIG PK =
      Spec.slhVerifyInternal (P f) (v M) (v SIG) (v PK) := by
  simp only [Fips205.slh_verify_internal, Spec.slhVerifyInternal, v_length, Spec.digestTree, Spec.digestLeaf]
  nums
  by_cases l : SIG.length ≠ 7856
  · rw [ite_eq_left l, ite_eq_left l]
  rw [ite_eq_right l, ite_eq_right l]
  have l := Decidable.not_not.mp l
  have dg := hs.Hmsg (Fips205.slice SIG 0 16) (Fips205.slice PK 0 16) (Fips205.slice PK 16 32) M
  generalize hash.Hmsg _ _ _ M = dig at dg ⊢
  have lf : Fips205.toInt (Fips205.slice dig 28 30) % 512 < 512 := Nat.mod_lt _ (by decide)
  have r := rep_keypair (Fips205.toInt (Fips205.slice dig 28 30) % 512) _ _
    (rep_type Fips205.FORS_TREE _ _
      (rep_tree (Fips205.toInt (Fips205.slice dig 21 28) % 18014398509481984) _ _ rep_zero))
  rw [ht_eq hs _ _ _ _ _ _ lf, fors_eq hs _ _ _ _ _ r (Nat.lt_trans lf (by decide))]
  simp only [toInt_eq, v_slice, dg]
  rw [List.take_of_length_le (l := List.drop 2928 (v SIG)) (by simp [l])]
  rfl

theorem verify_eq (M SIG ctx PK : Fips205.Bytes) :
    Fips205.slh_verify hash M SIG ctx PK =
      Spec.slhVerify (P f) (v M) (v SIG) (v ctx) (v PK) := by
  simp only [Fips205.slh_verify, Spec.slhVerify, Spec.withContext, verify_internal_eq hs, v_append,
    v_toByte, v_length, gt_iff_lt]

end

theorem sha2_agree : Sha2AgreeStmt := verify_eq same_sha2

theorem shake_agree : ShakeAgreeStmt := verify_eq same_shake

end Fips205Agree
