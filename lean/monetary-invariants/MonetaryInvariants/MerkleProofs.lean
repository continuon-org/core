import MonetaryInvariants.MerkleSpec

namespace MonetaryInvariants

private theorem computeRoot_append (H : Nat → Nat → Nat) (cur : Nat) (p1 p2 : MerkleProof) :
    computeRoot H cur (p1 ++ p2) = computeRoot H (computeRoot H cur p1) p2 := by
  induction p1 generalizing cur with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | mk dir sib =>
      cases dir <;> simp [computeRoot, ih]

private theorem extractProof_computeRoot (H : Nat → Nat → Nat) (tree : MerkleTree) :
    ∀ (path : List Direction) (val : Nat) (proof : MerkleProof),
      extractProof H tree path = some (val, proof) →
      computeRoot H val proof = merkleRoot H tree := by
  induction tree with
  | leaf v =>
    intro path val proof hExt
    cases path with
    | nil =>
      simp [extractProof] at hExt
      rcases hExt with ⟨rfl, rfl⟩
      rfl
    | cons d ds =>
      simp [extractProof] at hExt
  | node l r ihl ihr =>
    intro path val proof hExt
    cases path with
    | nil =>
      simp [extractProof] at hExt
    | cons d ds =>
      cases d with
      | left =>
        simp only [extractProof] at hExt
        cases hSub : extractProof H l ds with
        | none =>
          simp [hSub] at hExt
        | some vp =>
          rcases vp with ⟨v, p⟩
          simp [hSub] at hExt
          rcases hExt with ⟨rfl, rfl⟩
          rw [computeRoot_append, ihl ds v p hSub]
          rfl
      | right =>
        simp only [extractProof] at hExt
        cases hSub : extractProof H r ds with
        | none =>
          simp [hSub] at hExt
        | some vp =>
          rcases vp with ⟨v, p⟩
          simp [hSub] at hExt
          rcases hExt with ⟨rfl, rfl⟩
          rw [computeRoot_append, ihr ds v p hSub]
          rfl

/-- Verified Theorem: Merkle inclusion completeness. -/
theorem merkle_completeness : MerkleCompletenessStmt := by
  intro H tree path val proof hExt
  unfold verifyMerkleProof
  rw [extractProof_computeRoot H tree path val proof hExt]
  simp

private theorem computeRoot_binding (H : Nat → Nat → Nat) (hCR : CollisionResistant H) :
    ∀ (p1 p2 : MerkleProof) (v1 v2 : Nat),
      p1.map Prod.fst = p2.map Prod.fst →
      computeRoot H v1 p1 = computeRoot H v2 p2 →
      v1 = v2 := by
  intro p1
  induction p1 with
  | nil =>
    intro p2 v1 v2 hDirs hEq
    cases p2 with
    | nil => exact hEq
    | cons _ _ => simp at hDirs
  | cons step1 rest1 ih =>
    intro p2 v1 v2 hDirs hEq
    cases p2 with
    | nil => simp at hDirs
    | cons step2 rest2 =>
      rcases step1 with ⟨d1, s1⟩
      rcases step2 with ⟨d2, s2⟩
      simp at hDirs
      rcases hDirs with ⟨rfl, hRest⟩
      cases d1 with
      | left =>
        have hHash : H v1 s1 = H v2 s2 := ih rest2 (H v1 s1) (H v2 s2) hRest hEq
        exact (hCR v1 s1 v2 s2 hHash).1
      | right =>
        have hHash : H s1 v1 = H s2 v2 := ih rest2 (H s1 v1) (H s2 v2) hRest hEq
        exact (hCR s1 v1 s2 v2 hHash).2

/-- Verified Theorem: Under collision resistance, Merkle proofs are binding at every tree index. -/
theorem merkle_binding_soundness : MerkleBindingSoundnessStmt := by
  intro H v1 v2 p1 p2 root hCR hDirs hV1 hV2
  unfold verifyMerkleProof at hV1 hV2
  have hEq1 : computeRoot H v1 p1 = root := of_decide_eq_true hV1
  have hEq2 : computeRoot H v2 p2 = root := of_decide_eq_true hV2
  exact computeRoot_binding H hCR p1 p2 v1 v2 hDirs (hEq1.trans hEq2.symm)

/-! ## Refutations (L-261216-qzii) -/

/-- A verifier that always hashes the current node on the left. -/
theorem no_direction_fails_completeness :
    ¬ MerkleCompletenessFor (fun H leaf proof root =>
      decide (proof.foldl (fun cur step => H cur step.2) leaf = root)) := by
  intro h
  exact absurd (h (fun a b => 2 * a + b) (.node (.leaf 0) (.leaf 1)) [.right] 1 [(.right, 0)]
    (by decide)) (by decide)

/-- `CollisionResistant` is satisfiable, so the binding statement is not vacuous. -/
theorem collision_resistant_exists : CollisionResistant (fun a b => (a + b) * (a + b) + a) := by
  intro a b c d h
  simp only at h
  have hs : a + b = c + d := by
    rcases Nat.lt_trichotomy (a + b) (c + d) with hlt | heq | hlt
    · have := Nat.mul_le_mul (Nat.succ_le_of_lt hlt) (Nat.succ_le_of_lt hlt)
      simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add] at this h
      omega
    · exact heq
    · have := Nat.mul_le_mul (Nat.succ_le_of_lt hlt) (Nat.succ_le_of_lt hlt)
      simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add] at this h
      omega
  rw [hs] at h
  omega

theorem accept_all_fails_binding : ¬ MerkleBindingSoundnessFor (fun _ _ _ _ => true) := by
  intro h
  exact absurd (h _ 0 1 [] [] 0 collision_resistant_exists rfl rfl rfl) (by decide)

end MonetaryInvariants
