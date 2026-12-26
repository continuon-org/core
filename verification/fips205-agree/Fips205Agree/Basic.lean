import Fips205Agree.Statements

namespace Fips205Agree

@[simp] theorem v_u (X) : v (u X) = X := by simp [v, u, Function.comp_def]
@[simp] theorem v_nil : v [] = [] := rfl
@[simp] theorem v_append (X Y) : v (X ++ Y) = v X ++ v Y := by simp [v]
@[simp] theorem v_length (X) : (v X).length = X.length := by simp [v]
@[simp] theorem v_take (X n) : v (X.take n) = (v X).take n := by simp [v, List.map_take]
@[simp] theorem v_drop (X n) : v (X.drop n) = (v X).drop n := by simp [v, List.map_drop]
theorem v_inj {X Y} : v X = v Y ↔ X = Y := by
  constructor
  · intro h
    have := congrArg u h
    simpa [v, u, Function.comp_def] using this
  · rintro rfl; rfl

theorem v_slice (X i j) : v (Fips205.slice X i j) = ((v X).drop i).take (j - i) := by
  simp [Fips205.slice]

theorem v_get (X : Fips205.Bytes) (i : Nat) : (v X)[i]! = (X[i]!).toBitVec := by
  simp only [v, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases X[i]? <;> rfl

theorem spec_toByte_succ (x l : Nat) :
    Spec.toByte x (l + 1) = Spec.toByte (x / 256) l ++ [BitVec.ofNat 8 x] := by
  simp only [Spec.toByte, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi := List.mem_range.mp hi
    have e : 8 * (l + 1 - 1 - i) = 8 + 8 * (l - 1 - i) := by omega
    rw [e, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x 8]
  · simp

@[simp] theorem v_toByte (l : Nat) : ∀ x, v (Fips205.toByte x l) = Spec.toByte x l := by
  induction l with
  | zero => intro x; rfl
  | succ l ih =>
    intro x
    rw [spec_toByte_succ, Fips205.toByte, v_append, ih]
    congr 1
    simp only [v, List.map_cons, List.map_nil]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp

@[simp] theorem toByte_length (x l : Nat) : (Spec.toByte x l).length = l := by simp [Spec.toByte]

theorem toInt_eq (X) : Fips205.toInt X = Spec.toInt (v X) := by
  simp only [Fips205.toInt, Spec.toInt, v, List.foldl_map]
  rfl

theorem toInt_toByte (l : Nat) : ∀ x, Spec.toInt (Spec.toByte x l) = x % 256 ^ l := by
  induction l with
  | zero => intro x; simp [Spec.toByte, Spec.toInt, Nat.mod_one]
  | succ l ih =>
    intro x
    have h := ih (x / 256)
    rw [spec_toByte_succ]
    simp only [Spec.toInt, List.foldl_append, List.foldl_cons, List.foldl_nil] at h ⊢
    have p : x % 256 ^ (l + 1) = x % 256 + 256 * (x / 256 % 256 ^ l) := by
      rw [show 256 ^ (l + 1) = 256 * 256 ^ l from by rw [Nat.pow_succ, Nat.mul_comm], Nat.mod_mul]
    rw [h, p, BitVec.toNat_ofNat, Nat.add_comm]

theorem fill_eq (X : Fips205.Bytes) (b i bits total : Nat) :
    Fips205.base_2b.fill X b i bits total = Spec.base2bFill (v X) b i bits total := by
  fun_induction Fips205.base_2b.fill X b i bits total with
  | case1 i bits total h ih => rw [Spec.base2bFill, ite_eq_left h, ih, v_get]; rfl
  | case2 i bits total h => rw [Spec.base2bFill, ite_eq_right h]

theorem base_2b_eq (X : Fips205.Bytes) (b l : Nat) :
    Fips205.base_2b X b l = Spec.base2b (v X) b l := by
  suffices ∀ i bits total,
      Fips205.base_2b.go X b l i bits total = Spec.base2bGo (v X) b l i bits total from this 0 0 0
  induction l with
  | zero => intros; rfl
  | succ l ih =>
    intro i bits total
    simp only [Fips205.base_2b.go, Spec.base2bGo, fill_eq, ih]

theorem foldl_rel {α β γ : Type} (R : α → β → Prop) (f : α → γ → α) (g : β → γ → β) (l : List γ)
    (h : ∀ i ∈ l, ∀ a b, R a b → R (f a i) (g b i)) : ∀ a b, R a b → R (l.foldl f a) (l.foldl g b) := by
  induction l with
  | nil => intro a b r; exact r
  | cons i l ih =>
    intro a b r
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _ _ (h i List.mem_cons_self _ _ r)

/-! ## Addresses: our 32 bytes against their record -/

def Rep (A : Fips205.Bytes) (x : Spec.Adrs) : Prop := v A = x.bytes

theorem rep_zero : Rep (Fips205.toByte 0 32) Spec.Adrs.zero := by
  unfold Rep; rw [v_toByte]; decide

macro "adrs" : tactic => `(tactic|
  (intro A x h
   unfold Rep at h ⊢
   simp [Fips205.setLayerAddress, Fips205.setTreeAddress, Fips205.setTypeAndClear,
     Fips205.setKeyPairAddress, Fips205.setChainAddress, Fips205.setHashAddress, v_slice, h,
     Spec.Adrs.bytes, Spec.Adrs.setTypeAndClear, List.take_append, List.drop_append, List.take_of_length_le, List.drop_eq_nil_of_le]))

theorem rep_layer (l) : ∀ A x, Rep A x → Rep (Fips205.setLayerAddress A l) { x with layer := l } := by adrs
theorem rep_tree (t) : ∀ A x, Rep A x → Rep (Fips205.setTreeAddress A t) { x with tree := t } := by adrs
theorem rep_keypair (t) : ∀ A x, Rep A x → Rep (Fips205.setKeyPairAddress A t) { x with keypair := t } := by adrs
theorem rep_word2 (t) : ∀ A x, Rep A x → Rep (Fips205.setChainAddress A t) { x with word2 := t } := by adrs
theorem rep_word3 (t) : ∀ A x, Rep A x → Rep (Fips205.setHashAddress A t) { x with word3 := t } := by adrs
theorem zero12 : Spec.toByte 0 12 = Spec.toByte 0 4 ++ Spec.toByte 0 4 ++ Spec.toByte 0 4 := by decide
theorem rep_type (t) : ∀ A x, Rep A x → Rep (Fips205.setTypeAndClear A t) (x.setTypeAndClear t) := by
  intro A x h
  unfold Rep at h ⊢
  simp [Fips205.setTypeAndClear, v_slice, h, zero12, Spec.Adrs.bytes, Spec.Adrs.setTypeAndClear,
    List.take_append, List.take_of_length_le]

theorem get_keypair {A x} (h : Rep A x) (b : x.keypair < 2 ^ 32) :
    Fips205.getKeyPairAddress A = x.keypair := by
  unfold Rep at h
  have : v (Fips205.slice A 20 24) = Spec.toByte x.keypair 4 := by
    simp [v_slice, h, Spec.Adrs.bytes, List.drop_append, List.drop_eq_nil_of_le]
  rw [Fips205.getKeyPairAddress, toInt_eq, this, toInt_toByte]
  exact Nat.mod_eq_of_lt b

theorem get_word3 {A x} (h : Rep A x) (b : x.word3 < 2 ^ 32) :
    Fips205.getTreeIndex A = x.word3 := by
  unfold Rep at h
  have : v (Fips205.slice A 28 32) = Spec.toByte x.word3 4 := by
    simp [v_slice, h, Spec.Adrs.bytes, List.drop_append, List.take_of_length_le, List.drop_eq_nil_of_le]
  rw [Fips205.getTreeIndex, toInt_eq, this, toInt_toByte]
  exact Nat.mod_eq_of_lt b

theorem v_compress {A x} (h : Rep A x) : v (Fips205.compress A) = x.compress := by
  unfold Rep at h
  simp only [Fips205.compress, Spec.Adrs.compress, v_append, v_slice, ← h, v_get]
  rfl

/-! ## The hash functions -/

/-- Table 2, both 128s rows. -/
def P (f : Spec.HashFamily) : Spec.Params := { Spec.sha2_128s with family := f }

section
variable (f : Spec.HashFamily)
theorem P_n : (P f).n = 16 := by cases f <;> decide
theorem P_d : (P f).d = 7 := by cases f <;> decide
theorem P_h : (P f).h = 63 := by cases f <;> decide
theorem P_hp : (P f).hp = 9 := by cases f <;> decide
theorem P_a : (P f).a = 12 := by cases f <;> decide
theorem P_k : (P f).k = 14 := by cases f <;> decide
theorem P_lgw : (P f).lgw = 4 := by cases f <;> decide
theorem P_m : (P f).m = 30 := by cases f <;> decide
theorem P_family : (P f).family = f := by cases f <;> decide
theorem P_w : (P f).w = 16 := by cases f <;> decide
theorem P_len1 : (P f).len1 = 32 := by cases f <;> decide
theorem P_len2 : (P f).len2 = 3 := by cases f <;> decide
theorem P_len : (P f).len = 35 := by cases f <;> decide
theorem P_md : (P f).mdBytes = 21 := by cases f <;> decide
theorem P_tree : (P f).treeBytes = 7 := by cases f <;> decide
theorem P_leaf : (P f).leafBytes = 2 := by cases f <;> decide
theorem P_xmss : (P f).xmssSigBytes = 704 := by cases f <;> decide
theorem P_fors : (P f).forsSigBytes = 2912 := by cases f <;> decide
theorem P_sig : (P f).sigBytes = 7856 := by cases f <;> decide
end

/-- Puts the numbers of Table 2 in place of both texts' names. -/
macro "nums" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [P_n, P_d, P_h, P_hp, P_a, P_k, P_lgw, P_m, P_family, P_w, P_len1, P_len2, P_len, P_md, P_tree,
    P_leaf, P_xmss, P_fors, P_sig, Fips205.n, Fips205.d, Fips205.h', Fips205.a, Fips205.k, Fips205.lg_w,
    Fips205.m, Fips205.w, Fips205.len₁, Fips205.len₂, Fips205.len, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow] $[$loc]?)

/-- Our hash functions `hash` give the same bytes as theirs for the family `f`. -/
structure Same (hash : Fips205.HashFunctions) (f : Spec.HashFamily) : Prop where
  Hmsg : ∀ r s t m, v (hash.Hmsg r s t m) = Spec.Hmsg (P f) (v r) (v s) (v t) (v m)
  F : ∀ s A x m, Rep A x → v (hash.F s A m) = Spec.F (P f) (v s) x (v m)
  H : ∀ s A x m, Rep A x → v (hash.H s A m) = Spec.H (P f) (v s) x (v m)
  Tl : ∀ s A x m, Rep A x → v (hash.Tl s A m) = Spec.T (P f) (v s) x (v m)

/-- Our §11.2.1 over their SHA-256. -/
def sha2 : Fips205.HashFunctions := Fips205.sha2_128s fun X => u (Spec.sha256 (v X))
/-- Our §11.1 over their SHAKE256. -/
def shake : Fips205.HashFunctions := Fips205.shake_128s fun X l => u (Spec.shake256 (v X) (l / 8))

theorem flatMap_foldl {α β : Type} (g : α → List β) (l : List α) :
    ∀ acc, l.foldl (fun acc i => acc ++ g i) acc = acc ++ l.flatMap g := by
  induction l with
  | nil => intro acc; simp
  | cons i l ih => intro acc; simp [ih]

theorem mgf1_eq (S : Spec.Bytes → Spec.Bytes) (s : Fips205.Bytes) (h l : Nat) :
    v (Fips205.MGF1 (fun X => u (S (v X))) h s l) = Spec.mgf1 S h (v s) l := by
  simp only [Fips205.MGF1, Spec.mgf1, v_take]
  congr 1
  have := foldl_rel (fun a b => v a = b) (fun T c => T ++ u (S (v (s ++ Fips205.toByte c 4))))
    (fun T c => T ++ S (v s ++ Spec.toByte c 4)) (List.range ((l + h - 1) / h))
    (by intro i _ a b r; simp [r]) [] [] rfl
  rw [this, flatMap_foldl]; rfl

theorem same_sha2 : Same sha2 .sha2 where
  Hmsg r s t m := by
    simp only [sha2, Fips205.sha2_128s, mgf1_eq, Spec.Hmsg]; nums; simp
  F s A x m h := by
    simp only [sha2, Fips205.sha2_128s, Fips205.Trunc, Spec.F]; nums; simp [v_compress h]
  H s A x m h := by
    simp only [sha2, Fips205.sha2_128s, Fips205.Trunc, Spec.H]; nums; simp [v_compress h]
  Tl s A x m h := by
    simp only [sha2, Fips205.sha2_128s, Fips205.Trunc, Spec.T]; nums; simp [v_compress h]

theorem same_shake : Same shake .shake where
  Hmsg r s t m := by simp only [shake, Fips205.shake_128s, Spec.Hmsg]; nums; simp
  F s A x m h := by
    unfold Rep at h; simp only [shake, Fips205.shake_128s, Spec.F]; nums; simp [h]
  H s A x m h := by
    unfold Rep at h; simp only [shake, Fips205.shake_128s, Spec.H]; nums; simp [h]
  Tl s A x m h := by
    unfold Rep at h; simp only [shake, Fips205.shake_128s, Spec.T]; nums; simp [h]

end Fips205Agree
