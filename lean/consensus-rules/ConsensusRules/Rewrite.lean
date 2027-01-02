import ConsensusRules.SpendNonvacuity

/-!
What a rewrite of the chain can take from people, as theorems about the locked
spending rules. Nothing here changes a rule, and these statements are not locked.

Two branches, `A` and `B`, grow from the same blocks `P`. `B` wins. `restored` lists
blocks that put payments of `A` back on top of `B`: block for block, in the same
order, each with an empty coinbase.

* `restore`: every payment of `A` with a sound history can be put back.
* `restore_short`: on a lost branch of at most 720 blocks, a sound history needs only
  that nobody in it signed a rival payment that `B` holds.
* `restore_all`: without any rival payment, every payment of such a branch comes back.

No theorem mentions mining power. Each has one stated exception: two different
transactions with one `txid`, among the transactions at hand.

Scope: the rules of `SpendSpec.lean`, for `SingleSig` coins. The headers of the
restored blocks are not covered. They need proof of work, and block times that stay
below the last second, `2⁴⁰`. A winning branch whose clock is already close to that
second can leave no room for them, and then a payment can be lost although nobody
signed twice. That a block can be built does not mean that a miner builds it.
-/

namespace ConsensusRules.Rewrite

open WireCodec
open ConsensusRules.Spend

/-! ## The restored blocks -/

/-- A coinbase at height `h` that claims nothing. -/
def emptyCoinbase (h : Nat) : Transaction :=
  ⟨.coinbase ⟨toU64 h, ⟨[], by decide⟩, ⟨[], by decide⟩, by simp [coinbaseOutputsOk]⟩,
    ⟨[], by decide⟩, rfl⟩

/-- Put back: a payment that is marked and that `B` does not hold already. -/
def keep (ok : Spend → Bool) (B : List BlockTxs) (t : Transaction) : Bool :=
  match t.base with
  | .coinbase _ => false
  | .spend s => ok s && decide (.spend s ∉ basesOf B)

/-- The blocks of the lost branch, from height `h` on, with the kept payments only. -/
def restored (ok : Spend → Bool) (B : List BlockTxs) : Nat → List BlockTxs → List BlockTxs
  | _, [] => []
  | h, b :: rest => (emptyCoinbase h :: b.filter (keep ok B)) :: restored ok B (h + 1) rest

/-! ## Conditions on the lost branch -/

/-- A marked payment of `A` uses outputs of marked payments of `A` only, or older coins. -/
def Closed (env : Env) (A : List BlockTxs) (ok : Spend → Bool) : Prop :=
  ∀ s, .spend s ∈ basesOf A → ok s = true → ∀ i ∈ s.inputs.1,
    ∀ s', .spend s' ∈ basesOf A → i.prevout.txid = txid env.hash (.spend s') → ok s' = true

/-- No marked payment of `A` uses a coin that a miner made on `A`. -/
def OldMoney (env : Env) (A : List BlockTxs) (ok : Spend → Bool) : Prop :=
  ∀ s, .spend s ∈ basesOf A → ok s = true → ∀ i ∈ s.inputs.1,
    ∀ c, .coinbase c ∈ basesOf A → i.prevout.txid ≠ txid env.hash (.coinbase c)

/-- No marked payment of `A` has a rival on `B`: a different payment that spends one of
the same coins. -/
def NoRival (A B : List BlockTxs) (ok : Spend → Bool) : Prop :=
  ∀ s, .spend s ∈ basesOf A → ok s = true → ∀ s', .spend s' ∈ basesOf B →
    ∀ op ∈ prevouts s, op ∈ prevouts s' → s = s'

/-! ## Lists of transactions -/

theorem mem_basesOf {bs : List BlockTxs} {b : BaseTx} :
    b ∈ basesOf bs ↔ ∃ t ∈ bs.flatten, t.base = b := List.mem_map

theorem basesOf_append (xs ys : List BlockTxs) : basesOf (xs ++ ys) = basesOf xs ++ basesOf ys := by
  simp [basesOf]

theorem histFrom_append' (h : Nat) (xs ys : List BlockTxs) :
    histFrom h (xs ++ ys) = histFrom h xs ++ histFrom (h + xs.length) ys := by
  induction xs generalizing h with
  | nil => simp [histFrom]
  | cons x xs ih =>
    simp only [List.cons_append, histFrom, ih, List.length_cons, List.append_assoc]
    rw [show h + 1 + xs.length = h + (xs.length + 1) by omega]

theorem restored_append (ok : Spend → Bool) (B : List BlockTxs) (h : Nat) (xs : List BlockTxs)
    (b : BlockTxs) : restored ok B h (xs ++ [b]) =
      restored ok B h xs ++ [emptyCoinbase (h + xs.length) :: b.filter (keep ok B)] := by
  induction xs generalizing h with
  | nil => simp [restored]
  | cons x xs ih =>
    simp only [List.cons_append, restored, ih, List.length_cons]
    rw [show h + 1 + xs.length = h + (xs.length + 1) by omega]

theorem restored_length (ok : Spend → Bool) (B : List BlockTxs) (h : Nat) (xs : List BlockTxs) :
    (restored ok B h xs).length = xs.length := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => simp [restored, ih]

/-- A restored payment stands `d` blocks above its old place. -/
theorem mem_hist_restored {ok : Spend → Bool} {B xs : List BlockTxs} {h d : Nat}
    {p : Nat × Transaction} (hp : p ∈ histFrom (h + d) (restored ok B (h + d) xs)) :
    (∃ g, p.2 = emptyCoinbase g) ∨
      (keep ok B p.2 = true ∧ ∃ q ∈ histFrom h xs, q.2 = p.2 ∧ p.1 = q.1 + d) := by
  induction xs generalizing h with
  | nil => simp [restored, histFrom] at hp
  | cons x xs ih =>
    simp only [restored, histFrom, List.map_cons, List.cons_append, List.mem_cons,
      List.mem_append, List.mem_map, List.mem_filter] at hp
    rcases hp with rfl | ⟨t, ⟨h1, h2⟩, rfl⟩ | hp
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨h2, (h, t), by simp [histFrom, h1], rfl, rfl⟩
    · rw [show h + d + 1 = h + 1 + d by omega] at hp
      rcases ih hp with h1 | ⟨h1, q, h2, h3⟩
      · exact .inl h1
      · exact .inr ⟨h1, q, by simp [histFrom, h2], h3⟩

theorem hist_restored_of_mem {ok : Spend → Bool} {B xs : List BlockTxs} {h d : Nat}
    {q : Nat × Transaction} (hq : q ∈ histFrom h xs) (hk : keep ok B q.2 = true) :
    (q.1 + d, q.2) ∈ histFrom (h + d) (restored ok B (h + d) xs) := by
  induction xs generalizing h with
  | nil => simp [histFrom] at hq
  | cons x xs ih =>
    simp only [restored, histFrom, List.map_cons, List.cons_append, List.mem_cons,
      List.mem_append, List.mem_map, List.mem_filter] at hq ⊢
    rcases hq with ⟨t, h1, rfl⟩ | hq
    · exact .inr (.inl ⟨t, ⟨h1, hk⟩, rfl⟩)
    · have := ih hq
      rw [show h + 1 + d = h + d + 1 by omega] at this
      exact .inr (.inr this)

/-! ## Created and not spent means unspent -/

/-- Every output of an applied transaction that no applied transaction spends is unspent,
with the height it was created at. -/
def Present (env : Env) (hist : Hist) (u : Utxo) : Prop :=
  ∀ p ∈ hist, ∀ (op : OutPoint) (o : Spendable), op.txid = txid env.hash p.2.base →
    (outputsOf p.2.base)[op.vout.1]? = some (.spendable o) →
    (∀ q ∈ hist, op ∉ txSpent q.2.base) → lookup u op = some ⟨o, p.1, isCoinbaseTx p.2.base⟩

theorem Present.add {env : Env} {hist : Hist} {u : Utxo} (hp : Present env hist u) (h : Nat)
    (t : Transaction)
    (hf : ∀ kv ∈ created env h t.base, lookup (removeSpent u (txSpent t.base)) kv.1 = none) :
    Present env (hist ++ [(h, t)]) (removeSpent u (txSpent t.base) ++ created env h t.base) := by
  intro p hm op o h1 h2 h3
  rw [lookup_append]
  rcases List.mem_append.mp hm with hm | hm
  · have := hp p hm op o h1 h2 fun q hq => h3 q (List.mem_append_left _ hq)
    rw [lookup_removeSpent, ite_eq_right (h3 (h, t) (by simp)), this]
    rfl
  · simp only [List.mem_singleton] at hm
    subst hm
    have hc : (op, (⟨o, h, isCoinbaseTx t.base⟩ : UtxoEntry)) ∈ created env h t.base :=
      (set_ops.created_iff env h t.base op _).mpr ⟨h1, h2, rfl, rfl⟩
    rw [hf _ hc, Option.none_or]
    exact lookup_of_mem (created_nodup ..) hc

theorem runSpends_present {env : Env} {h : Nat} {txs : BlockTxs} {hist : Hist} {u u' : Utxo}
    {f : Nat} (hp : Present env hist u) (hr : runSpends env h u txs = some (u', f)) :
    Present env (hist ++ txs.map fun t => (h, t)) u' := by
  induction txs generalizing hist u f with
  | nil => simp only [runSpends, Option.some.injEq, Prod.mk.injEq] at hr; simpa [← hr.1] using hp
  | cons t rest ih =>
    obtain ⟨s, u₁, fee, fees, hb, h1, h2, _⟩ := runSpends_cons hr
    obtain ⟨prev, _, r, hu⟩ := spend_accept h1
    have hsp : txSpent t.base = prevouts s := by rw [hb]; rfl
    have hp1 : Present env (hist ++ [(h, t)]) u₁ := by
      rw [hu, ← hsp, ← hb]
      exact hp.add h t (by rw [hsp, hb]; exact r.fresh)
    simpa using ih hp1 h2

theorem Present.perm {env : Env} {l m : Hist} {u : Utxo} (h : Present env l u)
    (hm : ∀ p, p ∈ m ↔ p ∈ l) : Present env m u :=
  fun p hp op o h1 h2 h3 => h p ((hm p).mp hp) op o h1 h2 fun q hq => h3 q ((hm q).mpr hq)

theorem chain_present {env : Env} : ∀ bs u, connectChain rules env bs = some u →
    Present env (histFrom 1 bs) u := by
  apply chain_induction
  · intro p hp; simp [histFrom] at hp
  · intro bs u b u' _ hp hb
    obtain ⟨t₀, rest, c, mid, fees, rfl, hc, _, _, hrun, _, _, hf, rfl⟩ :=
      (block_exact env _ u b u').mp hb
    have h1 := runSpends_present hp hrun
    have h2 := h1.add (bs.length + 1) t₀ (by
      rw [hc]; simp only [txSpent, removeSpent_nil]; exact hf)
    rw [hc] at h2
    simp only [txSpent, removeSpent_nil] at h2
    refine h2.perm fun p => ?_
    rw [histFrom_append, Nat.add_comm 1]
    simp only [List.mem_append, List.map_cons, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr h)
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)

/-! ## Running blocks in parts -/

theorem connectFrom_split {env : Env} {h : Nat} {u u' : Utxo} {xs ys : List BlockTxs}
    (hc : connectFrom rules env h u (xs ++ ys) = some u') :
    ∃ v, connectFrom rules env h u xs = some v ∧
      connectFrom rules env (h + xs.length) v ys = some u' := by
  induction xs generalizing h u with
  | nil => exact ⟨u, rfl, hc⟩
  | cons x xs ih =>
    simp only [List.cons_append, connectFrom] at hc ⊢
    split at hc
    · simp at hc
    · next v hv =>
      obtain ⟨w, h1, h2⟩ := ih hc
      refine ⟨w, by simpa [hv] using h1, ?_⟩
      rw [List.length_cons, show h + (xs.length + 1) = h + 1 + xs.length by omega]
      exact h2

theorem runSpends_snoc {env : Env} {h : Nat} {u v w : Utxo} {xs : BlockTxs} {t : Transaction}
    {s : Spend} {f g : Nat} (h1 : runSpends env h u xs = some (v, f)) (hb : t.base = .spend s)
    (h2 : applySpend env h v s t.witness.1 = some (w, g)) :
    ∃ f', runSpends env h u (xs ++ [t]) = some (w, f') := by
  induction xs generalizing u f with
  | nil =>
    simp only [runSpends, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, _⟩ := h1
    exact ⟨_, by simp only [List.nil_append, runSpends, hb, h2]; rfl⟩
  | cons x xs ih =>
    obtain ⟨s', u₁, a, b, e1, e2, e3, _⟩ := runSpends_cons h1
    obtain ⟨f', e4⟩ := ih e3
    exact ⟨_, by simp only [List.cons_append, runSpends, e1, e2, e4]; rfl⟩

theorem runSpends_split {env : Env} {h : Nat} {u w : Utxo} {xs ys : BlockTxs} {f : Nat}
    (hr : runSpends env h u (xs ++ ys) = some (w, f)) :
    ∃ v g g', runSpends env h u xs = some (v, g) ∧ runSpends env h v ys = some (w, g') := by
  induction xs generalizing u f with
  | nil => exact ⟨u, 0, f, rfl, hr⟩
  | cons x xs ih =>
    obtain ⟨s', u₁, a, b, e1, e2, e3, _⟩ := runSpends_cons hr
    obtain ⟨v, g, g', e4, e5⟩ := ih e3
    exact ⟨v, _, g', by simp only [runSpends, e1, e2, e4]; rfl, e5⟩

theorem resolve_exists {u : Utxo} {ins : List TxIn}
    (h : ∀ i ∈ ins, ∃ e, lookup u i.prevout = some e) : ∃ prev, resolve u ins = some prev := by
  induction ins with
  | nil => exact ⟨[], rfl⟩
  | cons i rest ih =>
    obtain ⟨e, h1⟩ := h i (by simp)
    obtain ⟨es, h2⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨e :: es, by simp only [resolve, h1, h2]⟩

/-! ## One payment, moved up -/

/-- A payment that was accepted at height `h` on `u` is accepted at height `h + d` on `v`, if
`v` holds each of its coins with the same amount, lock and kind, at most `d` blocks younger. -/
theorem spend_moves {env : Env} {h d : Nat} {u v u' : Utxo} {s : Spend} {wits : List InputWitness}
    {fee : Nat} (ha : applySpend env h u s wits = some (u', fee))
    (hc : ∀ i ∈ s.inputs.1, ∀ e, lookup u i.prevout = some e → ∃ g, g ≤ e.createHeight + d ∧
      lookup v i.prevout = some ⟨e.output, g, e.isCoinbase⟩)
    (hf : ∀ n, lookup v ⟨txid env.hash (.spend s), n⟩ = none) :
    ∃ v' f, applySpend env (h + d) v s wits = some (v', f) := by
  obtain ⟨prev, hr, r, _⟩ := spend_accept ha
  have hr' := resolve_iff.mp hr
  obtain ⟨prev', hp⟩ : ∃ prev', resolve v s.inputs.1 = some prev' := by
    refine resolve_exists fun i hi => ?_
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hi
    have hlt : n < prev.length := by rw [hr'.1]; exact (List.getElem?_eq_some_iff.mp hn).1
    obtain ⟨g, _, h2⟩ := hc i hi _ (hr'.2 n i prev[n] hn (by simp))
    exact ⟨_, h2⟩
  have hp' := resolve_iff.mp hp
  have hlen : prev'.length = prev.length := hp'.1.trans hr'.1.symm
  have pair : ∀ (n : Nat) inp e, s.inputs.1[n]? = some inp → prev'[n]? = some e →
      ∃ e₀, prev[n]? = some e₀ ∧ e.output = e₀.output ∧ e.isCoinbase = e₀.isCoinbase ∧
        e.createHeight ≤ e₀.createHeight + d := by
    intro n inp e hi he
    have hlt : n < prev.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp he).1
    have h0 : prev[n]? = some prev[n] := by simp
    obtain ⟨g, h1, h2⟩ := hc inp (List.mem_of_getElem? hi) _ (hr'.2 n inp _ hi h0)
    have h3 := hp'.2 n inp e hi he
    rw [h2] at h3
    obtain rfl := Option.some.inj h3
    exact ⟨_, h0, rfl, rfl, h1⟩
  have hout : prev'.map (·.output) = prev.map (·.output) := by
    refine List.ext_getElem (by simp [hlen]) fun n h1 h2 => ?_
    simp only [List.length_map] at h1 h2
    have hi : n < s.inputs.1.length := by rw [← hp'.1]; exact h1
    obtain ⟨e₀, e1, e2, _⟩ := pair n s.inputs.1[n] prev'[n] (by simp) (by simp)
    rw [List.getElem?_eq_getElem h2] at e1
    simp only [List.getElem_map, e2, Option.some.inj e1]
  have hin : totalIn prev' = totalIn prev := by rw [← totalIn_eq, ← totalIn_eq, hout]
  refine ⟨_, fee, (spend_exact env (h + d) v s wits _ fee).mpr ⟨prev', ?_, rfl⟩⟩
  exact {
    witness_count := r.witness_count
    prev_count := hp'.1
    distinct_inputs := r.distinct_inputs
    max_in := by rw [hin]; exact r.max_in
    max_out := r.max_out
    conservation := by rw [hin]; exact r.conservation
    absolute_lock := Nat.le_trans r.absolute_lock (Nat.le_add_right _ _)
    one_burn := r.one_burn
    inputs := fun n inp e w hi he hw => by
      obtain ⟨e₀, e1, e2, e3, e4⟩ := pair n inp e hi he
      have q := r.inputs n inp e₀ w hi e1 hw
      exact {
        unspent := hp'.2 n inp e hi he
        relative_lock := by have := q.relative_lock; omega
        maturity := fun hcb => by have := q.maturity (e3 ▸ hcb); omega
        key_commitment := by rw [e2]; exact q.key_commitment
        signature := by have := q.signature; rw [hout, hin]; exact this }
    fresh := fun kv hk => by
      rw [lookup_removeSpent]
      split
      · rfl
      · have := hf kv.1.vout
        rw [← (mem_created hk).1] at this
        exact this }

/-! ## The step that puts one payment back -/

theorem mem_bases_of_hist {h : Nat} {bs : List BlockTxs} {p : Nat × Transaction}
    (hp : p ∈ histFrom h bs) : p.2.base ∈ basesOf bs := by
  rw [← histFrom_bases h]
  exact List.mem_map_of_mem (f := fun p => p.2.base) hp

theorem hist_ge {h : Nat} {bs : List BlockTxs} {p : Nat × Transaction}
    (hp : p ∈ histFrom h bs) : h ≤ p.1 ∧ p.1 < h + bs.length := by
  obtain ⟨m, b, h1, _, h3⟩ := mem_histFrom hp
  have := (List.getElem?_eq_some_iff.mp h1).1
  omega

theorem keep_iff {ok : Spend → Bool} {B : List BlockTxs} {t : Transaction} :
    keep ok B t = true ↔ ∃ s, t.base = .spend s ∧ ok s = true ∧ .spend s ∉ basesOf B := by
  unfold keep
  cases h : t.base with
  | coinbase c => simp
  | spend s => simp

/-- What was applied on `A` before the payment: `P`, the blocks `X` and the payments `pre`. -/
abbrev histA (P X : List BlockTxs) (pre : BlockTxs) : Hist :=
  histFrom 1 P ++ histFrom (1 + P.length) X ++ pre.map fun t => (1 + P.length + X.length, t)

/-- What was applied on `B` before the payment comes back. -/
abbrev histB (ok : Spend → Bool) (P B X : List BlockTxs) (pre : BlockTxs) : Hist :=
  histFrom 1 P ++ histFrom (1 + P.length) B ++
    histFrom (1 + P.length + B.length) (restored ok B (1 + P.length + B.length) X) ++
    (pre.filter (keep ok B)).map fun t => (1 + P.length + X.length + B.length, t)

theorem put_back {env : Env} {P A B X : List BlockTxs} {pre : BlockTxs} {ok : Spend → Bool}
    {a a' m : Utxo} {t : Transaction} {s : Spend} {fee : Nat}
    (closed : Closed env A ok) (old : OldMoney env A ok) (once : NoRival A B ok)
    (hX : ∀ b ∈ basesOf X, b ∈ basesOf A) (hpre : ∀ t ∈ pre, t.base ∈ basesOf A)
    (ht : .spend s ∈ basesOf A) (hb : t.base = .spend s) (hk : keep ok B t = true)
    (ia : Inv env (histA P X pre) a) (ua : Uniq env (histA P X pre) a)
    (ib : Inv env (histB ok P B X pre) m) (ub : Uniq env (histB ok P B X pre) m)
    (pb : Present env (histB ok P B X pre) m)
    (ha : applySpend env (1 + P.length + X.length) a s t.witness.1 = some (a', fee)) :
    (∃ m' f, applySpend env (1 + P.length + X.length + B.length) m s t.witness.1 = some (m', f)) ∨
      TxidCollision env ((histB ok P B X pre).map (·.2.base) ++ [.spend s]) := by
  obtain ⟨s₀, hs0, hok, hnB⟩ := keep_iff.mp hk
  rw [hb] at hs0; cases hs0
  have coins : ∀ i ∈ s.inputs.1, ∀ e, lookup a i.prevout = some e →
      ∃ g, g ≤ e.createHeight + B.length ∧
        lookup m i.prevout = some ⟨e.output, g, e.isCoinbase⟩ := by
    intro i hi e he
    have hop : i.prevout ∈ prevouts s := List.mem_map_of_mem hi
    -- Nothing that was applied on `A` before spends this coin.
    have freeA : ∀ q ∈ histA P X pre, i.prevout ∉ txSpent q.2.base := by
      intro q hq hsp
      have := ua.spent_gone _ (List.mem_flatMap.mpr ⟨q, hq, hsp⟩)
      rw [he] at this; cases this
    -- Nothing on the other side does.
    have freeB : ∀ q ∈ histB ok P B X pre, i.prevout ∉ txSpent q.2.base := by
      intro q hq hsp
      simp only [List.mem_append, List.mem_map, List.mem_filter] at hq
      rcases hq with ((hq | hq) | hq) | ⟨t', ⟨h1, h2⟩, rfl⟩
      · exact freeA q (by simp [hq]) hsp
      · have hq' := mem_bases_of_hist hq
        cases hqb : q.2.base with
        | coinbase c => rw [hqb] at hsp; simp [txSpent] at hsp
        | spend s' =>
          rw [hqb] at hsp hq'
          exact hnB (once s ht hok s' hq' _ hop hsp ▸ hq')
      · rcases mem_hist_restored hq with ⟨g, hg⟩ | ⟨_, q', h1, h2, _⟩
        · rw [hg] at hsp; simp [emptyCoinbase, txSpent] at hsp
        · exact freeA q' (by simp [h1]) (by rw [h2]; exact hsp)
      · exact freeA (1 + P.length + X.length, t') (by simp [h1]) hsp
    obtain ⟨p, hp, h1, h2, h3, h4⟩ := ia.origin _ (mem_of_lookup he)
    simp only at h1 h2 h3 h4
    -- A coin from `A` comes from a marked payment, which stands on the other side too.
    have fromA : p.2.base ∈ basesOf A → (keep ok B p.2 = true →
        (p.1 + B.length, p.2) ∈ histB ok P B X pre) → 1 + P.length ≤ p.1 →
        ∃ g, g ≤ e.createHeight + B.length ∧
          lookup m i.prevout = some ⟨e.output, g, e.isCoinbase⟩ := by
      intro hpA hmove hge
      cases hpb : p.2.base with
      | coinbase c =>
        rw [hpb] at h1 hpA
        exact absurd h1 (old s ht hok i hi c hpA)
      | spend s' =>
        rw [hpb] at h1 hpA
        have hok' := closed s ht hok i hi s' hpA h1
        by_cases hin : BaseTx.spend s' ∈ basesOf B
        · rw [← histFrom_bases (1 + P.length)] at hin
          obtain ⟨q, hq, hqb⟩ := List.mem_map.mp hin
          have hh := (hist_ge hq).2
          have := pb q (by simp [hq]) i.prevout e.output (by rw [hqb]; exact h1)
            (by rw [hqb, ← hpb]; exact h2) freeB
          refine ⟨q.1, by omega, ?_⟩
          rw [this, h4, hqb, hpb]
        · have hkp : keep ok B p.2 = true := keep_iff.mpr ⟨s', hpb, hok', hin⟩
          have := pb _ (hmove hkp) i.prevout e.output (by rw [hpb]; exact h1) h2 freeB
          exact ⟨p.1 + B.length, by omega, by rw [this, h4]⟩
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with (hp | hp) | ⟨t', h5, rfl⟩
    · have := pb p (by simp [hp]) i.prevout e.output h1 h2 freeB
      exact ⟨p.1, by omega, by rw [this, h4]⟩
    · refine fromA (hX _ (mem_bases_of_hist hp)) (fun hkp => ?_) (hist_ge hp).1
      have := hist_restored_of_mem (d := B.length) hp hkp
      simp [this]
    · refine fromA (hpre t' h5) (fun hkp => ?_) (by simp only; omega)
      simp [h5, hkp]
  have hnew : BaseTx.spend s ∉ (histB ok P B X pre).map (·.2.base) := by
    refine ub.spend_new fun i hi hn => ?_
    obtain ⟨n, hn'⟩ := Option.ne_none_iff_exists'.mp (spend_unspent ha i hi)
    obtain ⟨g, _, h2⟩ := coins i hi n hn'
    rw [hn] at h2; cases h2
  rcases fresh_or_collision ib hnew with hf | hc
  · exact .inl (spend_moves ha coins hf)
  · exact .inr hc

/-! ## All of them -/

theorem bases_restored {ok : Spend → Bool} {B xs ys : List BlockTxs} {h : Nat} {b : BaseTx}
    (hb : b ∈ basesOf (restored ok B h xs)) : b ∈ basesOf (restored ok B h (xs ++ ys)) := by
  induction xs generalizing h with
  | nil => simp [restored, basesOf] at hb
  | cons x xs ih =>
    have e : ∀ (c : BlockTxs) l, basesOf (c :: l) = c.map (·.base) ++ basesOf l := by
      intro c l; simp [basesOf]
    simp only [List.cons_append, restored, e, List.mem_append] at hb ⊢
    exact hb.imp id ih

/-- **Payments survive a rewrite.** `P ++ A` and `P ++ B` are two valid chains. Mark
payments of `A` such that every marked payment uses older coins or outputs of marked
payments, and none of them has a rival on `B`. Then blocks with exactly the marked
payments that `B` lacks, one for each block of `A` and in the same order, are valid
on top of `P ++ B`. -/
theorem restore {env : Env} {P A B : List BlockTxs} {uA uB : Utxo} {ok : Spend → Bool}
    (hA : connectChain rules env (P ++ A) = some uA)
    (hB : connectChain rules env (P ++ B) = some uB)
    (closed : Closed env A ok) (old : OldMoney env A ok) (once : NoRival A B ok)
    (hroom : P.length + B.length + A.length < 2 ^ 64) :
    (∃ u, connectChain rules env
        (P ++ B ++ restored ok B (1 + P.length + B.length) A) = some u) ∨
      TxidCollision env (basesOf (P ++ A) ++
        basesOf (P ++ B ++ restored ok B (1 + P.length + B.length) A)) := by
  refine Classical.byContradiction fun hno => ?_
  obtain ⟨hno1, hno2⟩ := not_or.mp hno
  refine hno1 ?_
  have key : ∀ X Y, A = X ++ Y → ∃ u, connectChain rules env
      (P ++ B ++ restored ok B (1 + P.length + B.length) X) = some u := by
    intro X
    induction hn : X.length generalizing X with
    | zero =>
      intro Y _
      obtain rfl := List.length_eq_zero_iff.mp hn
      exact ⟨uB, by simpa [restored] using hB⟩
    | succ n ih =>
      intro Y hXY
      have hne : X ≠ [] := by intro h; simp [h] at hn
      obtain ⟨X, b, rfl⟩ : ∃ X' b, X = X' ++ [b] :=
        ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
      obtain ⟨r, hr⟩ := ih X (by simpa using hn) (b :: Y) (by simpa using hXY)
      -- The block `b` on the lost branch.
      have hA' : connectChain rules env ((P ++ X) ++ (b :: Y)) = some uA := by
        rw [← hA, hXY]; simp
      obtain ⟨v, hv, hv'⟩ := connectFrom_split hA'
      obtain ⟨w, hw, _⟩ := connectFrom_split (xs := [b]) (ys := Y) (by simpa using hv')
      have hblk : connectBlock env (1 + (P ++ X).length) v b = some w := by
        simp only [connectFrom] at hw
        split at hw
        · simp at hw
        · next x hx => rw [← Option.some.inj hw, List.length_append]; exact hx
      obtain ⟨t₀, rest, c, mid, fees, rfl, hc0, _, _, hrun, _, _, _, _⟩ :=
        (block_exact env _ v _ w).mp hblk
      have ca := chain_inv _ _ hv
      have cr := chain_inv _ _ hr
      have pr := chain_present _ _ hr
      have bX : ∀ z ∈ basesOf X, z ∈ basesOf A := fun z hz => by
        rw [hXY, basesOf_append, basesOf_append]; simp [hz]
      have bb : ∀ t ∈ t₀ :: rest, t.base ∈ basesOf A := fun t ht => by
        rw [hXY]; exact mem_basesOf.mpr ⟨t, by simp at ht ⊢; rcases ht with h | h <;> simp [h], rfl⟩
      have hHA : histFrom 1 (P ++ X) = histFrom 1 P ++ histFrom (1 + P.length) X :=
        histFrom_append' ..
      have hHB : histFrom 1 (P ++ B ++ restored ok B (1 + P.length + B.length) X) =
          histFrom 1 P ++ histFrom (1 + P.length) B ++
            histFrom (1 + P.length + B.length) (restored ok B (1 + P.length + B.length) X) := by
        rw [histFrom_append', histFrom_append', List.length_append, Nat.add_assoc 1]
      have hk0 : keep ok B t₀ = false := by simp [keep, hc0]
      -- Every transaction at hand is in the two chains of the statement.
      have inA : ∀ pre suf, rest = pre ++ suf →
          ∀ z ∈ (histA P X pre).map (·.2.base), z ∈ basesOf (P ++ A) := by
        intro pre suf hps z hz
        simp only [List.map_append, histFrom_bases, List.map_map, List.mem_append,
          List.mem_map, Function.comp] at hz
        rw [basesOf_append, List.mem_append]
        rcases hz with (hz | hz) | ⟨t, ht, rfl⟩
        · exact .inl hz
        · exact .inr (bX z hz)
        · exact .inr (bb t (by simp [hps, ht]))
      have inB : ∀ pre suf, rest = pre ++ suf →
          ∀ z ∈ (histB ok P B X pre).map (·.2.base), z ∈ basesOf (P ++ A) ++
            basesOf (P ++ B ++ restored ok B (1 + P.length + B.length) A) := by
        intro pre suf hps z hz
        simp only [List.map_append, histFrom_bases, List.map_map, List.mem_append,
          List.mem_map, List.mem_filter, Function.comp, basesOf_append] at hz ⊢
        rcases hz with ((hz | hz) | hz) | ⟨t, ⟨ht, _⟩, rfl⟩
        · exact .inl (.inl hz)
        · exact .inr (.inl (.inr hz))
        · refine .inr (.inr ?_)
          have hXY' : A = X ++ ((t₀ :: rest) :: Y) := by rw [hXY]; simp
          rw [hXY']
          exact bases_restored hz
        · exact .inl (.inr (bb t (by simp [hps, ht])))
      have ua0 : Uniq env (histFrom 1 (P ++ X)) v := by
        refine ca.uniq.resolve_right fun h => hno2 (h.mono fun z hz => ?_)
        refine List.mem_append_left _ (inA [] rest rfl z ?_)
        rw [← histFrom_bases 1, hHA] at hz
        simpa using hz
      have ur0 : Uniq env (histFrom 1 (P ++ B ++
          restored ok B (1 + P.length + B.length) X)) r := by
        refine cr.uniq.resolve_right fun h => hno2 (h.mono fun z hz => ?_)
        refine inB [] rest rfl z ?_
        rw [← histFrom_bases 1, hHB] at hz
        simpa using hz
      have hlen : 1 + (P ++ X).length = 1 + P.length + X.length := by simp; omega
      rw [hlen] at hrun
      -- The payments of `b`, one after the other.
      have inner : ∀ pre suf, rest = pre ++ suf → ∃ m f,
          runSpends env (1 + P.length + X.length + B.length) r (pre.filter (keep ok B)) =
            some (m, f) := by
        intro pre
        induction hk : pre.length generalizing pre with
        | zero =>
          intro suf _
          obtain rfl := List.length_eq_zero_iff.mp hk
          exact ⟨r, 0, rfl⟩
        | succ k ihk =>
          intro suf hps
          have hne : pre ≠ [] := by intro h; simp [h] at hk
          obtain ⟨pre, t, rfl⟩ : ∃ p' t, pre = p' ++ [t] :=
            ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
          have hps' : rest = pre ++ (t :: suf) := by simpa using hps
          obtain ⟨m, f, hm⟩ := ihk pre (by simpa using hk) (t :: suf) hps'
          cases hkt : keep ok B t with
          | false => exact ⟨m, f, by simpa [List.filter_append, List.filter, hkt] using hm⟩
          | true =>
            rw [hps'] at hrun
            obtain ⟨a, g, g', e1, e2⟩ := runSpends_split hrun
            obtain ⟨s, a', fee, _, e3, e4, _, _⟩ := runSpends_cons e2
            obtain ⟨i1, _, i3⟩ := runSpends_inv ca.inv e1
            obtain ⟨j1, _, j3⟩ := runSpends_inv cr.inv hm
            have j4 := runSpends_present pr hm
            have i5 := (i3 ua0).resolve_right fun h => hno2 (h.mono fun z hz => by
              rw [hHA] at hz; exact List.mem_append_left _ (inA pre _ hps' z hz))
            have j5 := (j3 ur0).resolve_right fun h => hno2 (h.mono fun z hz => by
              rw [hHB] at hz; exact inB pre _ hps' z hz)
            rw [hHA] at i1 i5
            rw [hHB] at j1 j4 j5
            have htA : BaseTx.spend s ∈ basesOf A := e3 ▸ bb t (by simp [hps'])
            rcases put_back closed old once bX
              (fun t' ht' => bb t' (by simp [hps', ht'])) htA e3 hkt i1 i5 j1 j5 j4 e4 with
              ⟨m', f', h1⟩ | h1
            · obtain ⟨f'', h2⟩ := runSpends_snoc hm e3 h1
              exact ⟨m', f'', by simpa [List.filter_append, List.filter, hkt] using h2⟩
            · refine absurd (h1.mono fun z hz => ?_) hno2
              rcases List.mem_append.mp hz with hz | hz
              · exact inB pre _ hps' z hz
              · simp only [List.mem_singleton] at hz
                rw [hz, basesOf_append]
                simp [htA]
      obtain ⟨m, f, hm⟩ := inner rest [] (by simp)
      obtain ⟨_, _, j3⟩ := runSpends_inv cr.inv hm
      have j5 := (j3 ur0).resolve_right fun h => hno2 (h.mono fun z hz => by
        rw [hHB] at hz; exact inB rest [] (by simp) z hz)
      have hnd : (blockSpent (rest.filter (keep ok B))).Nodup := by
        have := j5.spent_nodup
        rw [List.flatMap_append, List.nodup_append] at this
        have h2 := this.2.1
        rw [List.flatMap_map] at h2
        exact h2
      have hh : 1 + P.length + X.length + B.length = 1 + P.length + B.length + X.length := by omega
      rw [hh] at hm
      have hXl : X.length < A.length := by rw [hXY]; simp
      refine ⟨m, ?_⟩
      rw [restored_append, ← List.append_assoc]
      refine connectFrom_append.mpr ⟨r, hr, ?_⟩
      have hl : 1 + (P ++ B ++ restored ok B (1 + P.length + B.length) X).length =
          1 + P.length + B.length + X.length := by simp [restored_length]; omega
      rw [hl, List.filter_cons, hk0]
      refine (block_exact env _ r _ m).mpr ⟨_, _, _, m, f, rfl, rfl, by omega, ?_, hm, hnd,
        by simp [totalOut], by simp [created, createdFrom, outputsOf],
        by simp [created, createdFrom, outputsOf]⟩
      exact toU64_val (by omega)
  exact key A [] (by simp)

/-- `restore` puts back every marked payment: it is on `B`, or in the restored block
that stands as many blocks above the tip of `B` as its old block stood above `P`. -/
theorem restored_has {ok : Spend → Bool} {A B : List BlockTxs} {h n : Nat} {b : BlockTxs}
    {t : Transaction} {s : Spend} (hb : A[n]? = some b) (ht : t ∈ b) (hs : t.base = .spend s)
    (hok : ok s = true) : .spend s ∈ basesOf B ∨
      ∃ b', (restored ok B h A)[n]? = some b' ∧ t ∈ b' := by
  by_cases hin : BaseTx.spend s ∈ basesOf B
  · exact .inl hin
  · right
    have hk : keep ok B t = true := keep_iff.mpr ⟨s, hs, hok, hin⟩
    induction A generalizing h n with
    | nil => simp at hb
    | cons x xs ih =>
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
        subst hb
        exact ⟨_, rfl, by simp [ht, hk]⟩
      | succ n => exact ih (h := h + 1) (by simpa using hb)

/-! ## Up to 720 blocks, all money is old -/

/-- A new coin waits 720 blocks. So on a lost branch of at most 720 blocks no payment can
use a coin that was mined on it. -/
theorem short_is_old {env : Env} {P A : List BlockTxs} {u : Utxo} (ok : Spend → Bool)
    (hA : connectChain rules env (P ++ A) = some u) (hs : A.length ≤ 720) :
    OldMoney env A ok ∨ TxidCollision env (basesOf (P ++ A)) := by
  by_cases hno : TxidCollision env (basesOf (P ++ A))
  · exact .inr hno
  refine .inl fun s hsA _ i hi c hc hid => hno ?_
  have up : ∀ b ∈ basesOf A, b ∈ basesOf (P ++ A) := fun b hb => by
    rw [basesOf_append]; exact List.mem_append_right _ hb
  have heights := (chain_inv _ _ hA).heights
  -- The height in a coinbase is the height of its block.
  have at_A : ∀ b ∈ basesOf A, ∃ n, n < A.length ∧ ∃ (bl : BlockTxs) (k : Nat) (t : Transaction),
      (P ++ A)[P.length + n]? = some bl ∧
      bl[k]? = some t ∧ t.base = b := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := mem_basesOf.mp hb
    obtain ⟨bl, h1, h2⟩ := List.mem_flatten.mp ht
    obtain ⟨n, hn⟩ := List.getElem?_of_mem h1
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h2
    refine ⟨n, (List.getElem?_eq_some_iff.mp hn).1, bl, k, t, ?_, hk, rfl⟩
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hn
  have cbh : ∀ (m : Nat) (bl : BlockTxs) (k : Nat) (t : Transaction), (P ++ A)[m]? = some bl →
      bl[k]? = some t → t.base = .coinbase c → c.blockHeight.1 = m + 1 := by
    intro m bl k t h1 h2 h3
    refine heights (m + 1, t) ?_ c h3
    have e : (P ++ A) = (P ++ A).take m ++ [bl] ++ (P ++ A).drop (m + 1) := by
      have hlt := (List.getElem?_eq_some_iff.mp h1)
      obtain ⟨hl, hg⟩ := hlt
      rw [← hg, List.take_append_getElem, List.take_append_drop]
    have hl := (List.getElem?_eq_some_iff.mp h1).1
    rw [e, histFrom_append', histFrom_append]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    refine List.mem_map.mpr ⟨t, List.mem_of_getElem? h2, ?_⟩
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hl), Nat.add_comm]
  obtain ⟨n, hn, bl, k, t, h1, h2, h3⟩ := at_A _ hsA
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hi
  obtain ⟨m, b', k', t', o, w, g1, g2, _, g4, _, _, g7, _⟩ :=
    input_provenance env _ u hA _ bl k t s h1 h2 h3 j i hj
  obtain ⟨n', _, bl', k'', t'', f1, f2, f3⟩ := at_A _ hc
  by_cases he : t'.base = .coinbase c
  · have a1 := cbh m b' k' t' g1 g2 he
    have a2 := cbh _ bl' k'' t'' f1 f2 f3
    have a3 := g7 ⟨c, he⟩
    omega
  · exact ⟨t'.base, mem_basesOf.mpr ⟨t', List.mem_flatten.mpr ⟨b', List.mem_of_getElem? g1,
      List.mem_of_getElem? g2⟩, rfl⟩, _, up _ hc, he, g4.trans hid⟩

/-- **A rewrite of at most 720 blocks**, about a day. A marked payment comes back if nobody
in its history since the split signed a rival that is on `B`. -/
theorem restore_short {env : Env} {P A B : List BlockTxs} {uA uB : Utxo} {ok : Spend → Bool}
    (hA : connectChain rules env (P ++ A) = some uA)
    (hB : connectChain rules env (P ++ B) = some uB)
    (closed : Closed env A ok) (once : NoRival A B ok) (hs : A.length ≤ 720)
    (hroom : P.length + B.length + A.length < 2 ^ 64) :
    (∃ u, connectChain rules env
        (P ++ B ++ restored ok B (1 + P.length + B.length) A) = some u) ∨
      TxidCollision env (basesOf (P ++ A) ++
        basesOf (P ++ B ++ restored ok B (1 + P.length + B.length) A)) := by
  rcases short_is_old ok hA hs with h | h
  · exact restore hA hB closed h once hroom
  · exact .inr (h.mono fun _ => List.mem_append_left _)

/-- **Nobody signed twice, nobody loses a payment.** If no coin is spent by two different
payments on the two branches, every payment of a lost branch of at most 720 blocks
comes back. -/
theorem restore_all {env : Env} {P A B : List BlockTxs} {uA uB : Utxo}
    (hA : connectChain rules env (P ++ A) = some uA)
    (hB : connectChain rules env (P ++ B) = some uB)
    (once : NoRival A B fun _ => true) (hs : A.length ≤ 720)
    (hroom : P.length + B.length + A.length < 2 ^ 64) :
    (∃ u, connectChain rules env
        (P ++ B ++ restored (fun _ => true) B (1 + P.length + B.length) A) = some u) ∨
      TxidCollision env (basesOf (P ++ A) ++
        basesOf (P ++ B ++ restored (fun _ => true) B (1 + P.length + B.length) A)) :=
  restore_short hA hB (fun _ _ _ _ _ _ _ _ => rfl) once hs hroom

/-! ## The conditions can be met, and the rival condition is needed -/

section Witness
open ConsensusRules.Spend.Vectors

/-- 720 blocks: `cbFirst`, which pays `keyA`, then empty coinbases. -/
def past : List BlockTxs := (matureChain 721).take 720

/-- `keyB` pays on what `txMature` paid it, at least one block later. -/
def txOnward : Transaction :=
  spendTx (mkSpend ⟨[input ⟨txid toyHash txMature.base, toU32 0⟩ 1], by simp [MAX_TX_INPUTS]⟩
    ⟨[pay keyA (amt 3000)], by simp [MAX_TX_OUTPUTS]⟩) [payTo keyB (amt 4000)] [keyB]

/-- The lost branch: a payment, and in the next block a payment that uses it. -/
def lost : List BlockTxs := [[emptyCoinbase 721, txMature], [emptyCoinbase 722, txOnward]]

/-- The branch that wins, three blocks without a payment. -/
def won : List BlockTxs := [[emptyCoinbase 721], [emptyCoinbase 722], [emptyCoinbase 723]]

/-- `keyA` signs the same coin away a second time, to itself. -/
def txRival : Transaction :=
  spendTx (sOne ⟨txid toyHash cbFirst.base, toU32 0⟩ (pay keyA (amt 4500))) [coinA] [keyA]

/-- Both branches are valid, and both payments stand in the restored blocks. -/
theorem restore_reached :
    (connectChain rules toyEnv (past ++ lost)).isSome = true ∧
    (connectChain rules toyEnv (past ++ won)).isSome = true ∧
    restored (fun _ => true) won 724 lost =
      [[emptyCoinbase 724, txMature], [emptyCoinbase 725, txOnward]] ∧
    (connectChain rules toyEnv (past ++ won ++ restored (fun _ => true) won 724 lost)).isSome =
      true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- With a rival on the winning branch neither payment comes back: the first lost its coin,
and the second falls with it, although `keyB` signed once. -/
theorem rival_takes_both :
    (connectChain rules toyEnv (past ++ [[emptyCoinbase 721, txRival]])).isSome = true ∧
    (connectChain rules toyEnv
      (past ++ [[emptyCoinbase 721, txRival], [emptyCoinbase 722, txMature]])).isSome = false ∧
    (connectChain rules toyEnv
      (past ++ [[emptyCoinbase 721, txRival], [emptyCoinbase 722, txOnward]])).isSome = false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Witness

end ConsensusRules.Rewrite
