import Collatz.Community.Ledger.ArithmeticOpening
import Collatz.Community.Ledger.OldStartPermanentMass
import Collatz.Ledger.ShortcutDrift

/-! # Bridge: ArithmeticOpening (`dimityA`) and OldStartPermanentMass (`P∞`)

fabianfranz's `ArithmeticOpening` defines the depth-zero opening `dimityA k j` (fee `dimityFee`,
survivors `DimityAlive`). Its fee is literally `OldStartPermanentMass.fee`, its map
`TaoDensity.T` is literally `shortcutStep`, and `DimityAlive j m` has the same first clause
(`m ≤ T^t m` for `t ≤ j`) as `Alive0`. Only that clause, monotonicity in `j`
(`dimity_later`) and `Permanent m → DimityAlive j m` are used, so the domination and limit of
`OldStartPermanentMass` transfer verbatim:

* `dimityA_le_dom` / `dimityA_bounded`: domination by the summable `dom` (uniform in `k ≤ j`).
* `dimityA_tendsto`: `dimityA k (j k) → P∞` whenever `k ≤ j k`; `dimityA_diag_tendsto`.
* `dimity_loss_summable`: `Σ_k (dimityA k k - dimityA k (k+2)) < ∞`.
* Converse: `noPermanent_of_collatz` (official Collatz ⇒ no permanent old start), hence
  `dimityA_diag_tendsto_zero_of_collatz` and the equivalence
  `dimity_small_iff_open_steps`:
  `(∀ ε > 0, ∀ K, ∃ k ≥ K, dimityA k k ≤ ε) ↔ NoNontrivialCycle ∧ NoDivergentOrbit`
  (forward direction is fabianfranz's `dimity_absolute`). -/

namespace CollatzConjecture.ArithmeticOpeningBridge

open Finset Filter Topology
open CollatzConjecture.Ceiling.ArithmeticOpening CollatzConjecture.OldStartPermanentMass
open scoped Classical

theorem T_eq_shortcut : CollatzConjecture.TaoDensity.T = shortcutStep := rfl

theorem dimityFee_eq_fee (m : ℕ) : dimityFee m = fee m := rfl

theorem permanent_dimityAlive {m : ℕ} (h : Permanent m) (j : ℕ) : DimityAlive j m := by
  refine ⟨fun t _ => ?_, fun _ _ _ t _ => ?_⟩ <;> rw [T_eq_shortcut] <;> exact h t

theorem dimityAlive_le {m j t : ℕ} (a : DimityAlive j m) (ht : t ≤ j) : m ≤ shortcutStep^[t] m := by
  have := a.1 t ht
  rwa [T_eq_shortcut] at this

theorem not_dimityAlive {m s j : ℕ} (hs : shortcutStep^[s] m < m) (h : s ≤ j) : ¬ DimityAlive j m :=
  fun a => absurd (dimityAlive_le a h) (not_le.mpr hs)

theorem dimityAlive_anti {j j' m : ℕ} (h : j ≤ j') (a : DimityAlive j' m) : DimityAlive j m :=
  dimity_later h a

theorem dimityA_eq_sum (k j : ℕ) :
    dimityA k j = ∑ m ∈ range (2 ^ k), if m % 4 = 3 ∧ DimityAlive j m then fee m else 0 := by
  have e : dimityA k j = ∑ m ∈ dimitySet k j, dimityFee m := rfl
  have e2 : dimitySet k j = (range (2 ^ k)).filter (fun m => m % 4 = 3 ∧ DimityAlive j m) := rfl
  rw [e, e2, sum_filter]
  rfl

theorem dom_eq_fee_dimity {m k j : ℕ} (hm : 0 < m) (hk : m < 2 ^ k) (hj : k ≤ j)
    (a : DimityAlive j m) : dom m = fee m := by
  have : Nat.log 2 m < k := Nat.log_lt_of_lt_pow (by omega) hk
  have hd : dom m = if m ≤ shortcutStep^[Nat.log 2 m + 1] m then fee m else 0 := rfl
  rw [hd, if_pos (dimityAlive_le a (by omega))]

/-- **Domination.** Each survivor's fee is its `dom` value. -/
theorem dimityA_le_dom (k j : ℕ) (hj : k ≤ j) : dimityA k j ≤ ∑ m ∈ range (2 ^ k), dom m := by
  rw [dimityA_eq_sum]
  apply sum_le_sum
  intro m hm
  split_ifs with h
  · rw [dom_eq_fee_dimity (by omega) (mem_range.mp hm) hj h.2]
  · exact dom_nonneg m

/-- **Domination, uniform.** `dimityA k j ≤ Σ' dom < ∞` for all `k ≤ j`. -/
theorem dimityA_bounded (k j : ℕ) (hj : k ≤ j) : dimityA k j ≤ ∑' m, dom m :=
  (dimityA_le_dom k j hj).trans (dom_summable.sum_le_tsum _ (fun m _ => dom_nonneg m))

/-- **Limit.** For horizons `j k ≥ k`, `dimityA k (j k) → P∞`. -/
theorem dimityA_tendsto (j : ℕ → ℕ) (hj : ∀ k, k ≤ j k) :
    Tendsto (fun k => dimityA k (j k)) atTop (𝓝 Pinf) := by
  have e : ∀ k, dimityA k (j k) =
      ∑' m, if m < 2 ^ k then (if m % 4 = 3 ∧ DimityAlive (j k) m then fee m else 0) else 0 := by
    intro k
    rw [dimityA_eq_sum, tsum_eq_sum (s := range (2 ^ k))]
    · apply sum_congr rfl
      intro m hm
      rw [if_pos (mem_range.mp hm)]
    · intro m hm
      rw [if_neg (fun h => hm (mem_range.mpr h))]
  simp only [e]
  have hP : Pinf = ∑' m, pterm m := rfl
  rw [hP]
  apply tendsto_tsum_of_dominated_convergence dom_summable
  · intro m
    apply tendsto_const_nhds.congr'
    have hpt : pterm m = if m % 4 = 3 ∧ Permanent m then fee m else 0 := rfl
    by_cases hp : Permanent m
    · filter_upwards [eventually_ge_atTop m] with k hk
      have : m < 2 ^ k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hk)
      simp only [hpt, if_pos this, permanent_dimityAlive hp, hp, and_true]
    · obtain ⟨s, hs⟩ : ∃ s, shortcutStep^[s] m < m := by
        by_contra h
        push_neg at h
        exact hp h
      filter_upwards [eventually_ge_atTop s] with k hk
      have na := not_dimityAlive hs (hk.trans (hj k))
      simp only [hpt, hp, na, and_false, if_false, ite_self]
  · refine Eventually.of_forall fun k m => ?_
    rw [Real.norm_eq_abs]
    split_ifs with h1 h2
    · rw [abs_of_nonneg (fee_nonneg m)]
      rw [dom_eq_fee_dimity (by omega) h1 (hj k) h2.2]
    · simpa using dom_nonneg m
    · simpa using dom_nonneg m

theorem dimityA_diag_tendsto : Tendsto (fun k => dimityA k k) atTop (𝓝 Pinf) :=
  dimityA_tendsto id (fun _ => le_rfl)

/-! ## Loss summability -/

noncomputable def dimityLoss (k m : ℕ) : ℝ :=
  if m < 2 ^ k ∧ m % 4 = 3 ∧ DimityAlive k m ∧ ¬ DimityAlive (k + 2) m then fee m else 0

theorem dimityLoss_nonneg (k m : ℕ) : 0 ≤ dimityLoss k m := by
  have e : dimityLoss k m =
      if m < 2 ^ k ∧ m % 4 = 3 ∧ DimityAlive k m ∧ ¬ DimityAlive (k + 2) m then fee m else 0 := rfl
  rw [e]; split_ifs
  · exact fee_nonneg m
  · exact le_rfl

theorem dimity_loss_eq (k : ℕ) :
    dimityA k k - dimityA k (k + 2) = ∑ m ∈ range (2 ^ k), dimityLoss k m := by
  rw [dimityA_eq_sum, dimityA_eq_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  have hm' := mem_range.mp hm
  have e : dimityLoss k m =
      if m < 2 ^ k ∧ m % 4 = 3 ∧ DimityAlive k m ∧ ¬ DimityAlive (k + 2) m then fee m else 0 := rfl
  rw [e]
  by_cases h4 : m % 4 = 3 <;> by_cases a : DimityAlive k m <;> by_cases b : DimityAlive (k + 2) m <;>
    simp [h4, a, b, hm']
  exact absurd (dimityAlive_anti (by omega) b) a

theorem dimity_loss_nonneg (k : ℕ) : 0 ≤ dimityA k k - dimityA k (k + 2) := by
  rw [dimity_loss_eq]
  exact sum_nonneg fun m _ => dimityLoss_nonneg k m

theorem dimity_loss_card_le_two (m K : ℕ) :
    ((range K).filter fun k => m < 2 ^ k ∧ m % 4 = 3 ∧ DimityAlive k m ∧
      ¬ DimityAlive (k + 2) m).card ≤ 2 := by
  set S := (range K).filter fun k => m < 2 ^ k ∧ m % 4 = 3 ∧ DimityAlive k m ∧ ¬ DimityAlive (k + 2) m
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · have hsub : S ⊆ {S.min' h, S.min' h + 1} := by
      intro k hk
      have h0 := S.min'_le k hk
      have hk0 := (mem_filter.mp (S.min'_mem h)).2
      have hk' := (mem_filter.mp hk).2
      rw [mem_insert, mem_singleton]
      by_contra hne
      push_neg at hne
      exact hk0.2.2.2 (dimityAlive_anti (by omega) hk'.2.2.1)
    exact (card_le_card hsub).trans (card_le_two)

theorem dimity_loss_column (m K : ℕ) : ∑ k ∈ range K, dimityLoss k m ≤ 2 * dom m := by
  set S := (range K).filter fun k => m < 2 ^ k ∧ m % 4 = 3 ∧ DimityAlive k m ∧ ¬ DimityAlive (k + 2) m
  have e : ∑ k ∈ range K, dimityLoss k m = ∑ _k ∈ S, fee m := by
    rw [sum_filter]; rfl
  rw [e, sum_const, nsmul_eq_mul]
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simpa using dom_nonneg m
  · obtain ⟨k, hk⟩ := h
    have hk' := (mem_filter.mp hk).2
    rw [dom_eq_fee_dimity (by omega) hk'.1 le_rfl hk'.2.2.1]
    have c : ((S.card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast dimity_loss_card_le_two m K
    nlinarith [fee_nonneg m]

/-- **Loss summability** for the hosted opening. -/
theorem dimity_loss_summable : Summable fun k => dimityA k k - dimityA k (k + 2) := by
  refine summable_of_sum_range_le dimity_loss_nonneg (c := 2 * ∑' m, dom m) fun K => ?_
  have e : ∀ k ∈ range K, dimityA k k - dimityA k (k + 2) =
      ∑ m ∈ range (2 ^ K), dimityLoss k m := by
    intro k hk
    rw [dimity_loss_eq]
    apply sum_subset (range_mono (Nat.pow_le_pow_right (by norm_num) (mem_range.mp hk).le))
    intro m _ hm
    have e : dimityLoss k m =
        if m < 2 ^ k ∧ m % 4 = 3 ∧ DimityAlive k m ∧ ¬ DimityAlive (k + 2) m then fee m else 0 := rfl
    rw [e, if_neg (fun h => hm (mem_range.mpr h.1))]
  rw [sum_congr rfl e, sum_comm]
  calc ∑ m ∈ range (2 ^ K), ∑ k ∈ range K, dimityLoss k m
      ≤ ∑ m ∈ range (2 ^ K), 2 * dom m := sum_le_sum fun m _ => dimity_loss_column m K
    _ = 2 * ∑ m ∈ range (2 ^ K), dom m := by rw [mul_sum]
    _ ≤ 2 * ∑' m, dom m := by
        have := dom_summable.sum_le_tsum (range (2 ^ K)) (fun m _ => dom_nonneg m)
        linarith

/-! ## Converse: Collatz ⇒ the opening vanishes -/

/-- The official statement leaves no permanent old start. -/
theorem noPermanent_of_collatz (h : ∀ n : ℕ, n > 0 → ∃ i, collatzStep^[i] n = 1) :
    ∀ m, m % 4 = 3 → ¬ Permanent m := by
  intro m h4 hp
  obtain ⟨i, hi⟩ := h m (by omega)
  have h2 : collatzStep^[i + 2] m = 2 := by
    rw [show i + 2 = (i + 1) + 1 from rfl, Function.iterate_succ_apply', Function.iterate_succ_apply',
      hi]
    decide
  obtain ⟨s, hs⟩ := exists_shortcutIterate_eq_collatzIterate_of_mod_three_ne_one
    (n := m) (i := i + 2) (by rw [h2]; decide)
  have := hp s
  omega

theorem Pinf_zero_of_collatz (h : ∀ n : ℕ, n > 0 → ∃ i, collatzStep^[i] n = 1) : Pinf = 0 :=
  Pinf_zero_iff_no_permanent.mpr (noPermanent_of_collatz h)

/-- **Converse.** Collatz forces the hosted diagonal opening to tend to zero. -/
theorem dimityA_diag_tendsto_zero_of_collatz (h : ∀ n : ℕ, n > 0 → ∃ i, collatzStep^[i] n = 1) :
    Tendsto (fun k => dimityA k k) atTop (𝓝 0) := by
  have := dimityA_diag_tendsto
  rwa [Pinf_zero_of_collatz h] at this

/-- The diagonal opening converges to `P∞`, so it tends to zero iff `P∞ = 0`. -/
theorem dimityA_diag_tendsto_zero_iff : Tendsto (fun k => dimityA k k) atTop (𝓝 0) ↔ Pinf = 0 :=
  ⟨fun t => tendsto_nhds_unique dimityA_diag_tendsto t,
    fun h => by have := dimityA_diag_tendsto; rwa [h] at this⟩

/-- **Equivalence.** Small diagonal openings at arbitrarily late `k` ⇔ both open steps.
Forward: `dimity_absolute` (fabianfranz). Backward: `noPermanent_of_collatz` and the limit. -/
theorem dimity_small_iff_open_steps :
    (∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k ≥ K, dimityA k k ≤ ε) ↔
      NoNontrivialCycle ∧ NoDivergentOrbit := by
  constructor
  · exact dimity_absolute
  · intro ⟨hc, hd⟩ ε hε K
    have t := dimityA_diag_tendsto_zero_of_collatz (collatz_of_open_steps hc hd)
    obtain ⟨K', hK'⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds hε))
    exact ⟨max K K', le_max_left _ _, (hK' _ (le_max_right _ _)).le⟩

end CollatzConjecture.ArithmeticOpeningBridge
