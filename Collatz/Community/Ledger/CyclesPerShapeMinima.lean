import Collatz.Community.Ledger.PassageCount

/-! # Few cycles per shape

A shortcut cycle (`T x = x/2` or `(3x+1)/2`) of *shape* `(S, K)` has a minimum `m` with
`T^[S] m = m` and `K = odds S m` odd steps in one lap. With `Λ = S log 2 - K log 3`:

* `two_pow_mul_pow_le`: `2^S · m^K ≤ (3m+1)^K` (from the landed `PassageCount.fee_numerator`
  and the lower bound `pathWeight ≥ (3m/(3m+1))^K` along a lap that stays `≥ m`);
* `min_le_of_cycle`: if `Λ > 0` then `m ≤ K/(3Λ)` (Eliahou's bound, shortcut form);
* `cycleMin_card_le`: hence a shape `(S, K)` with `Λ > 0` carries at most `⌊K/(3Λ)⌋₊` cycles
  (counted by their minima). This implies the per-shape bound `(K+1)(⌊K/(3Λ)⌋₊+1)` of
  notes/swarm/cycles.md L5.2 (`cycleMin_card_le_classes`).
-/

namespace CollatzConjecture.CyclesPerShape

open Finset CollatzConjecture.Ceiling CollatzConjecture.TaoDensity
  CollatzConjecture.NeighbourSlopeWalk CollatzConjecture.Ceiling.IntegerEntryTrace
  CollatzConjecture.Ceiling.IntegerTritTrace

/-- `m` is the minimum of a shortcut cycle of shape `(S, K)`. -/
def IsCycleMin (S K m : ℕ) : Prop :=
  0 < m ∧ 0 < S ∧ T^[S] m = m ∧ odds S m = K ∧ ∀ i, m ≤ T^[i] m

theorem factor_ge {m x : ℕ} (hm : 0 < m) (hx : m ≤ x) :
    ((3 * m : ℝ) / (3 * m + 1)) ^ (x % 2) ≤ factor x := by
  unfold factor
  split_ifs with ho
  · rw [Nat.odd_iff.mp ho, pow_one]
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hxR : (m : ℝ) ≤ x := by exact_mod_cast hx
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [Nat.not_odd_iff_even.mp ho |> Nat.even_iff.mp, pow_zero]

theorem weight_ge {m : ℕ} (hm : 0 < m) (t : ℕ) : ∀ x, (∀ i < t, m ≤ T^[i] x) →
    ((3 * m : ℝ) / (3 * m + 1)) ^ odds t x ≤ pathWeight x t := by
  induction t with
  | zero => intro x _; simp [pathWeight, odds]
  | succ t ih =>
    intro x hx
    rw [pathWeight, odds_succ', pow_add]
    have h0 := hx 0 (by omega)
    simp only [Function.iterate_zero, id] at h0
    have h1 := ih (T x) (fun i hi => by
      have := hx (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    apply mul_le_mul (factor_ge hm h0) h1 (by positivity)
    unfold factor; split_ifs <;> positivity

theorem two_pow_mul_pow_le {S K m : ℕ} (h : IsCycleMin S K m) :
    2 ^ S * m ^ K ≤ (3 * m + 1) ^ K := by
  obtain ⟨hm, -, hc, hK, hmin⟩ := h
  have hw := weight_ge hm S m (fun i _ => hmin i)
  have hf := PassageCount.fee_numerator m S
  rw [hc, hK] at hf
  rw [hK] at hw
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- w · 2^S = 3^K
  have hf' : pathWeight m S * 2 ^ S = 3 ^ K := by
    have := hf; field_simp at this; nlinarith [this]
  have key : ((3 * m : ℝ) / (3 * m + 1)) ^ K * 2 ^ S ≤ 3 ^ K := by
    rw [← hf']; exact mul_le_mul_of_nonneg_right hw (by positivity)
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_pow] at key
  have : (3 : ℝ) ^ K * ((m : ℝ) ^ K * 2 ^ S) ≤ 3 ^ K * ((3 * m + 1) ^ K) := by
    nlinarith
  have := le_of_mul_le_mul_left this (by positivity)
  exact_mod_cast (by linarith : (2 : ℝ) ^ S * (m : ℝ) ^ K ≤ (3 * m + 1) ^ K)

/-- **Eliahou's bound, shortcut form.** -/
theorem min_le_of_cycle {S K m : ℕ} (h : IsCycleMin S K m)
    (hΛ : 0 < (S : ℝ) * Real.log 2 - K * Real.log 3) :
    (m : ℝ) ≤ K / (3 * (S * Real.log 2 - K * Real.log 3)) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h.1
  have hp := two_pow_mul_pow_le h
  have hpR : (2 : ℝ) ^ S * (m : ℝ) ^ K ≤ (3 * m + 1) ^ K := by exact_mod_cast hp
  have hlog := Real.log_le_log (by positivity) hpR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  -- log(3m+1) - log(3m) ≤ 1/(3m)
  have hq : Real.log (3 * m + 1) - Real.log (3 * m) ≤ 1 / (3 * m) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (3 * m + 1) / (3 * m) by positivity)
    have e : (3 * (m : ℝ) + 1) / (3 * m) - 1 = 1 / (3 * m) := by field_simp; ring
    linarith
  have h3m : Real.log (3 * m) = Real.log 3 + Real.log m :=
    Real.log_mul (by norm_num) hm.ne'
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hΛle : (S : ℝ) * Real.log 2 - K * Real.log 3 ≤ K * (1 / (3 * m)) := by
    have := mul_le_mul_of_nonneg_left hq hK0
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  have : (S * Real.log 2 - K * Real.log 3) * (3 * m) ≤ K := by
    have := mul_le_mul_of_nonneg_right hΛle (by positivity : (0 : ℝ) ≤ 3 * m)
    rwa [mul_assoc, one_div, inv_mul_cancel₀ (by positivity), mul_one] at this
  nlinarith

/-- **At most `⌊K/(3Λ)⌋₊` cycles per shape `(S, K)`.** -/
theorem cycleMin_card_le {S K : ℕ} (hΛ : 0 < (S : ℝ) * Real.log 2 - K * Real.log 3)
    (F : Finset ℕ) (hF : ∀ m ∈ F, IsCycleMin S K m) :
    F.card ≤ ⌊(K : ℝ) / (3 * (S * Real.log 2 - K * Real.log 3))⌋₊ := by
  have hsub : F ⊆ Icc 1 ⌊(K : ℝ) / (3 * (S * Real.log 2 - K * Real.log 3))⌋₊ := by
    intro m hm
    rw [mem_Icc]
    exact ⟨(hF m hm).1, Nat.le_floor (min_le_of_cycle (hF m hm) hΛ)⟩
  simpa using card_le_card hsub

theorem cycleMin_finite {S K : ℕ} (hΛ : 0 < (S : ℝ) * Real.log 2 - K * Real.log 3) :
    {m | IsCycleMin S K m}.Finite ∧
      {m | IsCycleMin S K m}.ncard ≤ ⌊(K : ℝ) / (3 * (S * Real.log 2 - K * Real.log 3))⌋₊ := by
  have hsub : {m | IsCycleMin S K m} ⊆
      ↑(Icc 1 ⌊(K : ℝ) / (3 * (S * Real.log 2 - K * Real.log 3))⌋₊) := by
    intro m hm
    simp only [coe_Icc, Set.mem_Icc]
    exact ⟨hm.1, Nat.le_floor (min_le_of_cycle hm hΛ)⟩
  refine ⟨(Icc _ _).finite_toSet.subset hsub, ?_⟩
  calc _ ≤ (↑(Icc 1 ⌊(K : ℝ) / (3 * (S * Real.log 2 - K * Real.log 3))⌋₊) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Icc _ _).finite_toSet
    _ = _ := by rw [Set.ncard_coe_finset]; simp

/-- The per-shape bound of cycles.md L5.2, `(K+1)(⌊K/(3Λ)⌋₊+1)`. -/
theorem cycleMin_card_le_classes {S K : ℕ} (hΛ : 0 < (S : ℝ) * Real.log 2 - K * Real.log 3)
    (F : Finset ℕ) (hF : ∀ m ∈ F, IsCycleMin S K m) :
    F.card ≤ (K + 1) * (⌊(K : ℝ) / (3 * (S * Real.log 2 - K * Real.log 3))⌋₊ + 1) :=
  (cycleMin_card_le hΛ F hF).trans (by nlinarith)

#print axioms cycleMin_card_le
#print axioms cycleMin_finite
#print axioms cycleMin_card_le_classes

end CollatzConjecture.CyclesPerShape
