import Mathlib

/-!
# Decay forms: `B/N² → 0 ⟺ M/N → 0`, `L^p` equivalence, single-atom countermodel
(n-f295112da2)

* `sq_iff`: if `M² ≤ B ≤ 2NM` (with `N > 0`, `M ≥ 0`), then along any sequence
  `B/N² → 0 ⟺ M/N → 0`.
* `lp_iff`: if `M^p ≤ S ≤ M^(p-1) N` with `p ≥ 2`, then `S/N^p → 0 ⟺ M/N → 0`.
  `le_sum_pow` and `sum_pow_le` give these bounds for a finite family with maximum `M`
  and total `∑ x ≤ N`.
* `atom_sum`, `atom_mean`, `atom_at_zero`: the single-atom array (one entry `δN`, the
  other `R-1` entries `0`) has mean `δ/R → 0` while its maximum stays `δN`.
No decay claim is made.
-/

namespace DecayFormEquivalence

open Filter Topology Finset

theorem tendsto_zero_of_pow (x : ℕ → ℝ) (k : ℕ) (hk : k ≠ 0) (hx : ∀ j, 0 ≤ x j)
    (h : Tendsto (fun j => x j ^ k) atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  have h2 := h.rpow_const (p := (k : ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hk))] at h2
  refine h2.congr (fun j => ?_)
  exact Real.pow_rpow_inv_natCast (hx j) hk

theorem sq_iff (M B N : ℕ → ℝ) (hN : ∀ j, 0 < N j) (hM : ∀ j, 0 ≤ M j)
    (h1 : ∀ j, M j ^ 2 ≤ B j) (h2 : ∀ j, B j ≤ 2 * N j * M j) :
    Tendsto (fun j => B j / N j ^ 2) atTop (𝓝 0) ↔
      Tendsto (fun j => M j / N j) atTop (𝓝 0) := by
  constructor
  · intro h
    apply tendsto_zero_of_pow _ 2 (by norm_num) (fun j => div_nonneg (hM j) (hN j).le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun j => by positivity) (fun j => ?_)
    have hp : 0 < N j ^ 2 := by have := hN j; positivity
    show (M j / N j) ^ 2 ≤ B j / N j ^ 2
    rw [div_pow]
    exact div_le_div_of_nonneg_right (h1 j) hp.le
  · intro h
    have hu : Tendsto (fun j => 2 * (M j / N j)) atTop (𝓝 0) := by
      simpa using h.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun j => ?_) (fun j => ?_)
    · have hp : 0 < N j ^ 2 := by have := hN j; positivity
      have : 0 ≤ B j := le_trans (by positivity) (h1 j)
      exact div_nonneg this hp.le
    · have hp : 0 < N j ^ 2 := by have := hN j; positivity
      have e : 2 * (M j / N j) * N j ^ 2 = 2 * N j * M j := by
        have hn : N j ≠ 0 := (hN j).ne'
        rw [pow_two, ← mul_assoc, mul_assoc 2, div_mul_cancel₀ _ hn]
        ring
      show B j / N j ^ 2 ≤ 2 * (M j / N j)
      rw [div_le_iff₀ hp, e]
      exact h2 j

theorem lp_iff (M S N : ℕ → ℝ) (p : ℕ) (hp : 2 ≤ p) (hN : ∀ j, 0 < N j)
    (hM : ∀ j, 0 ≤ M j) (h1 : ∀ j, M j ^ p ≤ S j) (h2 : ∀ j, S j ≤ M j ^ (p - 1) * N j) :
    Tendsto (fun j => S j / N j ^ p) atTop (𝓝 0) ↔
      Tendsto (fun j => M j / N j) atTop (𝓝 0) := by
  constructor
  · intro h
    apply tendsto_zero_of_pow _ p (by omega) (fun j => div_nonneg (hM j) (hN j).le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun j => ?_) (fun j => ?_)
    · have := div_nonneg (hM j) (hN j).le
      exact pow_nonneg this p
    · have hpp : 0 < N j ^ p := pow_pos (hN j) p
      show (M j / N j) ^ p ≤ S j / N j ^ p
      rw [div_pow]
      exact div_le_div_of_nonneg_right (h1 j) hpp.le
  · intro h
    have hu : Tendsto (fun j => (M j / N j) ^ (p - 1)) atTop (𝓝 0) := by
      have := h.pow (p - 1)
      rwa [zero_pow (by omega)] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun j => ?_) (fun j => ?_)
    · have hpp : 0 < N j ^ p := pow_pos (hN j) p
      exact div_nonneg (le_trans (pow_nonneg (hM j) p) (h1 j)) hpp.le
    · have hpp : 0 < N j ^ p := pow_pos (hN j) p
      have hn : N j ≠ 0 := (hN j).ne'
      have hNp : N j ^ p = N j ^ (p - 1) * N j := by
        rw [← pow_succ]; congr 1; omega
      have e : (M j / N j) ^ (p - 1) * N j ^ p = M j ^ (p - 1) * N j := by
        rw [hNp, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hn]
      show S j / N j ^ p ≤ (M j / N j) ^ (p - 1)
      rw [div_le_iff₀ hpp, e]
      exact h2 j

theorem sum_pow_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (M : ℝ) (p : ℕ) (hp : 1 ≤ p)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (hM : ∀ i ∈ s, x i ≤ M) :
    ∑ i ∈ s, x i ^ p ≤ M ^ (p - 1) * ∑ i ∈ s, x i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have e : x i ^ p = x i ^ (p - 1) * x i := by
    rw [← pow_succ]; congr 1; omega
  rw [e]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i hi) (hM i hi) _) (h0 i hi)

theorem le_sum_pow {ι : Type*} (s : Finset ι) (x : ι → ℝ) (p : ℕ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (i0 : ι) (hi0 : i0 ∈ s) :
    x i0 ^ p ≤ ∑ i ∈ s, x i ^ p :=
  Finset.single_le_sum (f := fun i => x i ^ p) (fun i hi => pow_nonneg (h0 i hi) p) hi0

/-- The single-atom array: entry `δ N` at index `0`, all other entries `0`. -/
noncomputable def atom (δ N : ℝ) (R : ℕ) : Fin R → ℝ := fun i => if i.val = 0 then δ * N else 0

theorem atom_at_zero (δ N : ℝ) (R : ℕ) (hR : 0 < R) : atom δ N R ⟨0, hR⟩ = δ * N := by
  simp [atom]

theorem atom_sum (δ N : ℝ) (R : ℕ) (hR : 0 < R) : ∑ i, atom δ N R i = δ * N := by
  rw [Finset.sum_eq_single ⟨0, hR⟩]
  · simp [atom]
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [atom, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem atom_mean (δ N : ℝ) (R : ℕ) (hR : 0 < R) (hN : N ≠ 0) :
    (∑ i, atom δ N R i) / (R * N) = δ / R := by
  rw [atom_sum δ N R hR, mul_comm (R : ℝ) N, ← div_div, mul_div_cancel_right₀ δ hN]

theorem atom_mean_tendsto (δ : ℝ) : Tendsto (fun R : ℕ => δ / R) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat δ

end DecayFormEquivalence
