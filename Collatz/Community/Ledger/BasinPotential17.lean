import Mathlib

/-!
# Basin potential in the 3x+17 world: segment lemma and finite core

Staged slice of part `lean-093f8ecec4a6`.  With `z = -x - 17`, the map
`T x = x/2` (x even), `(3x+17)/2` (x odd) becomes
`Tz z = 3z/2` (z even), `(z-17)/2` (z odd), the target `x = -206`
becomes `z = 189`, and the potential `B = 2τ - 3m` is the sum of
`cost z = -1` (z even) / `+2` (z odd) along the orbit.

This file lands: the conjugacy, nonpositive invariance, the
above-200 segment lemma (any segment starting above 200 and first
returning to `≤ 200` at a positive value has cost `≥ 1`, via the
weight `37/25`), the entry window `[92, 200]`, and the finite
staying-inside core.  Assembly of the full bound (excursion
iteration against the finite core) remains open; see the part
hand-off.  No claim about Collatz itself is made here.
-/

namespace BasinPotential17

/-- The 3x+17 shortcut map on integers. -/
def Tx (x : ℤ) : ℤ := if Even x then x / 2 else (3 * x + 17) / 2

/-- The conjugate map in the coordinate `z = -x - 17`. -/
def Tz (z : ℤ) : ℤ := if Even z then 3 * z / 2 else (z - 17) / 2

/-- Per-step potential cost: `-1` on even `z` (odd `x`), `+2` on odd `z`. -/
def cost (z : ℤ) : ℤ := if Even z then -1 else 2

/-- Total potential cost of the first `n` steps from `z`. -/
def Bpath (z : ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, cost (Tz^[i] z)

theorem Tz_even {k : ℤ} : Tz (k + k) = 3 * k := by
  have h : Even (k + k) := ⟨k, rfl⟩
  simp [Tz, h]
  omega

theorem Tz_odd {k : ℤ} : Tz (2 * k + 1) = k - 8 := by
  have h : ¬ Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
  simp [Tz, h]
  omega

theorem cost_even {k : ℤ} : cost (k + k) = -1 := by
  have h : Even (k + k) := ⟨k, rfl⟩
  simp [cost, h]

theorem cost_odd {k : ℤ} : cost (2 * k + 1) = 2 := by
  have h : ¬ Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
  simp [cost, h]

/-- Conjugacy: `z = -x - 17` intertwines `Tx` and `Tz`. -/
theorem conjugate (x : ℤ) : Tz (-x - 17) = -Tx x - 17 := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : -(k + k) - 17 = 2 * (-k - 9) + 1 := by ring
    have h2 : Tx (k + k) = k := by
      have h : Even (k + k) := ⟨k, rfl⟩
      simp [Tx, h]
      omega
    rw [h1, Tz_odd, h2]
    ring
  · have h1 : -(2 * k + 1) - 17 = (-k - 9) + (-k - 9) := by ring
    have h2 : Tx (2 * k + 1) = 3 * k + 10 := by
      have h : ¬ Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
      simp [Tx, h]
      omega
    rw [h1, Tz_even, h2]
    ring

/-- Nonpositive `z` stays nonpositive, so it never reaches `189`. -/
theorem Tz_nonpos {z : ℤ} (hz : z ≤ 0) : Tz z ≤ 0 := by
  rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [Tz_even]; omega
  · rw [Tz_odd]; omega

theorem iterate_nonpos {z : ℤ} (hz : z ≤ 0) (n : ℕ) : Tz^[n] z ≤ 0 := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Tz_nonpos ih

/-- One-step weighted bound above 200, with weight `37/25`. -/
theorem step_bound {z : ℤ} (hz : 200 < z) :
    (z : ℝ) ≤ (Tz z : ℝ) * (37 / 25 : ℝ) ^ (cost z) := by
  rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [Tz_even, cost_even]
    have hk : (100 : ℝ) < k := by
      have : 200 < k + k := hz
      exact_mod_cast (by omega : 100 < k)
    rw [zpow_neg, zpow_one, inv_div]
    push_cast
    nlinarith
  · rw [Tz_odd, cost_odd]
    have hk : (100 : ℝ) ≤ k := by
      have : 200 < 2 * k + 1 := hz
      exact_mod_cast (by omega : 100 ≤ k)
    rw [zpow_two]
    push_cast
    nlinarith

theorem Bpath_succ (z : ℤ) (n : ℕ) :
    Bpath z (n + 1) = cost z + Bpath (Tz z) n := by
  unfold Bpath
  rw [Finset.sum_range_succ']
  have hsum : (∑ k ∈ Finset.range n, cost (Tz^[k + 1] z))
      = ∑ i ∈ Finset.range n, cost (Tz^[i] (Tz z)) :=
    Finset.sum_congr rfl fun i _ => by rw [Function.iterate_succ_apply]
  rw [hsum]
  simp only [Function.iterate_zero_apply]
  exact add_comm _ _

/-- Weighted bound along a segment staying above 200. -/
theorem segment_bound : ∀ (n : ℕ) (z : ℤ),
    (∀ i, i < n → 200 < Tz^[i] z) →
    (z : ℝ) ≤ (Tz^[n] z : ℝ) * (37 / 25 : ℝ) ^ (Bpath z n) := by
  intro n
  induction n with
  | zero =>
    intro z _
    simp [Bpath]
  | succ n ih =>
    intro z h
    have hz : 200 < z := by
      have := h 0 (Nat.succ_pos n)
      simpa using this
    have hrest : ∀ i, i < n → 200 < Tz^[i] (Tz z) := by
      intro i hi
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    have hstep := step_bound hz
    have hih := ih (Tz z) hrest
    have hpos : (0 : ℝ) ≤ (37 / 25 : ℝ) ^ (cost z) :=
      le_of_lt (zpow_pos (by norm_num) _)
    calc (z : ℝ) ≤ (Tz z : ℝ) * (37 / 25 : ℝ) ^ (cost z) := hstep
      _ ≤ ((Tz^[n] (Tz z) : ℝ) * (37 / 25 : ℝ) ^ (Bpath (Tz z) n))
            * (37 / 25 : ℝ) ^ (cost z) :=
          mul_le_mul_of_nonneg_right hih hpos
      _ = (Tz^[n + 1] z : ℝ) * (37 / 25 : ℝ) ^ (Bpath z (n + 1)) := by
          rw [Function.iterate_succ_apply, Bpath_succ,
            zpow_add₀ (by norm_num : (37 / 25 : ℝ) ≠ 0)]
          ring

/-- A segment starting above 200 and first returning to a positive
value `≤ 200` has potential cost at least `1`. -/
theorem segment_cost_pos {n : ℕ} {z : ℤ} (hz : 200 < z)
    (hend : Tz^[n] z ≤ 200) (hpos : 0 < Tz^[n] z)
    (hstay : ∀ i, i < n → 200 < Tz^[i] z) :
    1 ≤ Bpath z n := by
  by_contra hcon
  push Not at hcon
  have hB : Bpath z n ≤ 0 := by omega
  have hle : (37 / 25 : ℝ) ^ (Bpath z n) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) hB
  have hseg := segment_bound n z hstay
  have hzn : (0 : ℝ) ≤ (Tz^[n] z : ℝ) := by exact_mod_cast le_of_lt hpos
  have : (z : ℝ) ≤ (Tz^[n] z : ℝ) :=
    le_trans hseg (by
      calc (Tz^[n] z : ℝ) * (37 / 25 : ℝ) ^ (Bpath z n)
          ≤ (Tz^[n] z : ℝ) * 1 := mul_le_mul_of_nonneg_left hle hzn
        _ = (Tz^[n] z : ℝ) := mul_one _)
  have : z ≤ Tz^[n] z := by exact_mod_cast this
  omega

/-- First entry from above 200 lands in `[92, 200]`. -/
theorem entry_bounds {z : ℤ} (hz : 200 < z) (hend : Tz z ≤ 200) :
    92 ≤ Tz z ∧ Tz z ≤ 200 := by
  rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [Tz_even] at hend
    omega
  · rw [Tz_odd] at hend ⊢
    omega

-- The target cycle, total potential cost 0.
set_option maxRecDepth 100000 in
theorem target_cycle : Tz^[6] 189 = 189 ∧ Bpath 189 6 = 0 := by
  decide

-- Finite staying-inside core: first arrival at 189 within 13 steps,
-- staying in [1,200], cost >= -3, >= -1 off {56,84,86}.
set_option maxRecDepth 100000 in
theorem finite_core : ∀ a ∈ Finset.range 201, ∀ n ∈ Finset.range 14,
    Tz^[n] (a : ℤ) = 189 →
    (∀ i ∈ Finset.range n, Tz^[i] (a : ℤ) ≠ 189) →
    (∀ i ∈ Finset.range (n + 1), 1 ≤ Tz^[i] (a : ℤ) ∧ Tz^[i] (a : ℤ) ≤ 200) →
    -3 ≤ Bpath (a : ℤ) n ∧
      (a ≠ 56 ∧ a ≠ 84 ∧ a ≠ 86 → -1 ≤ Bpath (a : ℤ) n) := by
  decide

end BasinPotential17
