import Mathlib
import Collatz.Community.Ledger.No000SuperAtoms

set_option linter.unusedVariables false
set_option linter.style.longLine false

/-!
# The iid baseline for the critical no-`000` super-atom process

If the residues mod `3` of super-atoms were independent and uniform, a super-atom would have
`0`, `1` or `2` children with probability `1/3` each (residue `0`, `1`, `2`), i.e. a critical
Galton–Watson process with offspring generating function `φ(x) = (1 + x + x²)/3`, mean `1` and
variance `2/3`. Its extinction probabilities are the iterates `q_{k+1} = φ(q_k)`, `q_0 = 0`.

* `q_table`: `q_1..q_5 = 1/3, 13/27, 1249/2187, 9074533/14348907, 418447911348169/617673396283947`.
* `phi_critical`: `φ(1) = 1`, `φ'(1) = 1`, `φ''(1) = 2/3`.
* With `s_k = 1 - q_k` (survival): `s_{k+1} = s_k - s_k²/3`, and the exact telescoping identity
  `1/s_{k+1} = 1/s_k + 1/(3 - s_k)` (`inv_s_succ`).
* `s_bounds`: the two-sided framework `2/(k+2) ≤ s_k ≤ 3/(k+3)`, and the sharper
  `1/s_k ≤ 1 + k/3 + (1/2) Σ_{j<k} 1/(j+3)` (`inv_s_le_harmonic`).
* `k_mul_s_tendsto`: **Kolmogorov's law** for this process, `k · s_k → 3 = 2/σ²`.
* `collatz_more_persistent`: the exact 3-adic no-`000` extinction probabilities
  `P(Z_k = 0) = 1/3, 4/9, 14/27, 47/81, 152/243` (`No000SuperAtoms.extinction_table`) equal `q_1`
  at `k = 1` and are strictly below the iid `q_k` for `k = 2, …, 5`: the real Collatz trees are
  strictly more persistent than the independent model.

Connection to Collatz: `Z_k` counts the generation-`k` super-atoms of the no-`000` backward
Collatz tree; this file supplies the independent baseline (with its exact survival asymptotics)
against which the exact 3-adic anti-correlation of the children `f₁, f₁₀₀ = 4f₁ + 1` is measured.
-/

namespace CollatzConjecture.No000IidBaseline

open Finset Filter Topology

/-- The offspring generating function of the iid baseline. -/
noncomputable def phi (x : ℝ) : ℝ := (1 + x + x ^ 2) / 3

theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi ((1 + 2 * x) / 3) x :=
  ((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).add
    ((hasDerivAt_id' x).pow 2)).div_const 3).congr_deriv (by push_cast; ring)

theorem deriv_phi : deriv phi = fun x => (1 + 2 * x) / 3 :=
  funext fun x => (hasDerivAt_phi x).deriv

/-- The process is critical: `φ(1) = 1`, mean `φ'(1) = 1`, `φ''(1) = 2/3` (variance `2/3`). -/
theorem phi_critical :
    phi 1 = 1 ∧ deriv phi 1 = 1 ∧ deriv (deriv phi) 1 = 2 / 3 := by
  have h2 : HasDerivAt (fun x : ℝ => (1 + 2 * x) / 3) (2 / 3) 1 := by
    exact ((((hasDerivAt_id' (1 : ℝ)).const_mul 2).const_add 1).div_const 3).congr_deriv
      (by ring)
  refine ⟨by norm_num [phi], ?_, ?_⟩
  · rw [deriv_phi]; norm_num
  · rw [deriv_phi, h2.deriv]

/-- iid extinction probabilities by generation: `q_{k+1} = φ(q_k)`. -/
def q : ℕ → ℚ
  | 0 => 0
  | k + 1 => (1 + q k + q k ^ 2) / 3

theorem q_table :
    q 1 = 1 / 3 ∧ q 2 = 13 / 27 ∧ q 3 = 1249 / 2187 ∧ q 4 = 9074533 / 14348907 ∧
      q 5 = 418447911348169 / 617673396283947 := by
  norm_num [q]

/-- Survival probabilities `s_k = 1 - q_k`. -/
noncomputable def s (k : ℕ) : ℝ := 1 - (q k : ℝ)

theorem s_zero : s 0 = 1 := by simp [s, q]

theorem s_succ (k : ℕ) : s (k + 1) = s k - s k ^ 2 / 3 := by
  simp only [s, q]; push_cast; ring

theorem s_pos_le (k : ℕ) : 0 < s k ∧ s k ≤ 1 := by
  induction k with
  | zero => rw [s_zero]; norm_num
  | succ k ih =>
    rw [s_succ]
    obtain ⟨h0, h1⟩ := ih
    constructor <;> nlinarith

theorem s_pos (k : ℕ) : 0 < s k := (s_pos_le k).1

theorem s_le_one (k : ℕ) : s k ≤ 1 := (s_pos_le k).2

theorem s_strictAnti : StrictAnti s := by
  refine strictAnti_nat_of_succ_lt fun k => ?_
  rw [s_succ]; have := s_pos k; nlinarith

/-- The exact telescoping identity `1/s_{k+1} = 1/s_k + 1/(3 - s_k)`. -/
theorem inv_s_succ (k : ℕ) : (s (k + 1))⁻¹ = (s k)⁻¹ + (3 - s k)⁻¹ := by
  have h0 := s_pos k
  have h1 := s_le_one k
  have h3 : (3 - s k) ≠ 0 := by linarith
  rw [s_succ, show s k - s k ^ 2 / 3 = s k * (3 - s k) / 3 by ring]
  field_simp
  ring

theorem inv_s_eq_sum (k : ℕ) : (s k)⁻¹ = 1 + ∑ j ∈ range k, (3 - s j)⁻¹ := by
  induction k with
  | zero => simp [s_zero]
  | succ k ih => rw [inv_s_succ, ih, sum_range_succ]; ring

theorem step_bounds (k : ℕ) : 1 / 3 ≤ (3 - s k)⁻¹ ∧ (3 - s k)⁻¹ ≤ 1 / 2 := by
  have h0 := s_pos k
  have h1 := s_le_one k
  constructor
  · rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)
  · rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)

/-- `1 + k/3 ≤ 1/s_k ≤ 1 + k/2`. -/
theorem inv_s_bounds (k : ℕ) : 1 + (k : ℝ) / 3 ≤ (s k)⁻¹ ∧ (s k)⁻¹ ≤ 1 + (k : ℝ) / 2 := by
  rw [inv_s_eq_sum]
  constructor
  · have := sum_le_sum fun j (_ : j ∈ range k) => (step_bounds j).1
    simp only [sum_const, card_range, nsmul_eq_mul] at this
    linarith
  · have := sum_le_sum fun j (_ : j ∈ range k) => (step_bounds j).2
    simp only [sum_const, card_range, nsmul_eq_mul] at this
    linarith

/-- **Two-sided framework**: `2/(k+2) ≤ s_k ≤ 3/(k+3)`. -/
theorem s_bounds (k : ℕ) : 2 / ((k : ℝ) + 2) ≤ s k ∧ s k ≤ 3 / ((k : ℝ) + 3) := by
  obtain ⟨h1, h2⟩ := inv_s_bounds k
  have hs := s_pos k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · rw [div_le_iff₀ (by linarith)]
    have : (s k)⁻¹ * s k = 1 := inv_mul_cancel₀ hs.ne'
    nlinarith
  · rw [le_div_iff₀ (by linarith)]
    have : (s k)⁻¹ * s k = 1 := inv_mul_cancel₀ hs.ne'
    nlinarith

/-- Sharper upper bound for `1/s_k` with a harmonic correction:
`1/s_k ≤ 1 + k/3 + (1/2) Σ_{j<k} 1/(j+3)`, i.e. `k s_k = 3 - O(log k / k)` from below. -/
theorem inv_s_le_harmonic (k : ℕ) :
    (s k)⁻¹ ≤ 1 + (k : ℝ) / 3 + (1 / 2) * ∑ j ∈ range k, ((j : ℝ) + 3)⁻¹ := by
  rw [inv_s_eq_sum]
  have key : ∀ j ∈ range k, (3 - s j)⁻¹ ≤ 1 / 3 + (1 / 2) * ((j : ℝ) + 3)⁻¹ := by
    intro j _
    have h0 := s_pos j
    have h1 := s_le_one j
    have hb := (s_bounds j).2
    have hj : (0 : ℝ) < (j : ℝ) + 3 := by positivity
    rw [div_eq_mul_inv] at hb
    -- (3 - s)⁻¹ - 1/3 = s / (3 (3 - s)) ≤ s / 6
    have hne : (3 - s j) ≠ 0 := by linarith
    have e : (3 - s j)⁻¹ = 1 / 3 + s j / (3 * (3 - s j)) := by
      field_simp; ring
    rw [e]
    have : s j / (3 * (3 - s j)) ≤ s j / 6 := by
      apply div_le_div_of_nonneg_left h0.le (by norm_num) (by linarith)
    linarith
  have := sum_le_sum key
  rw [sum_add_distrib, ← mul_sum] at this
  simp only [sum_const, card_range, nsmul_eq_mul] at this
  linarith

theorem s_tendsto_zero : Tendsto s atTop (𝓝 0) := by
  have hup : Tendsto (fun k : ℕ => 3 / ((k : ℝ) + 3)) atTop (𝓝 0) := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (3 : ℝ)))
    exact this.const_div_atTop 3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun k => (s_pos k).le) (fun k => (s_bounds k).2)

/-- **Kolmogorov's estimate** for the iid baseline: `k · P(Z_k > 0) → 3 = 2/σ²`. -/
theorem k_mul_s_tendsto : Tendsto (fun k : ℕ => (k : ℝ) * s k) atTop (𝓝 3) := by
  have hu : Tendsto (fun j => (3 - s j)⁻¹) atTop (𝓝 (1 / 3)) := by
    have := ((tendsto_const_nhds (x := (3 : ℝ))).sub s_tendsto_zero).inv₀ (by norm_num)
    simpa using this
  have hc := hu.cesaro
  have hk : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsum := hk.add hc
  rw [zero_add] at hsum
  have heq : (fun k : ℕ => ((k : ℝ))⁻¹ + ((k : ℝ))⁻¹ * ∑ j ∈ range k, (3 - s j)⁻¹) =
      fun k : ℕ => ((k : ℝ))⁻¹ * (s k)⁻¹ := by
    funext k; rw [inv_s_eq_sum]; ring
  rw [heq] at hsum
  have hinv := hsum.inv₀ (by norm_num)
  have heq2 : (fun k : ℕ => (((k : ℝ))⁻¹ * (s k)⁻¹)⁻¹) = fun k : ℕ => (k : ℝ) * s k := by
    funext k; rw [mul_inv, inv_inv, inv_inv]
  rw [heq2] at hinv
  convert hinv using 2; norm_num

open CollatzConjecture.No000SuperAtoms in
/-- **The exact Collatz extinction probabilities versus the iid baseline**: equal at `k = 1`,
strictly smaller (the real trees survive strictly more often) for `k = 2, 3, 4, 5`. -/
theorem collatz_more_persistent :
    (((range 3).filter (fun y => Zk 1 y = 0)).card : ℚ) / 3 = q 1 ∧
    (((range 9).filter (fun y => Zk 2 y = 0)).card : ℚ) / 3 ^ 2 < q 2 ∧
    (((range 27).filter (fun y => Zk 3 y = 0)).card : ℚ) / 3 ^ 3 < q 3 ∧
    (((range 81).filter (fun y => Zk 4 y = 0)).card : ℚ) / 3 ^ 4 < q 4 ∧
    (((range 243).filter (fun y => Zk 5 y = 0)).card : ℚ) / 3 ^ 5 < q 5 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := extinction_table
  obtain ⟨q1, q2, q3, q4, q5⟩ := q_table
  rw [h1, h2, h3, h4, h5, q1, q2, q3, q4, q5]
  norm_num

end CollatzConjecture.No000IidBaseline
