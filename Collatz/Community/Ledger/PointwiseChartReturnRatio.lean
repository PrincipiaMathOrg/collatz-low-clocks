import Mathlib
import Collatz.Community.Ledger.PointwiseChartBound

/- Pointwise natural chart bound: quantified return ratio
   (lean-7f5cd10ac947; source note n-ff723c28d4).

   The staged file `PointwiseChartBound` proves the shifted-path
   identity `2^j * y = 3^e * x + C`, `C >= 0`, and the visit/count
   bounds under a quantified-ratio hypothesis.  This file proves
   that quantified ratio at actual shifted paths: a nonempty path
   from `Y > 0` to `y` with `0 < y <= Y` satisfies
   `(2Y + 1) * 3^e <= 2y * 2^j`, where `e` is the number of even
   shifted steps (ordinary odd steps).  For a return `y = Y` this
   is `2^j / 3^e >= 1 + 1 / (2Y)`.  Proof by peeling the last step:
   an even last step reduces to the prefix ending at `2y/3`; an odd
   last step uses the prefix identity and `3^e <= 2^j`.
   Instantiation at chart labels, Q(B), ChartAsk and both Row314
   callbacks remain open. -/
namespace PointwiseChartReturnRatio

open PointwiseChartBound

/-- `evenCount` peeled at the last step. -/
theorem evenCount_succ_last : ∀ (j : ℕ) (x : ℤ),
    evenCount (j + 1) x
      = evenCount j x + (if Even (step^[j] x) then 1 else 0) := by
  intro j
  induction j with
  | zero => intro x; by_cases hx : Even x <;> simp [evenCount, hx]
  | succ j ih =>
      intro x
      have h1 : evenCount (j + 2) x
          = (if Even x then 1 else 0) + evenCount (j + 1) (step x) := by
        simp only [evenCount]
      have h2 := ih (step x)
      have h3 : evenCount (j + 1) x
          = (if Even x then 1 else 0) + evenCount j (step x) := by
        simp only [evenCount]
      have h4 : step^[j + 1] x = step^[j] (step x) :=
        Function.iterate_succ_apply step j x
      rw [h1, h2, h3, h4]
      omega

/-- Quantified shifted-path bound: a nonempty path from `Y > 0`
    to `0 < y <= Y` in `j` steps with `e` even shifted steps
    satisfies `(2Y + 1) * 3^e <= 2y * 2^j`. -/
theorem quantified : ∀ (j : ℕ) {Y y : ℤ}, 0 < j → 0 < Y → 0 < y →
    y ≤ Y → step^[j] Y = y →
    (2 * Y + 1) * 3 ^ (evenCount j Y) ≤ 2 * y * 2 ^ j := by
  intro j
  induction j with
  | zero => intro Y y hj; omega
  | succ j ih =>
      intro Y y _hj hY hy hyY hpath
      set z := step^[j] Y with hz
      have hstep : step z = y := by
        rw [hz, ← hpath]
        exact (Function.iterate_succ_apply' step j Y).symm
      have htwo := two_mul_step z
      rw [hstep] at htwo
      have hec := evenCount_succ_last j Y
      by_cases hze : Even z
      · -- Even last step: `2y = 3z`, reduce to the prefix.
        rw [if_pos hze] at htwo hec
        have hj0 : 0 < j := by
          by_contra hcon
          push Not at hcon
          interval_cases j
          simp [hz] at htwo
          omega
        have hzpos : 0 < z := by omega
        have hzY : z ≤ Y := by omega
        have hpre := ih hj0 hY hzpos hzY rfl
        have h3 := mul_le_mul_of_nonneg_left hpre
          (show (0 : ℤ) ≤ 3 by norm_num)
        rw [hec, pow_succ, pow_succ]
        have heq1 : (2 * Y + 1) * (3 ^ (evenCount j Y) * 3)
            = 3 * ((2 * Y + 1) * 3 ^ (evenCount j Y)) := by ring
        rw [heq1]
        calc 3 * ((2 * Y + 1) * 3 ^ (evenCount j Y))
            ≤ 3 * (2 * z * 2 ^ j) := h3
          _ = 2 * y * (2 ^ j * 2) := by
              linear_combination -2 * (2 : ℤ) ^ j * htwo
      · -- Odd last step: `2y = z + 1`, use the prefix identity.
        rw [if_neg hze] at htwo hec
        have hidpre := identity j Y
        rw [← hz] at hidpre
        have hCpre := constC_nonneg j Y
        have hYP : Y * 3 ^ (evenCount j Y) ≤ 2 ^ j * z := by
          nlinarith [hidpre, hCpre]
        have hidfull := identity (j + 1) Y
        rw [hpath, hec] at hidfull
        simp only [add_zero] at hidfull
        have hCfull := constC_nonneg (j + 1) Y
        have hpowY : 3 ^ (evenCount j Y) * Y ≤ 2 ^ (j + 1) * Y := by
          have hle : 2 ^ (j + 1) * y ≤ 2 ^ (j + 1) * Y :=
            mul_le_mul_of_nonneg_left hyY (by positivity)
          nlinarith [hidfull, hCfull, hle]
        have hpow : (3 : ℤ) ^ (evenCount j Y) ≤ (2 : ℤ) ^ (j + 1) := by
          by_contra hcon
          push Not at hcon
          have hlt := mul_lt_mul_of_pos_right hcon hY
          omega
        rw [hec]
        simp only [add_zero]
        calc (2 * Y + 1) * 3 ^ (evenCount j Y)
            = 2 * (Y * 3 ^ (evenCount j Y))
              + 3 ^ (evenCount j Y) := by ring
          _ ≤ 2 * (2 ^ j * z) + 2 ^ (j + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left hYP (by norm_num))
                hpow
          _ = 2 * y * 2 ^ (j + 1) := by
              linear_combination -(2 : ℤ) ^ (j + 1) * htwo

/-- Return form: a nonempty shifted path returning to `Y > 0`
    satisfies `(2Y + 1) * 3^e <= 2Y * 2^j`. -/
theorem return_bound {j : ℕ} {Y : ℤ} (hj : 0 < j) (hY : 0 < Y)
    (hret : step^[j] Y = Y) :
    (2 * Y + 1) * 3 ^ (evenCount j Y) ≤ 2 * Y * 2 ^ j :=
  quantified j hj hY hY le_rfl hret

/-- Return ratio: `2^j / 3^e >= 1 + 1 / (2Y)`. -/
theorem return_ratio {j : ℕ} {Y : ℤ} (hj : 0 < j) (hY : 0 < Y)
    (hret : step^[j] Y = Y) :
    1 + 1 / (2 * (Y : ℚ))
      ≤ (2 : ℚ) ^ j / 3 ^ (evenCount j Y) := by
  have h := return_bound hj hY hret
  have hYq : (0 : ℚ) < Y := by exact_mod_cast hY
  have hq : (2 * (Y : ℚ) + 1) * 3 ^ (evenCount j Y)
      ≤ 2 * Y * 2 ^ j := by exact_mod_cast h
  have heq : 1 + 1 / (2 * (Y : ℚ)) = (2 * Y + 1) / (2 * Y) := by
    field_simp
  rw [heq, le_div_iff₀ (by positivity : (0 : ℚ) < 3 ^ (evenCount j Y)),
    div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : (0 : ℚ) < 2 * Y)]
  nlinarith [hq]

#print axioms quantified
#print axioms return_ratio

end PointwiseChartReturnRatio
