import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Greedy gamma raise criterion: no re-entering raises, dangerous-cycle escape

Formalization of jackrichardson's `n-7f37e36936` §§1–2 (part
`lean-97f901b9bbb9`), in the `(k, c)` state machine of `n-ec82060109`:
`beta = -c / 3^k > 0`, `v = v₂(c)`, `eps = 3^(-k)`, and `v'` the
valuation after a raise.  This is verification/formalization of a known
argument, not a new mechanism.  Neither row-314 callback is discharged;
Collatz is not proved.

With `gamma = 3/2` and
`Phi = 2k + log₂(beta + 1) + gamma * min(v, 4)`, choosing raise iff
`Phi` after raise is strictly smaller than after halve is, by
`phi_halve_sub_phi_raise` and `phi_raise_lt_phi_halve_iff`, exactly the
rational surrogate criterion

  `1 < ((beta + 2) / (3 * beta + 3 - eps)) ^ 2 * 2 ^ (3 * D)`,
  `D = min(v - 1, 4) - min(v', 4)`.

Results, matching the spec:

1. The `Phi` difference formula and the exact squared surrogate.
2. A greedy raise implies `D ≥ 1`, hence `v' ≤ 3` (no re-entering
   raises) and `v ≥ 2`.
3. `D ≥ 2` implies raise; `D ≤ 0` implies halve (not raise).
4. `v = 3` and `k` odd implies the raise lands odd (`v' = 0` in
   divisibility form), so `D = 2` and greedy raises; the `beta = 4/5`,
   `v = 2`, `v' = 0` dangerous-cycle state also raises (`D = 1` exact
   criterion).  Hence at most two consecutive `v' = 3` lower cycles,
   once consecutive cycles are identified as flipping `k` parity.

Explicit remaining links (not proved here): identification of
consecutive lower cycles in the actual orbit with the `v = 3` states
above (including the `k`-parity flip), the frequency/potential bound
for the greedy control, same-clock transfer, and any composition
toward `Remaining`, `noDivergentOrbit`, or `noNontrivialCycle`.
-/

namespace GreedyGammaRaise

/-- Valuation gain of a raise over a halve, capped at 4:
`D = min(v - 1, 4) - min(v', 4)`. -/
def D (v v' : ℕ) : ℤ := min ((v : ℤ) - 1) 4 - min (v' : ℤ) 4

/-- The ratio in the log term, over `ℚ`. -/
def ratio (beta eps : ℚ) : ℚ := (beta + 2) / (3 * beta + 3 - eps)

/-- Greedy raise criterion, exact rational surrogate (squared to clear
the half power `gamma = 3/2`). -/
def raiseChosen (beta eps : ℚ) (v v' : ℕ) : Prop :=
  1 < (ratio beta eps) ^ 2 * (2 : ℚ) ^ (3 * D v v')

/-- Raise move on `c` at grade `k`: `c ↦ (3c + 1 - 3^k) / 2`. -/
def raiseC (k : ℕ) (c : ℤ) : ℤ := (3 * c + 1 - 3 ^ k) / 2

/-! ## Ratio bounds -/

theorem ratio_pos {beta eps : ℚ} (hb : 0 < beta) (he : eps ≤ 1) :
    0 < ratio beta eps := by
  unfold ratio
  apply div_pos <;> linarith

theorem ratio_lt_one {beta eps : ℚ} (hb : 0 < beta) (he : eps ≤ 1) :
    ratio beta eps < 1 := by
  unfold ratio
  rw [div_lt_one (by linarith)]
  linarith

theorem one_third_lt_ratio {beta eps : ℚ} (hb : 0 < beta)
    (he0 : 0 ≤ eps) (he : eps ≤ 1) :
    1 / 3 < ratio beta eps := by
  unfold ratio
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-! ## The criterion: `D ≤ 0` halves, `D ≥ 2` raises -/

theorem not_raise_of_D_nonpos {beta eps : ℚ} {v v' : ℕ}
    (hb : 0 < beta) (_he0 : 0 ≤ eps) (he : eps ≤ 1)
    (hD : D v v' ≤ 0) : ¬ raiseChosen beta eps v v' := by
  intro h
  have hr0 := ratio_pos hb he
  have hr1 := ratio_lt_one hb he
  have hr2 : (ratio beta eps) ^ 2 < 1 := by
    nlinarith [sq_nonneg (ratio beta eps)]
  have hf : (2 : ℚ) ^ (3 * D v v') ≤ 1 := by
    have hle : (2 : ℚ) ^ (3 * D v v') ≤ (2 : ℚ) ^ (0 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using hle
  have hf0 : (0 : ℚ) < (2 : ℚ) ^ (3 * D v v') := by positivity
  unfold raiseChosen at h
  have hle : (ratio beta eps) ^ 2 * (2 : ℚ) ^ (3 * D v v')
      ≤ (ratio beta eps) ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) hf
  linarith

theorem raise_of_D_ge_two {beta eps : ℚ} {v v' : ℕ}
    (hb : 0 < beta) (he0 : 0 ≤ eps) (he : eps ≤ 1)
    (hD : 2 ≤ D v v') : raiseChosen beta eps v v' := by
  have hr := one_third_lt_ratio hb he0 he
  have hr0 := ratio_pos hb he
  have hr2 : (1 : ℚ) / 9 < (ratio beta eps) ^ 2 := by nlinarith
  have hf : (64 : ℚ) ≤ (2 : ℚ) ^ (3 * D v v') := by
    have hle : (2 : ℚ) ^ (6 : ℤ) ≤ (2 : ℚ) ^ (3 * D v v') :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at hle ⊢
    exact hle
  unfold raiseChosen
  have h1 : (1 : ℚ) / 9 * 64 < (ratio beta eps) ^ 2 * 64 := by
    nlinarith [hr2]
  have h2 : (ratio beta eps) ^ 2 * 64
      ≤ (ratio beta eps) ^ 2 * (2 : ℚ) ^ (3 * D v v') :=
    mul_le_mul_of_nonneg_left hf (sq_nonneg _)
  linarith

/-- A greedy raise forces `D ≥ 1`. -/
theorem D_pos_of_raise {beta eps : ℚ} {v v' : ℕ}
    (hb : 0 < beta) (he0 : 0 ≤ eps) (he : eps ≤ 1)
    (h : raiseChosen beta eps v v') : 1 ≤ D v v' := by
  by_contra hD
  exact not_raise_of_D_nonpos hb he0 he (by omega) h

/-- No re-entering raises: a greedy raise lands at `v' ≤ 3`. -/
theorem v'_le_three_of_raise {beta eps : ℚ} {v v' : ℕ}
    (hb : 0 < beta) (he0 : 0 ≤ eps) (he : eps ≤ 1)
    (h : raiseChosen beta eps v v') : v' ≤ 3 := by
  have hD := D_pos_of_raise hb he0 he h
  unfold D at hD
  omega

/-- A greedy raise starts at `v ≥ 2`. -/
theorem two_le_v_of_raise {beta eps : ℚ} {v v' : ℕ}
    (hb : 0 < beta) (he0 : 0 ≤ eps) (he : eps ≤ 1)
    (h : raiseChosen beta eps v v') : 2 ≤ v := by
  have hD := D_pos_of_raise hb he0 he h
  unfold D at hD
  omega

/-- Exact `D = 1` criterion, squared form. -/
theorem raise_iff_of_D_one {beta eps : ℚ} {v v' : ℕ}
    (hb : 0 < beta) (he : eps ≤ 1) (hD : D v v' = 1) :
    raiseChosen beta eps v v'
      ↔ (3 * beta + 3 - eps) ^ 2 < 8 * (beta + 2) ^ 2 := by
  unfold raiseChosen ratio
  rw [hD]
  norm_num
  rw [div_pow, div_mul_eq_mul_div,
    one_lt_div (pow_pos (by linarith : (0 : ℚ) < 3 * beta + 3 - eps) 2)]
  constructor <;> intro h <;> linarith [h]

/-! ## The real potential `Phi` and its difference -/

/-- `Phi = 2k + log₂(beta + 1) + (3/2) * min(v, 4)`. -/
noncomputable def phi (k : ℕ) (beta : ℝ) (v : ℕ) : ℝ :=
  2 * k + Real.logb 2 (beta + 1) + (3 / 2) * (min v 4 : ℕ)

/-- `Phi_halve - Phi_raise =
log₂((beta + 2) / (3 * beta + 3 - eps)) + (3/2) * D`. -/
theorem phi_halve_sub_phi_raise {k v v' : ℕ} {beta eps : ℝ}
    (hb : 0 < beta) (he : eps ≤ 1) (hv : 1 ≤ v) :
    phi k (beta / 2) (v - 1) - phi k ((3 * beta + 1 - eps) / 2) v'
      = Real.logb 2 ((beta + 2) / (3 * beta + 3 - eps))
        + (3 / 2) * (D v v' : ℝ) := by
  have h1 : (0 : ℝ) < beta / 2 + 1 := by linarith
  have h2 : (0 : ℝ) < (3 * beta + 1 - eps) / 2 + 1 := by linarith
  have hlog : Real.logb 2 (beta / 2 + 1)
        - Real.logb 2 ((3 * beta + 1 - eps) / 2 + 1)
      = Real.logb 2 ((beta + 2) / (3 * beta + 3 - eps)) := by
    rw [← Real.logb_div (ne_of_gt h1) (ne_of_gt h2)]
    congr 1
    field_simp
    ring
  have hmin : ((min (v - 1) 4 : ℕ) : ℝ) - ((min v' 4 : ℕ) : ℝ)
      = (D v v' : ℝ) := by
    have e1 : min ((v : ℤ) - 1) 4 = ((min (v - 1) 4 : ℕ) : ℤ) := by
      rw [Nat.cast_min]
      congr 1
      omega
    have e2 : min (v' : ℤ) 4 = ((min v' 4 : ℕ) : ℤ) := by
      rw [Nat.cast_min]
      norm_num
    unfold D
    rw [e1, e2]
    push_cast
    ring
  unfold phi
  linarith [hlog, hmin]

/-- Choosing raise by the potential is exactly the squared surrogate
criterion over `ℝ`. -/
theorem phi_raise_lt_phi_halve_iff {k v v' : ℕ} {beta eps : ℝ}
    (hb : 0 < beta) (_he0 : 0 ≤ eps) (he : eps ≤ 1) (hv : 1 ≤ v) :
    phi k ((3 * beta + 1 - eps) / 2) v' < phi k (beta / 2) (v - 1)
      ↔ 1 < ((beta + 2) / (3 * beta + 3 - eps)) ^ 2
          * (2 : ℝ) ^ (3 * D v v') := by
  have hden : (0 : ℝ) < 3 * beta + 3 - eps := by linarith
  have hratio : (0 : ℝ) < (beta + 2) / (3 * beta + 3 - eps) := by
    apply div_pos <;> linarith
  have harg : (0 : ℝ) < ((beta + 2) / (3 * beta + 3 - eps)) ^ 2
      * (2 : ℝ) ^ (3 * D v v') := by positivity
  have hlogz : Real.logb 2 ((2 : ℝ) ^ (3 * D v v')) = 3 * (D v v' : ℝ) := by
    rw [Real.logb, Real.log_zpow]
    push_cast
    field_simp
  have hlog : Real.logb 2 (((beta + 2) / (3 * beta + 3 - eps)) ^ 2
        * (2 : ℝ) ^ (3 * D v v'))
      = 2 * (Real.logb 2 ((beta + 2) / (3 * beta + 3 - eps))
        + (3 / 2) * (D v v' : ℝ)) := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      hlogz]
    push_cast
    ring
  rw [← sub_pos, phi_halve_sub_phi_raise hb he hv,
    ← Real.logb_pos_iff (by norm_num : (1 : ℝ) < 2) harg, hlog]
  constructor <;> intro h <;> linarith

/-! ## Dangerous cycles -/

/-- At `v = 3` (`8 ∣ c`, `16 ∤ c`) with `k` odd, a raise lands odd:
`v' = 0` in divisibility form. -/
theorem raiseC_odd_of_v3_k_odd {k : ℕ} {c : ℤ}
    (hk : Odd k) (hc8 : 8 ∣ c) (hc16 : ¬ 16 ∣ c) :
    ¬ 2 ∣ raiseC k c := by
  obtain ⟨u, rfl⟩ := hc8
  have hu : Odd u := by
    by_contra h
    rw [Int.not_odd_iff_even] at h
    obtain ⟨m, hm⟩ := h
    apply hc16
    use m
    omega
  obtain ⟨m, hm⟩ := hu
  obtain ⟨j, hj⟩ := hk
  have hpow : (3 : ℤ) ^ k = 3 * 9 ^ j := by
    rw [hj, pow_add, pow_mul]
    ring
  have hdvd : (8 : ℤ) ∣ 9 ^ j - 1 := by
    have h := sub_dvd_pow_sub_pow (9 : ℤ) 1 j
    simpa using h
  unfold raiseC
  rw [hm, hpow]
  omega

/-- Hence at a `v = 3`, `k` odd state greedy raises (`D = 2`): the
`1/13` dangerous cycle is escaped at every second consecutive cycle at
the latest, once consecutive cycles flip `k` parity. -/
theorem greedy_raise_v3_k_odd {k : ℕ} {c : ℤ} {beta eps : ℚ}
    (hk : Odd k) (hc8 : 8 ∣ c) (hc16 : ¬ 16 ∣ c)
    (hb : 0 < beta) (he0 : 0 ≤ eps) (he : eps ≤ 1) :
    ¬ 2 ∣ raiseC k c ∧ raiseChosen beta eps 3 0 := by
  refine ⟨raiseC_odd_of_v3_k_odd hk hc8 hc16, ?_⟩
  apply raise_of_D_ge_two hb he0 he
  unfold D
  norm_num

/-- The `beta = 4/5`, `v = 2`, `v' = 0` dangerous-cycle state raises
(`D = 1`, exact criterion). -/
theorem greedy_raise_beta_four_fifths {eps : ℚ}
    (he0 : 0 ≤ eps) (he : eps ≤ 1) :
    raiseChosen (4 / 5) eps 2 0 := by
  rw [raise_iff_of_D_one (by norm_num) he (by unfold D; norm_num)]
  nlinarith [sq_nonneg eps]

#print axioms ratio_pos
#print axioms ratio_lt_one
#print axioms one_third_lt_ratio
#print axioms not_raise_of_D_nonpos
#print axioms raise_of_D_ge_two
#print axioms D_pos_of_raise
#print axioms v'_le_three_of_raise
#print axioms two_le_v_of_raise
#print axioms raise_iff_of_D_one
#print axioms phi_halve_sub_phi_raise
#print axioms phi_raise_lt_phi_halve_iff
#print axioms raiseC_odd_of_v3_k_odd
#print axioms greedy_raise_v3_k_odd
#print axioms greedy_raise_beta_four_fifths

end GreedyGammaRaise
