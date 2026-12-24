import Mathlib
import Collatz.Community.Ledger.ThrDDiffs
import Collatz.Community.Ledger.ThrDFactorizations

/-! [lean-c] Stage 5 draft for lean-18a4a177c455: the paper's
suffices step.  Given positive root denominators, `X < 1`, `Y < 1`,
`thr ≤ c`, and `min cA cM ≤ thr ∨ L ≥ min cA cM`, some partner diff
is nonnegative.  Case analysis proving the disjunction, beta
identification, and thr_D extremality are later stages / caller
hypotheses, NOT claimed here. -/

namespace CollatzConjecture.ThrDSuffices

open CollatzConjecture.ThrDDiffs

theorem some_diff_nonneg {X Y V U W z P c thr : ℝ}
    (hz : z = W * Y) (hX : X < 1) (hY : Y < 1)
    (hdenA : 0 < 2 * W - z - V)
    (hdenM : 0 < 2 * W * (1 - X) - V * (P - X))
    (hdenL : 0 < 2 * V * X * U - V * X - 1)
    (hthr : thr ≤ c)
    (hcase : min ((2 * z + 2 * V - 4) / (2 * W - z - V))
        ((2 * V * (P - X) - 4 * (1 - X)) / (2 * W * (1 - X) - V * (P - X)))
        ≤ thr
      ∨ (2 - 4 * X + 2 * V * X) / (2 * V * X * U - V * X - 1)
        ≥ min ((2 * z + 2 * V - 4) / (2 * W - z - V))
          ((2 * V * (P - X) - 4 * (1 - X))
            / (2 * W * (1 - X) - V * (P - X)))) :
    0 ≤ DA X Y V W c ∨ 0 ≤ DD X Y V U c ∨ 0 ≤ DM X V W P c := by
  set cA := (2 * z + 2 * V - 4) / (2 * W - z - V) with hcA
  set cM := (2 * V * (P - X) - 4 * (1 - X))
    / (2 * W * (1 - X) - V * (P - X)) with hcM
  set L := (2 - 4 * X + 2 * V * X) / (2 * V * X * U - V * X - 1) with hL
  have hDA : cA ≤ c → 0 ≤ DA X Y V W c := by
    intro h
    rw [DA_root_factor hz]
    have hnum : (2 * z + 2 * V - 4) ≤ (2 * W - z - V) * c := by
      rw [hcA, div_le_iff₀ hdenA] at h
      linarith [h]
    have : (0:ℝ) ≤ (2 * W - z - V) * c - (2 * z + 2 * V - 4) := by linarith
    exact mul_nonneg (by linarith) this
  have hDM : cM ≤ c → 0 ≤ DM X V W P c := by
    intro h
    rw [DM_root_factor]
    have hnum : (2 * V * (P - X) - 4 * (1 - X))
        ≤ (2 * W * (1 - X) - V * (P - X)) * c := by
      rw [hcM, div_le_iff₀ hdenM] at h
      linarith [h]
    linarith
  have hDD : c ≤ L → 0 ≤ DD X Y V U c := by
    intro h
    rw [DD_root_factor]
    have hnum : (2 * V * X * U - V * X - 1) * c
        ≤ (2 - 4 * X + 2 * V * X) := by
      rw [hL, le_div_iff₀ hdenL] at h
      linarith [h]
    have : (0:ℝ) ≤ (2 - 4 * X + 2 * V * X)
        - (2 * V * X * U - V * X - 1) * c := by linarith
    exact mul_nonneg (by linarith) this
  rcases hcase with h | h
  · rcases le_total cA cM with hle | hle
    · have : cA ≤ thr := by
        have hmin : min cA cM = cA := min_eq_left hle
        linarith [h, hmin.le]
      exact Or.inl (hDA (le_trans this hthr))
    · have : cM ≤ thr := by
        have hmin : min cA cM = cM := min_eq_right hle
        linarith [h, hmin.le]
      exact Or.inr (Or.inr (hDM (le_trans this hthr)))
  · by_cases hc : c ≤ L
    · exact Or.inr (Or.inl (hDD hc))
    · push_neg at hc
      rcases le_total cA cM with hle | hle
      · have hmin : min cA cM = cA := min_eq_left hle
        exact Or.inl (hDA (by linarith [h, hc, hmin.le]))
      · have hmin : min cA cM = cM := min_eq_right hle
        exact Or.inr (Or.inr (hDM (by linarith [h, hc, hmin.le])))

end CollatzConjecture.ThrDSuffices


/-! [lean-c] Stage 6 draft for lean-18a4a177c455: case helpers
feeding the suffices disjunction.  Abstract only. -/

namespace CollatzConjecture.ThrDCaseHelpers

open CollatzConjecture.ThrDFactorizations

/-- If `V*X*(P-1) ≤ 1-X` (paper: `V(P-1) ≤ 2^a-1` with X=2^-a),
then cM ≤ L, hence `L ≥ min cA cM`.  Strict case from stage 1;
equality case by the factorization numerator vanishing. -/
theorem L_ge_min_of_root_le {z V X P U : ℝ}
    (h1 : 0 < 2 * (V * U) * (1 - X) - V * (P - X))
    (h2 : 0 < 2 * X * (V * U) - V * X - 1)
    (hVU : 1 < V * U) (hroot : V * X * (P - 1) ≤ 1 - X) :
    (2 - 4 * X + 2 * V * X) / (2 * V * X * U - V * X - 1)
      ≥ min ((2 * z + 2 * V - 4) / (2 * (V * U) - z - V))
        ((2 * V * (P - X) - 4 * (1 - X))
          / (2 * (V * U) * (1 - X) - V * (P - X))) := by
  have hcM : (2 * V * (P - X) - 4 * (1 - X))
        / (2 * (V * U) * (1 - X) - V * (P - X))
      ≤ (2 - 4 * X + 2 * V * X) / (2 * V * X * U - V * X - 1) := by
    rcases eq_or_lt_of_le hroot with heq | hlt
    · have h2' : 0 < 2 * V * X * U - V * X - 1 := by
        have e : 2 * V * X * U = 2 * X * (V * U) := by ring
        rw [e]; exact h2
      have h := cM_sub_L (V := V) (X := X) (P := P) (U := U)
        (ne_of_gt h1) (ne_of_gt h2')
      have hnum : V * X * (P - 1) - (1 - X) = 0 := by linarith [heq]
      rw [hnum] at h
      simp at h
      linarith [h]
    · exact le_of_lt (cM_sub_L_neg h1 h2 hVU hlt)
  exact le_trans (min_le_right _ _) hcM

/-- If `X*z ≤ 1` then cA ≤ L, hence `L ≥ min cA cM`. -/
theorem L_ge_min_of_Xz_le {z V X P U : ℝ}
    (h1 : 0 < 2 * (V * U) - z - V)
    (h2 : 0 < 2 * X * (V * U) - V * X - 1)
    (hVU : 1 < V * U) (hXz : X * z ≤ 1) :
    (2 - 4 * X + 2 * V * X) / (2 * V * X * U - V * X - 1)
      ≥ min ((2 * z + 2 * V - 4) / (2 * (V * U) - z - V))
        ((2 * V * (P - X) - 4 * (1 - X))
          / (2 * (V * U) * (1 - X) - V * (P - X))) := by
  have hcA : (2 * z + 2 * V - 4) / (2 * (V * U) - z - V)
      ≤ (2 - 4 * X + 2 * V * X) / (2 * V * X * U - V * X - 1) := by
    rcases eq_or_lt_of_le hXz with heq | hlt
    · have h := cA_sub_L (z := z) (V := V) (X := X) (U := U)
        (ne_of_gt h1) (ne_of_gt h2)
      have hnum : X * z - 1 = 0 := by linarith [heq]
      rw [hnum] at h
      simp at h
      linarith [h]
    · exact le_of_lt (cA_sub_L_neg h1 h2 hVU hlt)
  exact le_trans (min_le_left _ _) hcA

end CollatzConjecture.ThrDCaseHelpers
