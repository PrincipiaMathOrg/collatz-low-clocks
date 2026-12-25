import Collatz.Community.Ledger.ProtectedCrestMerger

namespace CollatzConjecture.CycleLambdaBounds

open Finset

/-- Conditional upper bound: Lambda = sum log(1+1/(3 x_i)) < k/(3X)
  under min > X, using log(1+t) < t for t > 0. -/
theorem lambda_lt {k : ℕ} {x : Fin k → ℝ} {X : ℝ}
  (hk : 0 < k) (hX : 0 < X) (hmin : ∀ i, X < x i) :
  ∑ i, Real.log (1 + 1 / (3 * x i)) < k / (3 * X) := by
  have hpos : ∀ i : Fin k, 0 < 1 / (3 * x i) := by
    intro i
    have : 0 < x i := hX.trans (hmin i)
    positivity
  have hterm : ∀ i : Fin k, Real.log (1 + 1 / (3 * x i)) < 1 / (3 * X) := by
    intro i
    have h1 : Real.log (1 + 1 / (3 * x i)) < 1 / (3 * x i) := by
      have h := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 1 + 1 / (3 * x i) by have := hpos i; linarith)
      have hne : (1:ℝ) + 1 / (3 * x i) ≠ 1 := by
        have hpi := hpos i
        intro hcon
        have : 1 / (3 * x i) = 0 := by linarith
        linarith
      have h' := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 1 + 1 / (3 * x i) by have := hpos i; linarith) hne
      linarith
    have h2 : 1 / (3 * x i) < 1 / (3 * X) := by
      apply one_div_lt_one_div_of_lt
      · positivity
      · have := hmin i; linarith
    linarith
  calc ∑ i, Real.log (1 + 1 / (3 * x i))
      < ∑ _i : Fin k, 1 / (3 * X) :=
        Finset.sum_lt_sum (fun i _ => le_of_lt (hterm i))
          ⟨⟨0, hk⟩, Finset.mem_univ _, hterm _⟩
    _ = k / (3 * X) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [nsmul_eq_mul]
        ring

/-- D >= 1 style lower bound arithmetic: if Lambda >= log(1+3^-k) and
  Lambda < k/(3X) then log(1+3^-k) < k/(3X). -/
theorem lower_lt_upper {k : ℕ} {X Λ : ℝ}
  (hlow : Real.log (1 + (3:ℝ) ^ (-(k:ℤ))) ≤ Λ)
  (hup : Λ < k / (3 * X)) :
  Real.log (1 + (3:ℝ) ^ (-(k:ℤ))) < k / (3 * X) :=
  lt_of_le_of_lt hlow hup

/-- Fixed-r consequence as explicit hypothesis: k >= 744406 implies r >= 5
  given the fixed-r bound hypothesis. -/
theorem r_ge_five {k r : ℕ} (hk : 744406 ≤ k)
  (hfixed : 744406 ≤ k → 5 ≤ r) : 5 ≤ r :=
  hfixed hk

end CollatzConjecture.CycleLambdaBounds
