import Mathlib
import Collatz.Community.Ledger.MeanResidualKappa

namespace MeanResidualKappaDiag

open Finset MeanResidualKappa

variable {ι : Type*} [Fintype ι]

theorem kappaMean_nonneg (A : ι → ℂ) : 0 ≤ kappaMean A :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

theorem kappaRes_nonneg (R : ι → ℂ) : 0 ≤ kappaRes R :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

theorem kappa_nonneg (A R : ι → ℂ) : 0 ≤ kappa A R :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

/-- Diagonal bound: each mean frequency term is at most the total mean kappa. -/
theorem normSq_le_kappaMean (A : ι → ℂ) (i : ι) :
    Complex.normSq (A i) ≤ kappaMean A :=
  Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (A j)) (Finset.mem_univ i)

theorem normSq_le_kappaRes (R : ι → ℂ) (i : ι) :
    Complex.normSq (R i) ≤ kappaRes R :=
  Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (R j)) (Finset.mem_univ i)

theorem normSq_add_le_kappa (A R : ι → ℂ) (i : ι) :
    Complex.normSq (A i + R i) ≤ kappa A R :=
  Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (A j + R j)) (Finset.mem_univ i)

/-- Cross term is controlled by the diagonal totals:
    `|2 Re κ_cross| ≤ κ_mean + κ_res`, from the exact decomposition and
    nonnegativity of all three kappas. -/
theorem abs_two_re_cross_le (A R : ι → ℂ) :
    |2 * (kappaCross A R).re| ≤ kappaMean A + kappaRes R := by
  have hdecomp := kappa_decomp A R
  have h1 : 2 * (kappaCross A R).re ≤ kappaMean A + kappaRes R := by
    have := kappa_le A R
    linarith [kappa_nonneg A R]
  have h2 : -(kappaMean A + kappaRes R) ≤ 2 * (kappaCross A R).re := by
    linarith [kappa_nonneg A R, kappaMean_nonneg A, kappaRes_nonneg R]
  exact abs_le.mpr ⟨by linarith, h1⟩

end MeanResidualKappaDiag
