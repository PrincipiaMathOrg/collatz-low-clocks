import Collatz.Community.Ledger.HeightOneE4Factors
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.RingTheory.PowerSeries.Expand

namespace CollatzConjecture.HeightOneJacobiChargeSeries
open HeightOneE4Factors (cut scale coefficient baseCoeff)
open HeightOneBuyerCoefficient (readAt selected)

noncomputable def E4 : PowerSeries ℂ :=
  UpperHalfPlane.qExpansion 1 (ModularForm.E (k := 4) (by decide))

theorem normalized_E4 (n : ℕ) : PowerSeries.coeff n E4 = (baseCoeff n : ℂ) := by
  unfold E4
  rw [EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 4) (by decide : Even 4)]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]
  by_cases hn : n = 0 <;> norm_num [baseCoeff,hn]

noncomputable def filterSeries (p : ℕ) (hp : p ≠ 0) (z : ℤ) (f : PowerSeries ℂ) :=
  f - (z:ℂ) • (PowerSeries.expand p hp f)

private theorem filter_coeff (p : ℕ) (hp : p ≠ 0) (z : ℤ) (f : PowerSeries ℂ)
    (g : ℕ → ℤ) (hg : ∀ n, PowerSeries.coeff n f = (g n : ℂ)) (n : ℕ) :
    PowerSeries.coeff n (filterSeries p hp z f) = (cut p z g n : ℂ) := by
  simp only [filterSeries, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_expand, hg, cut]
  by_cases hd : p ∣ n <;> simp [hd]

noncomputable def series (leading : Bool) : PowerSeries ℂ :=
  filterSeries 3 (by decide) (scale 3 leading) (filterSeries 2 (by decide) (scale 2 leading) E4)

theorem series_coeff (leading : Bool) (n : ℕ) :
    PowerSeries.coeff n (series leading) = (coefficient leading n : ℂ) := by
  exact filter_coeff 3 (by decide) _ _ _
    (filter_coeff 2 (by decide) _ _ _ normalized_E4) n

/-- Scalar q-series in the single lattice charge of squared norm 2r. -/
noncomputable def atCharge (r : ℕ) : PowerSeries ℂ :=
  PowerSeries.X^r * (series true + Complex.I • series false)

theorem actual_coeff (b r : ℕ) :
    PowerSeries.coeff b (atCharge r) = ((readAt b r).1 : ℂ) +
      Complex.I * ((readAt b r).2 : ℂ) := by
  rw [atCharge, PowerSeries.coeff_X_pow_mul']
  by_cases h : r ≤ b
  · have real := HeightOneE4Factors.shifted b r true
    have imag := HeightOneE4Factors.shifted b r false
    simp only [not_lt.mpr h, ite_false, Bool.false_eq_true, ite_true] at real imag
    simp only [ite_eq_left h, map_add, PowerSeries.coeff_smul, smul_eq_mul,
      series_coeff, real, imag, Int.cast_natCast]
  · have lt := Nat.lt_of_not_ge h
    simp [h, readAt, lt]

def observed (z : ℂ) (D : ℕ) : Prop :=
  ∃ A C : ℕ, z = (A:ℂ) + Complex.I*(C:ℂ) ∧ 0 < A ∧ A*D^3 ∣ C

theorem observed_iff (b r D : ℕ) :
    observed (PowerSeries.coeff b (atCharge r)) D ↔ selected b r D := by
  rw [actual_coeff]
  constructor
  · rintro ⟨A,C,eqn,pos,divides⟩
    have hr := congrArg Complex.re eqn
    have hi := congrArg Complex.im eqn
    simp at hr hi
    exact ⟨hr.symm ▸ pos, hr.symm ▸ hi.symm ▸ divides⟩
  · rintro ⟨pos,divides⟩
    exact ⟨_,_,rfl,pos,divides⟩

end CollatzConjecture.HeightOneJacobiChargeSeries

#print axioms CollatzConjecture.HeightOneJacobiChargeSeries.actual_coeff
#print axioms CollatzConjecture.HeightOneJacobiChargeSeries.observed_iff
