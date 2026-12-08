import Collatz.Ledger.ShiftedCorrectionCofactor
import Collatz.Ledger.InfiniteCoefficientStopping

/-! # The uniform shifted correction on a late escaping segment -/

namespace CollatzConjecture

open Filter Function
open scoped Topology

private theorem log_one_add_shiftedCorrectionRatio_eq {x : ℕ} (hx : 0 < x) (h : ℕ) :
    Real.log (1 + (shortcutShiftedCorrection h x : ℝ) /
      ((shortcutSlope h x : ℝ) * ((x : ℝ) + 1))) =
      (∑ j ∈ Finset.range h, shortcutLogCorrection (shortcutStep^[j] x)) +
        Real.log (1 + 1 / (shortcutStep^[h] x : ℝ)) - Real.log (1 + 1 / (x : ℝ)) := by
  let y := shortcutStep^[h] x
  let A : ℝ := (shortcutSlope h x : ℝ) * ((x : ℝ) + 1)
  have hy : 0 < y := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate h x
    change 0 < shortcutStep^[h] x
    rw [← hi]
    exact iterate_collatzStep_pos hx i
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hs : (0 : ℝ) < (shortcutSlope h x : ℝ) := by
    rw [shortcutSlope_eq_three_pow, Nat.cast_pow]
    positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have ha : (2 : ℝ)^h * ((y : ℝ) + 1) = A + shortcutShiftedCorrection h x := by
    dsimp only [A, y]
    exact_mod_cast shortcutShifted_affine h x
  have hNorm : 1 + (shortcutShiftedCorrection h x : ℝ) / A =
      (2 : ℝ)^h * ((y : ℝ) + 1) / A := by
    rw [ha, add_div, div_self hA.ne']
  have hAdd {u : ℝ} (hu : 0 < u) :
      Real.log (u + 1) = Real.log u + Real.log (1 + 1 / u) := by
    rw [← Real.log_mul hu.ne' (by positivity),
      show u * (1 + 1 / u) = u + 1 by field_simp]
  have hlog := log_shortcutIterate_eq_parityDrift_add_correction hx h
  unfold shortcutParityDrift at hlog
  change Real.log (y : ℝ) = _ at hlog
  change Real.log (1 + (shortcutShiftedCorrection h x : ℝ) / A) = _
  rw [hNorm, Real.log_div (by positivity) hA.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, hAdd hyR]
  dsimp only [A]
  rw [Real.log_mul hs.ne' (by positivity), hAdd hxR, hlog]
  ring

/-- The shifted correction, divided by the homogeneous term, has logarithm
bounded by the reciprocal sum including the terminal state. -/
theorem log_one_add_shiftedCorrectionRatio_le {x : ℕ} (hx : 0 < x) (h : ℕ) :
    Real.log (1 + (shortcutShiftedCorrection h x : ℝ) /
      ((shortcutSlope h x : ℝ) * ((x : ℝ) + 1))) ≤
      ∑ j ∈ Finset.range (h + 1), 1 / (shortcutStep^[j] x : ℝ) := by
  have hxTerm : 0 ≤ Real.log (1 + 1 / (x : ℝ)) := by
    apply Real.log_nonneg
    have hnonneg : 0 ≤ 1 / (x : ℝ) := by positivity
    linarith
  have hyTerm : Real.log (1 + 1 / (shortcutStep^[h] x : ℝ)) ≤ 1 / (shortcutStep^[h] x : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (shortcutStep^[h] x : ℝ) by positivity)
    linarith only [hh]
  have hsum : ∑ j ∈ Finset.range h, shortcutLogCorrection (shortcutStep^[j] x) ≤
      ∑ j ∈ Finset.range h, 1 / (shortcutStep^[j] x : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j x
    have hposNat : 0 < shortcutStep^[j] x := hi ▸ iterate_collatzStep_pos hx i
    have hpos : 0 < (shortcutStep^[j] x : ℝ) := by exact_mod_cast hposNat
    exact (shortcutLogCorrection_le _).trans
      (div_le_div_of_nonneg_left zero_le_one hpos (by linarith only [hpos]))
  rw [log_one_add_shiftedCorrectionRatio_eq hx, Finset.sum_range_succ]
  exact (sub_le_self _ hxTerm).trans (add_le_add hsum hyTerm)

/-- On a positive escaping orbit the normalized shifted correction tends
to zero uniformly over every finite endpoint of a late segment. -/
theorem eventually_shiftedCorrectionRatio_lt_of_unbounded {n : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, ∀ h : ℕ,
      (shortcutShiftedCorrection h (shortcutStep^[t] n) : ℝ) /
        ((shortcutSlope h (shortcutStep^[t] n) : ℝ) *
          ((shortcutStep^[t] n : ℝ) + 1)) < η := by
  let f (j : ℕ) : ℝ := 1 / (shortcutStep^[j] n : ℝ)
  have hs : Summable f := summable_shortcutReciprocals_of_unbounded hn hu
  have hlog : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  have ht := (tendsto_sum_nat_add f).eventually (eventually_lt_nhds hlog)
  filter_upwards [ht] with t ht
  intro h
  let x := shortcutStep^[t] n
  let A : ℝ := (shortcutSlope h x : ℝ) * ((x : ℝ) + 1)
  let E : ℝ := shortcutShiftedCorrection h x
  have hx : 0 < x := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate t n
    change 0 < shortcutStep^[t] n
    rw [← hi]
    exact iterate_collatzStep_pos hn i
  have hA : 0 < A := by
    dsimp [A]
    rw [shortcutSlope_eq_three_pow, Nat.cast_pow]
    positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hsum : ∑ j ∈ Finset.range (h + 1), 1 / (shortcutStep^[j] x : ℝ) =
      ∑ j ∈ Finset.range (h + 1), f (j + t) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [f, x, iterate_add_apply]
  have hupper := ((summable_nat_add_iff (f := f) t).2 hs).sum_le_tsum
    (Finset.range (h + 1)) (fun _ _ => by dsimp [f]; positivity)
  have hbound := log_one_add_shiftedCorrectionRatio_le hx h
  change Real.log (1 + E / A) ≤ _ at hbound
  have hlt : Real.log (1 + E / A) < Real.log (1 + η) :=
    ((hbound.trans_eq hsum).trans hupper).trans_lt ht
  exact (add_lt_add_iff_left 1).1 ((Real.log_lt_log_iff (by positivity) (by positivity)).1 hlt)

/-- The common-factor lower product bound holds at every nonzero correction
on every sufficiently late window of an escaping orbit, given the finite cover. -/
theorem eventually_shiftedCorrection_localProduct_ge_of_unbounded {S : Finset ℕ} {ε : ℝ}
    (h2 : 2 ∈ S) (hcover : CorrectionFiniteSlopeCover S ε) {n : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∀ᶠ t : ℕ in atTop, ∀ h : ℕ,
      let x := shortcutStep^[t] n
      let A := shortcutSlope h x * (x + 1)
      let E := shortcutShiftedCorrection h x
      let g := A.gcd E
      0 < E → correctionCofactor S g ^ 2 * ((A / g : ℕ) : ℝ) ^ (-ε) ≤
        correctionLocalProduct S A E := by
  obtain ⟨η, hη, hproduct⟩ := correctionLocalProduct_ge_commonFactor_of_small_ratio h2 hcover
  filter_upwards [eventually_shiftedCorrectionRatio_lt_of_unbounded hn hu hη] with t hsmall
  intro h
  let x := shortcutStep^[t] n
  let A := shortcutSlope h x * (x + 1)
  let E := shortcutShiftedCorrection h x
  let g := A.gcd E
  change 0 < E → correctionCofactor S g ^ 2 * ((A / g : ℕ) : ℝ) ^ (-ε) ≤
    correctionLocalProduct S A E
  intro hE
  have hA : 0 < A := by
    dsimp [A]
    rw [shortcutSlope_eq_three_pow]
    positivity
  have hg : 0 < g := Nat.gcd_pos_of_pos_left E hA
  have ha : g * (A / g) = A := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left A E))
  have he : g * (E / g) = E := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right A E))
  have haPos : 0 < A / g := Nat.div_pos (Nat.le_of_dvd hA (Nat.gcd_dvd_left A E)) hg
  have hePos : 0 < E / g := Nat.div_pos (Nat.le_of_dvd hE (Nat.gcd_dvd_right A E)) hg
  have hratio : (E : ℝ) / (A : ℝ) < η := by
    simpa only [A, E, x, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hsmall h
  have hscaled : ((E / g : ℕ) : ℝ) / ((A / g : ℕ) : ℝ) = (E : ℝ) / (A : ℝ) := by
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    calc
      _ = ((g : ℝ) * ((E / g : ℕ) : ℝ)) / ((g : ℝ) * ((A / g : ℕ) : ℝ)) :=
        (mul_div_mul_left _ _ hgR).symm
      _ = _ := by rw [← Nat.cast_mul, ← Nat.cast_mul, he, ha]
  have hp := hproduct g (A / g) (E / g) hg haPos hePos (hscaled.trans_lt hratio)
  rwa [ha, he] at hp

#print axioms log_one_add_shiftedCorrectionRatio_le
#print axioms eventually_shiftedCorrectionRatio_lt_of_unbounded
#print axioms eventually_shiftedCorrection_localProduct_ge_of_unbounded

end CollatzConjecture
