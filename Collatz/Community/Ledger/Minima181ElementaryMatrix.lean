import Collatz.Community.Ledger.Minima181ElementaryData
import Collatz.Community.Ledger.CompleteRunNormalization

/-! Actual bounds for13924 exact entries of the frozen181 growth matrix.
This is an elementary source-bin discharge, using the existing sharp theta
enclosure, actual peak/descent identity and cofactor reward. It needs no
F71, prime/Padé, count, height, supplied Growth or matrix-bound hypothesis.
Zero entries are explicitly OPEN, never asserted as height bounds. No
whole finite-window/rise row or full fine matrix is claimed. Original
elementary, actual-cycle, cofactor and matrix authors retain credit.
GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181ElementaryMatrix
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open CompleteRunNormalization Minima181ActualStates Minima181ElementaryData
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section
variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

/-- The sharp elementary bound, specialized to the actual frozen source bin.
This reuses the already known elementary argument; no new method is claimed. -/
theorem sharp_elementary_bound (s : Fin (heavy w).card) {b j : ℕ}
    (he : edge w s b j) :
    height w s j≤(gamma (phaseState w ha hd hi s b):ℝ)*height w s b := by
  have hmono := target_le_source (descentNodes w s b) (descentValuations w s b)
    (j-b) (edge_descends w ha hd hi s he)
  rw [edge_terminal w s he] at hmono
  have hclock := clock_mono hmono
  simp only [descentNodes,ite_true] at hclock
  change height w s j≤SingleContraction.peakHeight w (phase w s b) at hclock
  have hpeak := SingleContraction.peak_height_identity w ha hd hi (phase w s b)
  change SingleContraction.peakHeight w (phase w s b)=
    height w s b+(theta-1)*((rise w s b:ℝ)-1) at hpeak
  have hr := chronology_rise_reward w ha hd hi s b
  change (rise w s b:ℝ)≤(1-lower (phaseState w ha hd hi s b))*height w s b at hr
  have hrise : (1:ℝ)≤(rise w s b:ℝ) := by exact_mod_cast rise_pos w s b
  have htheta := delta_bounds.2
  change theta≤(deltaHi:ℝ) at htheta
  have hq : 0≤(deltaHi:ℝ)-1 := by norm_num [deltaHi]
  have hm1 : (theta-1)*((rise w s b:ℝ)-1)≤
      ((deltaHi:ℝ)-1)*((rise w s b:ℝ)-1) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right htheta 1) (by linarith only [hrise])
  have hm2 : ((deltaHi:ℝ)-1)*((rise w s b:ℝ)-1)≤
      ((deltaHi:ℝ)-1)*((1-lower (phaseState w ha hd hi s b))*height w s b) :=
    mul_le_mul_of_nonneg_left (by linarith only [hr]) hq
  calc
    _≤SingleContraction.peakHeight w (phase w s b) := hclock
    _=height w s b+(theta-1)*((rise w s b:ℝ)-1) := hpeak
    _≤height w s b+((deltaHi:ℝ)-1)*
        ((1-lower (phaseState w ha hd hi s b))*height w s b) :=
      add_le_add le_rfl (hm1.trans hm2)
    _=(1+((deltaHi:ℝ)-1)*(1-lower (phaseState w ha hd hi s b)))*height w s b := by ring
    _=(gamma (phaseState w ha hd hi s b):ℝ)*height w s b := by rw [gamma_real]

/-- Every positive entry of the literal sparse resource is an actual edge
bound. The sole applicability test says the state pair is covered here. -/
theorem actual_entry_bound (s : Fin (heavy w).card) {b j : ℕ}
    (he : edge w s b j)
    (hc : 0<entry (phaseState w ha hd hi s b) (phaseState w ha hd hi s j)) :
    height w s j≤
      ((entry (phaseState w ha hd hi s b) (phaseState w ha hd hi s j):ℝ)/(2:ℝ)^40)*
        height w s b := by
  have hrat := rational_bound (phaseState w ha hd hi s b) (phaseState w ha hd hi s j) hc
  have hreal : (gamma (phaseState w ha hd hi s b):ℝ)≤
      (entry (phaseState w ha hd hi s b) (phaseState w ha hd hi s j):ℝ)/(2:ℝ)^40 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hrat
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] using hh
  exact (sharp_elementary_bound w ha hd hi s he).trans
    (mul_le_mul_of_nonneg_right hreal (actualClock_pos w hd _).le)

/-- A zero cell records the still-open portion; all other cells are proved
against actual runs, not just finite numeric matrix comparisons. -/
theorem actual_covered_or_open (s : Fin (heavy w).card) {b j : ℕ}
    (he : edge w s b j) :
    entry (phaseState w ha hd hi s b) (phaseState w ha hd hi s j)=0 ∨
    height w s j≤
      ((entry (phaseState w ha hd hi s b) (phaseState w ha hd hi s j):ℝ)/(2:ℝ)^40)*
        height w s b := by
  by_cases hc : 0<entry (phaseState w ha hd hi s b) (phaseState w ha hd hi s j)
  · exact Or.inr (actual_entry_bound w ha hd hi s he hc)
  · exact Or.inl (Nat.eq_zero_of_not_pos hc)

#print axioms sharp_elementary_bound
#print axioms actual_entry_bound
#print axioms actual_covered_or_open
end
end CollatzConjecture.Minima181ElementaryMatrix
