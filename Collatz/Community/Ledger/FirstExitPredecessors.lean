import Collatz.Community.Ledger.OddClockPredecessors
import Collatz.Ledger.OddMergerObstruction
import Collatz.Ledger.BoundedOrbitDensity

/-!
# Odd predecessors under simultaneous time and height restrictions

The same ordinary prefix reaches a in time ≤ (523/50) log(x/a) and
stays under the source cutoff N. A divergent orbit would force a single
first exit, with controlled differences of arrival times, at every H ≥ N.

Uses the physical paths and growth estimates in Lech Mazur's
Geom2ShiftedWideSymmetricWholeHistoryOrdinaryClock (2026, Apache-2.0),
adapted to bound each interior height. See the project notices.
All counts refer to original positive starts.
-/

namespace CollatzConjecture.FirstExitPredecessors

/-- A directed path contained in the interval ending at H. -/
def Inside (H x y : ℕ) : Prop :=
  ∃ i : ℕ, collatzStep^[i] x = y ∧ ∀ j ≤ i, collatzStep^[j] x ≤ H

variable {H K x y z : ℕ}

theorem Inside.refl (hx : x ≤ H) : Inside H x x := by
  exact ⟨0, rfl, by simpa using hx⟩

theorem Inside.step (hx : x ≤ H) (hy : collatzStep x ≤ H) : Inside H x (collatzStep x) := by
  refine ⟨1, rfl, ?_⟩
  intro i hi
  interval_cases i
  · exact hx
  · exact hy

theorem Inside.mono (h : Inside H x y) (hle : H ≤ K) : Inside K x y := by
  obtain ⟨i, hi, hbound⟩ := h
  exact ⟨i, hi, fun j hj => (hbound j hj).trans hle⟩

theorem Inside.trans (h : Inside H x y) (k : Inside H y z) : Inside H x z := by
  obtain ⟨i, rfl, hi⟩ := h
  obtain ⟨j, rfl, hj⟩ := k
  refine ⟨j + i, Function.iterate_add_apply .., ?_⟩
  intro t ht
  rcases le_total t i with hti | hit
  · exact hi t hti
  · have hh := hj (t - i) (by omega)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hit] at hh
    exact hh

end CollatzConjecture.FirstExitPredecessors

/-!
# A stopped slope count on one complete dyadic interval

All estimates count original inputs. No distribution of a selected subset is assumed.
The slope in the project is the numerator. The denominator at time t is 2^t.
-/

namespace CollatzConjecture.FirstExitPredecessors

open Finset
open scoped Classical

/-- All shortcut slopes through t are at most A. -/
def Safe (A t n : ℕ) : Prop := ∀ j ≤ t, shortcutSlope j n ≤ A * 2^j

private noncomputable def credit (A t n : ℕ) : ℕ :=
  if Safe A t n then shortcutSlope t n else A * 2^t

private theorem safe_child (A t n : ℕ) : Safe A t (n + 2^t) ↔ Safe A t n := by
  have he (j : ℕ) (hj : j ≤ t) : shortcutSlope j (n + 2^t) = shortcutSlope j n := by
    obtain ⟨q, hq⟩ := pow_dvd_pow (2 : ℕ) hj
    rw [hq, shortcutSlope_add_pow]
  exact ⟨fun h j hj => (he j hj) ▸ h j hj, fun h j hj => (he j hj).symm ▸ h j hj⟩

private theorem siblings (t n : ℕ) :
    shortcutSlope (t+1) n + shortcutSlope (t+1) (n+2^t) = 4 * shortcutSlope t n := by
  have hshift := shortcutIterate_add_pow t n 1
  rw [mul_one, mul_one, shortcutSlope_eq_three_pow] at hshift
  have hh : Odd ((3 : ℕ) ^ shortcutOddCount t n) := (by decide : Odd (3 : ℕ)).pow
  have hflip : Even (shortcutStep^[t] (n+2^t)) ↔ ¬Even (shortcutStep^[t] n) := by
    rw [hshift, Nat.even_iff, Nat.even_iff]
    have := Nat.odd_iff.mp hh
    omega
  have hs : shortcutSlope t (n + 2^t) = shortcutSlope t n := by
    simpa only [mul_one] using shortcutSlope_add_pow t n 1
  rw [shortcutSlope_add, shortcutSlope_add, hs]
  simp only [shortcutSlope, hflip]
  split_ifs <;> ring

private theorem credit_next {A t n : ℕ} (h : Safe A t n) :
    credit A (t+1) n ≤ shortcutSlope (t+1) n := by
  unfold credit
  split
  · exact le_rfl
  · rename_i hn
    by_contra! hlt
    apply hn
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with he | he
    · exact he.symm ▸ hlt.le
    · exact h j (Nat.le_of_lt_succ he)

private theorem credit_stopped {A t n : ℕ} (h : ¬ Safe A t n) :
    credit A (t+1) n = A * 2^(t+1) := by
  have hn : ¬ Safe A (t+1) n := fun hs => h (fun j hj => hs j (by omega))
  exact ite_eq_right hn

private theorem credit_pair (A t n : ℕ) :
    credit A (t+1) n + credit A (t+1) (n+2^t) ≤ 4 * credit A t n := by
  by_cases h : Safe A t n
  · refine (Nat.add_le_add (credit_next h) (credit_next ((safe_child A t n).mpr h))).trans ?_
    rw [siblings, credit, ite_eq_left h]
  · have hn := mt (safe_child A t n).mp h
    rw [credit_stopped h, credit_stopped hn, credit, ite_eq_right h, pow_succ]
    exact le_of_eq (by ring)

private theorem credit_sum {A : ℕ} (hA : 1 ≤ A) (t : ℕ) :
    ∑ n ∈ range (2^t), credit A t n ≤ 2^t * 2^t := by
  induction t with
  | zero =>
    have h : Safe A 0 0 := by simpa [Safe, shortcutSlope] using hA
    simp [credit, h, shortcutSlope]
  | succ t ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add]
    simp_rw [show ∀ n : ℕ, 2^t + n = n + 2^t from fun _ => Nat.add_comm ..]
    rw [← sum_add_distrib]
    refine (sum_le_sum (fun n _ => credit_pair A t n)).trans ?_
    rw [← mul_sum]
    exact (Nat.mul_le_mul_left 4 ih).trans (by ring_nf; exact le_rfl)

/-- At most a fraction 1/A of the inputs ever exceed slope A through clock t. -/
theorem crossing_count {A : ℕ} (hA : 1 ≤ A) (t : ℕ) :
    ((range (2^t)).filter fun n => ¬Safe A t n).card * A ≤ 2^t := by
  let s := (range (2^t)).filter fun n => ¬Safe A t n
  have hl : ∑ n ∈ s, credit A t n = s.card * A * 2^t := by
    have hs : ∀ n ∈ s, credit A t n = A * 2^t := by
      intro n hn
      exact ite_eq_right (mem_filter.mp hn).2
    rw [sum_congr rfl hs, sum_const, smul_eq_mul, Nat.mul_assoc]
  have hu : ∑ n ∈ s, credit A t n ≤ 2^t * 2^t :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (credit_sum hA t)
  rw [hl] at hu
  exact Nat.le_of_mul_le_mul_right hu (by positivity)

/-- Use the project's exact quotient identity at small times or at small odd counts. -/
theorem small_slope_or_few_odds {A m x : ℕ} (hA : 1 ≤ A) (hx : x < 2^(2*m))
    (h : Safe A (2*m) x) {t : ℕ} (ht : shortcutSlope t x ≤ 3^m) :
    shortcutStep^[t] x ≤ A * 2^(2*m) := by
  rcases le_total t (2*m) with he | he
  · let d := 2^(2*m-t)
    have hd : 2^t * d = 2^(2*m) := by
      dsimp [d]
      rw [← pow_add, Nat.add_sub_of_le he]
    have hb := (shortcutIterate_lt_slope_mul_iff t x d).mpr (hd.symm ▸ hx)
    exact hb.le.trans ((Nat.mul_le_mul_right d (h _ he)).trans (by rw [Nat.mul_assoc, hd]))
  · have hb := (shortcutIterate_lt_slope_mul_iff t x 1).mpr (by
      rw [mul_one]
      exact hx.trans_le (Nat.pow_le_pow_right (by decide) he))
    rw [mul_one] at hb
    have hm : 3^m ≤ (2 : ℕ)^(2*m) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    exact hb.le.trans (ht.trans (hm.trans (Nat.le_mul_of_pos_left _ hA)))

end CollatzConjecture.FirstExitPredecessors

/-!
# Height control between the three clocks
Transfer the shortcut slope count to Syracuse states, then restore every ordinary peak.
-/

namespace CollatzConjecture.FirstExitPredecessors

open Erdos1135.Tao

private theorem halves (s y : ℕ) :
    shortcutStep^[s] (2^s * y) = y ∧ shortcutSlope s (2^s * y) = 1 := by
  induction s with
  | zero => simp [shortcutSlope]
  | succ s ih =>
    have he : Even (2^(s+1) * y) := by
      exact ⟨2^s * y, by rw [pow_succ]; ring⟩
    have hu : shortcutStep (2^(s+1) * y) = 2^s * y := by
      rw [shortcutStep, ite_eq_left he, pow_succ', mul_assoc]
      omega
    rw [Function.iterate_succ_apply, shortcutSlope, ite_eq_left he, one_mul, hu]
    exact ih

theorem shortcut_to_syracuse {x : ℕ} (h : Odd x) (j : ℕ) :
    ∃ t, shortcutStep^[t] x = syracuse^[j] x ∧ shortcutSlope t x = 3^j := by
  induction j generalizing x with
  | zero => exact ⟨0, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (syracuseExponent_pos_of_odd h).ne'
    have hne := Nat.not_even_iff_odd.mpr h
    have hstep : shortcutStep x = 2^s * syracuse x := by
      rw [shortcutStep, ite_eq_right hne, ← two_pow_syracuseExponent_mul_syracuse,
        hs, pow_succ', mul_assoc]
      omega
    obtain ⟨t, ht, ht'⟩ := ih (syracuse_odd x)
    obtain ⟨hvalue, hslope⟩ := halves s (syracuse x)
    refine ⟨s+t+1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hstep, Nat.add_comm s t, Function.iterate_add_apply,
        hvalue, Function.iterate_succ_apply, ht]
    · rw [shortcutSlope, ite_eq_right hne, hstep, shortcutSlope_add, hvalue, hslope, ht',
        pow_succ', one_mul]

private theorem ordinary_halves (s y H : ℕ) (h : 2^s * y ≤ H) : Inside H (2^s * y) y := by
  induction s with
  | zero =>
    simp only [pow_zero, one_mul] at h ⊢
    exact Inside.refl h
  | succ s ih =>
    have he : Even (2^(s+1) * y) := ⟨2^s * y, by rw [pow_succ]; ring⟩
    have hv : collatzStep (2^(s+1) * y) = 2^s * y := by
      rw [collatzStep, ite_eq_left he, pow_succ', mul_assoc]
      omega
    have hb : 2^s * y ≤ H := by rw [pow_succ', mul_assoc] at h; omega
    have hstep := Inside.step h (hv.trans_le hb)
    rw [hv] at hstep
    exact hstep.trans (ih hb)

theorem ordinary_syracuse_step {x K : ℕ} (h : Odd x) (hk : x ≤ K) :
    Inside (4*K) x (syracuse x) := by
  have hp := Odd.pos h
  have hv : collatzStep x = 2^(syracuseExponent x) * syracuse x := by
    rw [collatzStep, ite_eq_right (Nat.not_even_iff_odd.mpr h),
      two_pow_syracuseExponent_mul_syracuse]
  have hb : collatzStep x ≤ 4*K := by rw [hv, two_pow_syracuseExponent_mul_syracuse]; omega
  have ht := Inside.step (by omega : x ≤ 4*K) hb
  rw [hv] at ht hb
  exact ht.trans (ordinary_halves _ _ _ hb)

theorem ordinary_of_odd_ceiling {x d K : ℕ} (h : Odd x) (hb : ∀ j ≤ d, syracuse^[j] x ≤ K) :
    Inside (4*K) x (syracuse^[d] x) := by
  induction d with
  | zero =>
    have : x ≤ K := hb 0 le_rfl
    exact Inside.refl (by omega)
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact (ih (fun j hj => hb j (by omega))).trans
      (ordinary_syracuse_step (syracuse_iterate_odd _ _ h) (hb d (by omega)))

/-- Every solution of the late-height estimate gives bounded paths except on
the explicit crossing set. -/
theorem inside_of_late_estimate {A m x d : ℕ} (hA : 1 ≤ A) (hx : x < 2^(2*m))
    (h : Odd x) (hs : Safe A (2*m) x)
    (hlate : ∀ j, m ≤ j → j ≤ d → syracuse^[j] x ≤ x) :
    Inside (4*(A * 2^(2*m))) x (syracuse^[d] x) := by
  apply ordinary_of_odd_ceiling h
  intro j hj
  rcases le_total j m with hm | hm
  · obtain ⟨t, ht, ht'⟩ := shortcut_to_syracuse h j
    rw [← ht]
    exact small_slope_or_few_odds hA hx hs (ht'.trans_le (Nat.pow_le_pow_right (by decide) hm))
  · exact (hlate j hm hj).trans (hx.le.trans (Nat.le_mul_of_pos_left _ hA))

end CollatzConjecture.FirstExitPredecessors

/-!
# Height control after the initial m Syracuse steps

b is the largest floor of a selected path. Charge each complete block for its
depth. At an interior point use the cost of just the current block.
-/

namespace CollatzConjecture.FirstExitPredecessors

open Erdos1135.Tao
open Erdos1135.ND.PositiveDensity

/-- The endpoint has the sharper budget, needed for appending the next block. -/
def Envelope (x y d b : ℕ) : Prop :=
  Real.log (y : ℝ) + 13/100 * (d : ℝ) ≤ Real.log (x : ℝ) + (b : ℝ)/4 ∧
  ∀ j ≤ d, Real.log ((syracuse^[j] x : ℕ) : ℝ) + 13/100 * (j : ℝ) ≤
    Real.log (x : ℝ) + 2 * (b : ℝ)

private theorem log2upper : Real.log 2 ≤ 7/10 := Real.log_two_lt_d9.le.trans (by norm_num)

private theorem log4upper : Real.log 4 ≤ 14/10 := by
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  linarith only [log2upper]

private theorem log43lower : (28/100 : ℝ) ≤ Real.log (4/3) := by
  have ht := Real.sum_range_le_log_div (x := (1/7 : ℝ)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at ht
  linarith only [ht]

theorem block_price {b d : ℕ} (hb : 200 ≤ b) (hd : d ≤ 2*(b+1)) :
    13/100 * (d : ℝ) + Real.log 4 ≤ (b : ℝ) * Real.log (4/3) := by
  have hb' : (200 : ℝ) ≤ b := by exact_mod_cast hb
  have hd' : (d : ℝ) ≤ 2*((b : ℝ)+1) := by exact_mod_cast hd
  linarith only [hd', hb', log4upper, mul_le_mul_of_nonneg_left log43lower (Nat.cast_nonneg b)]

theorem shift_price {b r u : ℕ} (hb : 200 ≤ b) (hr : 10*r ≤ 3*b+5) :
    ((r : ℝ) - u) * Real.log 2 ≤ (b : ℝ)/4 := by
  have hb' : (200 : ℝ) ≤ b := by exact_mod_cast hb
  have hr' : 10*(r : ℝ) ≤ 3*(b : ℝ)+5 := by exact_mod_cast hr
  have hu : 0 ≤ (u : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg u)
    (Real.log_nonneg (by norm_num))
  linarith only [hb', hr', hu, mul_le_mul_of_nonneg_left log2upper (Nat.cast_nonneg r)]

private theorem interior {x b j : ℕ} (hx : Odd x) (hb : 200 ≤ b) (hj : j ≤ 2*(b+1)) :
    Real.log ((syracuse^[j] x : ℕ) : ℝ) + 13/100 * (j : ℝ) ≤
      Real.log (x : ℝ) + 7/4 * (b : ℝ) := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx.pos
  have hp : (0 : ℝ) < (syracuse^[j] x : ℕ) := by
    exact_mod_cast (syracuse_iterate_odd j _ hx).pos
  have hstep : ((syracuse^[j] x : ℕ) : ℝ) ≤ (2 : ℝ)^j * x := by
    exact_mod_cast syracuse_iterate_le_twoPow_mul j x hx
  have hlog := Real.log_le_log hp hstep
  rw [Real.log_mul (by positivity) hx'.ne', Real.log_pow] at hlog
  have hb' : (200 : ℝ) ≤ b := by exact_mod_cast hb
  have hj' : (j : ℝ) ≤ 2*((b : ℝ)+1) := by exact_mod_cast hj
  linarith only [hlog, hj', hb', mul_le_mul_of_nonneg_left log2upper (Nat.cast_nonneg j)]

theorem envelope_first {x y d b r u : ℕ} (hx : Odd x) (hb : 200 ≤ b)
    (hd : d ≤ 2*(b+1)) (hr : 10*r ≤ 3*b+5)
    (hg : Real.log (y : ℝ) + (b : ℝ) * Real.log (4/3) +
       ((u : ℝ) - (r : ℝ)) * Real.log 2 - Real.log 4 ≤ Real.log (x : ℝ)) :
    Envelope x y d b := by
  constructor
  · linarith only [hg, block_price hb hd, shift_price (u := u) hb hr]
  · intro j hj
    linarith only [interior hx hb (hj.trans hd), Nat.cast_nonneg (α := ℝ) b]

theorem Envelope.append {x y z d f b e : ℕ} (h : Envelope x y d b)
    (hxy : syracuse^[d] x = y) (hy : Odd y) (hf : 200 ≤ f) (hfb : f ≤ b)
    (he : e ≤ 2*(f+1))
    (hg : Real.log (z : ℝ) + (f : ℝ) * Real.log (4/3) - Real.log 4 ≤ Real.log (y : ℝ)) :
    Envelope x z (d+e) b := by
  constructor
  · rw [Nat.cast_add]
    linarith only [hg, h.1, block_price hf he]
  · intro j hj
    rcases le_total j d with hsmall | hlarge
    · exact h.2 j hsmall
    · have hstep := interior hy (hf.trans hfb) (show j - d ≤ 2*(b+1) by omega)
      have hi : syracuse^[j] x = syracuse^[j-d] y := by
        rw [← hxy, ← Function.iterate_add_apply, Nat.sub_add_cancel hlarge]
      rw [hi]
      rw [Nat.cast_sub hlarge] at hstep
      linarith only [hstep, h.1]

theorem final_floor_small {B b f m x : ℕ}
    (hx : 0 < x) (hY : x ≤ 2^(2*m)) (hm : 80*f ≤ m)
    (hfloor : 100*b ≤ 100*f+B)
    (hscale : (64/225+1/1000 : ℝ) * (B : ℝ) ≤ Real.log (x : ℝ)) : 16*b ≤ m := by
  have hlow : (0 : ℝ) < x := by exact_mod_cast hx
  have hhigh : (x : ℝ) ≤ (2 : ℝ)^(2*m) := by exact_mod_cast hY
  have hl := Real.log_le_log hlow hhigh
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hl
  have hfloor' : 100*(b : ℝ) ≤ 100*(f : ℝ)+B := by exact_mod_cast hfloor
  have hm' : 80*(f : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hres : 16*(b : ℝ) ≤ (m : ℝ) := by
    linarith only [hl, hscale, hfloor', hm', Nat.cast_nonneg (α := ℝ) m,
      mul_le_mul_of_nonneg_left log2upper (Nat.cast_nonneg m)]
  exact_mod_cast hres

theorem Envelope.late {x y d b m : ℕ} (h : Envelope x y d b) (hx : Odd x)
    (hm : 16*b ≤ m) : ∀ j, m ≤ j → j ≤ d → syracuse^[j] x ≤ x := by
  intro j hj hjd
  have hm' : 16*(b : ℝ) ≤ (j : ℝ) := by exact_mod_cast hm.trans hj
  have hlog : Real.log ((syracuse^[j] x : ℕ) : ℝ) ≤ Real.log (x : ℝ) := by
    linarith only [h.2 j hjd, hm', Nat.cast_nonneg (α := ℝ) j]
  have hs : (0 : ℝ) < (syracuse^[j] x : ℕ) := by
    exact_mod_cast (syracuse_iterate_odd j _ hx).pos
  have ht : (0 : ℝ) < x := by exact_mod_cast hx.pos
  exact_mod_cast (Real.log_le_log_iff hs ht).mp hlog

end CollatzConjecture.FirstExitPredecessors

/-!
# Apply the envelope to Mazur's selected paths

This file uses the inductive decomposition and physical growth bounds in
Geom2ShiftedWideSymmetricWholeHistoryOrdinaryClock (Lech Mazur, 2026).
Modified here to track every interior height from above.
-/

namespace CollatzConjecture.FirstExitPredecessors

open Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

private theorem floor_le_last (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) : U.floor ≤ (U.forwardIterate cap n).floor := by
  induction n generalizing U cap with
  | zero => exact le_rfl
  | succ n ih =>
    have h : U.floor ≤ (U.next (cap 0)).floor := by
      change U.floor ≤ U.floor + U.floor / 100
      omega
    exact h.trans (ih (U.next (cap 0)) (ndGeom2RootSideCapTail cap))

theorem terminalPath_envelope (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) :
    Envelope (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
      (U.state.root (fullTerminalAncestor z)) (U.fullTerminalPath cap n shift K z).depth
      (U.forwardIterate cap n).floor := by
  induction n generalizing U cap with
  | zero =>
    have hb := U.floor_twoHundred
    have h9 : ∀ _ : U.state.Label, 9 ≤ U.floor := fun _ => by omega
    have hx := (U.fullTerminalPath cap 0 shift K z).sourceOdd
    have hroot : ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
      (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i)
    have hg := rootSidePhysicalBlock_log_source_growth U.state.root_odd h9 hroot z
    have hd := ndGeom2ShiftedWideSymmetricSelectedDepth_le_two_mul_add_one
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_depth_mem z)
    let d := ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z
    have hdepth : (U.fullTerminalPath cap 0 shift K z).depth ≤ 2*(U.floor+1) := by
      change 0 + d ≤ 2*(U.floor+1)
      change d ≤ 2*U.floor+1 at hd
      omega
    exact envelope_first hx hb hdepth
      (ten_mul_ndGeom2ShiftedWideSymmetricShiftRadius_le_three_mul_add_five hb) hg
  | succ n ih =>
    let V := U.next (cap 0)
    let cap' := ndGeom2RootSideCapTail cap
    let first := U.forwardFirstIncidence cap n
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
    let edge := ndGeom2PredictableRootSideUnitChildIncidence.toPhysical first
    let e := ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth edge
    let p := V.fullTerminalPath cap' n shift K z
    have ht := ih V cap' shift z
    have hb := U.floor_twoHundred
    have h9 : ∀ _ : U.state.Label, 9 ≤ U.floor := fun _ => by omega
    have hroot : ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
      (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i)
    have hg := rootSidePhysicalBlock_log_source_growth U.state.root_odd h9 hroot edge
    change Real.log (U.state.root (fullTerminalAncestor z) : ℝ) +
      (U.floor : ℝ) * Real.log (4/3) +
      ((ndGeom2ShiftedWideSymmetricShiftRadius U.floor : ℝ) -
        ndGeom2ShiftedWideSymmetricShiftRadius U.floor) * Real.log 2 - Real.log 4 ≤
      Real.log (V.state.root (fullTerminalAncestor z) : ℝ) at hg
    simp only [sub_self, zero_mul, add_zero] at hg
    have hd := ndGeom2ShiftedWideSymmetricSelectedDepth_le_two_mul_add_one
      (ndGeom2PredictableRootSideBoundedOvershootIncidence_depth_mem edge)
    change e ≤ 2*U.floor+1 at hd
    exact ht.append p.terminal_eq (V.state.root_odd _) hb (floor_le_last U cap (n+1))
      (show e ≤ 2*(U.floor+1) by omega) hg

theorem terminalPath_late (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (hb : 32^5 ≤ U.floor) (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K)
    {m : ℕ} (hm : 80*U.floor ≤ m)
    (hx : ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z < 2^(2*m)) :
    ∀ j, m ≤ j → j ≤ (U.fullTerminalPath cap n shift K z).depth →
      Erdos1135.Tao.syracuse^[j] (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) ≤
        ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z := by
  have ho := (U.fullTerminalPath cap n shift K z).sourceOdd
  have hf := final_floor_small ho.pos hx.le hm
    (U.hundred_mul_forwardFloor_le_initial_add_fullClockFloorSum cap n)
    (U.fullTerminalPath_log_source_ge_floorSum hb cap n shift K z)
  exact (terminalPath_envelope U cap n shift K z).late ho hf

end CollatzConjecture.FirstExitPredecessors

namespace CollatzConjecture.FirstExitPredecessors

open OddClockPredecessors Finset
open scoped Classical

/-- Select a power of four at a constant factor below N. -/
theorem select_scale {K M N : ℕ} (hK : 0 < K) (hN : K * 4^M ≤ N) :
    ∃ m ≥ M, K * 2^(2*m) ≤ N ∧ N < 4 * K * 2^(2*m) := by
  let m := Nat.log 4 (N / K)
  have hl : 4^M ≤ N / K := (Nat.le_div_iff_mul_le hK).mpr (by rwa [Nat.mul_comm])
  have hd : 0 < N / K := lt_of_lt_of_le (by positivity) hl
  have hm : M ≤ m := Nat.le_log_of_pow_le (by decide) hl
  have hsmall : 4^m ≤ N / K := Nat.pow_log_le_self _ hd.ne'
  have hlarge : N / K < 4^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨m, hm, ?_, ?_⟩
  · rw [pow_mul, show (2 : ℕ)^2 = 4 by decide, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hK).mp hsmall
  · have hh := (Nat.div_lt_iff_lt_mul hK).mp hlarge
    rw [pow_succ] at hh
    rw [pow_mul, show (2 : ℕ)^2 = 4 by decide]
    exact hh.trans_eq (by ring)

theorem reaches_fits {a r : ℕ} (h : reachesTarget a r) : ∃ K : ℕ, Inside K r a := by
  obtain ⟨i, hi⟩ := h
  exact ⟨∑ j ∈ range (i+1), collatzStep^[j] r, i, hi, fun j hj =>
    single_le_sum (f := fun t => collatzStep^[t] r) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega))⟩

private theorem keep_half {A m : ℕ} {η : ℝ} (hA : 1 ≤ A)
    (hηA : 1 ≤ η / 2 * A) {s : Finset ℕ}
    (hs : ∀ x ∈ s, x < 2^(2*m)) (hcard : η * (2 : ℝ)^(2*m) ≤ (s.card : ℝ)) :
    η / 2 * (2 : ℝ)^(2*m) ≤ ((s.filter (Safe A (2*m))).card : ℝ) := by
  let t := s.filter (fun x => ¬Safe A (2*m) x)
  have hsub : t ⊆ (range (2^(2*m))).filter (fun x => ¬Safe A (2*m) x) := by
    intro x hx
    obtain ⟨hxs, hn⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (hs x hxs), hn⟩
  have hbad : t.card * A ≤ 2^(2*m) :=
    (Nat.mul_le_mul_right A (card_le_card hsub)).trans (crossing_count hA _)
  have hbad' : (t.card : ℝ) * A ≤ (2 : ℝ)^(2*m) := by exact_mod_cast hbad
  have hb : (t.card : ℝ) ≤ η / 2 * (2 : ℝ)^(2*m) := by
    apply (mul_le_mul_iff_left₀ (by exact_mod_cast hA : (0 : ℝ) < A)).mp
    calc
      _ ≤ (2 : ℝ)^(2*m) := hbad'
      _ ≤ η / 2 * A * (2 : ℝ)^(2*m) := le_mul_of_one_le_left (by positivity) hηA
      _ = _ := by ring
  have hsum : ((s.filter (Safe A (2*m))).card : ℝ) + t.card = s.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := s) (Safe A (2*m))
  linarith only [hsum, hb, hcard]

private theorem selected_path {m x r A : ℕ} (h : Selected r x) (hA : 1 ≤ A)
    (hm : 80 * 2^80 ≤ m) (hx : x < 2^(2*m)) (ho : Odd x) (hs : Safe A (2*m) x) :
    Inside (4*A*2^(2*m)) x r := by
  obtain ⟨U, cap, n, shift, z, hb, rfl, rfl, _, _⟩ := h
  have hf : 32^5 ≤ U.floor := by rw [hb]; norm_num
  have ht := terminalPath_late U hf cap n shift 1 z (m := m) (by rwa [hb]) hx
  have hpath := inside_of_late_estimate hA hx ho hs ht
  rw [(U.fullTerminalPath cap n shift 1 z).terminal_eq, ← Nat.mul_assoc] at hpath
  exact hpath

/-- If two different clocks witness the same target, the earlier one
satisfies both the height and the time bound. -/
private theorem combine {x a N : ℕ} {B : ℝ} (hh : Inside N x a)
    (ht : ∃ t : ℕ, collatzStep^[t] x = a ∧ (t : ℝ) ≤ B) :
    ∃ t : ℕ, collatzStep^[t] x = a ∧ (t : ℝ) ≤ B ∧ ∀ j ≤ t, collatzStep^[j] x ≤ N := by
  obtain ⟨i, hi, hbound⟩ := hh
  obtain ⟨t, h, htime⟩ := ht
  rcases le_total i t with hi' | ht'
  · exact ⟨i, hi, le_trans (by exact_mod_cast hi') htime, hbound⟩
  · exact ⟨t, h, htime, fun j hj => hbound _ (hj.trans ht')⟩

/-- Simultaneous control of the clock and every intermediate ordinary height.
The constant is for one fixed target and may be very small. -/
theorem finite_height_odd_clock {a : ℕ} (ha : 0 < a) (hthree : ¬3 ∣ a) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ s : Finset ℕ, c * N ≤ (s.card : ℝ) ∧ ∀ x ∈ s,
        x < N ∧ Odd x ∧ ∃ t : ℕ, collatzStep^[t] x = a ∧
          (t : ℝ) ≤ (523 / 50 : ℝ) * Real.log ((x : ℝ) / a) ∧
          ∀ j ≤ t, collatzStep^[j] x ≤ N := by
  obtain ⟨r, hr, η, hη, Y₀, hs⟩ := selected_supply ha hthree
  obtain ⟨L, hL⟩ := time_from_seed ha hr
  let M := max (80 * 2^80) (max Y₀ (32*L))
  obtain ⟨K₀, hK₀⟩ := reaches_fits hr
  obtain ⟨A, hA⟩ := exists_nat_gt (2 / η)
  have hAp : 0 < (A : ℝ) := lt_trans (by positivity) hA
  have hAn : 1 ≤ A := by exact_mod_cast hAp
  have hηA : 1 ≤ η / 2 * A := by
    have := (div_lt_iff₀ hη).mp hA
    nlinarith
  let K := 4*A
  have hK : 0 < K := by dsimp [K]; omega
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨(η/2) / (4*K), by positivity, max K₀ (K*4^M), ?_⟩
  intro N hN
  obtain ⟨m, hm, hlow, hhigh⟩ := select_scale (M := M) hK (show K * 4^M ≤ N by omega)
  have hl : m < 2^(2*m) := (show m ≤ 2*m by omega).trans_lt Nat.lt_two_pow_self
  obtain ⟨s, hsrc, hcard⟩ := hs (2^(2*m)) (by dsimp [M] at hm; omega)
  push_cast at hcard
  refine ⟨s.filter (Safe A (2*m)), ?_, ?_⟩
  · refine le_trans ?_ (keep_half hAn hηA (fun x hx => (hsrc x hx).2.1) hcard)
    have hhighR : (N : ℝ) ≤ 4 * (K : ℝ) * (2 : ℝ)^(2*m) := by exact_mod_cast hhigh.le
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 4 * (K : ℝ))).mpr
    exact (mul_le_mul_of_nonneg_left hhighR (by positivity : 0 ≤ η / 2)).trans_eq (by ring)
  · intro x hx
    obtain ⟨hxs, hsafe⟩ := mem_filter.mp hx
    obtain ⟨hx₀, hsmall, ho, hp⟩ := hsrc x hxs
    have hpath := selected_path hp hAn (m := m) (by dsimp [M] at hm; omega) hsmall ho hsafe
    have hxN : x < N := hsmall.trans_le ((Nat.le_mul_of_pos_left _ hK).trans hlow)
    exact ⟨hxN, ho, combine ((hpath.mono hlow).trans (hK₀.mono (by omega)))
      (hL x (by dsimp [M] at hm; omega) hp)⟩

/-- First contact with the boundary. All earlier iterates, including the last
vertex before the crossing, remain under the ceiling. -/
private theorem before_crossing {H a : ℕ} (ha : a ≤ H) (hu : HasUnboundedOrbit a) :
    ∃ t : ℕ, H < collatzStep (collatzStep^[t] a) ∧ ∀ j ≤ t, collatzStep^[j] a ≤ H := by
  classical
  have he := hu H
  have hp := Nat.find_spec he
  have hn : Nat.find he ≠ 0 := by
    intro hn
    rw [hn] at hp
    exact hp.not_ge ha
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [ht, Function.iterate_succ_apply'] at hp
  exact ⟨t, hp, fun j hj => le_of_not_gt (Nat.find_min he (by omega : j < Nat.find he))⟩

/-- A single divergent orbit would force a linear-size set of odd starts with
the same first exit at every H ≥ N. The sample is chosen before H. At height H
all their exit-vertex visit times are a common t plus the short times k to a. -/
theorem first_exit_group {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∃ a : ℕ, 0 < a ∧ ¬3 ∣ a ∧ HasUnboundedOrbit a ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∃ s : Finset ℕ, c * N ≤ (s.card : ℝ) ∧ (∀ x ∈ s, x < N ∧ Odd x) ∧
        ∀ H ≥ N, ∃ t z : ℕ, H < collatzStep z ∧ ∀ x ∈ s, ∃ k : ℕ,
          collatzStep^[k] x = a ∧ (k : ℝ) ≤ (523 / 50 : ℝ) * Real.log ((x : ℝ) / a) ∧
          collatzStep^[t+k] x = z ∧ ∀ j ≤ t+k, collatzStep^[j] x ≤ H := by
  have hbad : ¬ ReachesOne n := by
    rintro ⟨i, hi⟩
    have hu' := hasUnboundedOrbit_iterate hu i
    rw [hi] at hu'
    obtain ⟨j, hj⟩ := hu' 4
    rcases iterate_one_mem j with h | h | h <;> omega
  obtain ⟨a, ha, hthree, ⟨i, hi⟩, _⟩ := exists_bad_unit_of_not_reachesOne hn hbad
  have hua := hasUnboundedOrbit_iterate hu i
  rw [hi] at hua
  obtain ⟨c, hc, R, hcount⟩ := finite_height_odd_clock ha hthree
  refine ⟨a, ha, hthree, hua, c, hc, max R a, ?_⟩
  intro N hN
  obtain ⟨s, hcard, hs⟩ := hcount N (by omega)
  refine ⟨s, hcard, fun x hx => ⟨(hs x hx).1, (hs x hx).2.1⟩, ?_⟩
  intro H hH
  obtain ⟨t, he, ht⟩ := before_crossing (by omega : a ≤ H) hua
  refine ⟨t, collatzStep^[t] a, he, ?_⟩
  intro x hx
  obtain ⟨_, _, k, hk, htime, hbound⟩ := hs x hx
  refine ⟨k, hk, htime, by rw [Function.iterate_add_apply, hk], ?_⟩
  intro j hj
  rcases le_total j k with hjk | hkj
  · exact (hbound j hjk).trans hH
  · have hh := ht (j - k) (by omega)
    rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel hkj] at hh
    exact hh

/-- Visit the last vertex z before a first crossing in the interval of
ordinary clocks [t, t + (523/50) log N]. The interval may move with H. -/
def Visits (N H t z x : ℕ) : Prop :=
  ∃ k : ℕ, (k : ℝ) ≤ (523 / 50 : ℝ) * Real.log (N : ℝ) ∧
    collatzStep^[t+k] x = z ∧ ∀ j ≤ t+k, collatzStep^[j] x ≤ H

/-- Count each ordered pair of odd positive starts below N at most once.
The two visit clocks may differ. All intermediate ordinary heights matter. -/
noncomputable def shortExitPairs (N H : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico 1 N) ×ˢ (Ico 1 N)).filter fun p => Odd p.1 ∧ Odd p.2 ∧
    ∃ t z : ℕ, H < collatzStep z ∧ Visits N H t z p.1 ∧ Visits N H t z p.2

private theorem finite_bound (hb : NoDivergentOrbit) (N : ℕ) :
    ∃ H ≥ N, ∀ x ∈ Ico 1 N, ∀ i : ℕ, collatzStep^[i] x ≤ H := by
  induction N with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ N ih =>
    obtain ⟨H, hH, hs⟩ := ih
    by_cases hN : 0 < N
    · obtain ⟨B, hB⟩ := hb N hN
      refine ⟨max (H+1) B, by omega, ?_⟩
      intro x hx j
      obtain ⟨hx₁, hx₂⟩ := mem_Ico.mp hx
      rcases eq_or_ne x N with rfl | hn
      · exact (hB j).trans (le_max_right ..)
      · exact (hs x (mem_Ico.mpr ⟨hx₁, by omega⟩) j).trans (by omega)
    · exact ⟨N+1, le_rfl, by simp [show N = 0 by omega]⟩

/-- Exact reduction of boundedness. The upper estimate on the right is open. -/
theorem noDivergentOrbit_iff_short_first_exits :
    NoDivergentOrbit ↔ ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ N ≥ R, ∃ H ≥ N,
      ((shortExitPairs N H).card : ℝ) < ε * (N : ℝ)^2 := by
  constructor
  · intro hb ε he R
    obtain ⟨H, hH, hs⟩ := finite_bound hb (R+1)
    have hz : shortExitPairs (R+1) H = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨x, y⟩ hxy
      obtain ⟨hm, _, _, t, z, hez, ⟨k, _, hk, _⟩, _⟩ := mem_filter.mp hxy
      have hh := hs x (mem_product.mp hm).1 (t+k+1)
      rw [Function.iterate_succ_apply', hk] at hh
      exact hez.not_ge hh
    exact ⟨R+1, by omega, H, hH, by rw [hz, card_empty, Nat.cast_zero]; positivity⟩
  · intro h n hn
    by_contra hb
    obtain ⟨a, ha, _, _, c, hc, R, hgroup⟩ := first_exit_group hn
      ((hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mpr hb)
    obtain ⟨N, hN, H, hH, hsmall⟩ := h (c^2) (by positivity) R
    obtain ⟨s, hcard, hs, hu⟩ := hgroup N hN
    obtain ⟨t, z, hez, ht⟩ := hu H hH
    have row (x : ℕ) (hx : x ∈ s) : x ∈ Ico 1 N ∧ Odd x ∧ Visits N H t z x := by
      obtain ⟨hxN, ho⟩ := hs x hx
      obtain ⟨k, _, hk, hhit, hbound⟩ := ht x hx
      have hxp : 0 < (x : ℝ) := by exact_mod_cast ho.pos
      have hap : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have hle : (x : ℝ) / a ≤ N := (div_le_self hxp.le hap).trans (by exact_mod_cast hxN.le)
      exact ⟨mem_Ico.mpr ⟨ho.pos, hxN⟩, ho, k, hk.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) hle) (by norm_num)), hhit, hbound⟩
    have hsub : s ×ˢ s ⊆ shortExitPairs N H := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      obtain ⟨ix, ox, vx⟩ := row x hx
      obtain ⟨iy, oy, vy⟩ := row y hy
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ix, iy⟩, ox, oy, t, z, hez, vx, vy⟩
    have hcount := card_le_card hsub
    rw [card_product] at hcount
    apply hsmall.not_ge
    rw [← mul_pow, pow_two]
    exact (mul_self_le_mul_self (by positivity) hcard).trans (by exact_mod_cast hcount)

end CollatzConjecture.FirstExitPredecessors
