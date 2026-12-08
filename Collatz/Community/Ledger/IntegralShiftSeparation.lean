import Collatz.Community.Ledger.IntegralCycleObstructions
import Collatz.Community.Ledger.GeneralMatchingCycles
import Collatz.Community.Ledger.PrimitiveCycleReduction

namespace CollatzConjecture.ValleyAnalytic

open BinaryAlphabet

private theorem integer_envelope (n : ℕ) (hn : 334 ≤ n) :
    10^16 * (n+2)^5 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have h := Nat.pow_le_pow_left (show 32*(n+3) ≤ 33*(n+2) by omega) 5
    rw [mul_pow,mul_pow] at h
    have hh : 32^5 * (n+3)^5 ≤ 32^5 * (2*(n+2)^5) := by
      calc
        _ ≤ _ := h
        _ ≤ (32^5*2)*(n+2)^5 :=
          Nat.mul_le_mul_right _ (by decide : (33:ℕ)^5 ≤ 32^5*2)
        _ = _ := by ring
    have hh' := Nat.le_of_mul_le_mul_left hh (by decide : (0:ℕ)<32^5)
    calc
      _ ≤ 10^16*(2*(n+2)^5) := Nat.mul_le_mul_left _ hh'
      _ = 2*(10^16*(n+2)^5) := by ring
      _ ≤ 2*2^n := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- Explicit log-height envelope retaining the dyadic size of the actual period.
This is valid for every common lower bound on the actual phase heights. -/
theorem log_minimum_envelope (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hk : 2^334 ≤ w.length) {M : ℕ} (hM : 0 < M)
    (hfloor : ∀ j, M ≤ phaseHeight w j) :
    Real.log ((M:ℝ)+1) ≤ (10^12+1)*((Nat.log 2 w.length:ℝ)+2)^5 := by
  let n := Nat.log 2 w.length
  have hk0 : 0 < w.length := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^334) hk
  have hkR : (0:ℝ)<w.length := by exact_mod_cast hk0
  have hMR : 0 < (M:ℝ) := by exact_mod_cast hM
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hkN : (w.length:ℝ) ≤ (2:ℝ)^(n+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w.length).le
  have hkL := Real.log_le_log hkR hkN
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hkL
  have h2 : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have h2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hkLog : Real.log w.length ≤ (n:ℝ)+1 :=
    hkL.trans (mul_le_of_le_one_right (by positivity) h2')
  have hf := actual_height_bound w hd hi hk hM hfloor
  have hh := Real.log_le_log (Real.exp_pos _) hf
  rw [Real.log_exp, Real.log_div hkR.ne' hMR.ne'] at hh
  have hln : Real.log w.length / Real.log 2 ≤ (n:ℝ)+1 := (div_le_iff₀ h2).mpr hkL
  have hp : (Real.log w.length / Real.log 2 + 1)^5 ≤ ((n:ℝ)+2)^5 := by
    apply pow_le_pow_left₀ _ (by linarith)
    exact add_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hk0)) h2.le) zero_le_one
  have hm' := Real.log_le_log (by positivity) (show (M:ℝ)+1 ≤ 2*M by linarith)
  rw [Real.log_mul (by norm_num) hMR.ne'] at hm'
  have h5 : (n:ℝ)+2 ≤ ((n:ℝ)+2)^5 := by
    simpa only [pow_one] using pow_le_pow_right₀
      (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ) ≤ n+2) (show 1 ≤ 5 by decide)
  change _ ≤ (10^12+1)*((n:ℝ)+2)^5
  unfold logCost at hh
  linarith only [hkLog,hh,hp,hm',h5,h2']

/-- Merle's full range already gives many orders of room against any
single-cycle geometric obstruction at the rate 200 log(M+1)/k. -/
theorem minimum_log_small (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hk : 2^334 ≤ w.length) {M : ℕ} (hM : 0 < M)
    (hfloor : ∀ j, M ≤ phaseHeight w j) :
    200 * Real.log ((M:ℝ)+1) ≤ (w.length:ℝ)*Real.log 3 := by
  have hk0 : 0 < w.length := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^334) hk
  have hn := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hk0.ne').mpr hk
  have hN := (integer_envelope _ hn).trans (Nat.pow_log_le_self 2 hk0.ne')
  have hR : (10:ℝ)^16 * ((Nat.log 2 w.length:ℝ)+2)^5 ≤ w.length := by exact_mod_cast hN
  have hh := log_minimum_envelope w hd hi hk hM hfloor
  have hp : (0:ℝ) ≤ ((Nat.log 2 w.length:ℝ)+2)^5 := by positivity
  have h3 : 1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hw := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) w.length) h3
  linarith only [hR,hh,hp,hw]

end CollatzConjecture.ValleyAnalytic

namespace CollatzConjecture.ShiftWindowVariation

open Finset

/-- The infinite periodic reading of a finite word, extended by zero for the empty word. -/
def letter (w : List ℕ) (t : ℕ) := (w[t % w.length]?).getD 0

/-- Total absolute change when the exponent word is shifted by d sites. -/
def variation (w : List ℕ) (d : ℕ) :=
  ∑ t ∈ range w.length, Nat.dist (letter w t) (letter w (t+d))

private def win (w : List ℕ) (i d : ℕ) := ∑ t ∈ range d, letter w (i+t)

private theorem take_sum (w : List ℕ) (i d : ℕ) (hd : d≤w.length) :
    ((w.rotate i).take d).sum = win w i d := by
  induction d with
  | zero => simp [win]
  | succ d ih =>
    have hr : d < (w.rotate i).length := by simp; omega
    have hk : 0 < w.length := by omega
    rw [List.take_succ_eq_append_getElem hr, List.sum_append, ih (by omega)]
    simp only [List.sum_cons, List.sum_nil, add_zero, win, sum_range_succ]
    simp [List.getElem_rotate, letter, Nat.add_comm i d, Nat.mod_lt _ hk]

private theorem slide (w : List ℕ) (i d : ℕ) :
    win w (i+1) d + letter w i = win w i d + letter w (i+d) := by
  induction d with
  | zero => simp [win]
  | succ d ih =>
    simp only [win, sum_range_succ] at *
    rw [show i+1+d=i+(d+1) by omega]
    omega

private def cost (w : List ℕ) (d n : ℕ) :=
  ∑ t ∈ range n, Nat.dist (letter w t) (letter w (t+d))

private theorem walk (w : List ℕ) (d a b : ℕ) (hab : a≤b) :
    win w b d + cost w d a ≤ win w a d + cost w d b ∧
    win w a d + cost w d a ≤ win w b d + cost w d b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hh := slide w b d
    have hc : cost w d (b+1) = cost w d b + Nat.dist (letter w b) (letter w (b+d)) := by
      simp [cost, sum_range_succ]
    rw [hc, Nat.dist]
    omega

/-- Equal-length cyclic window sums differ by at most the total exponent variation
under the window-length shift. This bound is independent of the window length. -/
theorem window_sum_le_add_variation (w : List ℕ) (i j d : ℕ) (hd : d≤w.length) :
    ((w.rotate i).take d).sum ≤ ((w.rotate j).take d).sum + variation w d := by
  by_cases hw : w.length = 0
  · simp [List.length_eq_zero_iff.mp hw, variation]
  let a := i % w.length
  let b := j % w.length
  have hai : a ≤ w.length := (Nat.mod_lt i (by omega)).le
  have hbj : b ≤ w.length := (Nat.mod_lt j (by omega)).le
  have hC (q : ℕ) (hq : q≤w.length) : cost w d q ≤ variation w d := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono hq)
    intros; positivity
  rw [← List.rotate_mod w i, ← List.rotate_mod w j, take_sum w a d hd, take_sum w b d hd]
  rcases le_total a b with hab | hba
  · have h := (walk w d a b hab).2
    have := hC b hbj
    omega
  · have h := (walk w d b a hba).1
    have := hC a hai
    omega

/-- A bounded alphabet turns total variation into the ordinary Hamming distance. -/
theorem variation_le_hamming_mul (w : List ℕ) (d B : ℕ) (hB : ∀ a ∈ w, a≤B) :
    variation w d ≤ (TwoMismatchArc.mismatches w 0 d).card * B := by
  classical
  let F (t : ℕ) := Nat.dist (letter w t) (letter w (t+d))
  let E := TwoMismatchArc.mismatches w 0 d
  have he : E ⊆ range w.length := filter_subset _ _
  have hletter (t : ℕ) (ht : 0 < w.length) : letter w t ≤ B := by
    simpa [letter, Nat.mod_lt t ht] using hB _ (List.getElem_mem (n:=t%w.length)
      (l:=w) (by exact Nat.mod_lt t ht))
  have hzero (t : ℕ) (ht : t ∈ range w.length) (h : t ∉ E) : F t = 0 := by
    have ht' := mem_range.mp ht
    have heq : (w.rotate 0)[t]? = (w.rotate d)[t]? := by
      by_contra h'
      exact h (mem_filter.mpr ⟨ht,h'⟩)
    rw [List.rotate_zero, List.getElem?_rotate ht'] at heq
    simp only [F, letter, Nat.mod_eq_of_lt ht', heq, Nat.dist_self]
  have hsum : ∑ t ∈ range w.length, F t = ∑ t ∈ E, F t :=
    (sum_subset he (fun t ht h => hzero t ht h)).symm
  change ∑ t ∈ range w.length, F t ≤ E.card * B
  rw [hsum]
  calc
    _ ≤ ∑ _t ∈ E, B := by
      apply sum_le_sum
      intro t ht
      have hk := (mem_range.mp (he ht)).pos
      have h₁ := hletter t hk
      have h₂ := hletter (t+d) hk
      simp only [F,Nat.dist]
      omega
    _ = _ := by simp

end CollatzConjecture.ShiftWindowVariation

namespace CollatzConjecture.SelfShiftInvariance

open Finset TwoMismatchArc

/-- Changing the time origin cyclically permutes the positions at which two
rotations differ. -/
theorem mismatch_card_rotate {α : Type*} [DecidableEq α] (w : List α) (i j t : ℕ) :
    (mismatches w (i+t) (j+t)).card = (mismatches w i j).card := by
  classical
  by_cases hw : w.length=0
  · simp [mismatches,hw]
  have hp : 0<w.length := by omega
  have move (r : ℕ) (hr : r<w.length) :
      r ∈ mismatches w (i+t) (j+t) ↔ (r+t)%w.length ∈ mismatches w i j := by
    have hi : r < (w.rotate i).length := by simpa using hr
    have hj : r < (w.rotate j).length := by simpa using hr
    simp only [mismatches,mem_filter,mem_range,hr,Nat.mod_lt _ hp,true_and]
    rw [← List.rotate_rotate w i t, ← List.rotate_rotate w j t,
      List.getElem?_rotate hi, List.getElem?_rotate hj, List.length_rotate, List.length_rotate]
  have small {a b r : ℕ} (h : r ∈ mismatches w a b) : r<w.length :=
    mem_range.mp (mem_filter.mp h).1
  refine card_bij (fun a _ => (a+t)%w.length) (fun a ha => (move a (small ha)).mp ha) ?_ ?_
  · intro a ha b hb he
    exact (Nat.ModEq.add_right_cancel' t he).eq_of_lt_of_lt (small ha) (small hb)
  · intro b hb
    let a := (b+(w.length-t%w.length))%w.length
    have ha : a<w.length := Nat.mod_lt _ hp
    have hinv : (a+t)%w.length = b := by
      dsimp [a]
      rw [Nat.mod_add_mod, ← Nat.add_mod_mod]
      have ht := Nat.mod_lt t hp
      rw [show b+(w.length-t%w.length)+t%w.length = b+w.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (small hb)]
    exact ⟨a, (move a ha).mpr (hinv ▸ hb), hinv⟩

end CollatzConjecture.SelfShiftInvariance

namespace CollatzConjecture.ShiftContraction

open Finset ShiftWindowVariation BinaryAlphabet

/-- The sum of upward discrepancies of the original exponents relative to their shift. -/
def upward (w : List ℕ) (d : ℕ) : ℕ :=
  ∑ t ∈ range w.length, (letter w t - letter w (t+d))

private theorem periodic_sum (f : ℕ → ℕ) (k : ℕ) (hp : ∀ t, f (t+k)=f t) (j : ℕ) :
    ∑ t ∈ range k, f (j+t) = ∑ t ∈ range k, f t := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := (sum_range_succ' (fun t => f (j+t)) k).symm.trans
      (sum_range_succ (fun t => f (j+t)) k)
    simp only [Nat.add_zero, hp, Nat.add_succ, Nat.succ_add] at hs ⊢
    omega

private theorem letter_periodic (w : List ℕ) (t : ℕ) : letter w (t+w.length) = letter w t := by
  simp [letter]

theorem twice_upward (w : List ℕ) (d : ℕ) : 2 * upward w d = variation w d := by
  let f := letter w
  have he := periodic_sum f w.length (letter_periodic w) d
  simp only [Nat.add_comm d] at he
  have hbalance : (∑ t ∈ range w.length, ((f t-f (t+d))+f (t+d))) =
      ∑ t ∈ range w.length, ((f (t+d)-f t)+f t) := by
    apply sum_congr rfl
    intro t _; omega
  simp only [sum_add_distrib,he] at hbalance
  unfold upward variation
  simp only [Nat.dist,sum_add_distrib]
  change 2*(∑ t ∈ range w.length,(f t-f (t+d))) =
    (∑ t ∈ range w.length,(f t-f (t+d))) + ∑ t ∈ range w.length,(f (t+d)-f t)
  omega

private theorem step {x y x' y' b a c K : ℕ} (h : y ≤ 2^K*x)
    (hx : 2^a*x'=3*x+b) (hy : 2^c*y'=3*y+b) : y' ≤ 2^(K+(a-c))*x' := by
  have hp : 1 ≤ 2^K := Nat.one_le_two_pow
  have hb := Nat.mul_le_mul_right b hp
  simp only [Nat.one_mul] at hb
  have he : 2^a ≤ 2^((a-c)+c) := Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left (c:=2^c)
  · calc
      2^c*y' = 3*y+b := hy
      _ ≤ 2^K*(3*x+b) := by linarith only [Nat.mul_le_mul_left 3 h,hb]
      _ = 2^K*(2^a*x') := by rw [hx]
      _ ≤ 2^K*(2^((a-c)+c)*x') := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)
      _ = 2^c*(2^(K+(a-c))*x') := by rw [pow_add,pow_add]; ring
  · positivity

/-- Multiplicative comparison for an arbitrary positive periodic pair of scaled Collatz
trajectories. No logarithmic defect enters the ratio. -/
theorem periodic_pair_bound (k d : ℕ) (a Y : ℕ → ℕ) (b : ℕ)
    (hk : 0<k) (ha : ∀ t, a (t+k)=a t)
    (hmod : ∀ t, Y (t%k)=Y t)
    (hedge : ∀ t, 2^(a t)*Y (t+1) = 3*Y t+b) (m : ℕ) :
    Y (m+d) ≤ 2^(∑ t ∈ range k, (a t-a (t+d)))*Y m := by
  classical
  obtain ⟨j,hj,hmax⟩ := (range k).exists_max_image Y ⟨0,mem_range.mpr hk⟩
  have hstart := hmax ((j+d)%k) (mem_range.mpr (Nat.mod_lt _ hk))
  rw [hmod] at hstart
  let F (t : ℕ) := a t-a (t+d)
  have hper (t : ℕ) : F (t+k)=F t := by
    dsimp [F]; rw [ha,show t+k+d=t+d+k by omega,ha]
  have walk (n : ℕ) : Y ((j+n)+d) ≤ 2^(∑ t ∈ range n,F (j+t))*Y (j+n) := by
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      have hh := step ih (hedge (j+n)) (hedge (j+n+d))
      rw [sum_range_succ]
      simpa only [F,Nat.add_assoc,Nat.add_comm 1 d] using hh
  let n := (m%k+k-j)%k
  have hn : n≤k := (Nat.mod_lt _ hk).le
  have hit : (j+n)%k=m%k := by
    have hj' := mem_range.mp hj
    dsimp [n]
    rw [Nat.add_mod_mod,show j+(m%k+k-j)=m%k+k by omega]
    simp
  have hrot : Y (j+n)=Y m := by rw [← hmod (j+n),hit,hmod]
  have hrot' : Y (j+n+d)=Y (m+d) := by
    rw [←hmod (j+n+d),←hmod (m+d),Nat.add_mod,hit,←Nat.add_mod]
  have hsum : (∑ t ∈ range n,F (j+t)) ≤ ∑ t ∈ range k,F t := by
    rw [← periodic_sum F k hper j]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (by intros; omega)
  rw [← hrot,← hrot']
  exact (walk n).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hsum))

/-- At every phase, the reduced numerator after a shift d is at most 2^U times
the original numerator, where 2U equals the total absolute exponent variation. -/
theorem numerator_ratio (w : List ℕ) (m d : ℕ) (hd : 0<cycleDenominator w) :
    (cycleRoot (w.rotate (m+d))).num.toNat ≤ 2^(upward w d)*(cycleRoot (w.rotate m)).num.toNat := by
  have hw : 0<w.length := by
    by_contra! h
    have he : w=[] := List.length_eq_zero_iff.mp (by omega)
    simp [he,cycleDenominator] at hd
  let Y (i : ℕ) := (cycleRoot (w.rotate i)).num.toNat
  have hy (t : ℕ) : Y (t%w.length)=Y t := by simp only [Y,List.rotate_mod]
  apply periodic_pair_bound w.length d (letter w) Y (cycleRoot w).den hw (letter_periodic w)
    hy _ m
  intro t
  let z : Fin w.length := ⟨t%w.length,Nat.mod_lt _ hw⟩
  have hz : w.rotate z.val = w.rotate t := List.rotate_mod w t
  have hnext := rotate_finRotate w z
  rw [hz,List.rotate_rotate] at hnext
  have ha : phaseExponent w z = letter w t := by
    simp [MatchingBlocks.phaseExponent_eq_getElem,letter,z,Nat.mod_lt t hw]
  simpa only [Y,phaseHeight,phaseRoot,hnext,hz,ha] using phaseHeight_edge w hd z

theorem integral_ratio (w : List ℕ) (m d : ℕ) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) :
    cycleValue (w.rotate (m+d)) ≤ 2^(upward w d)*cycleValue (w.rotate m) := by
  have h (t : ℕ) : (cycleRoot (w.rotate t)).num.toNat = cycleValue (w.rotate t) := by
    have hdt : 0<cycleDenominator (w.rotate t) := by rwa [cycleDenominator_list_rotate]
    rw [cycleRoot_eq_cycleValue hdt ((cycleRoot_den_list_rotate w t hd).trans hi)]
    simp
  simpa only [h] using numerator_ratio w m d hd

theorem log_height_add_one (w : List ℕ) (m d : ℕ) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) :
    Real.log ((cycleValue (w.rotate (m+d)):ℝ)+1) ≤ Real.log ((cycleValue (w.rotate m):ℝ)+1) +
      (upward w d:ℝ)*Real.log 2 := by
  have h : (cycleValue (w.rotate (m+d)):ℝ) ≤ 2^(upward w d)*cycleValue (w.rotate m) := by
    exact_mod_cast integral_ratio w m d hd hi
  have hp : (1:ℝ)≤2^(upward w d) := one_le_pow₀ (by norm_num)
  have hh : (cycleValue (w.rotate (m+d)):ℝ)+1 ≤ 2^(upward w d)*((cycleValue (w.rotate m):ℝ)+1) := by linarith
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl
  linarith only [hl]

/-- Reversing the comparison preserves its upward cost: on a full period the
sum of positive differences equals the sum of negative differences. -/
theorem upward_complement (w : List ℕ) (d : ℕ) (hk : 0<w.length) :
    upward w (w.length - d%w.length) = upward w d := by
  let k := w.length
  let e := k-d%k
  have hre (t : ℕ) : letter w (t+d+e) = letter w t := by
    have hd : d%k<k := Nat.mod_lt _ hk
    have hde : (t+d+e)%k = t%k := by
      rw [Nat.add_assoc,←Nat.add_mod_mod t (d+e) k,←Nat.mod_add_mod d k e,
        show d%k+e=k by dsimp [e]; omega]
      simp
    exact congrArg (fun n => (w[n]?).getD 0) hde
  let f (t : ℕ) := Nat.dist (letter w t) (letter w (t+e))
  have hf (t : ℕ) : f (t+k)=f t := by
    dsimp only [f,k]; rw [letter_periodic,show t+w.length+e=t+e+w.length by omega,letter_periodic]
  have hp := periodic_sum f k hf d
  have hvar : variation w e = variation w d := by
    change ∑ t ∈ range k,f t = _
    rw [← hp]
    apply sum_congr rfl
    intro t _
    dsimp only [f]
    rw [Nat.add_comm d t,hre,Nat.dist_comm]
  have h₁ := twice_upward w e
  have h₂ := twice_upward w d
  rw [hvar] at h₁
  change upward w e=upward w d
  omega

/-- The symmetric scaled ratio, with the identical cost for both directions. -/
theorem numerator_ratio_reverse (w : List ℕ) (m d : ℕ) (hd : 0<cycleDenominator w) :
    (cycleRoot (w.rotate m)).num.toNat ≤ 2^(upward w d)*(cycleRoot (w.rotate (m+d))).num.toNat := by
  have hk : 0<w.length := by
    by_contra! h
    have he : w=[] := List.length_eq_zero_iff.mp (by omega)
    simp [he,cycleDenominator] at hd
  let k := w.length
  let e := k-d%k
  have h := numerator_ratio w (m+d) e hd
  rw [show upward w e=upward w d from upward_complement w d hk] at h
  have hmod : (m+d+e)%k=m%k := by
    have hh : d%k<k := Nat.mod_lt _ hk
    rw [Nat.add_assoc,←Nat.add_mod_mod m (d+e) k,←Nat.mod_add_mod d k e,
      show d%k+e=k by dsimp [e]; omega]
    simp
  have heq : w.rotate (m+d+e)=w.rotate m := by
    rw [← List.rotate_mod w (m+d+e),hmod,List.rotate_mod]
  rwa [heq] at h

end CollatzConjecture.ShiftContraction

namespace CollatzConjecture.ShiftMismatchScan

open Finset TwoMismatchArc ThreeGapEndpoint ThreeGapObstruction

/-- A forward scan through marked clocks. Each clear interval, plus its
following mark, increases the shifted clock by at most a factor of a. -/
theorem scan {a R : ℝ} (ha : 0 ≤ a) (S : Finset ℕ) (k : ℕ)
    (hS : ∀ s ∈ S, s<k)
    (hgap : ∀ t L : ℕ, t+L≤k → (∀ j<L, t+j ∉ S) →
      (t:ℝ)+L+1+R ≤ a*((t:ℝ)+R)) :
    (k:ℝ)+1+R ≤ a^(S.card+1)*R := by
  classical
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · let m := S.max' hne
      have hm : m ∈ S := S.max'_mem hne
      have hmk := hS m hm
      have left := ih (S.erase m) (Finset.erase_ssubset hm) m
        (fun s hs => lt_of_le_of_ne (S.le_max' s (mem_of_mem_erase hs)) (ne_of_mem_erase hs))
      have hleft := left (by
        intro t L htl hnone
        apply hgap t L (by omega)
        intro j hj h
        exact hnone j hj (mem_erase.mpr ⟨by omega,h⟩))
      have hr := hgap (m+1) (k-(m+1)) (by omega) (by
        intro j _ h
        have := S.le_max' _ h
        dsimp [m] at *
        omega)
      have hsum : m+1+(k-(m+1))=k := by omega
      have hsumR : (m+1:ℝ)+(k-(m+1):ℕ)=k := by exact_mod_cast hsum
      have hc : (S.erase m).card+1=S.card := card_erase_add_one hm
      rw [hc] at hleft
      push_cast at hr
      have hle : (k:ℝ)+1+R ≤ a*((m:ℝ)+1+R) := by linarith only [hr,hsumR]
      calc
        _ ≤ a*((m:ℝ)+1+R) := hle
        _ ≤ a*(a^S.card*R) := mul_le_mul_of_nonneg_left hleft ha
        _ = _ := by rw [pow_succ]; ring
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      simpa [he] using hgap 0 k (by omega) (by simp [he])

theorem clear_prefix (w : List ℕ) (i j t L : ℕ) (hL : t+L≤w.length)
    (hclear : ∀ u<L, t+u ∉ mismatches w i j) :
    (w.rotate (i+t)).take L = (w.rotate (j+t)).take L := by
  rw [← List.rotate_rotate, ← List.rotate_rotate]
  apply List.ext_getElem?'
  intro r hr
  have hrL : r < L := by simpa [Nat.min_eq_left (show L≤w.length by omega)] using hr
  have hrt : r+t < w.length := by omega
  have hh : (w.rotate i)[r+t]? = (w.rotate j)[r+t]? := by
    have h := hclear r hrL
    rw [Nat.add_comm t r] at h
    simpa only [mismatches,mem_filter,mem_range,hrt,true_and,not_not] using h
  have hri : r < (w.rotate i).length := by simp; omega
  have hrj : r < (w.rotate j).length := by simp; omega
  simpa only [List.getElem?_take, ite_eq_left hrL, List.getElem?_rotate hri,
    List.getElem?_rotate hrj,List.length_rotate,Nat.mod_eq_of_lt hrt] using hh

theorem matching_start (w : List ℕ) (i j L : ℕ)
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hL : L ≤ w.length) (he : (w.rotate i).take L = (w.rotate j).take L)
    (hne : w.rotate i ≠ w.rotate j) :
    2^L ≤ max (cycleValue (w.rotate i)) (cycleValue (w.rotate j)) := by
  have h1 := prefix_path w i L hd hi hL
  have h2 := prefix_path w j L hd hi hL
  rw [← he] at h2
  have hs := affineWord_start_difference_dvd h2 h1
  have hm : cycleValue (w.rotate i) ≡ cycleValue (w.rotate j)
      [MOD 2^((w.rotate i).take L).sum] := Nat.modEq_iff_dvd.mpr (by simpa using hs)
  have hh : 2^((w.rotate i).take L).sum ≤ max (cycleValue (w.rotate i)) (cycleValue (w.rotate j)) := by
    by_contra! h
    obtain ⟨li,lj⟩ := max_lt_iff.mp h
    exact hne (phase_eq_of_height_eq w i j ha hd hi (hm.eq_of_lt_of_lt li lj))
  have hsum (v : List ℕ) (hpos : ∀ a ∈ v, 0<a) : v.length ≤ v.sum := by
    induction v with
    | nil => simp
    | cons a v ih =>
      have := hpos a (by simp)
      have hh' := ih (fun b hb => hpos b (List.mem_cons_of_mem _ hb))
      simp only [List.length_cons,List.sum_cons]
      omega
  have hl := hsum ((w.rotate i).take L)
    (fun a hm => ha a (List.mem_rotate.mp (List.mem_of_mem_take hm)))
  rw [List.length_take,List.length_rotate,Nat.min_eq_left hL] at hl
  exact (Nat.pow_le_pow_right (by decide) hl).trans hh

/-- A shift d from any designated starting phase i in a positive integral
cycle. Each disagreement permits one additional multiplicative expansion of
the clock. The period need not be primitive if the two rotations differ. -/
theorem actual_scan (w : List ℕ) (i d : ℕ)
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : w.rotate i ≠ w.rotate (i+d)) :
    (w.length:ℝ) ≤ (Real.log 3/Real.log 2)^((mismatches w i (i+d)).card+1) *
      (8*((d:ℝ)+Real.log ((cycleValue (w.rotate i):ℝ)+1)+1)) := by
  let M : ℝ := cycleValue (w.rotate i)
  let A : ℝ := Real.log 3/Real.log 2
  let R : ℝ := 8*((d:ℝ)+Real.log (M+1)+1)
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have hlm : 0 ≤ Real.log (M+1) := Real.log_nonneg (by linarith)
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : Real.log (3/2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have ha1 : 3/2 ≤ A := by
    apply (le_div_iff₀ hpos).mpr
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
    rw [Real.log_pow,Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hid : A*Real.log 2=Real.log 3 := div_mul_cancel₀ _ hpos.ne'
  have hgap (t L : ℕ) (htL : t+L≤w.length) (hclear : ∀ j<L, t+j ∉ mismatches w i (i+d)) :
      (t:ℝ)+L+1+R ≤ A*((t:ℝ)+R) := by
    have hp := clear_prefix w i (i+d) t L htL hclear
    have hne' : w.rotate (i+t) ≠ w.rotate (i+d+t) := by
      rw [←List.rotate_rotate,←List.rotate_rotate]
      exact fun h => hne (List.rotate_eq_rotate.mp h)
    have h := matching_start w (i+t) (i+d+t) L ha hd hi (by omega) hp hne'
    have hg1 := growth_from_phase w ha hd hi i t
    have hg2 := growth_from_phase w ha hd hi i (d+t)
    rw [←Nat.add_assoc] at hg2
    have hge : (3/2:ℝ)^t ≤ (3/2:ℝ)^(d+t) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow : (2:ℝ)^L ≤ (3/2:ℝ)^(d+t)*(M+1) := by
      have h' : (2:ℝ)^L ≤ max (cycleValue (w.rotate (i+t)):ℝ) (cycleValue (w.rotate (i+d+t)):ℝ) := by exact_mod_cast h
      exact h'.trans (max_le (hg1.trans (mul_le_mul_of_nonneg_right hge (by linarith))) hg2)
    have hh := Real.log_le_log (by positivity) hpow
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow, Real.log_pow, hlogR] at hh
    push_cast at hh
    have hL : (L:ℝ) ≤ (A-1)*((d:ℝ)+t)+Real.log (M+1)/Real.log 2 := by
      apply le_of_mul_le_mul_right _ hpos
      rw [add_mul,div_mul_cancel₀ _ hpos.ne']
      linear_combination hh - ((d:ℝ)+t)*hid
    have hl2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : Real.log (M+1)/Real.log 2 ≤ 2*Real.log (M+1) :=
      (div_le_iff₀ hpos).mpr (by nlinarith [mul_nonneg hlm (sub_nonneg.mpr hl2)])
    have hpay : (A-1)*((R:ℝ)-d) ≥ 2*Real.log (M+1)+1 := by
      have h0 : 0≤ R-d := by dsimp [R]; linarith [Nat.cast_nonneg (α:=ℝ) d]
      have hh' := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ A-1 by linarith) h0
      dsimp [R] at *
      linarith
    linarith
  have hh := scan (by linarith : 0≤A) (mismatches w i (i+d)) w.length
    (by intro s hs; exact mem_range.mp (mem_filter.mp hs).1) hgap
  have hR : 0 ≤ R := by dsimp [R]; positivity
  change (w.length:ℝ) ≤ A^_*R
  linarith

end CollatzConjecture.ShiftMismatchScan

namespace CollatzConjecture.ShiftMismatchScan

open Finset TwoMismatchArc ThreeGapObstruction

/-- Initial heights for the aligned comparison. This bound is independent of
the clock distance between the two copies. -/
theorem low_pair_scan (w : List ℕ) (i j : ℕ)
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : w.rotate i ≠ w.rotate j) :
    (w.length:ℝ) ≤ (Real.log 3/Real.log 2)^((mismatches w i j).card+1) *
      (8*(Real.log (((max (cycleValue (w.rotate i)) (cycleValue (w.rotate j)):ℕ):ℝ)+1)+1)) := by
  let M : ℝ := (max (cycleValue (w.rotate i)) (cycleValue (w.rotate j)) : ℕ)
  let A : ℝ := Real.log 3/Real.log 2
  let R : ℝ := 8*(Real.log (M+1)+1)
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have hlm : 0 ≤ Real.log (M+1) := Real.log_nonneg (by linarith)
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : Real.log (3/2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have ha1 : 3/2 ≤ A := by
    apply (le_div_iff₀ hpos).mpr
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
    rw [Real.log_pow,Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hid : A*Real.log 2=Real.log 3 := div_mul_cancel₀ _ hpos.ne'
  have hgap (t L : ℕ) (htL : t+L≤w.length) (hclear : ∀ u<L, t+u ∉ mismatches w i j) :
      (t:ℝ)+L+1+R ≤ A*((t:ℝ)+R) := by
    have hp := clear_prefix w i j t L htL hclear
    have hne' : w.rotate (i+t) ≠ w.rotate (j+t) := by
      rw [←List.rotate_rotate,←List.rotate_rotate]
      exact fun h => hne (List.rotate_eq_rotate.mp h)
    have h := matching_start w (i+t) (j+t) L ha hd hi (by omega) hp hne'
    have hg1 := growth_from_phase w ha hd hi i t
    have hg2 := growth_from_phase w ha hd hi j t
    have hb1 : (cycleValue (w.rotate i):ℝ) ≤ M := by dsimp [M]; exact_mod_cast le_max_left (cycleValue (w.rotate i)) (cycleValue (w.rotate j))
    have hb2 : (cycleValue (w.rotate j):ℝ) ≤ M := by dsimp [M]; exact_mod_cast le_max_right (cycleValue (w.rotate i)) (cycleValue (w.rotate j))
    have hpow : (2:ℝ)^L ≤ (3/2:ℝ)^t*(M+1) := by
      have h' : (2:ℝ)^L ≤ max (cycleValue (w.rotate (i+t)):ℝ) (cycleValue (w.rotate (j+t)):ℝ) := by exact_mod_cast h
      exact h'.trans (max_le (hg1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
        (hg2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))))
    have hh := Real.log_le_log (by positivity) hpow
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow, Real.log_pow, hlogR] at hh
    have hL : (L:ℝ) ≤ (A-1)*(t:ℝ)+Real.log (M+1)/Real.log 2 := by
      apply le_of_mul_le_mul_right _ hpos
      rw [add_mul,div_mul_cancel₀ _ hpos.ne']
      linear_combination hh - (t:ℝ)*hid
    have hl2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv : Real.log (M+1)/Real.log 2 ≤ 2*Real.log (M+1) :=
      (div_le_iff₀ hpos).mpr (by nlinarith [mul_nonneg hlm (sub_nonneg.mpr hl2)])
    have hpay : (A-1)*R ≥ 2*Real.log (M+1)+1 := by
      have h0 : 0≤ R := by dsimp [R]; positivity
      have hh' := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ A-1 by linarith) h0
      dsimp [R] at *
      linarith
    linarith
  have hh := scan (by linarith : 0≤A) (mismatches w i j) w.length
    (by intro s hs; exact mem_range.mp (mem_filter.mp hs).1) hgap
  have hR : 0 ≤ R := by dsimp [R]; positivity
  change (w.length:ℝ) ≤ A^_*R
  linarith

end CollatzConjecture.ShiftMismatchScan

namespace CollatzConjecture.ShiftMismatchScan

open Finset TwoMismatchArc ThreeGapObstruction ThreeGapEndpoint

/-- The final matching arc ends exactly at the two starts, so its ternary
modulus pays for the last arc without an additional factor of log₂(3). -/
theorem cyclic_low_pair_scan (w : List ℕ) (i j : ℕ)
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : w.rotate i ≠ w.rotate j) :
    (w.length:ℝ) ≤ (Real.log 3/Real.log 2)^(mismatches w i j).card *
      ((Real.log (((max (cycleValue (w.rotate i)) (cycleValue (w.rotate j)):ℕ):ℝ)+1)+Real.log 2)/Real.log (3/2)) := by
  let M : ℝ := (max (cycleValue (w.rotate i)) (cycleValue (w.rotate j)) : ℕ)
  let A : ℝ := Real.log 3/Real.log 2
  let R : ℝ := (Real.log (M+1)+Real.log 2)/Real.log (3/2)
  have heps : (0:ℝ)<Real.log (3/2) := Real.log_pos (by norm_num)
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have hlm : 0 ≤ Real.log (M+1) := Real.log_nonneg (by linarith)
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : Real.log (3/2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have ha1 : 3/2 ≤ A := by
    apply (le_div_iff₀ hpos).mpr
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
    rw [Real.log_pow,Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hid : A*Real.log 2=Real.log 3 := div_mul_cancel₀ _ hpos.ne'
  have hgap (t L : ℕ) (htL : t+L≤w.length) (hclear : ∀ u<L, t+u ∉ mismatches w i j) :
      (t:ℝ)+L+1+R ≤ A*((t:ℝ)+R) := by
    have hp := clear_prefix w i j t L htL hclear
    have hne' : w.rotate (i+t) ≠ w.rotate (j+t) := by
      rw [←List.rotate_rotate,←List.rotate_rotate]
      exact fun h => hne (List.rotate_eq_rotate.mp h)
    have h := matching_start w (i+t) (j+t) L ha hd hi (by omega) hp hne'
    have hg1 := growth_from_phase w ha hd hi i t
    have hg2 := growth_from_phase w ha hd hi j t
    have hb1 : (cycleValue (w.rotate i):ℝ) ≤ M := by dsimp [M]; exact_mod_cast le_max_left (cycleValue (w.rotate i)) (cycleValue (w.rotate j))
    have hb2 : (cycleValue (w.rotate j):ℝ) ≤ M := by dsimp [M]; exact_mod_cast le_max_right (cycleValue (w.rotate i)) (cycleValue (w.rotate j))
    have hpow : (2:ℝ)^L ≤ (3/2:ℝ)^t*(M+1) := by
      have h' : (2:ℝ)^L ≤ max (cycleValue (w.rotate (i+t)):ℝ) (cycleValue (w.rotate (j+t)):ℝ) := by exact_mod_cast h
      exact h'.trans (max_le (hg1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
        (hg2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))))
    have hh := Real.log_le_log (by positivity) hpow
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow, Real.log_pow, hlogR] at hh
    have hL : (L:ℝ) ≤ (A-1)*(t:ℝ)+Real.log (M+1)/Real.log 2 := by
      apply le_of_mul_le_mul_right _ hpos
      rw [add_mul,div_mul_cancel₀ _ hpos.ne']
      linear_combination hh - (t:ℝ)*hid
    have hpay : (A-1)*R=Real.log (M+1)/Real.log 2+1 := by
      dsimp [A,R]
      rw [hlogR] at heps ⊢
      field_simp [hpos.ne',heps.ne']
    linarith only [hpay,hL]
  let S := mismatches w i j
  have hslt (t : ℕ) (ht : t∈S) : t<w.length :=
    mem_range.mp (mem_filter.mp ht).1
  have hS : S.Nonempty := by
    by_contra! hempty
    apply hne
    apply List.ext_getElem?'
    intro t ht
    have htk : t<w.length := by simpa using ht
    by_contra h
    exact (Finset.not_nonempty_iff_eq_empty.mpr hempty) ⟨t,mem_filter.mpr ⟨mem_range.mpr htk,h⟩⟩
  let m := S.max' hS
  have hm : m∈S := S.max'_mem _
  have hmk := hslt m hm
  have hs := scan (by linarith : 0≤A) (S.erase m) m
    (by intro t ht; exact lt_of_le_of_ne (S.le_max' t (mem_of_mem_erase ht)) (ne_of_mem_erase ht))
    (by intro t L ht hc; apply hgap _ _ (by omega); intro u hu hmem
        exact hc u hu (mem_erase.mpr ⟨by omega,hmem⟩))
  rw [Finset.card_erase_add_one hm] at hs
  let L := w.length-(m+1)
  have htot : m+1+L=w.length := by dsimp [L]; omega
  have hc := clear_prefix w i j (m+1) L htot.le (by
    intro u hu h
    have hl := S.le_max' _ (show (m+1)+u∈S from h)
    change m+1+u≤ m at hl
    omega)
  have hj : w.rotate (i+(m+1)) ≠ w.rotate (j+(m+1)) := by
    simpa only [List.rotate_rotate] using
      (show (w.rotate i).rotate (m+1) ≠ (w.rotate j).rotate (m+1) from
        fun h => hne (List.rotate_eq_rotate.mp h))
  have hc' := matching_endpoint_bound w (i+(m+1)) (j+(m+1)) L ha hd hi (by omega) hc hj
  have hrot (v : ℕ) : w.rotate (v+(m+1)+L)=w.rotate v := by
    rw [Nat.add_assoc,htot,Nat.add_comm,←List.rotate_rotate,List.rotate_length]
  rw [hrot,hrot] at hc'
  have hp : (3:ℝ)^L ≤ M := by dsimp [M]; exact_mod_cast hc'
  have hlog := Real.log_le_log (by positivity : 0<(3:ℝ)^L) (hp.trans (by linarith : M≤M+1))
  rw [Real.log_pow] at hlog
  have hLR : (L:ℝ)≤R := by
    apply (le_div_iff₀ heps).mpr
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0:ℝ)<3/2)
      (by norm_num : (3/2:ℝ)≤3)) (Nat.cast_nonneg (α:=ℝ) L)
    linarith
  have htot' : (m:ℝ)+1+L=w.length := by exact_mod_cast htot
  change (w.length:ℝ) ≤ A^S.card*R
  linarith only [htot',hLR,hs]


end CollatzConjecture.ShiftMismatchScan

namespace CollatzConjecture.ShiftMismatchScan

open BinaryAlphabet PrimitiveCycleReduction TwoMismatchArc Finset

theorem phase_floor_231 (w : List ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hn : cycleRoot w≠1)
    {M : ℕ} (hM : 1000000<M) (hf : ∀ j, M≤phaseHeight w j) :
    Real.log ((M:ℝ)+1) ≤ (w.length:ℝ)/231+1/1000000 := by
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hn
  have hpow : (3:ℝ)^w.length < (2:ℝ)^w.sum := by exact_mod_cast sub_pos.mp hd
  have hlog := Real.log_lt_log (by positivity : (0:ℝ)<3^w.length) hpow
  rw [Real.log_pow,Real.log_pow] at hlog
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hg : |(w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3| < (w.length:ℝ)/(3*M) := by
    rw [abs_of_pos (sub_pos.mpr hlog)]
    calc
      _ < _ := CycleShapeSparsity.defect_lt_reciprocal_sum w hd hi
      _ ≤ (1/3:ℝ)* ∑ _j : Fin w.length, (M:ℝ)⁻¹ := by
        gcongr with j
        exact_mod_cast hf j
      _ = _ := by simp; ring
  have hfall : 231*Real.log M < w.length := lt_of_not_ge
    (fun h => FewValleyNumeric.impossible_log_floor w.length w.sum M hk (by omega) h (sub_pos.mpr hlog) hg)
  have hp := Real.log_le_sub_one_of_pos (show 0<((M:ℝ)+1)/M by positivity)
  rw [Real.log_div (by positivity) hm.ne'] at hp
  have hr : ((M:ℝ)+1)/M-1=1/M := by field_simp; ring
  have hm' : (1000000:ℝ) ≤ M := by exact_mod_cast hM.le
  have hrec : (1:ℝ)/M ≤ 1/1000000 := (one_div_le_one_div_of_le (by norm_num) hm')
  rw [hr] at hp
  linarith only [hfall,hp,hrec]

theorem nontrivial_of_distinct_shift (w : List ℕ) (d : ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : w≠w.rotate d) :
    cycleRoot w≠1 := by
  intro h
  have he := MerleArc.replicate_of_root_one ha hd hi h
  apply hne
  conv_rhs => rw [he,List.rotate_replicate]
  exact he

/-- For every period, the mismatch count and the total variation jointly pay
for the period. A mismatch changes the exponent by its full integer amount. -/
theorem all_period_cyclic_cost (w : List ℕ) (d : ℕ)
    (ha : ∀ a ∈ w, 0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : w≠w.rotate d) :
    (w.length:ℝ)*Real.log (3/2) ≤ (Real.log 3/Real.log 2)^(mismatches w 0 d).card*
      ((w.length:ℝ)/231+1/1000000+(ShiftWindowVariation.variation w d:ℝ)/2*Real.log 2+Real.log 2) := by
  classical
  have hn := nontrivial_of_distinct_shift w d ha hd hi hne
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hn
  let iz : Fin w.length := ⟨0,by omega⟩
  obtain ⟨i,_,hmin⟩ := (univ : Finset (Fin w.length)).exists_min_image
    (phaseHeight w) ⟨iz,mem_univ _⟩
  have hf := phase_floor_231 w ha hd hi hn
    (CycleFrontierMillion.nontrivial_phase_above_million w ha hd hi hn i) (fun j => hmin j (mem_univ _))
  rw [phaseHeight_eq_cycleValue_rotate w hd hi] at hf
  have hpair := ShiftContraction.log_height_add_one w i.val d hd hi
  have hhalf : (ShiftWindowVariation.variation w d:ℝ)/2=(ShiftContraction.upward w d:ℝ) := by
    have h : 2*(ShiftContraction.upward w d:ℝ)=(ShiftWindowVariation.variation w d:ℝ) := by
      exact_mod_cast ShiftContraction.twice_upward w d
    linarith
  have hj : w.rotate i.val ≠ w.rotate (i.val+d) := by
    intro he
    apply hne
    have h : w.rotate i.val = (w.rotate d).rotate i.val := by
      simpa only [List.rotate_rotate,Nat.add_comm d i.val] using he
    exact List.rotate_eq_rotate.mp h
  have hh := cyclic_low_pair_scan w i.val (i.val+d) ha hd hi hj
  have hc := SelfShiftInvariance.mismatch_card_rotate w 0 d i.val
  rw [Nat.zero_add,Nat.add_comm d i.val] at hc
  rw [hc,←mul_div_assoc] at hh
  have heps : (0:ℝ)<Real.log (3/2) := Real.log_pos (by norm_num)
  have hβ : (0:ℝ)≤Real.log 3/Real.log 2 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have hv : 0≤(ShiftWindowVariation.variation w d:ℝ)/2*Real.log 2 :=
    mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have H : Real.log ((max (cycleValue (w.rotate i.val)) (cycleValue (w.rotate (i.val+d))):ℕ)+1:ℝ) ≤
      (w.length:ℝ)/231+1/1000000+(ShiftWindowVariation.variation w d:ℝ)/2*Real.log 2 := by
    rcases le_total (cycleValue (w.rotate i.val)) (cycleValue (w.rotate (i.val+d))) with h|h
    · rw [max_eq_right h,hhalf]; linarith only [hf,hpair]
    · rw [max_eq_left h]; linarith only [hf,hv]
  exact ((le_div_iff₀ heps).mp hh).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left H _) (pow_nonneg hβ _))

theorem numerical_cost {k h V B C : ℕ}
    (hk : 3631≤k) (hsmall : h≤B) (hvar : C*V≤k)
    (hcert : (1585/1000:ℚ)^B*
      (1/231+1/(3631*1000000)+694/(2000*C)+694/(1000*3631)) < 405/1000)
    (hC : 0<C)
    (hc : (k:ℝ)*Real.log (3/2) ≤ (Real.log 3/Real.log 2)^h*
      ((k:ℝ)/231+1/1000000+(V:ℝ)/2*Real.log 2+Real.log 2)) : False := by
  have h₂ : Real.log 2 ≤ 694/1000 := by linarith [Real.log_two_lt_d9]
  have h₂p : 0<Real.log 2 := Real.log_pos (by norm_num)
  have h₃ : Real.log 3/Real.log 2 ≤ 1585/1000 := by
    apply (div_le_iff₀ h₂p).mpr
    linarith [Real.log_three_lt_d9,Real.log_two_gt_d9]
  have hε : 405/1000 ≤ Real.log (3/2) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]
  have hN : 0≤ (k:ℝ) := by positivity
  have hβ : 0≤ Real.log 3/Real.log 2 := div_nonneg (Real.log_nonneg (by norm_num)) h₂p.le
  have hx : (Real.log 3/Real.log 2)^h ≤ (1585/1000:ℝ)^B :=
    (pow_le_pow_left₀ hβ h₃ _).trans (pow_le_pow_right₀ (by norm_num) hsmall)
  have hk' : (3631:ℝ)≤k := by exact_mod_cast hk
  have hv' : (C:ℝ)*V ≤ k := by exact_mod_cast hvar
  have hC' : 0<(C:ℝ) := by exact_mod_cast hC
  have hvc : (V:ℝ) ≤ k/C := (le_div_iff₀ hC').mpr (by linarith)
  have hb : (k:ℝ)/231+1/1000000+(V:ℝ)/2*Real.log 2+Real.log 2 ≤
       (1/231+1/(3631*1000000)+694/(2000*C)+694/(1000*3631))*(k:ℝ) := by
    have hv₂ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤(V:ℝ)/2)
    have hh (x : ℝ) : x*(k/C)=(x/C)*k := by ring
    have hv₃ := mul_le_mul_of_nonneg_left hvc (by norm_num : (0:ℝ)≤694/2000)
    rw [hh] at hv₃
    ring_nf at hv₃ ⊢
    linarith only [hv₂,hv₃,h₂,hk']
  have hcert' := (Rat.cast_lt (K:=ℝ)).mpr hcert
  push_cast at hcert'
  have hcoeff := mul_lt_mul_of_pos_right hcert' (show 0<(k:ℝ) by linarith)
  have hx' := mul_le_mul hx hb (by positivity : 0≤(k:ℝ)/231+1/1000000+(V:ℝ)/2*Real.log 2+Real.log 2)
    (by positivity)
  have he := mul_le_mul_of_nonneg_left hε hN
  nlinarith only [hc,hcoeff,hx',he]

/-- Four mismatches force a macroscopic total change of the exponents. -/
theorem variation_gt_sixth_of_four (w : List ℕ) (d : ℕ)
    (ha : ∀ a ∈ w, 0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : w≠w.rotate d) (hh : (mismatches w 0 d).card≤4) :
    w.length < 6*ShiftWindowVariation.variation w d := by
  by_contra! hv
  exact numerical_cost (SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi
    (nontrivial_of_distinct_shift w d ha hd hi hne)) hh hv (by decide +kernel)
    (by decide) (all_period_cyclic_cost w d ha hd hi hne)

/-- Nine mismatches force a visible fraction of the full period in variation. -/
theorem variation_gt_two_hundredth_of_nine (w : List ℕ) (d : ℕ)
    (ha : ∀ a ∈ w, 0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : w≠w.rotate d) (hh : (mismatches w 0 d).card≤9) :
    w.length < 200*ShiftWindowVariation.variation w d := by
  by_contra! hv
  exact numerical_cost (SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi
    (nontrivial_of_distinct_shift w d ha hd hi hne)) hh hv (by decide +kernel)
    (by decide) (all_period_cyclic_cost w d ha hd hi hne)

/-- Any two distinct cyclic shifts of a binary positive integral word differ
in at least ten positions, regardless of period or shift. -/
theorem ten_le_hamming_of_binary (w : List ℕ) (d : ℕ)
    (ha : ∀ a ∈ w, 0<a) (hbin : ∀ a ∈ w, a≤2) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : w≠w.rotate d) : 10≤(mismatches w 0 d).card := by
  by_contra! h
  have hc := variation_gt_two_hundredth_of_nine w d ha hd hi hne (by omega)
  have hv := ShiftWindowVariation.variation_le_hamming_mul w d 2 hbin
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi
    (nontrivial_of_distinct_shift w d ha hd hi hne)
  omega

/-- A four-site discrepancy forces at least one individual changed exponent
to differ by more than k/24, at its actual mismatch position. -/
theorem exists_large_changed_site_of_four (w : List ℕ) (d : ℕ)
    (ha : ∀ a ∈ w, 0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : w≠w.rotate d) (hh : (mismatches w 0 d).card≤4) :
    ∃ t ∈ mismatches w 0 d, w.length <
      24*Nat.dist (ShiftWindowVariation.letter w t) (ShiftWindowVariation.letter w (t+d)) := by
  classical
  by_contra! hs
  let S := mismatches w 0 d
  let F (t : ℕ) := Nat.dist (ShiftWindowVariation.letter w t) (ShiftWindowVariation.letter w (t+d))
  have he : S ⊆ range w.length := filter_subset _ _
  have hzero (t : ℕ) (ht : t∈range w.length) (h : t∉S) : F t=0 := by
    have ht' := mem_range.mp ht
    have hsame : (w.rotate 0)[t]?=(w.rotate d)[t]? := by
      by_contra h'
      exact h (mem_filter.mpr ⟨ht,h'⟩)
    rw [List.rotate_zero,List.getElem?_rotate ht'] at hsame
    simp only [F,ShiftWindowVariation.letter,Nat.mod_eq_of_lt ht',hsame,Nat.dist_self]
  have hsum : ShiftWindowVariation.variation w d = ∑t ∈ S,F t :=
    (sum_subset he hzero).symm
  have hb : 24*(ShiftWindowVariation.variation w d) ≤ 4*w.length := by
    rw [hsum,Finset.mul_sum]
    calc ∑ t ∈ S, 24*F t ≤ ∑ _t ∈ S,w.length := sum_le_sum (by intro t ht; exact hs t ht)
         _ = S.card*w.length := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ hh
  have hv := variation_gt_sixth_of_four w d ha hd hi hne hh
  omega



end CollatzConjecture.ShiftMismatchScan

namespace CollatzConjecture.ShiftMismatchRate

open ValleyAnalytic Finset BinaryAlphabet PrimitiveCycleReduction TwoMismatchArc

/-- Inverting the scan estimate loses an arbitrarily small fraction of the
leading logarithm, uniformly in the disagreement count. -/
theorem eventual_hamming_rate (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A) (e : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ h : ℕ,
      (k:ℝ) ≤ slope^(h+1) * (A * ((Nat.log 2 k:ℝ)+2)^e * ((h:ℝ)+1)) →
      (1-ε)*Real.log k ≤ (h:ℝ)*Real.log slope := by
  let β := Real.log slope
  have hβ : 0 < β := Real.log_pos (by linarith [three_halves_le_slope])
  let D := slope*A*4^e*(β⁻¹+1)
  have hD : 0 < D := by dsimp [D]; positivity [slope_pos]
  have hdec := (isLittleO_log_rpow_rpow_atTop ((e+1:ℕ):ℝ) hε).bound (inv_pos.mpr hD)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hdec,
    tendsto_natCast_atTop_atTop.eventually hlog, Filter.eventually_ge_atTop 1]
    with k hk hL hk1
  intro h hscan
  change 1 ≤ Real.log (k:ℝ) at hL
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk1
  have hLpos : 0 < Real.log k := zero_lt_one.trans_le hL
  change ‖Real.log (k:ℝ) ^ ((e+1:ℕ):ℝ)‖ ≤ D⁻¹ * ‖(k:ℝ) ^ ε‖ at hk
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul] at hk
  have hDk := (le_div_iff₀ hD).mp hk
  by_cases hlarge : Real.log k ≤ (h:ℝ)*β
  · change _ ≤ (h:ℝ)*β
    nlinarith only [hlarge, mul_pos hε hLpos]
  have hh : (h:ℝ) ≤ Real.log k * β⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hβ]
    exact le_of_not_ge hlarge
  have hh' : (h:ℝ)+1 ≤ (β⁻¹+1)*Real.log k := by linarith only [hh,hL]
  have hdyad := Real.natLog_le_logb k 2
  unfold Real.logb at hdyad
  norm_num only [Nat.cast_ofNat] at hdyad
  have hlin : Real.log k / Real.log 2 ≤ 2 * Real.log k := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    nlinarith only [mul_nonneg hLpos.le (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (Nat.log 2 k:ℝ)+2)
    (show (Nat.log 2 k:ℝ)+2 ≤ 4*Real.log k by linarith only [hlin,hdyad,hL]) e
  have hpay : slope * (A*((Nat.log 2 k:ℝ)+2)^e*((h:ℝ)+1)) ≤ (k:ℝ)^ε := calc
    _ ≤ slope * (A*(4*Real.log k)^e*((β⁻¹+1)*Real.log k)) := by
      gcongr
      exact slope_pos.le
    _ = (Real.log k)^(e+1)*D := by dsimp [D]; rw [pow_succ,mul_pow]; ring
    _ ≤ _ := hDk
  have hm := mul_le_mul_of_nonneg_left hpay (pow_nonneg slope_pos.le h)
  rw [pow_succ] at hscan
  have ha : (k:ℝ) ≤ ValleyAnalytic.slope^h * (k:ℝ)^ε := by
    rw [mul_assoc] at hscan
    exact hscan.trans hm
  have hl := Real.log_le_log hkR ha
  rw [Real.log_mul (pow_pos slope_pos _).ne' (Real.rpow_pos_of_pos hkR _).ne',
    Real.log_pow, Real.log_rpow hkR] at hl
  linarith

end CollatzConjecture.ShiftMismatchRate

namespace CollatzConjecture.ShiftMismatchRate

open ValleyAnalytic Finset BinaryAlphabet PrimitiveCycleReduction TwoMismatchArc

/-- Scanning from a least-height phase gives a distance-sensitive bound
at every offset, including offsets from nonprimitive cycles. -/
theorem minimum_scan (w : List ℕ) (d : ℕ) (ha : ∀ a ∈ w, 0<a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hne : w ≠ w.rotate d)
    (hk : 2^334 ≤ w.length) :
    (w.length:ℝ) ≤ ValleyAnalytic.slope^((mismatches w 0 d).card+1) *
      (8*((d:ℝ)+(10^12+1)*((Nat.log 2 w.length:ℝ)+2)^5+1)) := by
  classical
  have hlen : 0 < w.length := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^334) hk
  let i0 : Fin w.length := ⟨0,hlen⟩
  obtain ⟨i,_,hmin⟩ := (univ : Finset (Fin w.length)).exists_min_image (phaseHeight w)
    ⟨i0,mem_univ _⟩
  have hfloor (j : Fin w.length) := hmin j (mem_univ _)
  have hM := log_minimum_envelope w hd hi hk (phaseHeight_pos w hd i) hfloor
  rw [phaseHeight_eq_cycleValue_rotate w hd hi] at hM
  have hjne : w.rotate i.val ≠ w.rotate (i.val+d) := by
    intro he
    apply hne
    have h : w.rotate i.val = (w.rotate d).rotate i.val := by
      simpa only [List.rotate_rotate,Nat.add_comm d i.val] using he
    exact List.rotate_eq_rotate.mp h
  have hs := ShiftMismatchScan.actual_scan w i.val d ha hd hi hjne
  have hc := SelfShiftInvariance.mismatch_card_rotate w 0 d i.val
  rw [Nat.zero_add,Nat.add_comm d i.val] at hc
  rw [hc] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (by linarith only [hM]) (pow_nonneg slope_pos.le _))

/-- For every fixed power of the log-period, all nonidentical rotations by
offsets in that range have logarithmically many symbol disagreements. -/
theorem eventual_short_shift_hamming (ε B : ℝ) (hε : 0 < ε) (hB : 0 ≤ B) (e : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (w : List ℕ) (d : ℕ), w.length = k →
      (∀ a ∈ w, 0 < a) → 0 < cycleDenominator w → (cycleRoot w).den = 1 →
      w ≠ w.rotate d → (d:ℝ) ≤ B*((Nat.log 2 k:ℝ)+2)^e →
      (1-ε)*Real.log k ≤ ((mismatches w 0 d).card:ℝ)*Real.log ValleyAnalytic.slope := by
  let C : ℝ := 10^12+1
  have hC : 0 < C := by norm_num [C]
  have hA : 0 < 8*(B+C+1) := by linarith
  filter_upwards [eventual_hamming_rate ε _ hε hA (max 5 e), Filter.eventually_ge_atTop (2^334)]
    with k hrate hk
  intro w d hw ha hd hi hne hdist
  subst k
  have hs := minimum_scan w d ha hd hi hne hk
  let N := (Nat.log 2 w.length:ℝ)+2
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 w.length)]
  have h₅ : N^5 ≤ N^(max 5 e) := pow_le_pow_right₀ hN (le_max_left _ _)
  have he : N^e ≤ N^(max 5 e) := pow_le_pow_right₀ hN (le_max_right _ _)
  have hpow : 1 ≤ N^(max 5 e) := one_le_pow₀ hN
  have hcost : (d:ℝ) + C*N^5+1 ≤ (B+C+1)*N^(max 5 e) := by
    change (d:ℝ) ≤ B*N^e at hdist
    linarith only [hdist,mul_le_mul_of_nonneg_left h₅ hC.le,mul_le_mul_of_nonneg_left he hB,hpow]
  apply hrate _ (hs.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg slope_pos.le _)
  change 8*_ ≤ 8*(B+C+1)*N^(max 5 e)*(((mismatches w 0 d).card:ℝ)+1)
  calc
    8*_ ≤ 8*((B+C+1)*N^(max 5 e)) := by linarith only [hcost]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg hA.le (by positivity))
        (by linarith [Nat.cast_nonneg (α:=ℝ) (mismatches w 0 d).card])

end CollatzConjecture.ShiftMismatchRate

namespace CollatzConjecture.ShiftMismatchRate

open ValleyAnalytic TwoMismatchArc BinaryAlphabet

/-- Every fixed polynomial in the integer log is eventually smaller than
any prescribed positive power of the period, with its prefactor included. -/
theorem eventually_polylog_power (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) (e : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, A*((Nat.log 2 k:ℝ)+2)^e ≤ (k:ℝ)^ε := by
  let D := A*4^e
  have hD : 0 < D := by dsimp [D]; positivity
  have hdec := (isLittleO_log_rpow_rpow_atTop (e:ℝ) hε).bound (inv_pos.mpr hD)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hdec,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    Filter.eventually_ge_atTop 1] with k hk hL hk1
  change 1 ≤ Real.log (k:ℝ) at hL
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk1
  have hLpos : 0 < Real.log k := zero_lt_one.trans_le hL
  change ‖Real.log (k:ℝ) ^ (e:ℝ)‖ ≤ D⁻¹ * ‖(k:ℝ) ^ ε‖ at hk
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul] at hk
  have hdyad := Real.natLog_le_logb k 2
  unfold Real.logb at hdyad
  norm_num only [Nat.cast_ofNat] at hdyad
  have hlin : Real.log k / Real.log 2 ≤ 2 * Real.log k := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    nlinarith only [mul_nonneg hLpos.le (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]
  calc
    _ ≤ A*(4*Real.log k)^e := by gcongr; linarith only [hL,hlin,hdyad]
    _ = (Real.log k)^e*D := by dsimp [D]; rw [mul_pow]; ring
    _ ≤ _ := (le_div_iff₀ hD).mp hk

/-- For fixed H, a nonidentical rotation with at most H disagreements must
have displacement at least a positive fraction of the entire period. -/
theorem eventual_linear_distance (H : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (w : List ℕ) (d : ℕ), w.length=k →
      (∀ a ∈ w, 0<a) → 0<cycleDenominator w → (cycleRoot w).den=1 →
      w≠w.rotate d → (mismatches w 0 d).card≤H →
      (k:ℝ) ≤ 16*ValleyAnalytic.slope^(H+1)*d := by
  let a := ValleyAnalytic.slope
  have ha : 1 ≤ a := by dsimp [a]; linarith [three_halves_le_slope]
  let A := 16*a^(H+1)*(10^12+2)
  have hA : 0 < A := by dsimp [A]; positivity
  filter_upwards [eventually_polylog_power A 1 hA zero_lt_one 5, Filter.eventually_ge_atTop (2^334)]
    with k hsmall hk
  rintro w d rfl hpos hd hi hne hH
  let N := (Nat.log 2 w.length:ℝ)+2
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 w.length)]
  have h₅ : 1 ≤ N^5 := one_le_pow₀ hN
  have hs := minimum_scan w d hpos hd hi hne hk
  have hh : a^((mismatches w 0 d).card+1) ≤ a^(H+1) :=
    pow_le_pow_right₀ ha (Nat.add_le_add_right hH 1)
  have hcoarse : (w.length:ℝ) ≤ a^(H+1)*(8*((d:ℝ)+(10^12+1)*N^5+1)) :=
    hs.trans (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [Real.rpow_one] at hsmall
  change 16*a^(H+1)*(10^12+2)*N^5 ≤ (w.length:ℝ) at hsmall
  change (w.length:ℝ) ≤ 16*a^(H+1)*d
  nlinarith only [hcoarse,hsmall,mul_nonneg (show 0≤a^(H+1) by positivity) (sub_nonneg.mpr h₅)]

/-- The log of the displacement and the number of disagreements pay, jointly,
for the full leading log-period, even with an unbounded alphabet. -/
theorem eventual_distance_penalty (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (w : List ℕ) (d : ℕ), w.length=k →
      (∀ a ∈ w, 0<a) → 0<cycleDenominator w → (cycleRoot w).den=1 → w≠w.rotate d →
      (1-ε)*Real.log k ≤ ((mismatches w 0 d).card:ℝ)*Real.log ValleyAnalytic.slope +
        Real.log ((d:ℝ)+1) := by
  let a := ValleyAnalytic.slope
  have ha : 0 < a := slope_pos
  let A := a*8*(10^12+2)
  have hA : 0 < A := by dsimp [A]; positivity
  filter_upwards [eventually_polylog_power A ε hA hε 5, Filter.eventually_ge_atTop (2^334)]
    with k hsmall hk
  rintro w d rfl hpos hd hi hne
  let N := (Nat.log 2 w.length:ℝ)+2
  let h := (mismatches w 0 d).card
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 w.length)]
  have h₅ : 1 ≤ N^5 := one_le_pow₀ hN
  have hk0 : 0 < w.length := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^334) hk
  have hkR : (0:ℝ) < w.length := by exact_mod_cast hk0
  have hD : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
  have hv : (d:ℝ)+(10^12+1)*N^5+1 ≤ ((d:ℝ)+1)*((10^12+2)*N^5) := by
    nlinarith only [h₅,hD,mul_nonneg hD (sub_nonneg.mpr h₅)]
  have hs := minimum_scan w d hpos hd hi hne hk
  have hc : (w.length:ℝ) ≤ a^h*((d:ℝ)+1)*(w.length:ℝ)^ε := calc
    _ ≤ a^(h+1)*(8*((d:ℝ)+(10^12+1)*N^5+1)) := hs
    _ ≤ a^(h+1)*(8*(((d:ℝ)+1)*((10^12+2)*N^5))) := by gcongr
    _ = a^h*((d:ℝ)+1)*(A*N^5) := by dsimp [A]; rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  have hl := Real.log_le_log hkR hc
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hkR _).ne',
    Real.log_mul (by positivity) (by positivity),Real.log_pow, Real.log_rpow hkR] at hl
  change _ ≤ (h:ℝ)*Real.log a + Real.log ((d:ℝ)+1)
  linarith

/-- Even polynomial-sized displacements have logarithmically many mismatches:
an offset at most k^δ costs at most δ of the leading logarithm. -/
theorem eventual_power_offset (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (w : List ℕ) (d : ℕ), w.length=k →
      (∀ a ∈ w, 0<a) → 0<cycleDenominator w → (cycleRoot w).den=1 → w≠w.rotate d →
      (d:ℝ) ≤ (k:ℝ)^δ →
      (1-δ-ε)*Real.log k ≤ ((mismatches w 0 d).card:ℝ)*Real.log ValleyAnalytic.slope := by
  have hhalf : 0 < ε/2 := half_pos hε
  have hlim := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventual_distance_penalty (ε/2) hhalf,
    hlim.eventually_ge_atTop (Real.log 2 / (ε/2)), Filter.eventually_ge_atTop 1]
    with k hpen hlarge hk
  intro w d hw hpos hd hi hne hdist
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hkR : 0 < (k:ℝ) := zero_lt_one.trans_le hk1
  have hpow : 1 ≤ (k:ℝ)^δ := Real.one_le_rpow hk1 hδ
  have h := Real.log_le_log (by positivity : 0 < (d:ℝ)+1)
    (show (d:ℝ)+1 ≤ 2*(k:ℝ)^δ by linarith only [hpow,hdist])
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hkR _).ne', Real.log_rpow hkR] at h
  change Real.log 2/(ε/2) ≤ Real.log (k:ℝ) at hlarge
  have he := (div_le_iff₀ hhalf).mp hlarge
  linarith only [hpen w d hw hpos hd hi hne,h,he]

end CollatzConjecture.ShiftMismatchRate

namespace CollatzConjecture.ShiftMismatchScan

open BinaryAlphabet PrimitiveCycleReduction TwoMismatchArc Finset

/-- The log-height comparison at a minimum, together with variation, removes
the numerical offset from the scan altogether. -/
theorem all_offset_variation_cost (w : List ℕ) (d : ℕ)
    (ha : ∀ a ∈ w, 0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : w ≠ w.rotate d) (hk : 2^334 ≤ w.length) :
    (w.length:ℝ) ≤ (Real.log 3/Real.log 2)^((mismatches w 0 d).card+1) *
      (8*((10^12+1)*((Nat.log 2 w.length:ℝ)+2)^5 +
        (ShiftWindowVariation.variation w d:ℝ)/2*Real.log 2+1)) := by
  classical
  have hlen : 0<w.length := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^334) hk
  let i0 : Fin w.length := ⟨0,hlen⟩
  obtain ⟨i,_,hmin⟩ := (univ : Finset (Fin w.length)).exists_min_image (phaseHeight w)
    ⟨i0,mem_univ _⟩
  have hfloor (j : Fin w.length) := hmin j (mem_univ _)
  have hM := ValleyAnalytic.log_minimum_envelope w hd hi hk (phaseHeight_pos w hd i) hfloor
  rw [phaseHeight_eq_cycleValue_rotate w hd hi] at hM
  have hpair := ShiftContraction.log_height_add_one w i.val d hd hi
  have htwice : 2*(ShiftContraction.upward w d:ℝ)=(ShiftWindowVariation.variation w d:ℝ) := by
    exact_mod_cast ShiftContraction.twice_upward w d
  have hhalf : (ShiftWindowVariation.variation w d:ℝ)/2 * Real.log 2 =
      (ShiftContraction.upward w d:ℝ)*Real.log 2 := by rw [←htwice]; ring
  have hjne : w.rotate i.val ≠ w.rotate (i.val+d) := by
    intro he
    apply hne
    have h : w.rotate i.val = (w.rotate d).rotate i.val := by
      simpa only [List.rotate_rotate,Nat.add_comm d i.val] using he
    exact List.rotate_eq_rotate.mp h
  have hh := low_pair_scan w i.val (i.val+d) ha hd hi hjne
  have hc := SelfShiftInvariance.mismatch_card_rotate w 0 d i.val
  rw [Nat.zero_add,Nat.add_comm d i.val] at hc
  rw [hc] at hh
  have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hV : 0≤(ShiftWindowVariation.variation w d:ℝ)/2*Real.log 2 := by positivity
  have hboth : Real.log ((max (cycleValue (w.rotate i.val)) (cycleValue (w.rotate (i.val+d))) : ℕ)+1:ℝ) ≤
      (10^12+1)*((Nat.log 2 w.length:ℝ)+2)^5 +
        (ShiftWindowVariation.variation w d:ℝ)/2*Real.log 2 := by
    rcases le_total (cycleValue (w.rotate i.val)) (cycleValue (w.rotate (i.val+d))) with h|h
    · rw [max_eq_right h,hhalf]; linarith only [hpair,hM]
    · rw [max_eq_left h]; linarith only [hM,hV]
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hboth]) (by positivity))

/-- A bounded exponent change per disagreement yields a polylogarithmic
prefactor times one plus the Hamming count. -/
theorem coarsen_variation {k h v A e : ℕ}
    (hv : v ≤ (h+1)*(A*(Nat.log 2 k+2)^e)) :
    8*((10^12+1)*((Nat.log 2 k:ℝ)+2)^5 + (v:ℝ)/2*Real.log 2+1) ≤
      (8*((10^12+1)+A+1))*(((Nat.log 2 k:ℝ)+2)^(max 5 e))*((h:ℝ)+1) := by
  let N := (Nat.log 2 k:ℝ)+2
  have hN : 1≤N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 k)]
  have h₅ : N^5 ≤ N^(max 5 e) := pow_le_pow_right₀ hN (le_max_left _ _)
  have hE : N^e ≤ N^(max 5 e) := pow_le_pow_right₀ hN (le_max_right _ _)
  have hpow : 1 ≤ N^(max 5 e) := one_le_pow₀ hN
  have hh : 1 ≤ (h:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) h]
  have hpay : 1 ≤ N^(max 5 e)*((h:ℝ)+1) := one_le_mul_of_one_le_of_one_le hpow hh
  have h₅' : N^5 ≤ N^(max 5 e)*((h:ℝ)+1) :=
    h₅.trans (le_mul_of_one_le_right (by positivity) hh)
  have hvr : (v:ℝ) ≤ ((h:ℝ)+1)*((A:ℝ)*N^e) := by dsimp [N]; exact_mod_cast hv
  have hvr' : (v:ℝ)/2*Real.log 2 ≤ (A:ℝ)*(N^(max 5 e)*((h:ℝ)+1)) := calc
    _ ≤ (v:ℝ)/2 := mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
    _ ≤ (v:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) v]
    _ ≤ ((h:ℝ)+1)*((A:ℝ)*N^e) := hvr
    _ ≤ ((h:ℝ)+1)*((A:ℝ)*N^(max 5 e)) := by gcongr
    _ = _ := by ring
  change 8*((10^12+1)*N^5+(v:ℝ)/2*Real.log 2+1) ≤ _
  change _ ≤ (8*((10^12+1)+(A:ℝ)+1))*(N^(max 5 e))*((h:ℝ)+1)
  nlinarith only [hpay,h₅',hvr']

end CollatzConjecture.ShiftMismatchScan

namespace CollatzConjecture.ShiftMismatchScan

open TwoMismatchArc ShiftWindowVariation

/-- For arbitrary shift lengths, a polylogarithmic mean change per mismatch
forces a logarithmic Hamming count with the full leading coefficient. The
actual word need not be primitive. -/
theorem eventual_hamming_of_variation (A e : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (w : List ℕ) (d : ℕ), w.length = k →
      (∀ a ∈ w, 0<a) → 0<cycleDenominator w → (cycleRoot w).den=1 → w ≠ w.rotate d →
      variation w d ≤ ((mismatches w 0 d).card+1)*(A*(Nat.log 2 k+2)^e) →
      (1-ε)*Real.log k ≤ ((mismatches w 0 d).card:ℝ)*Real.log ValleyAnalytic.slope := by
  let C : ℝ := 8*((10^12+1)+(A:ℝ)+1)
  have hC : 0<C := by dsimp [C]; positivity
  filter_upwards [ShiftMismatchRate.eventual_hamming_rate ε C hε hC (max 5 e),
    Filter.eventually_ge_atTop (2^334)] with k hrate hlarge
  rintro w d rfl ha hd hi hne hv
  apply hrate (mismatches w 0 d).card
  have hc := all_offset_variation_cost w d ha hd hi hne hlarge
  exact hc.trans (mul_le_mul_of_nonneg_left (coarsen_variation hv) (by positivity))

/-- In particular every distinct shift of a sufficiently long actual cycle
whose exponents grow at most polylogarithmically has large Hamming distance.
This allows all coefficients, degrees and arbitrarily large numerical offsets. -/
theorem eventual_hamming_bounded_exponents (A e : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (w : List ℕ) (d : ℕ), w.length = k →
      (∀ a ∈ w, 0<a) → 0<cycleDenominator w → (cycleRoot w).den=1 → w ≠ w.rotate d →
      (∀ a ∈ w, a ≤ A*(Nat.log 2 k+2)^e) →
      (1-ε)*Real.log k ≤ ((mismatches w 0 d).card:ℝ)*Real.log ValleyAnalytic.slope := by
  filter_upwards [eventual_hamming_of_variation A e hε] with k hrate
  intro w d hk ha hd hi hne hB
  apply hrate w d hk ha hd hi hne
  exact (variation_le_hamming_mul w d _ hB).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

end CollatzConjecture.ShiftMismatchScan

namespace CollatzConjecture.ShiftMismatchScan

open Finset TwoMismatchArc ShiftWindowVariation

private theorem eventually_scaled_polylog_lt (C : ℝ) (hC : 0<C) (e : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, C*((Nat.log 2 k:ℝ)+2)^e < k := by
  let D := C*3^e
  have hD : 0<D := by dsimp [D]; positivity
  have h := (tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1:ℝ)<2)).eventually_lt_const
    (show (0:ℝ)<1/D by positivity)
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp h
  filter_upwards [Filter.eventually_ge_atTop (2^(J+1))] with k hk
  let n := Nat.log 2 k
  have hn : J+1 ≤ n := Nat.le_log_of_pow_le (by decide) hk
  have hz := (div_lt_div_iff₀ (by positivity) hD).mp (hJ n (by omega))
  have hnR : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hpower : ((n:ℝ)+2)^e ≤ (3*n)^e := pow_le_pow_left₀ (by positivity) (by linarith) e
  rw [mul_pow] at hpower
  have hpos : k≠0 := by have := Nat.one_le_two_pow (n:=J+1); omega
  have h₂ : (2:ℝ)^n ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 hpos
  change C*((n:ℝ)+2)^e < k
  calc
    _ ≤ C*(3^e*(n:ℝ)^e) := mul_le_mul_of_nonneg_left hpower hC.le
    _ = (n:ℝ)^e*D := by dsimp [D]; ring
    _ < (2:ℝ)^n := by simpa only [one_mul] using hz
    _ ≤ k := h₂

/-- One genuine mismatch accounts for at least the mean variation at all
mismatches. The conclusion and witness are in the original word. -/
theorem large_jump_of_variation (w : List ℕ) (d : ℕ) (hV : 0 < variation w d) :
    ∃ t ∈ mismatches w 0 d, variation w d ≤ (mismatches w 0 d).card *
      Nat.dist (letter w t) (letter w (t+d)) := by
  classical
  let E := mismatches w 0 d
  let F (t : ℕ) := Nat.dist (letter w t) (letter w (t+d))
  have he : E ⊆ range w.length := filter_subset _ _
  have hsum : variation w d = ∑ t ∈ E, F t := by
    apply (sum_subset he ?_).symm
    intro t ht h
    have ht' := mem_range.mp ht
    have heq : (w.rotate 0)[t]? = (w.rotate d)[t]? := by
      by_contra h'
      exact h (mem_filter.mpr ⟨ht,h'⟩)
    rw [List.rotate_zero,List.getElem?_rotate ht'] at heq
    simp only [letter,Nat.mod_eq_of_lt ht',heq,Nat.dist_self]
  have hne : E.Nonempty := by
    by_contra! h
    simp [h] at hsum
    omega
  obtain ⟨t,ht,hmax⟩ := E.exists_max_image F hne
  refine ⟨t,ht,?_⟩
  rw [hsum]
  exact (sum_le_sum hmax).trans_eq (by simp [E,F])

/-- For a fixed H, any sufficiently long actual positive integral cycle and
any offset producing at most H symbol disagreements must make a jump of
linear size in the period at one of the mismatching exponents. -/
theorem eventual_linear_jump (H : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (w : List ℕ) (d : ℕ), w.length=k →
      (∀ a ∈ w, 0<a) → 0<cycleDenominator w → (cycleRoot w).den=1 →
      w≠w.rotate d →
      (mismatches w 0 d).card≤H →
      ∃ t ∈ mismatches w 0 d, (k:ℝ) ≤
        8*ValleyAnalytic.slope^(H+1)*H*(Nat.dist (letter w t) (letter w (t+d)):ℕ) := by
  let a := ValleyAnalytic.slope
  have ha : 1≤a := by dsimp [a]; linarith [ValleyAnalytic.three_halves_le_slope]
  let C := 16*a^(H+1)*((10^12+1)+1)
  have hC : 0<C := by dsimp [C]; positivity
  filter_upwards [eventually_scaled_polylog_lt C hC 5,Filter.eventually_ge_atTop (2^334)]
    with k hk hlen
  rintro w d rfl hpos hd hi hne hH
  let N := (Nat.log 2 w.length:ℝ)+2
  let V := variation w d
  let h := (mismatches w 0 d).card
  have hsl : a^(h+1) ≤ a^(H+1) := pow_le_pow_right₀ ha (Nat.add_le_add_right hH 1)
  have hV : 0≤(V:ℝ) := Nat.cast_nonneg _
  have hN : 1≤N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 w.length)]
  have h₅ : 1≤N^5 := one_le_pow₀ hN
  have hpow : 0≤a^(H+1) := by positivity
  have hh : (w.length:ℝ) ≤ a^(H+1) * (8*((10^12+1)*N^5+(V:ℝ)/2*Real.log 2+1)) := by
    apply le_trans (all_offset_variation_cost w d hpos hd hi hne hlen)
    apply mul_le_mul_of_nonneg_right hsl
    have hz : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hlv : (V:ℝ)*Real.log 2 ≤ V := mul_le_of_le_one_right hV (by linarith [Real.log_two_lt_d9])
  have hlin : (w.length:ℝ) ≤ 8*a^(H+1)*V := by
    change 16*a^(H+1)*((10^12+1)+1)*N^5 < w.length at hk
    nlinarith only [hh,hk,mul_nonneg hpow (sub_nonneg.mpr h₅),
      mul_nonneg hpow (sub_nonneg.mpr hlv)]
  have hVp : 0 < V := by
    by_contra! hv
    have hz : V=0 := by omega
    rw [hz,Nat.cast_zero,mul_zero] at hlin
    have hkl : 0<w.length := lt_of_lt_of_le (by positivity : 0<(2:ℕ)^334) hlen
    exact (not_lt_of_ge hlin) (by exact_mod_cast hkl)
  obtain ⟨t,ht,hmax⟩ := large_jump_of_variation w d hVp
  have hav := hmax.trans (Nat.mul_le_mul_right _ hH)
  have hab : (V:ℝ) ≤ (H:ℝ)*(Nat.dist (letter w t) (letter w (t+d)):ℕ) := by exact_mod_cast hav
  refine ⟨t,ht,?_⟩
  have := mul_le_mul_of_nonneg_left hab (show 0≤8*a^(H+1) by positivity)
  change (w.length:ℝ) ≤ 8*a^(H+1)*H*(Nat.dist (letter w t) (letter w (t+d)):ℕ)
  linarith only [hlin,this]

end CollatzConjecture.ShiftMismatchScan

namespace CollatzConjecture.ShiftMismatchRate

open Finset ValleyAnalytic BinaryAlphabet TwoMismatchArc

/-- Disagreements between a rotated word and an arbitrary reference word,
counted over one full copy of the cycle. -/
def templateDisagreements (w z : List ℕ) (j : ℕ) : Finset ℕ :=
  (range w.length).filter fun t => (w.rotate j)[t]? ≠ z[t]?

/-- The rotation indices within the given Hamming radius of a template. -/
def nearTemplate (w z : List ℕ) (H : ℕ) : Finset ℕ :=
  (range w.length).filter fun j => (templateDisagreements w z j).card ≤ H

private theorem pair_bound (w z : List ℕ) (a b H : ℕ)
    (ha : a ∈ nearTemplate w z H) (hb : b ∈ nearTemplate w z H) :
    (mismatches w a b).card ≤ 2*H := by
  have hsub : mismatches w a b ⊆ templateDisagreements w z a ∪ templateDisagreements w z b := by
    intro t ht
    obtain ⟨htr,hne⟩ := mem_filter.mp ht
    by_cases he : (w.rotate a)[t]? = z[t]?
    · exact mem_union_right _ (mem_filter.mpr ⟨htr, fun he' => hne (he.trans he'.symm)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨htr,he⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  omega

/-- For a fixed radius, every Hamming ball around every template contains
boundedly many rotations of any sufficiently long primitive integral word.
The bound is independent of the period, alphabet and template. -/
theorem eventual_template_packing (H : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (w z : List ℕ), w.length=k →
      (∀ a ∈ w, 0<a) → 0<cycleDenominator w → (cycleRoot w).den=1 →
      PrimitiveRotations w →
      (nearTemplate w z H).card ≤ ⌈16*ValleyAnalytic.slope^(2*H+1)⌉₊ := by
  filter_upwards [eventual_linear_distance (2*H),Filter.eventually_ge_atTop 1] with k hsep hk
  rintro w z rfl ha hd hi hp
  let C : ℝ := 16*ValleyAnalytic.slope^(2*H+1)
  let B := ⌈C⌉₊
  have hC : 0 < C := by dsimp [C]; positivity [slope_pos]
  have hCB : C ≤ (B:ℝ) := Nat.le_ceil _
  have hB : 0 < B := by exact_mod_cast hC.trans_le hCB
  let f := fun j : ℕ => B*j/w.length
  have hcmp {a b : ℕ} (hnear : a ∈ nearTemplate w z H) (hnear' : b ∈ nearTemplate w z H)
      (hab : a<b) : f a < f b := by
    have hb := mem_range.mp (mem_filter.mp hnear').1
    have hne : w ≠ w.rotate (b-a) := by
      intro he
      have hh : (⟨0,hk⟩ : Fin w.length) = ⟨b-a,by omega⟩ := hp (by simpa using he)
      have hz := congrArg Fin.val hh
      dsimp at hz
      omega
    have hcount := SelfShiftInvariance.mismatch_card_rotate w 0 (b-a) a
    rw [Nat.zero_add,Nat.sub_add_cancel hab.le] at hcount
    have hdist := hsep w (b-a) rfl ha hd hi hne (hcount ▸ pair_bound w z a b H hnear hnear')
    have hh : (w.length:ℝ) ≤ (B:ℝ)*((b-a:ℕ):ℝ) :=
      hdist.trans (mul_le_mul_of_nonneg_right hCB (Nat.cast_nonneg _))
    have hi' : w.length ≤ B*(b-a) := by exact_mod_cast hh
    have hi'' : B*a + w.length ≤ B*b := by
      calc
        _ ≤ B*a+B*(b-a) := Nat.add_le_add_left hi' _
        _ = B*b := by rw [← Nat.mul_add]; congr 1; omega
    have hs : (B*a + w.length)/w.length ≤ (B*b)/w.length := Nat.div_le_div_right hi''
    simpa [f,Nat.add_div_right _ hk] using hs
  change (nearTemplate w z H).card ≤ B
  calc
    _ ≤ (range B).card := by
      apply card_le_card_of_injOn f
      · intro j hj
        apply mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul hk).mpr
        exact Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp hj).1) hB
      · intro a ha b hb he
        rcases lt_trichotomy a b with h|h|h
        · exact ((hcmp ha hb h).ne he).elim
        · exact h
        · exact ((hcmp hb ha h).ne he.symm).elim
    _ = _ := card_range _

end CollatzConjecture.ShiftMismatchRate

namespace CollatzConjecture.FourMismatchSpacing

open ThreeGapGeometry ThreeGapObstruction ThreeGapEndpoint BinaryAlphabet PrimitiveCycleReduction Finset TwoMismatchArc

/-- Endpoints of the three disjoint matching runs stay separated after any
choice of clock origin, even when an arbitrary suffix is omitted. -/
private theorem clock_wrap {s e k : ℕ} (hs : s<k) (he : e<k) :
    (s+e)%k = s+e ∨ (s+e)%k+k = s+e := by
  by_cases h : s+e<k
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Measured forward from *any* fixed index, two distinct later endpoints
from the same copy have enough clocks between them for the whole later run. -/
private theorem clock_separation_partial (p q r k m b : ℕ) (hk : p+q+r+3≤k)
    (i j : Fin 3) (hne : i≠j)
    (hij : clock k m b (endpoint p q r i) ≤ clock k m b (endpoint p q r j)) :
    clock k m b (endpoint p q r i) + lengths p q r j ≤ clock k m b (endpoint p q r j) := by
  let s := (b+(k-m))%k
  have hs : s<k := Nat.mod_lt _ (by omega)
  have hex (a : Fin 3) : endpoint p q r a < k := by
    fin_cases a <;> simp [endpoint, starts, lengths] <;> omega
  have hx := clock_wrap hs (hex i)
  have hy := clock_wrap hs (hex j)
  change (s + endpoint p q r i) % k ≤ (s + endpoint p q r j) % k at hij
  change (s + endpoint p q r i) % k + lengths p q r j ≤ (s + endpoint p q r j) % k
  fin_cases i <;> fin_cases j <;> first | contradiction | (simp [endpoint,starts,lengths] at hx hy hij ⊢; omega)


private theorem three_coverage {k : ℕ} (L T : Fin 3 → ℕ) (c : Fin 3 → Bool)
    (ht : ∀ i, T i ≤ k) (hgap : ∀ i, 200*L i ≤ k+74*T i)
    (hsep : ∀ i j, i≠j → c i=c j → T i≤T j → T i+L j≤T j) :
    800*(L 0+L 1+L 2) ≤ 789*k := by
  have hmax (i : Fin 3) : 8*L i ≤ 3*k := by have := hgap i; have := ht i; omega
  obtain ⟨i,j,hij,hc⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have bound (x y : Fin 3) (hxy : x≠y) (hcol : c x=c y) (hT : T x≤T y) :
      800*(L 0+L 1+L 2) ≤ 789*k := by
    have hpair := hsep x y hxy hcol hT
    have hu := ht y
    have hv := hgap x
    have h0 := hmax 0
    have h1 := hmax 1
    have h2 := hmax 2
    fin_cases x <;> fin_cases y <;> norm_num at hv hpair hu
    all_goals first | contradiction | omega
  rcases le_total (T i) (T j) with h | h
  · exact bound i j hij hc h
  · exact bound j i hij.symm hc.symm h

private theorem two_exceptional_runs (w : List ℕ) (x y p q r : ℕ)
    (ha : ∀ a ∈ w, 0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : w.rotate x ≠ w.rotate y) (hN : p+q+r+2<w.length)
    (hclear : ∀ t : Fin 3, (w.rotate (x+starts p q t)).take (lengths p q r t) =
      (w.rotate (y+starts p q t)).take (lengths p q r t)) :
    800*(p+q+r) ≤ 789*w.length := by
  classical
  let L := lengths p q r
  let E := endpoint p q r
  have hw : 0<w.length := by omega
  have hroot : cycleRoot w≠1 := by
    intro h
    have hrep := MerleArc.replicate_of_root_one ha hd hi h
    apply hne
    conv_lhs => rw [hrep,List.rotate_replicate]
    conv_rhs => rw [hrep,List.rotate_replicate]
  have lower (t : Fin 3) : 3 ^ L t ≤ max (cycleValue (w.rotate (x+E t)))
      (cycleValue (w.rotate (y+E t))) := by
    have hL : L t ≤ w.length := by fin_cases t <;> simp [L,lengths] <;> omega
    have hneq : w.rotate (x+starts p q t) ≠ w.rotate (y+starts p q t) := by
      rwa [←List.rotate_rotate w x,←List.rotate_rotate w y,ne_eq,List.rotate_eq_rotate]
    have hl := matching_endpoint_bound w (x+starts p q t) (y+starts p q t) (L t)
      ha hd hi hL (hclear t) hneq
    simpa only [Nat.add_assoc,L,E,endpoint] using hl
  obtain ⟨m,_,hmin⟩ := (univ : Finset (Fin w.length)).exists_min_image
    (phaseHeight w) ⟨⟨0,hw⟩,mem_univ _⟩
  let M := phaseHeight w m
  have hM : M=cycleValue (w.rotate m.val) := phaseHeight_eq_cycleValue_rotate w hd hi m
  have hfloor := actual_floor w ha hd hi hroot (phaseHeight_pos w hd m) (fun j => hmin j (mem_univ _))
  let C (t : Fin 3) : Bool := decide (3^L t ≤ cycleValue (w.rotate (x+E t)))
  let B (c : Bool) := if c then x else y
  have chosen (t : Fin 3) : 3^L t ≤ cycleValue (w.rotate (B (C t)+E t)) := by
    by_cases h : 3^L t ≤ cycleValue (w.rotate (x+E t))
    · simp [B,C,h]
    · have hl := lower t
      simp only [le_max_iff] at hl
      simpa [B,C,h] using hl.resolve_left h
  let T (t : Fin 3) := clock w.length m.val (B (C t)) (E t)
  apply three_coverage L T C (fun _ => (Nat.mod_lt _ hw).le)
  · intro t
    have hgr := growth_from_phase w ha hd hi m.val (T t)
    have hrot : w.rotate (m.val+T t) = w.rotate (B (C t)+E t) :=
      clock_rotate w m.val (B (C t)) (E t) m.isLt.le
    rw [hrot,←hM] at hgr
    have hh := (show (3:ℝ)^L t ≤ cycleValue (w.rotate (B (C t)+E t)) by exact_mod_cast chosen t).trans hgr
    have hlog := Real.log_le_log (by positivity) hh
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hlog
    have hb := mul_le_mul_of_nonneg_left ascent_slope (Nat.cast_nonneg (T t) : (0:ℝ) ≤ _)
    change 200*Real.log ((M:ℝ)+1) ≤ (w.length:ℝ)*Real.log 3 at hfloor
    have hrec : (200*(L t:ℝ))*Real.log 3 ≤ ((w.length:ℝ)+74*(T t:ℝ))*Real.log 3 := by linarith
    exact_mod_cast le_of_mul_le_mul_right hrec (Real.log_pos (by norm_num : (1:ℝ)<3))
  · intro u v huv hc ht
    change clock w.length m.val (B (C u)) (E u) ≤ clock w.length m.val (B (C v)) (E v) at ht
    change clock w.length m.val (B (C u)) (E u)+L v ≤ clock w.length m.val (B (C v)) (E v)
    rw [hc] at ht ⊢
    exact clock_separation_partial p q r w.length m.val (B (C v)) (by omega) u v huv ht

/-- A proper circular subwindow with at most two Hamming errors misses a
positive proportion of the period. Choosing the time origin is unrestricted. -/
theorem two_error_prefix (w : List ℕ) (i j N : ℕ)
    (ha : ∀ a ∈ w, 0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : w.rotate i ≠ w.rotate j) (hN : N<w.length)
    (hc : ((mismatches w i j) ∩ range N).card ≤ 2) :
    11*w.length ≤ 800*(w.length-N+2) := by
  classical
  by_cases hn : 2≤N
  · have hsub : (mismatches w i j ∩ range N) ⊆ range N := inter_subset_right
    obtain ⟨U,hU,hUR,hsize⟩ := exists_subsuperset_card_eq hsub hc (by simpa using hn)
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hsize
    have hchoose (a b : ℕ) (hab : a<b) (hb : b<N)
        (hcover : ∀ m<N, m ∈ mismatches w i j → m=a ∨ m=b) :
        11*w.length ≤ 800*(w.length-N+2) := by
      let p := a
      let q := b-a-1
      let r := N-b-1
      have hs : p+q+r+2=N := by dsimp [p,q,r]; omega
      have h := two_exceptional_runs w i j p q r ha hd hi hne (by omega) (by
        intro t
        apply ShiftMismatchScan.clear_prefix
        · fin_cases t <;> simp [starts,lengths,p,q,r] <;> omega
        · intro u hu hh
          have hlt : starts p q t+u<N := by fin_cases t <;> simp [starts,lengths,p,q,r] at hu ⊢ <;> omega
          have hc' := hcover _ hlt hh
          fin_cases t <;> simp [starts,lengths,p,q,r] at hc' hu <;> omega)
      omega
    have ham : a ∈ range N := hUR (by simp)
    have hbm : b ∈ range N := hUR (by simp)
    have hcov (m : ℕ) (hm : m<N) (hm' : m ∈ mismatches w i j) : m=a ∨ m=b := by
      simpa using hU (mem_inter.mpr ⟨hm',mem_range.mpr hm⟩)
    rcases lt_or_gt_of_ne hab with h|h
    · exact hchoose a b h (mem_range.mp hbm) hcov
    · exact hchoose b a h (mem_range.mp ham) (fun m hm hm' => (hcov m hm hm').symm)
  · omega

end CollatzConjecture.FourMismatchSpacing
