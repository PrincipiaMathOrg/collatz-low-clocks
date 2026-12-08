import Collatz.Community.Ledger.MerleTwoLogBound
import Mathlib
import Collatz.Ledger.CycleSuffix
import Collatz.Ledger.CycleRealization
import Collatz.Community.Ledger.PrimitiveWordFactorization

/-!
# Arithmetic residue periods in integral Collatz block cycles

Supporting the existing Cycle Arithmetic route. The main consumer is
`ClosureNoWrap.residue_periods_faithful`: for equal positive block clocks,
an actual integral cycle has exactly the same cyclic periods in its block
numerator residue profile as in its block words. The denominator positivity,
integer boundary paths, parity, and required range are all derived.

The proof combines exact affine closure, odd integer congruences, contraction
bounds, and the accepted Merle logarithmic estimates. Existing CycleSuffix,
CycleRealization and primitive-word authors retain their credit; Eric Merle's
formal logarithmic input is imported unchanged. Related elementary block
arguments appear in rStation papers 259 and 270; no exhaustive literature
priority claim is made. This does not prove the unrestricted collision bound,
exclude arbitrary aperiodic residue profiles, or close noNontrivialCycle.
-/


/-!
Automatic short numerator fibers at every positive Collatz block clock.
The Diophantine inputs are the accepted Merle finite bridge and
`Logs23.lam_lower_standard`; the remaining finite check has 334 cases.
-/

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

namespace CollatzConjecture.SingleFiberRange

def firstSum (k : ℕ) : ℕ := Nat.log 2 (3 ^ k) + 1

def numeratorDiameter (k s : ℕ) : ℕ :=
  2 * (2 ^ (s - k) - 1) * (3 ^ (k - 1) - 2 ^ (k - 1))

private theorem length_le_sum {k s : ℕ} (hd : 3 ^ k < 2 ^ s) : k ≤ s := by
  by_contra h
  have hs : s ≤ k := by omega
  have h2 : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hs
  have h3 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  omega

private theorem small_gap_certificate :
    ∀ k : Fin 336, 2 ≤ k.val →
      3 ^ k.val + 2 ^ (firstSum k.val - k.val) < 2 ^ firstSum k.val := by
  decide +kernel

private theorem power_gap_mono {k s t : ℕ} (hks : k ≤ s) (hst : s ≤ t)
    (hgap : 3 ^ k + 2 ^ (s - k) < 2 ^ s) :
    3 ^ k + 2 ^ (t - k) < 2 ^ t := by
  induction t, hst using Nat.le_induction with
  | base => exact hgap
  | succ t ht ih =>
    rw [show t + 1 - k = (t - k) + 1 by omega, pow_succ, pow_succ]
    have hp : 0 < 3 ^ k := by positivity
    nlinarith

private theorem small_power_gap {k s : ℕ} (hk : 2 ≤ k) (hk' : k < 336)
    (hd : 3 ^ k < 2 ^ s) : 3 ^ k + 2 ^ (s - k) < 2 ^ s := by
  have hc := small_gap_certificate ⟨k,hk'⟩ hk
  have hcrit : 3 ^ k < 2 ^ firstSum k := by
    exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (3 ^ k)
  have hks : k ≤ firstSum k := length_le_sum hcrit
  have hfirst : firstSum k ≤ s := by
    have hlog := Nat.log_lt_of_lt_pow (by positivity : 3 ^ k ≠ 0) hd
    dsimp [firstSum]
    omega
  exact power_gap_mono hks hfirst hc

private theorem log_gap_lower {k s : ℕ} (hk : 336 ≤ k)
    (hd : 3 ^ k < 2 ^ s) :
    1 / ((2 : ℝ) ^ k - 1) ≤ (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
  have hdr : (3 : ℝ) ^ k < (2 : ℝ) ^ s := by exact_mod_cast hd
  have hp := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ k) hdr
  rw [Real.log_pow,Real.log_pow] at hp
  have hpos : 0 < (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by linarith
  by_cases hbig : 20000 < k
  · have hks := length_le_sum hd
    have h := Logs23.lam_lower_standard k (s-k) hbig
    rw [show k+(s-k)=s by omega,abs_of_pos hpos] at h
    exact h
  · have hsmall : k < Logs23.qBr' := by
      have hq : 20000 < Logs23.qBr' := by unfold Logs23.qBr'; decide +kernel
      omega
    have hg := Logs23.bridge_gap_thm k (s : ℤ) (by omega) hsmall
    push_cast at hg
    rw [abs_of_pos hpos] at hg
    have hv := Logs23.bridge_value_thm
    have hnum : (10 : ℕ)^101+1 ≤ 2^336 := by decide +kernel
    have hmono : (2 : ℕ)^336 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk
    have hpow : (10 : ℝ)^101 ≤ (2 : ℝ)^k-1 := by
      have h : (10 : ℝ)^101+1 ≤ (2 : ℝ)^k := by exact_mod_cast hnum.trans hmono
      linarith
    exact (one_div_le_one_div_of_le (by positivity : (0 : ℝ)<10^101) hpow).trans
      (hv.trans hg)

private theorem large_power_gap {k s : ℕ} (hk : 336 ≤ k)
    (hd : 3 ^ k < 2 ^ s) : 3 ^ k + 2 ^ (s-k) < 2 ^ s := by
  have hks := length_le_sum hd
  have hdr : (3 : ℝ)^k < (2 : ℝ)^s := by exact_mod_cast hd
  have hp := Real.log_lt_log (by positivity : (0 : ℝ)<3^k) hdr
  rw [Real.log_pow,Real.log_pow] at hp
  set a : ℝ := (s : ℝ)*Real.log 2-(k : ℝ)*Real.log 3 with ha
  have hapos : 0<a := by dsimp [a];linarith
  have hl := log_gap_lower hk hd
  change 1/((2 : ℝ)^k-1) ≤ a at hl
  have hC : 0 < (2 : ℝ)^k-1 := by
    have h : (2 : ℝ) ≤ 2^k := by
      calc (2 : ℝ)=2^1 := by norm_num
           _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hl' : 1 ≤ a*((2 : ℝ)^k-1) := (div_le_iff₀ hC).mp hl
  have heq : Real.exp a = (2 : ℝ)^s/(3 : ℝ)^k := by
    rw [ha,Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,
      Real.exp_log (by norm_num),Real.exp_log (by norm_num)]
  have he : a+1 < Real.exp a := by
    have hquad := Real.quadratic_le_exp_of_nonneg hapos.le
    have hsq : 0<a^2 := sq_pos_of_pos hapos
    nlinarith
  rw [heq] at he
  have hm : (a+1)*(3 : ℝ)^k < (2 : ℝ)^s :=
    (lt_div_iff₀ (by positivity : (0 : ℝ)<3^k)).mp he
  have hmul := mul_lt_mul_of_pos_right hm hC
  have hlow := mul_le_mul_of_nonneg_left hl' (by positivity : (0 : ℝ)≤3^k)
  have hr : (2 : ℝ)^s < ((2 : ℝ)^s-(3 : ℝ)^k)*(2 : ℝ)^k := by
    nlinarith [hmul,hlow]
  have hn : (2 : ℕ)^s < (2^s-3^k)*2^k := by
    have hc : ((2^s : ℕ):ℝ) < (((2^s-3^k)*2^k : ℕ):ℝ) := by
      rw [Nat.cast_mul,Nat.cast_sub hd.le]
      push_cast
      exact hr
    exact_mod_cast hc
  have hb : (2 : ℕ)^s = 2^(s-k)*2^k := by rw [←pow_add,Nat.sub_add_cancel hks]
  nth_rw 1 [hb] at hn
  have hE : 2^(s-k) < 2^s-3^k := Nat.lt_of_mul_lt_mul_right hn
  omega

/-- The exact integer power separation used to bound every numerator fiber. -/
theorem excess_pow_lt_gap {k s : ℕ} (hk : 2 ≤ k) (hd : 3^k<2^s) :
    2^(s-k)<2^s-3^k := by
  have h : 3^k+2^(s-k)<2^s := by
    by_cases hs : k<336
    · exact small_power_gap hk hs hd
    · exact large_power_gap (by omega) hd
  omega

/-- The complete numerator range is shorter than `3^k` times the signed gap.
Consequently every same-clock residue fiber has quotient diameter below `3^k`. -/
theorem numeratorDiameter_lt_three_pow_gap {k s : ℕ} (hk : 0<k)
    (hd : 3^k<2^s) : numeratorDiameter k s < 3^k*(2^s-3^k) := by
  by_cases hk1 : k=1
  · subst k
    simp only [numeratorDiameter, Nat.sub_self, pow_zero, Nat.sub_self, mul_zero]
    have : 0<2^s-3^1 := Nat.sub_pos_of_lt hd
    positivity
  · have hk2 : 2≤k := by omega
    have he := excess_pow_lt_gap hk2 hd
    have ha : 0<(3 : ℕ)^(k-1) := by positivity
    have hlt : 2*2^(s-k)<3*(2^s-3^k) := by nlinarith
    have hmul := Nat.mul_lt_mul_of_pos_right hlt ha
    have heq : (3 : ℕ)^k=3*3^(k-1) := by
      rw [←pow_succ'];congr 1;omega
    unfold numeratorDiameter
    calc
      2*(2^(s-k)-1)*(3^(k-1)-2^(k-1)) ≤ 2*2^(s-k)*3^(k-1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
      _ < 3*(2^s-3^k)*3^(k-1) := hmul
      _ = 3^k*(2^s-3^k) := by rw [heq];ring

theorem numeratorDiameter_lt_two_pow_gap {k s : ℕ} (hk : 0<k)
    (hd : 3^k<2^s) : numeratorDiameter k s < 2^s*(2^s-3^k) := by
  have h := numeratorDiameter_lt_three_pow_gap hk hd
  exact h.trans_le (Nat.mul_le_mul_right _ hd.le)

end CollatzConjecture.SingleFiberRange


namespace CollatzConjecture.ClosureNoWrap

open Finset

/-- A finite closed affine graph cannot have more state spread than the
spread of its fixed-point offsets. -/
theorem state_spread {ι : Type*} [Fintype ι] [Nonempty ι]
    (next : Equiv.Perm ι) (x t : ι → ℤ) (A B a lo hi : ℤ)
    (hB : 0 ≤ B) (hBA : B < A)
    (hedge : ∀ i, A * x (next i) = B * x i + a + (A-B) * t i)
    (hlo : ∀ i, lo ≤ t i) (hhi : ∀ i, t i ≤ hi) :
    ∀ i j, x i - x j ≤ hi-lo := by
  classical
  obtain ⟨imax, _, hmax⟩ := exists_max_image univ x univ_nonempty
  obtain ⟨imin, _, hmin⟩ := exists_min_image univ x univ_nonempty
  have hD : 0 < A-B := by omega
  let pmax := next.symm imax
  let pmin := next.symm imin
  have hemax := hedge pmax
  have hemin := hedge pmin
  simp only [pmax, pmin, Equiv.apply_symm_apply] at hemax hemin
  have hmaxB := mul_le_mul_of_nonneg_left (hmax pmax (mem_univ _)) hB
  have hminB := mul_le_mul_of_nonneg_left (hmin pmin (mem_univ _)) hB
  have hmaxt := mul_le_mul_of_nonneg_left (hhi pmax) hD.le
  have hmint := mul_le_mul_of_nonneg_left (hlo pmin) hD.le
  have hbmax : (A-B)*x imax ≤ a+(A-B)*hi := by
    dsimp [pmax] at hmaxB hmaxt
    nlinarith only [hemax, hmaxB, hmaxt]
  have hbmin : a+(A-B)*lo ≤ (A-B)*x imin := by
    dsimp [pmin] at hminB hmint
    nlinarith only [hemin, hminB, hmint]
  have hspread : x imax-x imin ≤ hi-lo := by
    nlinarith only [hbmax, hbmin, hD]
  intro i j
  have hxi := hmax i (mem_univ _)
  have hxj := hmin j (mem_univ _)
  omega

/-- Modulo the numerator clock, a sufficiently short fixed-point interval
admits no wrap between different boundary states. -/
theorem difference_eq_offset_difference {ι : Type*} [Fintype ι] [Nonempty ι]
    (next : Equiv.Perm ι) (x t : ι → ℤ) (A B a lo hi : ℤ)
    (hB : 0 ≤ B) (hBA : B < A) (hcop : IsCoprime A B)
    (hedge : ∀ i, A * x (next i) = B * x i + a + (A-B) * t i)
    (hlo : ∀ i, lo ≤ t i) (hhi : ∀ i, t i ≤ hi)
    (hshort : 2*(hi-lo) < A) :
    ∀ i j, x i-x j = t i-t j := by
  have hx := state_spread next x t A B a lo hi hB hBA hedge hlo hhi
  intro i j
  have hdiv : A ∣ B*((x i-x j)-(t i-t j)) := by
    refine ⟨x (next i)-x (next j)-(t i-t j), ?_⟩
    linear_combination -(hedge i) + hedge j
  have hd := hcop.dvd_of_dvd_mul_left hdiv
  have habs : |(x i-x j)-(t i-t j)| < A := by
    apply abs_lt.mpr
    constructor
    · have h1 := hx j i
      have h2 := hlo j
      have h3 := hhi i
      omega
    · have h1 := hx i j
      have h2 := hlo i
      have h3 := hhi j
      omega
  have hz := Int.eq_zero_of_abs_lt_dvd hd habs
  omega

/-- All edges of the finite affine graph are fixed once no wrap is possible. -/
theorem fixed_edges_of_difference {ι : Type*} [Fintype ι] [Nonempty ι]
    (next : Equiv.Perm ι) (x t : ι → ℤ) (A B a : ℤ)
    (hB : 0 ≤ B) (hBA : B < A)
    (hedge : ∀ i, A * x (next i) = B * x i + a + (A-B) * t i)
    (hdiff : ∀ i j, x i-x j=t i-t j) : ∀ i, x (next i)=x i := by
  classical
  obtain ⟨imax, _, hmax⟩ := exists_max_image univ t univ_nonempty
  obtain ⟨imin, _, hmin⟩ := exists_min_image univ t univ_nonempty
  have hemax := hedge imax
  have hemin := hedge imin
  have hm := hdiff (next imax) imax
  have hn := hdiff (next imin) imin
  have hstepmax := hmax (next imax) (mem_univ _)
  have hstepmin := hmin (next imin) (mem_univ _)
  have hD : 0 < A-B := by omega
  have hA : 0 < A := lt_of_le_of_lt hB hBA
  have hconst : a=(A-B)*(x imax-t imax) := by
    have hl : a ≤ (A-B)*(x imax-t imax) := by
      nlinarith only [hemax, hm, hstepmax, hA]
    have hr : (A-B)*(x imin-t imin) ≤ a := by
      nlinarith only [hemin, hn, hstepmin, hA]
    have hz : x imin-t imin=x imax-t imax := by have := hdiff imax imin; omega
    rw [hz] at hr
    exact le_antisymm hl hr
  intro i
  have hi := hedge i
  have hc : x imax-t imax=x i-t i := by have := hdiff i imax; omega
  rw [hc] at hconst
  have heq : A*(x (next i)-x i)=0 := by
    rw [hconst] at hi
    linear_combination hi
  have := (mul_eq_zero.mp heq).resolve_left hA.ne'
  omega

theorem cyclic_offsets_constant {n : ℕ} (x t : Fin (n+1) → ℤ)
    (A B a lo hi : ℤ) (hB : 0 ≤ B) (hBA : B < A) (hcop : IsCoprime A B)
    (hedge : ∀ i, A*x (finRotate _ i)=B*x i+a+(A-B)*t i)
    (hlo : ∀ i, lo ≤ t i) (hhi : ∀ i, t i ≤ hi)
    (hshort : 2*(hi-lo)<A) : ∀ i j, t i=t j := by
  have hd := difference_eq_offset_difference (finRotate _) x t A B a lo hi
    hB hBA hcop hedge hlo hhi hshort
  have hf := fixed_edges_of_difference (finRotate _) x t A B a hB hBA hedge hd
  have hx (i : Fin (n+1)) : x i=x 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hr : finRotate (n+1) i.castSucc=i.succ := finRotate_of_lt i.isLt
      rw [← hr, hf]
      exact ih
  intro i j
  have h := hd i j
  rw [hx i, hx j] at h
  omega

/-- Odd state and offset differences double the no-wrap modulus. -/
theorem difference_eq_offset_difference_odd {ι : Type*} [Fintype ι] [Nonempty ι]
    (next : Equiv.Perm ι) (x t : ι → ℤ) (A B a lo hi : ℤ)
    (hB : 0 ≤ B) (hBA : B < A) (hcop : IsCoprime (2*A) B)
    (hedge : ∀ i, A * x (next i) = B * x i + a + (A-B) * t i)
    (hlo : ∀ i, lo ≤ t i) (hhi : ∀ i, t i ≤ hi)
    (hxpar : ∀ i j, 2 ∣ x i-x j) (htpar : ∀ i j, 2 ∣ t i-t j)
    (hshort : hi-lo < A) :
    ∀ i j, x i-x j = t i-t j := by
  have hx := state_spread next x t A B a lo hi hB hBA hedge hlo hhi
  intro i j
  obtain ⟨v, hv⟩ := dvd_sub (hxpar (next i) (next j)) (htpar i j)
  have hdiv : (2*A) ∣ B*((x i-x j)-(t i-t j)) := by
    refine ⟨v, ?_⟩
    linear_combination -(hedge i) + hedge j + A*hv
  have hd := hcop.dvd_of_dvd_mul_left hdiv
  have habs : |(x i-x j)-(t i-t j)| < 2*A := by
    apply abs_lt.mpr
    constructor
    · have h1 := hx j i
      have h2 := hlo j
      have h3 := hhi i
      omega
    · have h1 := hx i j
      have h2 := hlo i
      have h3 := hhi j
      omega
  have hz := Int.eq_zero_of_abs_lt_dvd hd habs
  omega

theorem cyclic_offsets_constant_odd {n : ℕ} (x t : Fin (n+1) → ℤ)
    (A B a lo hi : ℤ) (hB : 0 ≤ B) (hBA : B < A) (hcop : IsCoprime (2*A) B)
    (hedge : ∀ i, A*x (finRotate _ i)=B*x i+a+(A-B)*t i)
    (hlo : ∀ i, lo ≤ t i) (hhi : ∀ i, t i ≤ hi)
    (hxpar : ∀ i j, 2 ∣ x i-x j) (htpar : ∀ i j, 2 ∣ t i-t j)
    (hshort : hi-lo<A) : ∀ i j, t i=t j := by
  have hd := difference_eq_offset_difference_odd (finRotate _) x t A B a lo hi
    hB hBA hcop hedge hlo hhi hxpar htpar hshort
  have hf := fixed_edges_of_difference (finRotate _) x t A B a hB hBA hedge hd
  have hx (i : Fin (n+1)) : x i=x 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hr : finRotate (n+1) i.castSucc=i.succ := finRotate_of_lt i.isLt
      rw [← hr, hf]
      exact ih
  intro i j
  have h := hd i j
  rw [hx i, hx j] at h
  omega

def blockBoundary (U : List (List ℕ)) (j : ℕ) : ℕ :=
  cycleValue ((U.drop j).flatten ++ (U.take j).flatten)

private theorem take_drop_flatten (U : List (List ℕ)) (j : ℕ) :
    (U.take j).flatten ++ (U.drop j).flatten=U.flatten := by
  rw [← List.flatten_append, List.take_append_drop]

private theorem boundary_den (U : List (List ℕ))
    (hd : 0<cycleDenominator U.flatten) (j : ℕ) :
    0<cycleDenominator ((U.drop j).flatten ++ (U.take j).flatten) := by
  have hc : cycleDenominator ((U.drop j).flatten ++ (U.take j).flatten)=
      cycleDenominator ((U.take j).flatten ++ (U.drop j).flatten) := by
    simp only [cycleDenominator, List.sum_append, List.length_append]
    ring
  rw [hc, take_drop_flatten]
  exact hd

private theorem boundary_integral (U : List (List ℕ))
    (hd : 0<cycleDenominator U.flatten) (hi : (cycleRoot U.flatten).den=1) (j : ℕ) :
    (cycleRoot ((U.drop j).flatten ++ (U.take j).flatten)).den=1 := by
  have hdp : 0<cycleDenominator ((U.take j).flatten ++ (U.drop j).flatten) := by
    rw [take_drop_flatten]
    exact hd
  have hc := cycleRoot_den_append_comm (U.take j).flatten (U.drop j).flatten hdp
  rw [take_drop_flatten] at hc
  rw [← hc]
  exact hi

theorem boundary_affine (U : List (List ℕ))
    (hd : 0<cycleDenominator U.flatten) (hi : (cycleRoot U.flatten).den=1)
    (j : Fin U.length) :
    AffineWord U[j.val] (blockBoundary U j.val) (blockBoundary U (j.val+1)) := by
  let v := (U.drop (j.val+1)).flatten ++ (U.take j.val).flatten
  have hc : U[j.val] ++ v=(U.drop j.val).flatten ++ (U.take j.val).flatten := by
    rw [List.drop_eq_getElem_cons j.isLt]
    simp only [v, List.flatten_cons, List.append_assoc]
  have hn : v ++ U[j.val]=
      (U.drop (j.val+1)).flatten ++ (U.take (j.val+1)).flatten := by
    rw [← List.take_concat_get j.isLt]
    simp only [v, List.concat_eq_append, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  have hdc : 0<cycleDenominator (U[j.val] ++ v) := by
    rw [hc]
    exact boundary_den U hd j.val
  have hic : (cycleRoot (U[j.val] ++ v)).den=1 := by
    rw [hc]
    exact boundary_integral U hd hi j.val
  have hp := affineWord_prefix_of_integral_root U[j.val] v hdc hic
  simpa only [hc, hn, blockBoundary] using hp

@[simp] theorem blockBoundary_length (U : List (List ℕ)) :
    blockBoundary U U.length=blockBoundary U 0 := by
  simp [blockBoundary]

private theorem boundary_finRotate {n : ℕ} (f : Fin (n+1) → List ℕ)
    (i : Fin (n+1)) :
    blockBoundary (List.ofFn f) (finRotate (n+1) i).val=
      blockBoundary (List.ofFn f) (i.val+1) := by
  by_cases he : i=Fin.last n
  · subst i
    simp only [finRotate_last, Fin.val_zero, Fin.val_last]
    simpa only [List.length_ofFn] using (blockBoundary_length (List.ofFn f)).symm
  · rw [coe_finRotate_of_ne_last he]

private theorem odd_start {w : List ℕ} {x y : ℕ}
    (hw : w≠[]) (hpos : ∀ a∈w,0<a) (h : AffineWord w x y) : Odd x := by
  cases w with
  | nil => contradiction
  | cons a w =>
    cases h with
    | cons he ht =>
      have ha : a≠0 := (hpos a (by simp)).ne'
      have hsum : 2 ∣ 3*x+1 := by
        rw [← he]
        exact (dvd_pow_self 2 ha).trans (dvd_mul_right _ _)
      have hm := Nat.mod_eq_zero_of_dvd hsum
      rw [Nat.odd_iff]
      omega

private theorem numerator_odd {w : List ℕ} (hw : w≠[])
    (hpos : ∀ a∈w,0<a) : Odd (wordNumerator w) := by
  cases w with
  | nil => contradiction
  | cons a w =>
    have ha : a≠0 := (hpos a (by simp)).ne'
    have he : Even (2^a*wordNumerator w) :=
      even_iff_two_dvd.mpr ((dvd_pow_self 2 ha).trans (dvd_mul_right _ _))
    have ho : Odd ((3 : ℕ)^w.length) := (by decide : Odd (3 : ℕ)).pow
    simpa only [wordNumerator] using ho.add_even he

private theorem two_dvd_sub_odd (x y : ℕ) (hx : Odd x) (hy : Odd y) :
    (2 : ℤ) ∣ (x : ℤ)-y := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have hu' : (x : ℤ)=2*(u : ℤ)+1 := by exact_mod_cast hu
  have hv' : (y : ℤ)=2*(v : ℤ)+1 := by exact_mod_cast hv
  refine ⟨(u : ℤ)-v, ?_⟩
  omega

/-- Every integral concatenation of a short common numerator fiber has
identical block words. Boundary values and all integer edges are derived. -/
theorem blocks_eq_of_short_fiber {n k s : ℕ} (f : Fin (n+1) → List ℕ)
    (hlen : ∀ i, (f i).length=k) (hsum : ∀ i, (f i).sum=s)
    (hpos : ∀ i a, a∈f i → 0<a)
    (hbase : 0<(2 : ℤ)^s-(3 : ℤ)^k)
    (a lo hi : ℤ) (t : Fin (n+1) → ℤ)
    (hnum : ∀ i, (wordNumerator (f i) : ℤ)=a+((2 : ℤ)^s-(3 : ℤ)^k)*t i)
    (hlo : ∀ i, lo≤t i) (hhi : ∀ i, t i≤hi)
    (hshort : hi-lo<(2 : ℤ)^s)
    (hd : 0<cycleDenominator (List.ofFn f).flatten)
    (hint : (cycleRoot (List.ofFn f).flatten).den=1) :
    ∀ i j, f i=f j := by
  have hk : 0<k := by
    by_contra! hz
    have hk0 : k=0 := by omega
    have hf0 : f 0=[] := List.length_eq_zero_iff.mp (by rw [hlen, hk0])
    have hs0 : s=0 := by simpa only [hf0, List.sum_nil] using (hsum 0).symm
    simp only [hk0, hs0, pow_zero, sub_self] at hbase
    omega
  have hs : 0<s := by
    by_contra! hz
    have hs0 : s=0 := by omega
    have hb : 0<(3 : ℤ)^k := by positivity
    simp only [hs0, pow_zero] at hbase
    omega
  let x : Fin (n+1) → ℕ := fun i=>blockBoundary (List.ofFn f) i.val
  have haff (i : Fin (n+1)) : AffineWord (f i) (x i) (x (finRotate _ i)) := by
    have h := boundary_affine (List.ofFn f) hd hint
      ⟨i.val, by simpa using i.isLt⟩
    simpa only [List.getElem_ofFn, Fin.eta, x, boundary_finRotate] using h
  have hedge (i : Fin (n+1)) :
      (2 : ℤ)^s*(x (finRotate _ i) : ℤ)=
        (3 : ℤ)^k*(x i : ℤ)+a+((2 : ℤ)^s-(3 : ℤ)^k)*t i := by
    have h := affineWord_formula (haff i)
    rw [hsum, hlen] at h
    have h' : (2 : ℤ)^s*(x (finRotate _ i) : ℤ)=
        (3 : ℤ)^k*(x i : ℤ)+(wordNumerator (f i) : ℤ) := by exact_mod_cast h
    rw [hnum] at h'
    linarith only [h']
  have hnonempty (i : Fin (n+1)) : f i≠[] := by
    intro he
    have := hlen i
    simp only [he, List.length_nil] at this
    omega
  have hxodd (i : Fin (n+1)) : Odd (x i) :=
    odd_start (hnonempty i) (hpos i) (haff i)
  have hNodd (i : Fin (n+1)) : Odd (wordNumerator (f i)) :=
    numerator_odd (hnonempty i) (hpos i)
  have hc2 : IsCoprime (2 : ℤ) ((3 : ℤ)^k) :=
    (show IsCoprime (2 : ℤ) 3 from ⟨-1,1,by norm_num⟩).pow_right
  have hcop : IsCoprime (2*(2 : ℤ)^s) ((3 : ℤ)^k) := by
    rw [← pow_succ']
    exact (show IsCoprime (2 : ℤ) 3 from ⟨-1,1,by norm_num⟩).pow_left.pow_right
  have htpar (i j : Fin (n+1)) : (2 : ℤ) ∣ t i-t j := by
    have hdN := two_dvd_sub_odd _ _ (hNodd i) (hNodd j)
    have hrel : (wordNumerator (f i) : ℤ)-wordNumerator (f j)=
        ((2 : ℤ)^s-(3 : ℤ)^k)*(t i-t j) := by rw [hnum, hnum]; ring
    rw [hrel] at hdN
    have hA : (2 : ℤ) ∣ (2 : ℤ)^s := dvd_pow_self 2 hs.ne'
    have hdB : (2 : ℤ) ∣ (3 : ℤ)^k*(t i-t j) := by
      have h := dvd_sub (hA.trans (dvd_mul_right _ (t i-t j))) hdN
      convert h using 1; ring
    exact hc2.dvd_of_dvd_mul_left hdB
  have ht := cyclic_offsets_constant_odd (fun i=>(x i : ℤ)) t
    ((2 : ℤ)^s) ((3 : ℤ)^k) a lo hi (by positivity) (by omega) hcop hedge
    hlo hhi (fun i j=>two_dvd_sub_odd _ _ (hxodd i) (hxodd j)) htpar hshort
  intro i j
  apply eq_of_wordNumerator_eq (by rw [hlen, hlen]) (by rw [hsum, hsum]) (hpos i) (hpos j)
  have h : (wordNumerator (f i) : ℤ)=(wordNumerator (f j) : ℤ) := by rw [hnum, hnum, ht i j]
  exact_mod_cast h

/-- The numerator fiber is automatically short: no caller spread, height,
primitivity, period or auxiliary analytic premise is supplied. -/
theorem blocks_eq_of_common_fiber {n k s : ℕ} (f : Fin (n+1) → List ℕ)
    (hlen : ∀ i, (f i).length=k) (hsum : ∀ i, (f i).sum=s)
    (hpos : ∀ i a, a∈f i → 0<a) (hbase : 3^k<2^s)
    (hfiber : ∀ i, wordNumerator (f i) % (2^s-3^k)=
      wordNumerator (f 0) % (2^s-3^k))
    (hd : 0<cycleDenominator (List.ofFn f).flatten)
    (hint : (cycleRoot (List.ofFn f).flatten).den=1) :
    ∀ i j, f i=f j := by
  have hk : 0<k := by
    by_contra! hz
    have hk0 : k=0 := by omega
    have hf0 : f 0=[] := List.length_eq_zero_iff.mp (by rw [hlen, hk0])
    have hs0 : s=0 := by simpa only [hf0, List.sum_nil] using (hsum 0).symm
    simp only [hk0, hs0, pow_zero, lt_self_iff_false] at hbase
  by_cases hk1 : k=1
  · have he (i : Fin (n+1)) : f i=[s] := by
      have hl : (f i).length=1 := (hlen i).trans hk1
      obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hl
      have hs := hsum i
      simp only [ha, List.sum_singleton] at hs
      simpa only [hs] using ha
    intro i j
    rw [he i, he j]
  have hk2 : 2≤k := by omega
  have hD : 0<2^s-3^k := Nat.sub_pos_of_lt hbase
  have hE := SingleFiberRange.excess_pow_lt_gap hk2 hbase
  have hN (i : Fin (n+1)) : wordNumerator (f i)<(2^s-3^k)*3^k := by
    have h := wordNumerator_lt_pow_excess (f i) (hpos i)
    rw [hsum, hlen] at h
    exact h.trans (Nat.mul_lt_mul_of_pos_right hE (by positivity))
  have hquot (i : Fin (n+1)) : wordNumerator (f i)/(2^s-3^k)<3^k :=
    (Nat.div_lt_iff_lt_mul hD).mpr (by simpa only [Nat.mul_comm] using hN i)
  let t : Fin (n+1) → ℤ := fun i=>((wordNumerator (f i)/(2^s-3^k) : ℕ) : ℤ)
  let a : ℤ := ((wordNumerator (f 0) % (2^s-3^k) : ℕ) : ℤ)
  have hnum (i : Fin (n+1)) : (wordNumerator (f i) : ℤ)=
      a+((2 : ℤ)^s-(3 : ℤ)^k)*t i := by
    have h := Nat.mod_add_div (wordNumerator (f i)) (2^s-3^k)
    rw [hfiber] at h
    have hc : ((2^s-3^k : ℕ) : ℤ)=(2 : ℤ)^s-(3 : ℤ)^k := by
      rw [Nat.cast_sub hbase.le]
      push_cast
      rfl
    dsimp [a,t]
    rw [← hc]
    exact_mod_cast h.symm
  have hBA : (3 : ℤ)^k<(2 : ℤ)^s := by exact_mod_cast hbase
  apply blocks_eq_of_short_fiber f hlen hsum hpos (by omega) a 0 ((3 : ℤ)^k-1) t hnum
  · intro i
    dsimp [t]
    positivity
  · intro i
    have h : ((wordNumerator (f i)/(2^s-3^k) : ℕ) : ℤ)<(3 : ℤ)^k := by
      exact_mod_cast hquot i
    change ((wordNumerator (f i)/(2^s-3^k) : ℕ) : ℤ) ≤ _
    omega
  · omega
  · exact hd
  · exact hint

private theorem flatten_replicate (u : List ℕ) (r : ℕ) :
    (List.replicate r u).flatten=CycleWordPowers.wordPower u r := by
  induction r with
  | zero => simp [CycleWordPowers.wordPower]
  | succ r ih => simp only [List.replicate_succ, List.flatten_cons,
      CycleWordPowers.wordPower, ih]

/-- The actual primitive mixed-block concatenation is excluded at every
block count; the short-fiber premise has already been discharged. -/
theorem not_integral_of_primitive_common_fiber {n k s : ℕ} (hn : 1≤n)
    (f : Fin (n+1) → List ℕ)
    (hlen : ∀ i, (f i).length=k) (hsum : ∀ i, (f i).sum=s)
    (hpos : ∀ i a, a∈f i → 0<a) (hbase : 3^k<2^s)
    (hfiber : ∀ i, wordNumerator (f i) % (2^s-3^k)=
      wordNumerator (f 0) % (2^s-3^k))
    (hp : BinaryAlphabet.PrimitiveRotations (List.ofFn f).flatten)
    (hd : 0<cycleDenominator (List.ofFn f).flatten) :
    (cycleRoot (List.ofFn f).flatten).den≠1 := by
  intro hint
  have he := blocks_eq_of_common_fiber f hlen hsum hpos hbase hfiber hd hint
  have hf : f=(fun _=>f 0) := funext (fun i=>he i 0)
  have hw : (List.ofFn f).flatten=CycleWordPowers.wordPower (f 0) (n+1) := by
    rw [hf, List.ofFn_const, flatten_replicate]
  have hne : f 0≠[] := by
    intro hempty
    have hk0 : k=0 := by simpa only [hempty, List.length_nil] using (hlen 0).symm
    have hs0 : s=0 := by simpa only [hempty, List.sum_nil] using (hsum 0).symm
    simp only [hk0, hs0, pow_zero, lt_self_iff_false] at hbase
  have hnp := PrimitiveWordFactorization.not_primitive_wordPower (f 0) (n+1) hne (by omega)
  apply hnp
  rwa [← hw]

/-- A nonzero base residue excludes every concatenation from that fiber,
including powers; no primitive-word premise is required. -/
theorem not_integral_of_nonzero_common_fiber {n k s : ℕ}
    (f : Fin (n+1) → List ℕ)
    (hlen : ∀ i, (f i).length=k) (hsum : ∀ i, (f i).sum=s)
    (hpos : ∀ i a, a∈f i → 0<a) (hbase : 3^k<2^s)
    (hfiber : ∀ i, wordNumerator (f i) % (2^s-3^k)=
      wordNumerator (f 0) % (2^s-3^k))
    (hnonzero : wordNumerator (f 0) % (2^s-3^k)≠0)
    (hd : 0<cycleDenominator (List.ofFn f).flatten) :
    (cycleRoot (List.ofFn f).flatten).den≠1 := by
  intro hint
  have he := blocks_eq_of_common_fiber f hlen hsum hpos hbase hfiber hd hint
  have hf : f=(fun _=>f 0) := funext (fun i=>he i 0)
  have hw : (List.ofFn f).flatten=CycleWordPowers.wordPower (f 0) (n+1) := by
    rw [hf, List.ofFn_const, flatten_replicate]
  have hne : f 0≠[] := by
    intro hempty
    have hk0 : k=0 := by simpa only [hempty, List.length_nil] using (hlen 0).symm
    have hs0 : s=0 := by simpa only [hempty, List.sum_nil] using (hsum 0).symm
    simp only [hk0, hs0, pow_zero, lt_self_iff_false] at hbase
  have hdb : 0<cycleDenominator (f 0) := by
    unfold cycleDenominator
    rw [hsum, hlen]
    have h : (3 : ℤ)^k<(2 : ℤ)^s := by exact_mod_cast hbase
    omega
  have hdi : (cycleRoot (f 0)).den=1 :=
    CycleWordPowers.integral_base hne (n+1) (by rwa [← hw]) (by rwa [← hw])
  have hv := (cycleRoot_den_eq_one_iff_dvd (f 0) hdb).mp hdi
  apply hnonzero
  have hm := Nat.mod_eq_zero_of_dvd hv
  simpa only [cycleDenominatorNat, hsum, hlen] using hm

/-- Equal numerator residues propagate an exact boundary difference. -/
theorem same_residue_pair_transition {ι : Type*} (next : ι → ι)
    (x t r : ι → ℤ) (A B : ℤ) (hA : 0<A) (hBA : B<A)
    (hcop : IsCoprime (2*A) B)
    (hedge : ∀ i, A*x (next i)=B*x i+r i+(A-B)*t i)
    (hxlo : ∀ i, 0≤x i) (hxhi : ∀ i, x i<B)
    (htlo : ∀ i, 0≤t i) (hthi : ∀ i, t i<B)
    (hxpar : ∀ i j, 2∣x i-x j)
    (htpar : ∀ i j, r i=r j → 2∣t i-t j)
    (i j : ι) (hr : r i=r j) :
    x i-x j=t i-t j ∧ x (next i)-x (next j)=x i-x j := by
  have hei := hedge i
  rw [hr] at hei
  obtain ⟨v,hv⟩ := dvd_sub (hxpar (next i) (next j)) (htpar i j hr)
  have hdiv : (2*A)∣B*((x i-x j)-(t i-t j)) := by
    refine ⟨v, ?_⟩
    linear_combination -hei + hedge j + A*hv
  have hd := hcop.dvd_of_dvd_mul_left hdiv
  have habs : |(x i-x j)-(t i-t j)|<2*A := by
    rw [abs_lt]
    constructor <;>
      have h1 := hxlo i <;> have h2 := hxlo j <;>
      have h3 := hxhi i <;> have h4 := hxhi j <;>
      have h5 := htlo i <;> have h6 := htlo j <;>
      have h7 := hthi i <;> have h8 := hthi j <;> omega
  have hz := Int.eq_zero_of_abs_lt_dvd hd habs
  have heq : x i-x j=t i-t j := by omega
  refine ⟨heq, ?_⟩
  have hh : A*(x (next i)-x (next j))=
      B*(x i-x j)+(A-B)*(t i-t j) := by
    linear_combination hei - hedge j
  rw [← heq] at hh
  have hzero : A*((x (next i)-x (next j))-(x i-x j))=0 := by
    linear_combination hh
  have := (mul_eq_zero.mp hzero).resolve_left hA.ne'
  omega

/-- Any symmetry of the residue profile commuting with the cycle preserves
both the actual integer boundary states and the quotient profile. -/
theorem residue_symmetry_rigid {n : ℕ}
    (π : Equiv.Perm (Fin (n+1)))
    (hcomm : ∀ i, π (finRotate _ i)=finRotate _ (π i))
    (x t r : Fin (n+1) → ℤ) (A B : ℤ) (hA : 0<A) (hBA : B<A)
    (hcop : IsCoprime (2*A) B)
    (hedge : ∀ i, A*x (finRotate _ i)=B*x i+r i+(A-B)*t i)
    (hxlo : ∀ i, 0≤x i) (hxhi : ∀ i, x i<B)
    (htlo : ∀ i, 0≤t i) (hthi : ∀ i, t i<B)
    (hxpar : ∀ i j, 2∣x i-x j)
    (htpar : ∀ i j, r i=r j → 2∣t i-t j)
    (hr : ∀ i, r (π i)=r i) : ∀ i, x (π i)=x i ∧ t (π i)=t i := by
  classical
  let δ : Fin (n+1) → ℤ := fun i=>x (π i)-x i
  have hp (i : Fin (n+1)) := same_residue_pair_transition (finRotate _) x t r
    A B hA hBA hcop hedge hxlo hxhi htlo hthi hxpar htpar (π i) i (hr i)
  have hδ (i : Fin (n+1)) : δ (finRotate _ i)=δ i := by
    dsimp [δ]
    rw [hcomm]
    exact (hp i).2
  have hδ0 (i : Fin (n+1)) : δ i=δ 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hrot : finRotate (n+1) i.castSucc=i.succ := finRotate_of_lt i.isLt
      rw [← hrot, hδ]
      exact ih
  obtain ⟨imax, _, hmax⟩ := exists_max_image univ x univ_nonempty
  obtain ⟨imin, _, hmin⟩ := exists_min_image univ x univ_nonempty
  have hmax' := hmax (π imax) (mem_univ _)
  have hmin' := hmin (π imin) (mem_univ _)
  have hz : δ 0=0 := by
    have hm := hδ0 imax
    have hn := hδ0 imin
    dsimp [δ] at hm hn
    change x (π 0)-x 0=0
    omega
  intro i
  have hx : x (π i)=x i := by
    have h := hδ0 i
    rw [hz] at h
    dsimp [δ] at h
    omega
  refine ⟨hx, ?_⟩
  have h := (hp i).1
  rw [hx] at h
  omega

private theorem boundary_lt_of_numerator_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    (next : Equiv.Perm ι) (x N : ι → ℤ) (A B : ℤ)
    (hB : 0≤B) (hBA : B<A)
    (hedge : ∀ i, A*x (next i)=B*x i+N i)
    (hN : ∀ i, N i<(A-B)*B) : ∀ i, x i<B := by
  classical
  obtain ⟨imax, _, hmax⟩ := exists_max_image univ x univ_nonempty
  let p := next.symm imax
  have he := hedge p
  simp only [p, Equiv.apply_symm_apply] at he
  have hb := mul_le_mul_of_nonneg_left (hmax p (mem_univ _)) hB
  have hn := hN p
  have hD : 0<A-B := by omega
  have hm : (A-B)*x imax<(A-B)*B := by
    dsimp [p] at hb hn
    nlinarith only [he,hb,hn]
  have hxm : x imax<B := by nlinarith only [hm,hD]
  intro i
  have h := hmax i (mem_univ _)
  omega

/-- In a genuine integral cycle, every symmetry of the block numerator
residues is a symmetry of the actual block words. -/
theorem blocks_symmetry_of_residue_symmetry {n k s : ℕ}
    (π : Equiv.Perm (Fin (n+1)))
    (hcomm : ∀ i, π (finRotate _ i)=finRotate _ (π i))
    (f : Fin (n+1) → List ℕ)
    (hlen : ∀ i, (f i).length=k) (hsum : ∀ i, (f i).sum=s)
    (hpos : ∀ i a, a∈f i → 0<a) (hbase : 3^k<2^s)
    (hres : ∀ i, wordNumerator (f (π i)) % (2^s-3^k)=
      wordNumerator (f i) % (2^s-3^k))
    (hd : 0<cycleDenominator (List.ofFn f).flatten)
    (hint : (cycleRoot (List.ofFn f).flatten).den=1) :
    ∀ i, f (π i)=f i := by
  have hk : 0<k := by
    by_contra! hz
    have hk0 : k=0 := by omega
    have hf0 : f 0=[] := List.length_eq_zero_iff.mp (by rw [hlen, hk0])
    have hs0 : s=0 := by simpa only [hf0, List.sum_nil] using (hsum 0).symm
    simp only [hk0, hs0, pow_zero, lt_self_iff_false] at hbase
  by_cases hk1 : k=1
  · have he (i : Fin (n+1)) : f i=[s] := by
      have hl : (f i).length=1 := (hlen i).trans hk1
      obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hl
      have hs := hsum i
      simp only [ha, List.sum_singleton] at hs
      simpa only [hs] using ha
    intro i
    rw [he (π i), he i]
  have hk2 : 2≤k := by omega
  have hs : 0<s := by
    have hb : 0<3^k := by positivity
    by_contra! hz
    have : s=0 := by omega
    simp only [this, pow_zero] at hbase
    omega
  have hD : 0<2^s-3^k := Nat.sub_pos_of_lt hbase
  have hDcast : ((2^s-3^k : ℕ) : ℤ)=(2 : ℤ)^s-(3 : ℤ)^k := by
    rw [Nat.cast_sub hbase.le]
    push_cast
    rfl
  have hBA : (3 : ℤ)^k<(2 : ℤ)^s := by exact_mod_cast hbase
  have hE := SingleFiberRange.excess_pow_lt_gap hk2 hbase
  have hN (i : Fin (n+1)) : wordNumerator (f i)<(2^s-3^k)*3^k := by
    have h := wordNumerator_lt_pow_excess (f i) (hpos i)
    rw [hsum, hlen] at h
    exact h.trans (Nat.mul_lt_mul_of_pos_right hE (by positivity))
  have hquot (i : Fin (n+1)) : wordNumerator (f i)/(2^s-3^k)<3^k :=
    (Nat.div_lt_iff_lt_mul hD).mpr (by simpa only [Nat.mul_comm] using hN i)
  let x : Fin (n+1) → ℕ := fun i=>blockBoundary (List.ofFn f) i.val
  let t : Fin (n+1) → ℤ := fun i=>((wordNumerator (f i)/(2^s-3^k) : ℕ) : ℤ)
  let r : Fin (n+1) → ℤ := fun i=>((wordNumerator (f i) % (2^s-3^k) : ℕ) : ℤ)
  have hnum (i : Fin (n+1)) : (wordNumerator (f i) : ℤ)=
      r i+((2 : ℤ)^s-(3 : ℤ)^k)*t i := by
    dsimp [r,t]
    rw [← hDcast]
    exact_mod_cast (Nat.mod_add_div (wordNumerator (f i)) (2^s-3^k)).symm
  have haff (i : Fin (n+1)) : AffineWord (f i) (x i) (x (finRotate _ i)) := by
    have h := boundary_affine (List.ofFn f) hd hint
      ⟨i.val, by simpa using i.isLt⟩
    simpa only [List.getElem_ofFn, Fin.eta, x, boundary_finRotate] using h
  have hedgeN (i : Fin (n+1)) :
      (2 : ℤ)^s*(x (finRotate _ i) : ℤ)=
        (3 : ℤ)^k*(x i : ℤ)+(wordNumerator (f i) : ℤ) := by
    have h := affineWord_formula (haff i)
    rw [hsum, hlen] at h
    exact_mod_cast h
  have hedge (i : Fin (n+1)) :
      (2 : ℤ)^s*(x (finRotate _ i) : ℤ)=
        (3 : ℤ)^k*(x i : ℤ)+r i+((2 : ℤ)^s-(3 : ℤ)^k)*t i := by
    have h := hedgeN i
    rw [hnum] at h
    linarith only [h]
  have hxhi (i : Fin (n+1)) : (x i : ℤ)<(3 : ℤ)^k := by
    apply boundary_lt_of_numerator_lt (finRotate _) (fun j=>(x j : ℤ))
      (fun j=>(wordNumerator (f j) : ℤ)) ((2 : ℤ)^s) ((3 : ℤ)^k)
      (by positivity) hBA hedgeN
    intro j
    have hh : (wordNumerator (f j) : ℤ)<
        ((2^s-3^k : ℕ) : ℤ)*((3^k : ℕ) : ℤ) := by exact_mod_cast hN j
    simpa only [hDcast, Nat.cast_pow, Nat.cast_ofNat] using hh
  have hnonempty (i : Fin (n+1)) : f i≠[] := by
    intro he
    have := hlen i
    simp only [he, List.length_nil] at this
    omega
  have hxodd (i : Fin (n+1)) : Odd (x i) :=
    odd_start (hnonempty i) (hpos i) (haff i)
  have hNodd (i : Fin (n+1)) : Odd (wordNumerator (f i)) :=
    numerator_odd (hnonempty i) (hpos i)
  have hc2 : IsCoprime (2 : ℤ) ((3 : ℤ)^k) :=
    (show IsCoprime (2 : ℤ) 3 from ⟨-1,1,by norm_num⟩).pow_right
  have hcop : IsCoprime (2*(2 : ℤ)^s) ((3 : ℤ)^k) := by
    rw [← pow_succ']
    exact (show IsCoprime (2 : ℤ) 3 from ⟨-1,1,by norm_num⟩).pow_left.pow_right
  have htpar (i j : Fin (n+1)) (hr : r i=r j) : (2 : ℤ) ∣ t i-t j := by
    have hdN := two_dvd_sub_odd _ _ (hNodd i) (hNodd j)
    have hrel : (wordNumerator (f i) : ℤ)-wordNumerator (f j)=
        ((2 : ℤ)^s-(3 : ℤ)^k)*(t i-t j) := by rw [hnum, hnum, hr]; ring
    rw [hrel] at hdN
    have hA : (2 : ℤ) ∣ (2 : ℤ)^s := dvd_pow_self 2 hs.ne'
    have hdB : (2 : ℤ) ∣ (3 : ℤ)^k*(t i-t j) := by
      have h := dvd_sub (hA.trans (dvd_mul_right _ (t i-t j))) hdN
      convert h using 1; ring
    exact hc2.dvd_of_dvd_mul_left hdB
  have hr (i : Fin (n+1)) : r (π i)=r i := by
    dsimp [r]
    exact_mod_cast hres i
  have hp := residue_symmetry_rigid π hcomm (fun i=>(x i : ℤ)) t r
    ((2 : ℤ)^s) ((3 : ℤ)^k) (by positivity) hBA hcop hedge
    (fun _=>by positivity) hxhi (fun _=>by dsimp [t]; positivity)
    (fun i=>by dsimp [t]; exact_mod_cast hquot i)
    (fun i j=>two_dvd_sub_odd _ _ (hxodd i) (hxodd j)) htpar hr
  intro i
  apply eq_of_wordNumerator_eq (by rw [hlen, hlen]) (by rw [hsum, hsum])
    (hpos (π i)) (hpos i)
  have h : (wordNumerator (f (π i)) : ℤ)=(wordNumerator (f i) : ℤ) := by
    rw [hnum, hnum, hr, (hp i).2]
  exact_mod_cast h

/-- Every cyclic period of the residue profile is exactly a period of the
actual block profile; the converse follows without integrality. -/
theorem residue_period_iff_block_period {n k s : ℕ}
    (f : Fin (n+1) → List ℕ)
    (hlen : ∀ i, (f i).length=k) (hsum : ∀ i, (f i).sum=s)
    (hpos : ∀ i a, a∈f i → 0<a) (hbase : 3^k<2^s)
    (hd : 0<cycleDenominator (List.ofFn f).flatten)
    (hint : (cycleRoot (List.ofFn f).flatten).den=1) (h : Fin (n+1)) :
    (∀ i, wordNumerator (f (i+h)) % (2^s-3^k)=
      wordNumerator (f i) % (2^s-3^k)) ↔ (∀ i, f (i+h)=f i) := by
  constructor
  · intro hr
    have hc (i : Fin (n+1)) : finCycle h (finRotate _ i)=finRotate _ (finCycle h i) := by
      simp only [finCycle_apply, finRotate_apply]
      ac_rfl
    have hb := blocks_symmetry_of_residue_symmetry (finCycle h) hc f hlen hsum hpos hbase
      (by simpa only [finCycle_apply] using hr) hd hint
    simpa only [finCycle_apply] using hb
  · intro hb i
    rw [hb i]

private theorem sum_flatten_nat (U : List (List ℕ)) :
    U.flatten.sum=(U.map List.sum).sum := by
  induction U with
  | nil => simp
  | cons u U ih => simp only [List.flatten_cons, List.sum_append, List.map_cons,
      List.sum_cons, ih]

/-- Equal contracting block clocks make the full signed denominator positive. -/
theorem positive_block_denominator {n k s : ℕ} (f : Fin (n+1) → List ℕ)
    (hlen : ∀ i, (f i).length=k) (hsum : ∀ i, (f i).sum=s)
    (hbase : 3^k<2^s) : 0<cycleDenominator (List.ofFn f).flatten := by
  have hl : (List.ofFn f).flatten.length=(n+1)*k := by
    simp only [List.length_flatten, List.map_ofFn, Function.comp_def, hlen, List.ofFn_const,
      List.sum_replicate_nat]
  have hs : (List.ofFn f).flatten.sum=(n+1)*s := by
    simp only [sum_flatten_nat, List.map_ofFn, Function.comp_def, hsum, List.ofFn_const,
      List.sum_replicate_nat]
  have hp := Nat.pow_lt_pow_left hbase (by omega : n+1≠0)
  have hclock : 3^((n+1)*k)<2^((n+1)*s) := by
    simpa only [← pow_mul, Nat.mul_comm] using hp
  unfold cycleDenominator
  rw [hs, hl]
  apply sub_pos.mpr
  exact_mod_cast hclock

/-- Complete period faithfulness for actual integral block words, with
the full denominator positivity derived internally from the block clocks. -/
theorem residue_periods_faithful {n k s : ℕ}
    (f : Fin (n+1) → List ℕ)
    (hlen : ∀ i, (f i).length=k) (hsum : ∀ i, (f i).sum=s)
    (hpos : ∀ i a, a∈f i → 0<a) (hbase : 3^k<2^s)
    (hint : (cycleRoot (List.ofFn f).flatten).den=1) (h : Fin (n+1)) :
    (∀ i, wordNumerator (f (i+h)) % (2^s-3^k)=
      wordNumerator (f i) % (2^s-3^k)) ↔ (∀ i, f (i+h)=f i) :=
  residue_period_iff_block_period f hlen hsum hpos hbase
    (positive_block_denominator f hlen hsum hbase) hint h

/-- A periodic residue profile with a genuinely different block at that
shift excludes the actual full integral cycle root. -/
theorem not_integral_of_residue_period_mismatch {n k s : ℕ}
    (f : Fin (n+1) → List ℕ)
    (hlen : ∀ i, (f i).length=k) (hsum : ∀ i, (f i).sum=s)
    (hpos : ∀ i a, a∈f i → 0<a) (hbase : 3^k<2^s) (h : Fin (n+1))
    (hres : ∀ i, wordNumerator (f (i+h)) % (2^s-3^k)=
      wordNumerator (f i) % (2^s-3^k))
    (hmismatch : ∃ i, f (i+h)≠f i) :
    (cycleRoot (List.ofFn f).flatten).den≠1 := by
  intro hint
  have hp := (residue_periods_faithful f hlen hsum hpos hbase hint h).mp hres
  obtain ⟨i,hi⟩ := hmismatch
  exact hi (hp i)

end CollatzConjecture.ClosureNoWrap
