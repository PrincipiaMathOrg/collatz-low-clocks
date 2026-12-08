import Collatz.Community.Ledger.ActualBlockCertificates
import Collatz.Community.Ledger.AffineFrequencyBlock
import Collatz.Community.Ledger.CyclicLabelOrder
import Collatz.Community.Ledger.GeneralMatchingCycles
import Collatz.Community.Ledger.CyclicIntegerEnergy

/-!
General actual-word block-spectrum lattice bounds supporting the existing
Cycle Arithmetic Fourier part. Every block start, offset, normalized height,
endpoint twist and forcing coefficient comes from the actual word.
The canonical wrapper computes the common block count and the finite checker
uses an exact integer second moment. No prime-order, word-pattern, vanishing
mode, supplied recurrence or external analytic premise is used.
The generic packing methods are classical; the credited finite Parseval proof
is replayed in CyclicIntegerEnergy. No unrestricted cycle exclusion is claimed.
-/

namespace CollatzConjecture.CycleBlockLatticeEnergy

open BinaryAlphabet ActualBlockProfiles Finset
open Fin.CommRing
open scoped BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem phase_eq_add (w : List ℕ) (i : Fin w.length) (r : ℕ) :
    haveI := i.neZero
    phase w i r = i+(r:Fin w.length) := by
  let := i.neZero
  induction r with
  | zero => simp [phase_zero]
  | succ r ih =>
    rw [phase_succ,ih,finRotate_apply]
    simp only [Nat.cast_add,Nat.cast_one,add_assoc]

theorem phase_full (w : List ℕ) (i : Fin w.length) :
    phase w i w.length = i := by
  let := i.neZero
  rw [phase_eq_add,Fin.natCast_self,add_zero]

theorem prefixCost_full (w : List ℕ) (i : Fin w.length) :
    prefixCost w i w.length = w.sum := by
  let := i.neZero
  unfold prefixCost
  rw [← Fin.sum_univ_eq_sum_range (fun t => phaseExponent w (phase w i t))]
  simp_rw [phase_eq_add,Fin.cast_val_eq_self]
  exact (Equiv.sum_comp (Equiv.addLeft i) (phaseExponent w)).trans
    (MatchingBlocks.sum_phaseExponent w)

section Blocks
variable (w : List ℕ) (i : Fin w.length) (q p g : ℕ) [NeZero g]

omit [NeZero g] in
theorem blockStarts_injective (hk : w.length=g*q) (hq : 0<q) :
    Function.Injective (blockStarts w i q g) := by
  let := i.neZero
  intro j l he
  unfold blockStarts at he
  simp only [phase_eq_add] at he
  have hc := add_left_cancel he
  have hval := congrArg Fin.val hc
  have hj : j.val*q<w.length := by nlinarith [j.isLt]
  have hl : l.val*q<w.length := by nlinarith [l.isLt]
  simp only [Fin.val_natCast,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hl] at hval
  apply Fin.ext
  nlinarith

theorem block_cost_twist (hk : w.length=g*q) (hs : w.sum=g*p) (j : Fin g) :
    cost w (blockStarts w i q g) (blockOffsets w i q p g) j q =
      cost w (blockStarts w i q g) (blockOffsets w i q p g) (finRotate g j) 0+p := by
  have hrot : (finRotate g j).val=(j.val+1)%g := by
    simp [finRotate_apply,Fin.val_add,Nat.add_mod]
  simp only [block_cost,Nat.add_zero]
  by_cases hj : j.val+1<g
  · rw [hrot,Nat.mod_eq_of_lt hj]
    rw [show (j.val+1)*q=j.val*q+q by ring]
    push_cast
    ring
  · have he : j.val+1=g := by have := j.isLt; omega
    rw [hrot,he,Nat.mod_self]
    have hlast : j.val*q+q=w.length := by nlinarith
    rw [hlast,prefixCost_full,hs]
    simp only [Nat.zero_mul,prefixCost,range_zero,sum_empty,Nat.cast_zero,
      sub_zero,zero_add]
    push_cast
    nlinarith

theorem block_baseline_twist (hk : w.length=g*q) (hs : w.sum=g*p) :
    baseline w (blockStarts w i q g) (blockOffsets w i q p g) q =
      baseline w (blockStarts w i q g) (blockOffsets w i q p g) 0+p := by
  apply le_antisymm
  · obtain ⟨j,hj⟩ := exists_height_zero w (blockStarts w i q g)
      (blockOffsets w i q p g) 0
    have hc := height_cast w (blockStarts w i q g) (blockOffsets w i q p g) j 0
    have hb := baseline_le_cost w (blockStarts w i q g) (blockOffsets w i q p g)
      ((finRotate g).symm j) q
    rw [block_cost_twist w i q p g hk hs,Equiv.apply_symm_apply] at hb
    rw [hj] at hc
    norm_num only [Nat.cast_zero] at hc
    omega
  · apply le_inf'
    intro j _
    rw [block_cost_twist w i q p g hk hs]
    linarith only [baseline_le_cost w (blockStarts w i q g)
      (blockOffsets w i q p g) (finRotate g j) 0]

theorem block_height_twist (hk : w.length=g*q) (hs : w.sum=g*p) (j : Fin g) :
    height w (blockStarts w i q g) (blockOffsets w i q p g) j q =
      height w (blockStarts w i q g) (blockOffsets w i q p g) (finRotate g j) 0 := by
  have h1 := height_cast w (blockStarts w i q g) (blockOffsets w i q p g) j q
  have h0 := height_cast w (blockStarts w i q g) (blockOffsets w i q p g) (finRotate g j) 0
  rw [block_cost_twist w i q p g hk hs,block_baseline_twist w i q p g hk hs] at h1
  omega

theorem block_increment_sum (ha : ∀ a ∈ w,0<a) (hk : w.length=g*q) (hs : w.sum=g*p) :
    (∑ r ∈ range q, increment w (blockStarts w i q g) (blockOffsets w i q p g) r)=p := by
  have h := sum_increment w (blockStarts w i q g) (blockOffsets w i q p g) ha q
  rw [block_baseline_twist w i q p g hk hs] at h
  omega

omit [NeZero g] in
theorem block_phase_twist (hk : w.length=g*q) (j : Fin g) :
    phase w (blockStarts w i q g j) q = blockStarts w i q g (finRotate g j) := by
  unfold blockStarts
  rw [← phase_add]
  have hrot : (finRotate g j).val=(j.val+1)%g := by
    simp [finRotate_apply,Fin.val_add,Nat.add_mod]
  by_cases hj : j.val+1<g
  · rw [hrot,Nat.mod_eq_of_lt hj]
    congr 1
    ring
  · have he : j.val+1=g := by have := j.isLt; omega
    rw [hrot,he,Nat.mod_self,Nat.zero_mul,phase_zero]
    rw [show j.val*q+q=w.length by nlinarith]
    exact phase_full w i

end Blocks

/-- Cleared rational phase numerators are odd without assuming integrality. -/
theorem phaseHeight_odd (w : List ℕ) (hd : 0<cycleDenominator w)
    (ha : ∀ a ∈ w,0<a) (j : Fin w.length) : Odd (phaseHeight w j) := by
  have hbdiv : (cycleRoot w).den ∣ cycleDenominatorNat w := by
    rw [cycleRoot_den w hd]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hcop : Nat.Coprime 2 (cycleRoot w).den :=
    Nat.Coprime.of_dvd_right hbdiv (cycleDenominatorNat_coprime_two w hd)
  have hb := Nat.odd_iff.mp (Nat.coprime_two_left.mp hcop)
  have ha0 := MatchingBlocks.phaseExponent_pos w ha j
  have hdiv : 2 ∣ 2^phaseExponent w j*phaseHeight w (finRotate w.length j) :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 ha0.ne') _
  rw [phaseHeight_edge w hd j] at hdiv
  have hmod := Nat.mod_eq_zero_of_dvd hdiv
  apply Nat.odd_iff.mpr
  omega

section Actual
variable (w : List ℕ) (i : Fin w.length) (q p g : ℕ) [NeZero g]

def liftedState (j : Fin g) (r : ℕ) : ℕ :=
  2^height w (blockStarts w i q g) (blockOffsets w i q p g) j r *
    phaseHeight w (phase w (blockStarts w i q g j) r)

def intercept (j : Fin g) : ℕ :=
  ∑ r ∈ range q, 3^(q-1-r) *
    2^(∑ t ∈ range r, increment w (blockStarts w i q g) (blockOffsets w i q p g) t) *
    2^height w (blockStarts w i q g) (blockOffsets w i q p g) j r

theorem liftedState_twist (hk : w.length=g*q) (hs : w.sum=g*p) (j : Fin g) :
    liftedState w i q p g j q = liftedState w i q p g (finRotate g j) 0 := by
  unfold liftedState
  rw [block_height_twist w i q p g hk hs,block_phase_twist w i q g hk,phase_zero]

theorem liftedState_injective (hd : 0<cycleDenominator w) (ha : ∀ a ∈ w,0<a)
    (hp : PrimitiveRotations w) (hk : w.length=g*q) (hq : 0<q) :
    Function.Injective (fun j => liftedState w i q p g j 0) := by
  have hinj := (phaseHeight_injective w hd ha hp).comp
    (blockStarts_injective w i q g hk hq)
  have hodd : ∀ j : Fin g, Odd (phaseHeight w (blockStarts w i q g j)) :=
    fun j => phaseHeight_odd w hd ha _
  have h := CyclicLabelOrder.dyadic_lift_injective
    (fun j => height w (blockStarts w i q g) (blockOffsets w i q p g) j 0)
    (fun j => phaseHeight w (blockStarts w i q g j)) hodd hinj
  simpa only [liftedState,phase_zero] using h

theorem liftedState_recurrence (hd : 0<cycleDenominator w) (ha : ∀ a ∈ w,0<a)
    (j : Fin g) (r : ℕ) :
    2^increment w (blockStarts w i q g) (blockOffsets w i q p g) r *
        liftedState w i q p g j (r+1) =
      3*liftedState w i q p g j r+
        (cycleRoot w).den*2^height w (blockStarts w i q g) (blockOffsets w i q p g) j r := by
  have hc := calibration w (blockStarts w i q g) (blockOffsets w i q p g) ha j r
  have he := phaseHeight_edge w hd (phase w (blockStarts w i q g j) r)
  rw [← phase_succ] at he
  unfold liftedState
  calc
    _ = 2^(increment w (blockStarts w i q g) (blockOffsets w i q p g) r+
        height w (blockStarts w i q g) (blockOffsets w i q p g) j (r+1)) *
        phaseHeight w (phase w (blockStarts w i q g j) (r+1)) := by
      rw [pow_add]
      ring
    _ = 2^(phaseExponent w (phase w (blockStarts w i q g j) r)+
        height w (blockStarts w i q g) (blockOffsets w i q p g) j r) *
        phaseHeight w (phase w (blockStarts w i q g j) (r+1)) := by rw [hc]
    _ = 2^height w (blockStarts w i q g) (blockOffsets w i q p g) j r *
        (2^phaseExponent w (phase w (blockStarts w i q g j) r) *
          phaseHeight w (phase w (blockStarts w i q g j) (r+1))) := by
      rw [pow_add]
      ring
    _ = _ := by rw [he]; ring

theorem actual_intercept_equation (hd : 0<cycleDenominator w) (ha : ∀ a ∈ w,0<a)
    (hk : w.length=g*q) (hs : w.sum=g*p) (j : Fin g) :
    ((cycleRoot w).den:ℝ)*(intercept w i q p g j:ℝ) =
      (2:ℝ)^p*(liftedState w i q p g (finRotate g j) 0:ℝ)-
        (3:ℝ)^q*(liftedState w i q p g j 0:ℝ) := by
  let e : ℕ → ℕ := increment w (blockStarts w i q g) (blockOffsets w i q p g)
  let V : ℕ → ℝ := fun r => ((cycleRoot w).den:ℝ)*
    (2:ℝ)^height w (blockStarts w i q g) (blockOffsets w i q p g) j r
  have hr : ∀ r<q, (2:ℝ)^e r*(liftedState w i q p g j (r+1):ℝ) =
      3*(liftedState w i q p g j r:ℝ)+V r := by
    intro r _
    dsimp only [e,V]
    exact_mod_cast liftedState_recurrence w i q p g hd ha j r
  have h := AffineFrequencyBlock.affine_endpoint e
    (fun r => (liftedState w i q p g j r:ℝ)) V q hr
  have he : AffineFrequencyBlock.prefixExponent e q=p :=
    block_increment_sum w i q p g ha hk hs
  rw [he,liftedState_twist w i q p g hk hs] at h
  have hF : AffineFrequencyBlock.blockForcing e V q =
      ((cycleRoot w).den:ℝ)*(intercept w i q p g j:ℝ) := by
    unfold AffineFrequencyBlock.blockForcing intercept
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    dsimp [V,AffineFrequencyBlock.prefixExponent,e]
    ring
  rw [hF] at h
  linarith

/-- General actual-word lattice bound, including arbitrary composite g. -/
theorem actual_lattice_bound (hd : 0<cycleDenominator w) (ha : ∀ a ∈ w,0<a)
    (hp : PrimitiveRotations w) (hk : w.length=g*q) (hs : w.sum=g*p) (hg : 2≤g) :
    ((2:ℝ)^p-(3:ℝ)^q)^2*(g:ℝ)*((g:ℝ)^2-1)+
      12*(2:ℝ)^p*(3:ℝ)^q*(4*(g:ℝ)-6) ≤
      12*((cycleRoot w).den:ℝ)^2*CyclicIntegerEnergy.centered
        (fun j : Fin g => (intercept w i q p g j:ℝ)) := by
  have hq : 0<q := by
    by_contra! hh
    have hz : q=0 := by omega
    rw [hz,Nat.mul_zero] at hk
    have := i.isLt
    omega
  have hzi : Function.Injective (fun j : Fin g => (liftedState w i q p g j 0:ℤ)) := by
    intro j l he
    apply liftedState_injective w i q p g hd ha hp hk hq
    exact Nat.cast_injective he
  have H := CyclicIntegerEnergy.integer_affine_energy hg
    (fun j : Fin g => (liftedState w i q p g j 0:ℤ)) hzi
    ((2:ℝ)^p) ((3:ℝ)^q) (by positivity) (by positivity)
  have hfun : (fun j : Fin g =>
      ((cycleRoot w).den:ℝ)*(intercept w i q p g j:ℝ)) =
      (fun j => (2:ℝ)^p*((liftedState w i q p g (finRotate g j) 0:ℤ):ℝ)-
        (3:ℝ)^q*((liftedState w i q p g j 0:ℤ):ℝ)) := by
    funext j
    simpa only [Int.cast_natCast] using actual_intercept_equation w i q p g hd ha hk hs j
  rw [← hfun,CyclicIntegerEnergy.centered_smul] at H
  simpa only [mul_assoc] using H

end Actual

section Spectral
variable (w : List ℕ) (i : Fin w.length) (q p g : ℕ) [NeZero g]

theorem actual_spectral_bound (hd : 0<cycleDenominator w) (ha : ∀ a ∈ w,0<a)
    (hp : PrimitiveRotations w) (hk : w.length=g*q) (hs : w.sum=g*p) (hg : 2≤g) :
    (g:ℝ)*(((2:ℝ)^p-(3:ℝ)^q)^2*(g:ℝ)*((g:ℝ)^2-1)+
      12*(2:ℝ)^p*(3:ℝ)^q*(4*(g:ℝ)-6)) ≤
      12*((cycleRoot w).den:ℝ)^2*CyclicIntegerEnergy.spectralEnergy
        (fun j : Fin g => (intercept w i q p g j:ℝ)) := by
  have h := mul_le_mul_of_nonneg_left
    (actual_lattice_bound w i q p g hd ha hp hk hs hg) (Nat.cast_nonneg (α:=ℝ) g)
  rw [CyclicIntegerEnergy.spectralEnergy_eq]
  nlinarith only [h]

end Spectral

/-- All block dimensions and offsets are computed from the word. -/
def canonicalIntercept (w : List ℕ) (i : Fin w.length)
    (j : Fin (Nat.gcd w.length w.sum)) : ℕ :=
  let : NeZero w.length := i.neZero
  let g := Nat.gcd w.length w.sum
  let : NeZero g := ⟨(Nat.gcd_pos_of_pos_left _ (NeZero.pos w.length)).ne'⟩
  intercept w i (w.length/g) (w.sum/g) g j

noncomputable def canonicalSpectralEnergy (w : List ℕ) (i : Fin w.length) : ℝ :=
  let : NeZero w.length := i.neZero
  let g := Nat.gcd w.length w.sum
  let : NeZero g := ⟨(Nat.gcd_pos_of_pos_left _ (NeZero.pos w.length)).ne'⟩
  CyclicIntegerEnergy.spectralEnergy (fun j : Fin g => (canonicalIntercept w i j:ℝ))

theorem canonical_lattice_bound (w : List ℕ) (i : Fin w.length)
    (hd : 0<cycleDenominator w) (ha : ∀ a ∈ w,0<a) (hp : PrimitiveRotations w)
    (hg : 2 ≤ Nat.gcd w.length w.sum) :
    let g := Nat.gcd w.length w.sum
    let q := w.length/g
    let p := w.sum/g
    (((2:ℝ)^p-(3:ℝ)^q)^2*(g:ℝ)*((g:ℝ)^2-1)+
      12*(2:ℝ)^p*(3:ℝ)^q*(4*(g:ℝ)-6)) ≤
      12*((cycleRoot w).den:ℝ)^2*CyclicIntegerEnergy.centered
        (fun j : Fin g => (canonicalIntercept w i j:ℝ)) := by
  let g := Nat.gcd w.length w.sum
  let : NeZero g := ⟨(show g ≠ 0 by omega)⟩
  have hk : w.length=g*(w.length/g) := by
    simpa only [Nat.mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_left w.length w.sum)).symm
  have hs : w.sum=g*(w.sum/g) := by
    simpa only [Nat.mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_right w.length w.sum)).symm
  simpa only [canonicalIntercept] using
    actual_lattice_bound w i (w.length/g) (w.sum/g) g hd ha hp hk hs hg

theorem canonical_spectral_bound (w : List ℕ) (i : Fin w.length)
    (hd : 0<cycleDenominator w) (ha : ∀ a ∈ w,0<a) (hp : PrimitiveRotations w)
    (hg : 2 ≤ Nat.gcd w.length w.sum) :
    let g := Nat.gcd w.length w.sum
    let q := w.length/g
    let p := w.sum/g
    (g:ℝ)*(((2:ℝ)^p-(3:ℝ)^q)^2*(g:ℝ)*((g:ℝ)^2-1)+
      12*(2:ℝ)^p*(3:ℝ)^q*(4*(g:ℝ)-6)) ≤
      12*((cycleRoot w).den:ℝ)^2*canonicalSpectralEnergy w i := by
  let g := Nat.gcd w.length w.sum
  let : NeZero g := ⟨(show g ≠ 0 by omega)⟩
  have hk : w.length=g*(w.length/g) := by
    simpa only [Nat.mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_left w.length w.sum)).symm
  have hs : w.sum=g*(w.sum/g) := by
    simpa only [Nat.mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_right w.length w.sum)).symm
  simpa only [canonicalSpectralEnergy,canonicalIntercept] using
    actual_spectral_bound w i (w.length/g) (w.sum/g) g hd ha hp hk hs hg

theorem integral_canonical_spectral_bound (w : List ℕ) (i : Fin w.length)
    (hd : 0<cycleDenominator w) (ha : ∀ a ∈ w,0<a) (hp : PrimitiveRotations w)
    (hg : 2 ≤ Nat.gcd w.length w.sum) (hi : (cycleRoot w).den=1) :
    let g := Nat.gcd w.length w.sum
    let q := w.length/g
    let p := w.sum/g
    (g:ℝ)*(((2:ℝ)^p-(3:ℝ)^q)^2*(g:ℝ)*((g:ℝ)^2-1)+
      12*(2:ℝ)^p*(3:ℝ)^q*(4*(g:ℝ)-6)) ≤
      12*canonicalSpectralEnergy w i := by
  simpa only [hi,Nat.cast_one,one_pow,mul_one] using
    canonical_spectral_bound w i hd ha hp hg

/-- The unnormalized DFT energy as an exact integer second moment. -/
def canonicalMoment (w : List ℕ) (i : Fin w.length) : ℤ :=
  (Nat.gcd w.length w.sum:ℤ)*
      (∑ j : Fin (Nat.gcd w.length w.sum), (canonicalIntercept w i j:ℤ)^2)-
    (∑ j : Fin (Nat.gcd w.length w.sum), (canonicalIntercept w i j:ℤ))^2

def latticeThreshold (w : List ℕ) : ℤ :=
  let g := Nat.gcd w.length w.sum
  let q := w.length/g
  let p := w.sum/g
  (g:ℤ)*(((2:ℤ)^p-(3:ℤ)^q)^2*(g:ℤ)*((g:ℤ)^2-1)+
    12*(2:ℤ)^p*(3:ℤ)^q*(4*(g:ℤ)-6))

theorem canonicalSpectralEnergy_eq_moment (w : List ℕ) (i : Fin w.length) :
    canonicalSpectralEnergy w i=(canonicalMoment w i:ℝ) := by
  let : NeZero w.length := i.neZero
  let : NeZero (Nat.gcd w.length w.sum) :=
    ⟨(Nat.gcd_pos_of_pos_left _ (NeZero.pos w.length)).ne'⟩
  unfold canonicalSpectralEnergy
  rw [CyclicIntegerEnergy.spectralEnergy_eq_moment]
  unfold canonicalMoment
  push_cast
  rfl

theorem canonical_integer_bound (w : List ℕ) (i : Fin w.length)
    (hd : 0<cycleDenominator w) (ha : ∀ a ∈ w,0<a) (hp : PrimitiveRotations w)
    (hg : 2 ≤ Nat.gcd w.length w.sum) :
    latticeThreshold w ≤ 12*((cycleRoot w).den:ℤ)^2*canonicalMoment w i := by
  have h := canonical_spectral_bound w i hd ha hp hg
  rw [canonicalSpectralEnergy_eq_moment] at h
  unfold latticeThreshold
  exact_mod_cast h

private def rotationsDecidable (w : List ℕ) : Decidable (PrimitiveRotations w) := by
  unfold PrimitiveRotations Function.Injective
  infer_instance

/-- A true answer certifies nonintegrality using exact word data alone. -/
def check (w : List ℕ) : Bool :=
  letI := rotationsDecidable w
  if hw : 0<w.length then
    decide (∀ a ∈ w,0<a) &&
    decide (0<cycleDenominator w) &&
    decide (PrimitiveRotations w) &&
    decide (2 ≤ Nat.gcd w.length w.sum) &&
    decide (12*canonicalMoment w ⟨0,hw⟩<latticeThreshold w)
  else false

theorem check_sound (w : List ℕ) (hc : check w=true) :
    (cycleRoot w).den ≠ 1 := by
  have hw : 0<w.length := by
    by_contra! hh
    simp [check,hh] at hc
  have H : (∀ a ∈ w,0<a) ∧ 0<cycleDenominator w ∧
      PrimitiveRotations w ∧ 2 ≤ Nat.gcd w.length w.sum ∧
      12*canonicalMoment w ⟨0,hw⟩<latticeThreshold w := by
    simpa only [check,dite_eq_left hw,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
  intro hi
  have hb := canonical_integer_bound w ⟨0,hw⟩ H.2.1 H.1 H.2.2.1 H.2.2.2.1
  rw [hi] at hb
  norm_num only [Nat.cast_one,one_pow,mul_one] at hb
  exact (not_lt_of_ge hb) H.2.2.2.2

theorem composite_example_check : check [1,2,3,2]=true := by decide

theorem nonprimitive_control : check [2,2]=false := by decide

theorem composite_example_nonintegral : (cycleRoot [1,2,3,2]).den ≠ 1 :=
  check_sound _ composite_example_check

/-- A primitive positive high-energy control which this finite test does not reject. -/
theorem high_energy_control :
    let w := [1,1,1,1,1,1,1,1,7]
    0<cycleDenominator w ∧ (∀ a ∈ w,0<a) ∧ PrimitiveRotations w ∧
      Nat.gcd w.length w.sum=3 ∧ w.length<w.sum ∧ w.sum<2*w.length ∧
      canonicalMoment w ⟨0,by decide⟩=136458 ∧ latticeThreshold w=188424 ∧
      check w=false := by
  let := rotationsDecidable [1,1,1,1,1,1,1,1,7]
  decide

end CollatzConjecture.CycleBlockLatticeEnergy
