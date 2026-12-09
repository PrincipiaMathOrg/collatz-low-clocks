import Collatz.Community.Ledger.CycleBlockLatticeEnergy

/-!
# Ternary residue refinement of actual cycle lattice energy

Supporting Cycle Arithmetic / explore-gcd-period; GPT-6.1-Sol.
For any primitive positive word with positive cycle denominator, and any
common block count g>=2, the actual normalized lifted states are integers
prime to three, even when the cycle root has nonunit denominator b.
Their cyclic squared-jump sum is at least 9*g-20. Consequently, with
A=2^p, B=3^q and actual normalized forcing F, the existing energy floor
is strengthened by replacing 4*g-6 with max(4*g-6,9*g-20):
12*b^2*V(F) >= (A-B)^2*g*(g^2-1) + 12*A*B*max(4*g-6,9*g-20).
The canonical exact check derives every caller condition from the word.

The actual-word layer imports CycleBlockLatticeEnergy unchanged.
The total-variation argument below follows the accepted CyclicIntegerEnergy
proof, with explicit credit; the new inputs are ternary compression and
the stronger integer jump inequality. NinthPowerPacking.phaseHeight_not_dvd_three
in CollatzCycleAdvances proves the integral special case of the residue fact.
The methods are elementary classical packing; no worldwide novelty is claimed.

Connection to Collatz: check_sound proves nonintegrality for the words this
finite test accepts, a family case toward IntegralCycleWordExclusion and
noNontrivialCycle. Exclusion of ALL remaining words is unproved, and the
explicit high-energy control shows that this check is not complete.
-/

set_option maxHeartbeats 1000000
namespace CollatzConjecture.CycleTernaryLatticeEnergy
open Finset
open scoped BigOperators

private def compress (z : ℤ) : ℤ := z-z/3

private theorem compress_mono {x y : ℤ} (h : x≤y) : compress x≤compress y := by
  dsimp [compress]
  omega

private theorem compress_injective {x y : ℤ} (hx : x%3≠0) (hy : y%3≠0)
    (h : compress x=compress y) : x=y := by
  dsimp [compress] at h
  omega

/-- A set of distinct integers avoiding multiples of three has larger diameter. -/
theorem unit_diameter (n : ℕ) (z : ℕ → ℤ)
    (hz : Set.InjOn z (range n)) (hu : ∀j∈range n,z j%3≠0)
    (a b : ℕ) (ha : a∈range n) (hb : b∈range n)
    (hmin : ∀j∈range n,z a≤z j) (hmax : ∀j∈range n,z j≤z b) :
    3*(n:ℤ)-4≤2*(z b-z a) := by
  have hci : Set.InjOn (fun j => compress (z j)) (range n) := by
    intro j hj k hk he
    exact hz hj hk (compress_injective (hu j hj) (hu k hk) he)
  have hsub : (range n).image (fun j => compress (z j)) ⊆
      Icc (compress (z a)) (compress (z b)) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨compress_mono (hmin j hj),compress_mono (hmax j hj)⟩
  have hc := card_le_card hsub
  rw [card_image_iff.mpr hci,card_range,Int.card_Icc] at hc
  have hab := compress_mono (hmin b hb)
  have ha3 := hu a ha
  have hb3 := hu b hb
  dsimp [compress] at hc hab
  omega

private theorem twice_partial_sum {ι : Type*} [DecidableEq ι]
    (S T : Finset ι) (hT : T ⊆ S) (d : ι → ℝ) (hzero : ∑i∈S,d i=0) :
    2*|∑i∈T,d i|≤∑i∈S,|d i| := by
  have he := sum_sdiff (f:=d) hT
  have heabs := sum_sdiff (f:=fun i => |d i|) hT
  have hc : ∑i∈S\T,d i = -(∑i∈T,d i) := by linarith
  have h1 := abs_sum_le_sum_abs d T
  have h2 := abs_sum_le_sum_abs d (S\T)
  rw [hc,abs_neg] at h2
  linarith

private theorem variation_between_ordered (f : ℕ → ℝ) (n a b : ℕ)
    (hcycle : f n=f 0) (hab : a≤b) (hb : b≤n) :
    2*|f b-f a|≤∑j∈range n,|f (j+1)-f j| := by
  have hsub : Ico a b ⊆ range n := by
    intro j hj
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hj).2 hb)
  have hz : ∑j∈range n,(f (j+1)-f j)=0 := by rw [sum_range_sub,hcycle,sub_self]
  have ht : ∑j∈Ico a b,(f (j+1)-f j)=f b-f a := by
    rw [sum_Ico_eq_sub _ hab,sum_range_sub,sum_range_sub]
    ring
  simpa only [ht] using twice_partial_sum (range n) (Ico a b) hsub
    (fun j => f (j+1)-f j) hz

private theorem variation_between (f : ℕ → ℝ) (n a b : ℕ)
    (hcycle : f n=f 0) (ha : a≤n) (hb : b≤n) :
    2*|f b-f a|≤∑j∈range n,|f (j+1)-f j| := by
  rcases le_total a b with hab|hba
  · exact variation_between_ordered f n a b hcycle hab hb
  · simpa only [abs_sub_comm] using variation_between_ordered f n b a hcycle hba ha

private theorem jump_square_five (d : ℤ) : 5*|d|-6≤d^2 := by
  by_cases h : |d|≤2
  · have hz := abs_nonneg d
    rcases (show |d|=0 ∨ |d|=1 ∨ |d|=2 by omega) with h0|h1|h2
    all_goals nlinarith [sq_abs d]
  · have ht : 3≤|d| := by omega
    have hp := mul_nonneg (show 0≤|d|-2 by omega) (show 0≤|d|-3 by omega)
    nlinarith [sq_abs d]

/-- The sieve gives coefficient nine instead of four in the cyclic jump floor. -/
theorem unit_cyclic_jump_nat (n : ℕ) (hn : 2≤n) (z : ℕ → ℤ)
    (hcycle : z n=z 0) (hz : Set.InjOn z (range n))
    (hu : ∀j∈range n,z j%3≠0) :
    9*(n:ℝ)-20≤∑j∈range n,((z (j+1):ℝ)-z j)^2 := by
  classical
  have hne : (range n).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨a,ha,hmin⟩ := exists_min_image (range n) z hne
  obtain ⟨b,hb,hmax⟩ := exists_max_image (range n) z hne
  have hdiam := unit_diameter n z hz hu a b ha hb hmin hmax
  have hdiamR : 3*(n:ℝ)-4≤2*((z b:ℝ)-z a) := by exact_mod_cast hdiam
  have hminmax := hmin b hb
  have hcycleR : (z n:ℝ)=(z 0:ℝ) := by exact_mod_cast hcycle
  have htv := variation_between (fun j => (z j:ℝ)) n a b hcycleR
    (mem_range.mp ha).le (mem_range.mp hb).le
  rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hminmax : 0≤(z b:ℝ)-z a)] at htv
  have hsq : ∑j∈range n,(5*|((z (j+1):ℝ)-z j)|-6)≤
      ∑j∈range n,((z (j+1):ℝ)-z j)^2 := by
    apply sum_le_sum
    intro j hj
    exact_mod_cast jump_square_five (z (j+1)-z j)
  simp only [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_range] at hsq
  linarith only [hsq,htv,hdiamR]

theorem unit_cyclic_jump {n : ℕ} (hn : 2≤n) (f : Fin n → ℤ)
    (hf : Function.Injective f) (hu : ∀j,f j%3≠0) :
    9*(n:ℝ)-20≤∑i : Fin n,((f (finRotate n i):ℝ)-f i)^2 := by
  have hn0 : 0<n := by omega
  let : NeZero n := ⟨hn0.ne'⟩
  let z : ℕ → ℤ := fun j => f ⟨j%n,Nat.mod_lt _ hn0⟩
  have hz : Set.InjOn z (range n) := by
    intro i hi j hj he
    have h := congrArg Fin.val (hf he)
    simpa only [Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using h
  have hc : z n=z 0 := by simp [z]
  have h := unit_cyclic_jump_nat n hn z hc hz (fun j _ => hu _)
  have he : (∑j∈range n,((z (j+1):ℝ)-z j)^2)=
      ∑i : Fin n,((f (finRotate n i):ℝ)-f i)^2 := by
    rw [←Fin.sum_univ_eq_sum_range (fun j => ((z (j+1):ℝ)-z j)^2)]
    apply sum_congr rfl
    intro i _
    have hi : (⟨(i.val+1)%n,Nat.mod_lt _ hn0⟩ : Fin n)=finRotate n i := by
      apply Fin.ext
      simp [finRotate_apply,Fin.val_add,Nat.add_mod]
    simp only [z,Nat.mod_eq_of_lt i.isLt,hi]
  rwa [he] at h

theorem unit_affine_energy {n : ℕ} (hn : 2≤n) (f : Fin n → ℤ)
    (hf : Function.Injective f) (hu : ∀j,f j%3≠0)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B) :
    (A-B)^2*(n:ℝ)*((n:ℝ)^2-1)+12*A*B*(9*(n:ℝ)-20)≤
      12*CyclicIntegerEnergy.centered
        (fun i => A*(f (finRotate n i):ℝ)-B*(f i:ℝ)) := by
  have hv := CyclicIntegerEnergy.integer_variance (by omega : 0<n) f hf
  have hj := unit_cyclic_jump hn f hf hu
  have he := CyclicIntegerEnergy.centered_affine_difference (finRotate n)
    (fun i => (f i:ℝ)) A B
  have hv' := mul_le_mul_of_nonneg_left hv (sq_nonneg (A-B))
  have hj' := mul_le_mul_of_nonneg_left hj (show 0≤12*A*B by positivity)
  nlinarith only [he,hv',hj']

open BinaryAlphabet CycleBlockLatticeEnergy ActualBlockProfiles

/-- The integral-only fact in NinthPowerPacking extends to cleared rational states.
The denominator is prime to three because it divides the actual cycle denominator. -/
theorem phaseHeight_unit_three (w : List ℕ) (hd : 0<cycleDenominator w)
    (j : Fin w.length) : ¬3∣phaseHeight w j := by
  have hbdiv : (cycleRoot w).den∣cycleDenominatorNat w := by
    rw [cycleRoot_den w hd]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hcop : Nat.Coprime 3 (cycleRoot w).den :=
    Nat.Coprime.of_dvd_right hbdiv (cycleDenominatorNat_coprime_three w hd)
  have hnot : ¬3∣(cycleRoot w).den := by
    intro h
    have h0 := Nat.gcd_eq_left_iff_dvd.mpr h
    have h1 := hcop.gcd_eq_one
    omega
  have he := phaseHeight_edge w hd ((finRotate w.length).symm j)
  rw [Equiv.apply_symm_apply] at he
  intro hj
  have hmod := congrArg (fun n : ℕ => n%3) he
  have hb0 : (cycleRoot w).den%3=0 := by
    simpa [Nat.mul_mod,Nat.mod_eq_zero_of_dvd hj] using hmod.symm
  exact hnot (Nat.dvd_of_mod_eq_zero hb0)

theorem liftedState_unit_three (w : List ℕ) (i : Fin w.length) (q p g : ℕ)
    [NeZero g] (hd : 0<cycleDenominator w) (j : Fin g) (r : ℕ) :
    ¬3∣liftedState w i q p g j r := by
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with h|h
  · have hh := Nat.prime_three.dvd_of_dvd_pow h
    norm_num at hh
  · exact phaseHeight_unit_three w hd _ h

/-- An actual arbitrary-profile bound: no supplied residue condition or recurrence. -/
theorem actual_lattice_bound (w : List ℕ) (i : Fin w.length) (q p g : ℕ)
    [NeZero g] (hd : 0<cycleDenominator w) (ha : ∀a∈w,0<a)
    (hp : PrimitiveRotations w) (hk : w.length=g*q) (hs : w.sum=g*p) (hg : 2≤g) :
    ((2:ℝ)^p-(3:ℝ)^q)^2*(g:ℝ)*((g:ℝ)^2-1)+
      12*(2:ℝ)^p*(3:ℝ)^q*(9*(g:ℝ)-20)≤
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
  have hunit (j : Fin g) : (liftedState w i q p g j 0:ℤ)%3≠0 := by
    intro he
    apply liftedState_unit_three w i q p g hd j 0
    have hh := Int.dvd_of_emod_eq_zero he
    exact_mod_cast hh
  have H := unit_affine_energy hg
    (fun j : Fin g => (liftedState w i q p g j 0:ℤ)) hzi hunit
    ((2:ℝ)^p) ((3:ℝ)^q) (by positivity) (by positivity)
  have hfun : (fun j : Fin g => ((cycleRoot w).den:ℝ)*(intercept w i q p g j:ℝ))=
      (fun j => (2:ℝ)^p*((liftedState w i q p g (finRotate g j) 0:ℤ):ℝ)-
        (3:ℝ)^q*((liftedState w i q p g j 0:ℤ):ℝ)) := by
    funext j
    simpa only [Int.cast_natCast] using actual_intercept_equation w i q p g hd ha hk hs j
  rw [←hfun,CyclicIntegerEnergy.centered_smul] at H
  simpa only [mul_assoc] using H

theorem actual_spectral_bound (w : List ℕ) (i : Fin w.length) (q p g : ℕ)
    [NeZero g] (hd : 0<cycleDenominator w) (ha : ∀a∈w,0<a)
    (hp : PrimitiveRotations w) (hk : w.length=g*q) (hs : w.sum=g*p) (hg : 2≤g) :
    (g:ℝ)*(((2:ℝ)^p-(3:ℝ)^q)^2*(g:ℝ)*((g:ℝ)^2-1)+
      12*(2:ℝ)^p*(3:ℝ)^q*(9*(g:ℝ)-20))≤
      12*((cycleRoot w).den:ℝ)^2*CyclicIntegerEnergy.spectralEnergy
        (fun j : Fin g => (intercept w i q p g j:ℝ)) := by
  have h := actual_lattice_bound w i q p g hd ha hp hk hs hg
  have H := mul_le_mul_of_nonneg_left h (show 0≤(g:ℝ) by positivity)
  rw [CyclicIntegerEnergy.spectralEnergy_eq]
  nlinarith only [H]

def rawThreshold (w : List ℕ) : ℤ :=
  let g := Nat.gcd w.length w.sum
  let q := w.length/g
  let p := w.sum/g
  (g:ℤ)*(((2:ℤ)^p-(3:ℤ)^q)^2*(g:ℤ)*((g:ℤ)^2-1)+
    12*(2:ℤ)^p*(3:ℤ)^q*(9*(g:ℤ)-20))

theorem canonical_raw_integer_bound (w : List ℕ) (i : Fin w.length)
    (hd : 0<cycleDenominator w) (ha : ∀a∈w,0<a) (hp : PrimitiveRotations w)
    (hg : 2≤Nat.gcd w.length w.sum) :
    rawThreshold w≤12*((cycleRoot w).den:ℤ)^2*canonicalMoment w i := by
  let g := Nat.gcd w.length w.sum
  let : NeZero g := ⟨(show g≠0 by omega)⟩
  have hk : w.length=g*(w.length/g) := by
    simpa only [Nat.mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_left w.length w.sum)).symm
  have hs : w.sum=g*(w.sum/g) := by
    simpa only [Nat.mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_right w.length w.sum)).symm
  have h := actual_spectral_bound w i (w.length/g) (w.sum/g) g hd ha hp hk hs hg
  change (g:ℝ)*(((2:ℝ)^(w.sum/g)-(3:ℝ)^(w.length/g))^2*(g:ℝ)*((g:ℝ)^2-1)+
      12*(2:ℝ)^(w.sum/g)*(3:ℝ)^(w.length/g)*(9*(g:ℝ)-20))≤
      12*((cycleRoot w).den:ℝ)^2*canonicalSpectralEnergy w i at h
  rw [canonicalSpectralEnergy_eq_moment] at h
  unfold rawThreshold
  exact_mod_cast h

/-- Keep the old bound at small g, and the stronger residue bound wherever better. -/
def threshold (w : List ℕ) : ℤ :=
  max (CycleBlockLatticeEnergy.latticeThreshold w) (rawThreshold w)

theorem canonical_integer_bound (w : List ℕ) (i : Fin w.length)
    (hd : 0<cycleDenominator w) (ha : ∀a∈w,0<a) (hp : PrimitiveRotations w)
    (hg : 2≤Nat.gcd w.length w.sum) :
    threshold w≤12*((cycleRoot w).den:ℤ)^2*canonicalMoment w i :=
  max_le (CycleBlockLatticeEnergy.canonical_integer_bound w i hd ha hp hg)
    (canonical_raw_integer_bound w i hd ha hp hg)

private def rotationsDecidable (w : List ℕ) : Decidable (PrimitiveRotations w) := by
  unfold PrimitiveRotations Function.Injective
  infer_instance

/-- Exact actual-word test, retaining all the previous energy check's coverage. -/
def check (w : List ℕ) : Bool :=
  letI := rotationsDecidable w
  if hw : 0<w.length then
    decide (∀a∈w,0<a) &&
    decide (0<cycleDenominator w) &&
    decide (PrimitiveRotations w) &&
    decide (2≤Nat.gcd w.length w.sum) &&
    decide (12*canonicalMoment w ⟨0,hw⟩<threshold w)
  else false

theorem check_sound (w : List ℕ) (hc : check w=true) :
    (cycleRoot w).den≠1 := by
  have hw : 0<w.length := by
    by_contra! hh
    simp [check,hh] at hc
  have H : (∀a∈w,0<a) ∧ 0<cycleDenominator w ∧
      PrimitiveRotations w ∧ 2≤Nat.gcd w.length w.sum ∧
      12*canonicalMoment w ⟨0,hw⟩<threshold w := by
    simpa only [check,dite_eq_left hw,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hc
  intro hi
  have hb := canonical_integer_bound w ⟨0,hw⟩ H.2.1 H.1 H.2.2.1 H.2.2.2.1
  rw [hi] at hb
  norm_num only [Nat.cast_one,one_pow,mul_one] at hb
  exact (not_lt_of_ge hb) H.2.2.2.2

def sampleWord : List ℕ := [1,1,4,1,3,3,1,1,1,2,1,1]

theorem sample_thresholds :
    12*canonicalMoment sampleWord ⟨0,by decide⟩=456132 ∧
      CycleBlockLatticeEnergy.latticeThreshold sampleWord=420720 ∧
      threshold sampleWord=669552 := by decide

theorem sample_check : check sampleWord=true := by decide

/-- The old energy check fails at every rotation of this primitive sample. -/
theorem sample_old_all_rotations :
    ∀i : Fin sampleWord.length,
      CycleBlockLatticeEnergy.check (sampleWord.rotate i.val)=false := by decide

theorem sample_nonintegral : (cycleRoot sampleWord).den≠1 :=
  check_sound _ sample_check

theorem nonprimitive_control : check [2,2]=false := by decide

/-- This stronger finite check still has high-energy failures. -/
theorem high_energy_control : check [1,1,1,1,1,1,1,1,7]=false := by decide

end CollatzConjecture.CycleTernaryLatticeEnergy

#print axioms CollatzConjecture.CycleTernaryLatticeEnergy.unit_cyclic_jump
#print axioms CollatzConjecture.CycleTernaryLatticeEnergy.phaseHeight_unit_three
#print axioms CollatzConjecture.CycleTernaryLatticeEnergy.actual_lattice_bound
#print axioms CollatzConjecture.CycleTernaryLatticeEnergy.canonical_integer_bound
#print axioms CollatzConjecture.CycleTernaryLatticeEnergy.check_sound
#print axioms CollatzConjecture.CycleTernaryLatticeEnergy.sample_nonintegral
