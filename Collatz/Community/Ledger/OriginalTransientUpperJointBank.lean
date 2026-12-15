import Collatz.Community.Ledger.OriginalTransientUpperBankCore
import Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockSparseBarrier

/-! # Simultaneous historical bank misses along the 328-step sparse chain

For each prescribed depth a finite collection of positive rational reference
points suffices. The order of 2 modulo powers of 3 provides arbitrarily large
common block scales at which every one-block bank misses on the whole chain.
-/
namespace CollatzConjecture.OriginalTransientUpperJointBank

open Filter
open OriginalTransientUpperBankCore (A bankNumerator)
open OriginalTransientUpperCycleTerminal (Run data certified Family Joint)
open OriginalCenteredReturnFamily (members parent origin origin_spec mem_members)
open TriplingFullHorizonResidual (Residual4)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open WidePaidDiophantine (CZRational23)
open private exponent_eq from Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockSparseBarrier
set_option Elab.async false
set_option exponentiation.threshold 2000

/-- Every exponent available to the historical bank misses the indicated
terminal precision, simultaneously for the first k ancestors. -/
def Clear (k m : ℕ) := ∀ j ≤ k, ∀ d ≤ 2000*m, ¬3^(10*m-1) ∣ bankNumerator j*2^d+A^j

private theorem period {k M : ℕ} (base : 2 ≤ M) (room : 2000*512^(k+1) ≤ M) :
    2000*(512^(k+1)*M) < 2*3^(10*M-2) := by
  calc
    _ = (2000*512^(k+1))*M := (Nat.mul_assoc ..).symm
    _ ≤ 2^M*2^M := Nat.mul_le_mul (room.trans (Nat.lt_two_pow_self (n:=M)).le) (Nat.lt_two_pow_self (n:=M)).le
    _ = 2^(M+M) := (pow_add ..).symm
    _ ≤ 3^(10*M-2) := (Nat.pow_le_pow_left (by decide) _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    _ < _ := by
      have pos : 0<(3:ℕ)^(10*M-2) := by positivity
      omega

private theorem exclusive {j M u v i d : ℕ} (start : M ≤ u) (width : 330*j+6 ≤ M)
    (base : 2 ≤ M) (gap : 512*u ≤ v) (period : 2000*v < 2*3^(10*M-2))
    (ic : i ≤ 2000*u) (dc : d ≤ 2000*v)
    (first : 3^(10*u-1) ∣ bankNumerator j*2^i+A^j)
    (second : 3^(10*v-1) ∣ bankNumerator j*2^d+A^j) : False := by
  have restrict {w t : ℕ} (depth : M ≤ w) (div : 3^(10*w-1) ∣ bankNumerator j*2^t+A^j) :
      bankNumerator j*2^t+A^j ≡ 0 [MOD 3^(10*M-1)] :=
    Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow 3 (by omega)).trans div)
  have same:=Nat.ModEq.add_right_cancel' (A^j) ((restrict start first).trans (restrict (by omega) second).symm)
  have eqn:=Nat.ModEq.cancel_left_of_coprime ((OriginalTransientUpperBankCore.numerator_unit j).pow_left _) same
  rw [show 10*M-1=(10*M-2)+1 by omega] at eqn
  have id:=exponent_eq eqn (by omega) (by omega)
  subst d
  have cap : bankNumerator j*2^i+A^j ≤ 2^(i+330*j+6) := calc
    _ ≤ bankNumerator j*2^i+A^j*2^i := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
    _ = 2^i*(bankNumerator j+A^j) := by ring
    _ ≤ 2^i*2^(330*j+6) := Nat.mul_le_mul_left _ (OriginalTransientUpperBankCore.numerator_bound j)
    _ = _ := by rw [←pow_add,Nat.add_assoc]
  have cut : 2^(i+330*j+6)<3^(10*v-1) :=
    (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by omega : i+330*j+6<10*v-1)).trans_le
      (Nat.pow_le_pow_left (by decide) _)
  have positive : 0<bankNumerator j*2^i+A^j := by positivity
  have := Nat.le_of_dvd positive second
  omega

/-- A common admissible scale can be chosen above every numerical lower bound. -/
theorem clear (k L : ℕ) : ∃ m>L, Clear k m := by
  classical
  let M:=2000*512^(k+1)+(330*k+6)+(L+2)
  let level (i : Fin (k+2)):=512^i.val*M
  have start (i : Fin (k+2)) : M ≤ level i := Nat.le_mul_of_pos_left _ (by positivity : 0<(512:ℕ)^i.val)
  have huge := period (M:=M) (k:=k) (by dsimp only [M];omega) (by dsimp only [M];omega)
  by_contra absent
  have every (i : Fin (k+2)) : ∃ j : Fin (k+1), ∃ d ≤ 2000*level i,
      3^(10*level i-1) ∣ bankNumerator j.val*2^d+A^j.val := by
    by_contra! no
    apply absent
    refine ⟨level i,?_,?_⟩
    · have := start i;dsimp only [M] at this;omega
    · intro j hj d hd
      exact no ⟨j,by omega⟩ d hd
  choose f good using every
  obtain ⟨i,t,distinct,equal⟩:=Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have contradicts {i t : Fin (k+2)} (ord : i<t) (same : f i=f t) : False := by
    obtain ⟨d,dc,di⟩:=good i
    obtain ⟨e,ec,ei⟩:=good t
    rw [same] at di
    have grow : 512*level i ≤ level t := calc
      _ = 512^(i.val+1)*M := by rw [pow_succ'];dsimp only [level];ring
      _ ≤ _ := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide) (show i.val+1 ≤ t.val from ord))
    have limit : 2000*level t < 2*3^(10*M-2) := calc
      _ ≤ 2000*(512^(k+1)*M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right M
        (Nat.pow_le_pow_right (by decide) (by have:=t.isLt;omega)))
      _ < _ := huge
    exact exclusive (start i) (by have:=(f t).isLt;dsimp only [M];omega)
      (by dsimp only [M];omega) grow limit dc ec di ei
  rcases lt_or_gt_of_ne distinct with ord|ord
  · exact contradicts ord equal
  · exact contradicts ord equal.symm

private theorem size {H j X Z : ℕ} (way : Run H j X Z) : X ≤ 4^j*Z := by
  induction way with
  | zero => simp
  | @succ j P C Z _ edge tail ih =>
    calc
      _ ≤ 4*C := (OriginalSeparatedCycleBlocks.bounds certified edge tail.first.large).2
      _ ≤ 4*(4^j*Z) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ];ring

/-- On a common cleared scale the bank misses at every ancestor of the
same terminal, even if the ancestor was specified by a separate run. -/
theorem all_banks {k H m Z : ℕ} (large : 2*k+2 ≤ m) (cleared : Clear k m)
    (near : Z ≡ 10 [MOD 3^(10*m-1)]) (cap : Z.log2+1 ≤ 1251*m) :
    ∀ {j X}, j ≤ k → Run H j X Z → TriplingExactWordDecision.bank X (6*X-1)=false := by
  intro j X bound path
  apply OriginalTransientUpperBankCore.bank path near _ (cleared j bound)
  have zp:=path.last.large
  have zlt : Z<2^(1251*m) := (Nat.log2_lt (by omega : Z≠0)).mp (by omega)
  have lifted : X+1 ≤ 2^(2*j+1251*m) := calc
    X+1 ≤ 4^j*2^(1251*m) := Nat.succ_le_of_lt ((size path).trans_lt (Nat.mul_lt_mul_of_pos_left zlt (by positivity)))
    _ = _ := by rw [pow_add,pow_mul (2:ℕ) 2 j];rfl
  have le : X+1<2^(2000*m+1) := lifted.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega : X+1≠0)).mpr le)

/-- All historical banks can miss on an arbitrarily long chain of genuine
original sparse parents, simultaneously with actual terminal Residual4. -/
theorem cofinal (cz : CZRational23) (k H L : ℕ) :
    ∃ P Z, L<Z ∧ Run H k P Z ∧ Residual4 Z ∧
      ∀ {j X}, j ≤ k → Run H j X Z → TriplingExactWordDecision.bank X (6*X-1)=false := by
  have pop := (OriginalTransientUpperCycleTerminal.share cz k H).eventually
    (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))
  obtain ⟨stage,atStage⟩:=Filter.eventually_atTop.mp (pop.and (OriginalSeparatedCycleBlocks.block certified k H))
  obtain ⟨m,high,cleared⟩:=clear k (stage+2*k+L+3)
  obtain ⟨positive,physical⟩:=atStage m (by omega)
  change 0<((members 10 (Family k H) (Joint k H) m).card:ℝ)/(count m:ℝ) at positive
  have nonempty : 0<(members 10 (Family k H) (Joint k H) m).card := by
    by_contra! empty
    have : (members 10 (Family k H) (Joint k H) m).card=0 := by omega
    rw [this,Nat.cast_zero,zero_div] at positive
    exact (lt_irrefl _ positive)
  obtain ⟨t,member⟩:=Finset.card_pos.mp nonempty
  obtain ⟨ht,⟨P,way⟩,res⟩:=mem_members.mp member
  let Z:=parent 10 (Family k H) m t
  obtain ⟨floor,originNear,places⟩:=origin_spec physical
  have zp : L<Z := calc
    L < m := by omega
    _ < 2^(1000*m) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 1000*m))
    _ ≤ origin 10 (Family k H) m := floor
    _ ≤ Z := Nat.le_add_right ..
  have moved : Z ≡ origin 10 (Family k H) m [MOD 3^(10*m-1)] := by
    unfold Z parent stride
    rw [show 2^(1000*m+109)*3^(10*m-1)*t=3^(10*m-1)*(2^(1000*m+109)*t) by ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  exact ⟨P,Z,zp,way,res,all_banks (by omega) cleared (moved.trans originNear) (places t ht).1⟩

#print axioms clear
#print axioms all_banks
#print axioms cofinal
end CollatzConjecture.OriginalTransientUpperJointBank
