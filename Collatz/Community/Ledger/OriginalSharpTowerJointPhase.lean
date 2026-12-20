import Collatz.Community.Ledger.OriginalSharpTowerPlacedChoice
import Mathlib.Tactic.Primality.Lucas

/-! # Prescribing the block scale together with two tower phases

Every sufficiently late scale admits the given dyadic cofactor. Restricting
the scales to a progression makes the two differently powered cofactors
on the positive and negative trajectories compatible.
-/
namespace CollatzConjecture.OriginalSharpTowerJointPhase

open Function Filter
open OriginalSharedTowerRequestCrossing (Crossing child ray)
open OriginalSharpTowerRequestDescent (Funded)
open OriginalSharpTowerObservation (Node parent)
open OriginalSharpTowerObservationBlock (Placed origin spec)
open OriginalSharpTowerPairDescent (laps)
open OriginalSharpTowerCofactorChoice (Normalized)
open OriginalFourthSharedTowerReduction (upperStart)
open WidePaidEnumeration (count)
open WidePaidDiophantine (CZRational23)
open TriplingOneFamilySparseRequests (source)
open private classes from Collatz.Community.Ledger.OriginalSharpTowerCofactorChoice
open private floor short from Collatz.Community.Ledger.OriginalSharpTowerObservation
open private upgrade from Collatz.Community.Ledger.OriginalSharpTowerRequestDescent
set_option Elab.async false

/-- A single cofactor modulus works for every sufficiently large scale. -/
theorem at_scales (cz : CZRational23) (d : ℕ) : ∀ᶠ m in atTop, ∀ r<2^d,∃ B>m,∃ u t w,
    Placed m B ∧ Node m B u ∧ source ray t=upperStart 50 u ∧ Crossing B (child t) ∧
      Normalized m B w ∧ (3^(laps m)*w)%(2^d)=r := by
  have net:=OriginalSparseBlockResidues.all_residues cz floor short
    (fun m t=>Funded m (parent m t)) upgrade (2*2^d) (by positivity)
  filter_upwards [eventually_ge_atTop 200,net] with m big all
  intro r fits
  obtain ⟨a,ab,choose⟩:=classes big d r fits
  obtain ⟨t,inside,congruent,full⟩:=all a ab
  obtain ⟨w,shape,requested⟩:=choose t congruent
  obtain ⟨u,i,node,call,route,_⟩:=full.witness
  have high : m<parent m t := calc
    m < 2^(1000*m) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 1000*m))
    _ ≤ origin m := (spec big).large
    _ ≤ _ := Nat.le_add_right ..
  exact ⟨parent m t,high,u,i,w,(spec big).points t inside,node,call,route,shape,requested⟩


abbrev scaleBase : ℕ := 122348736809438052698
abbrev scalePeriod : ℕ := 147573952589676412928
abbrev postResidue : ℕ := 684522786123017704661
abbrev positiveResidue : ℕ := 13514652046580463

private theorem coefficients :
    3^(500*scaleBase+35) ≡ 1945101349242911792251 [MOD 2^71] ∧
    3^(500*scalePeriod) ≡ 1 [MOD 2^71] := by
  simp only [Nat.ModEq,←Mathlib.Tactic.Primality.powMod_def]
  decide +kernel

theorem phases (j : ℕ) {w : ℕ} (input : (3^(laps (scaleBase+scalePeriod*j))*w)%(2^71)=positiveResidue) :
    (3^(laps (scaleBase+scalePeriod*j))*w)%(2^66)=positiveResidue ∧
    3^(2*laps (scaleBase+scalePeriod*j)-1)*w ≡ postResidue [MOD 2^71] := by
  let k:=laps (scaleBase+scalePeriod*j)
  have co : 3^k*w ≡ positiveResidue [MOD 2^71] := input
  have more : 3^(k-1) ≡ 1945101349242911792251 [MOD 2^71] := by
    have e : k-1=(500*scaleBase+35)+(500*scalePeriod)*j := by
      dsimp only [k,laps]
      rw [Nat.mul_add,←Nat.mul_assoc]
      omega
    rw [e,pow_add,pow_mul]
    simpa only [one_pow,Nat.mul_one] using coefficients.1.mul (coefficients.2.pow j)
  have positive : (3^k*w)%(2^66)=positiveResidue := co.of_dvd (pow_dvd_pow 2 (by decide : 66≤71))
  refine ⟨positive,?_⟩
  change 3^(2*k-1)*w ≡ _ [MOD _]
  have e : 2*k-1=(k-1)+k := by
    have hk : 1≤k := by dsimp only [k,laps];omega
    omega
  rw [e,pow_add,Nat.mul_assoc]
  exact (more.mul co).trans (by decide +kernel : 1945101349242911792251*positiveResidue ≡ postResidue [MOD 2^71])

theorem cofinal (cz : CZRational23) (L : ℕ) : ∃ m>L,∃ B>L,∃ u t w,
    Placed m B ∧ Node m B u ∧ source ray t=upperStart 50 u ∧ Crossing B (child t) ∧ Normalized m B w ∧
    (3^(laps m)*w)%(2^66)=positiveResidue ∧ 3^(2*laps m-1)*w ≡ postResidue [MOD 2^71] := by
  obtain ⟨N,late⟩:=eventually_atTop.1 (at_scales cz 71)
  let j:=N+L+1
  let m:=scaleBase+scalePeriod*j
  have nt : j ≤ m := by dsimp only [m,scaleBase,scalePeriod];omega
  have size : L < m := by dsimp only [j] at nt;omega
  obtain ⟨B,gt,u,t,w,p,node,call,cross,addr,bits⟩:=late m (by dsimp only [j] at nt;omega)
    positiveResidue (by decide +kernel)
  exact ⟨m,size,B,size.trans gt,u,t,w,p,node,call,cross,addr,phases j bits⟩

#print axioms at_scales
#print axioms phases
#print axioms cofinal
end CollatzConjecture.OriginalSharpTowerJointPhase
