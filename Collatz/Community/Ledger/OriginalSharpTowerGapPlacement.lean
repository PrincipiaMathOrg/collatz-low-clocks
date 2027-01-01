import Collatz.Community.Ledger.OriginalSharpTowerVariableWallet
import Collatz.Community.Ledger.OriginalParallelRayMeeting
import Mathlib.FieldTheory.Finite.Basic

/-! # Placing a crest merger of any fixed height difference on actual residuals

The large positive and negative powers use different exponents of three.
An Euler period in the block scale permits the same binary class to be
used for both, with no bound on the precision of that fixed class.
-/
namespace CollatzConjecture.OriginalSharpTowerGapPlacement

open Function Filter
open OriginalParallelRayMeeting (Sync)
open OriginalSharpTowerPairDescent (laps)
open OriginalSharpTowerObservationBlock (Placed)
open OriginalSharpTowerCofactorChoice (Normalized)
open OriginalSharpTowerObservation (Node)
open OriginalSharedTowerRequestCrossing (Crossing ray child)
open OriginalSharedTowerFourthMeeting (scaledResidue)
open OriginalFourthSharedTowerReduction (upperStart)
open TriplingOneFamilySparseRequests (source)
open WidePaidDiophantine (CZRational23)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 200000

structure Rule (s : ℕ) where
  bits : ℕ
  start : ℕ
  clock : ℕ
  precision : 66≤bits
  phase : start%2^66=scaledResidue
  merge : ∀ t, let q:=start+2^bits*t
    T^[clock] (3^(laps s+30)*q-1)=T^[clock] (3^(laps s+30-s)*q-1)

/-- The two fixed heads on the positive arm class have ternary slopes
after its 66 specified binary digits have been consumed. -/
theorem rule_of_sync (s : ℕ) (can : ∀ a u b v : ℕ, Sync a (3^u) b (3^v)) :
    Nonempty (Rule s) := by
  let U:=laps s+30
  let V:=U-s
  let base (i : ℕ):=3^i*scaledResidue-1
  have one (i t : ℕ) : T^[66] (3^i*(scaledResidue+2^66*t)-1)=
      T^[66] (base i)+3^(shortcutOddCount 66 (base i)+i)*t := by
    have pos : 0<3^i*scaledResidue := Nat.mul_pos (by positivity) (by decide +kernel)
    have form : 3^i*(scaledResidue+2^66*t)-1=base i+2^66*(3^i*t) := by
      rw [Nat.mul_add,show 3^i*(2^66*t)=2^66*(3^i*t) by ring]
      dsimp only [base]
      omega
    rw [form,shortcutIterate_add_pow,shortcutSlope_eq_three_pow,pow_add,Nat.mul_assoc]
  obtain ⟨r,c,hit⟩:=can (T^[66] (base U)) (shortcutOddCount 66 (base U)+U)
    (T^[66] (base V)) (shortcutOddCount 66 (base V)+V)
  refine ⟨⟨66+r,scaledResidue+2^66*c,r+66,Nat.le_add_right ..,?_,?_⟩⟩
  · exact Eq.trans (Nat.add_mul_mod_self_left ..) (Nat.mod_eq_of_lt (by decide +kernel))
  · intro t
    dsimp only
    have expand : scaledResidue+2^66*c+2^(66+r)*t=scaledResidue+2^66*(c+2^r*t) := by rw [pow_add];ring
    rw [expand,iterate_add_apply T r 66,iterate_add_apply T r 66,one,one]
    exact hit t

private theorem positive {m B w : ℕ} (addr : Normalized m B w) : 0<w := by
  unfold Normalized at addr
  by_contra! h
  rw [show w=0 by omega,Nat.mul_zero,Nat.mul_zero] at addr
  omega

/-- A later block has the same upper residue because its extra power
of three is one modulo the entire chosen binary precision. -/
theorem place {s : ℕ} (a : Rule s) (cz : CZRational23) (L : ℕ) :
    ∃ m>L,∃ B>L,∃ u t w,Placed m B ∧ Node m B u ∧ source ray t=upperStart 50 u ∧
      Crossing B (child t) ∧ Normalized m B w ∧ 0<w ∧
      (3^(laps m)*w)%2^66=scaledResidue ∧
      T^[a.clock] (3^(2*laps m+30)*w-1)=T^[a.clock] (3^(2*laps m+30-s)*w-1) := by
  obtain ⟨N,net⟩:=eventually_atTop.1 (OriginalSharpTowerJointPhase.at_scales cz a.bits)
  let P:=Nat.totient (2^a.bits)
  have pp : 0<P := Nat.totient_pos.mpr (by positivity)
  let j:=N+L+a.start+1
  let m:=s+P*j
  let e:=P*(500*j)
  have jm : j ≤ m := (Nat.le_mul_of_pos_left j pp).trans (Nat.le_add_left ..)
  have hi : L < m := by dsimp only [j] at jm;omega
  have expand : laps m=laps s+e := by dsimp only [laps,m,e];ring
  have enough : s≤laps s+30 := by dsimp only [laps];omega
  obtain ⟨B,big,u,t,w,p,node,call,cross,addr,congr⟩:=net m (by dsimp only [j] at jm;omega)
    (a.start%2^a.bits) (Nat.mod_lt _ (by positivity))
  have wp:=positive addr
  let q:=3^(laps m)*w
  have m0 : q ≡ a.start [MOD 2^a.bits] := congr
  have unit : 3^e ≡ 1 [MOD 2^a.bits] := by
    have per:=Nat.ModEq.pow_totient ((by decide : Nat.Coprime 3 2).pow_right a.bits)
    rw [show e=P*(500*j) by rfl,pow_mul]
    simpa only [one_pow] using per.pow (500*j)
  have equal : 3^e*q ≡ a.start [MOD 2^a.bits] := by simpa only [Nat.one_mul] using unit.mul m0
  have small : a.start ≤ 3^e*q := calc
    a.start ≤ j := by dsimp only [j];omega
    _ ≤ m := jm
    _ ≤ laps m := by dsimp only [laps];omega
    _ ≤ 2^(laps m) := Nat.lt_two_pow_self.le
    _ ≤ 3^(laps m) := Nat.pow_le_pow_left (by decide) _
    _ ≤ q := Nat.le_mul_of_pos_right _ wp
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨i,line⟩:=(Nat.modEq_iff_exists_eq_add small).mp equal.symm
  have form : 3^(2*laps m+30)*w=3^(laps s+30)*(3^e*q) := by
    dsimp only [q]
    rw [←Nat.mul_assoc (3^e),←Nat.mul_assoc,←pow_add,←pow_add]
    congr 2
    omega
  have form' : 3^(2*laps m+30-s)*w=3^(laps s+30-s)*(3^e*q) := by
    dsimp only [q]
    rw [←Nat.mul_assoc (3^e),←Nat.mul_assoc,←pow_add,←pow_add]
    congr 2
    omega
  have phase : q%2^66=scaledResidue :=
    Eq.trans (m0.of_dvd (pow_dvd_pow 2 a.precision)) a.phase
  refine ⟨m,hi,B,hi.trans big,u,t,w,p,node,call,cross,addr,wp,phase,?_⟩
  rw [form,form',line]
  exact a.merge i

#print axioms rule_of_sync
#print axioms place
end CollatzConjecture.OriginalSharpTowerGapPlacement
