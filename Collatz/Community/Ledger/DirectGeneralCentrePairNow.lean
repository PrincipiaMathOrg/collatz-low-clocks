import Collatz.Community.Ledger.DirectJointCentreNow
import Collatz.Community.Ledger.DirectCentreCarryNow
import Collatz.Community.Ledger.OriginalInverseWeightedPhaseNow

namespace CollatzConjecture.DirectGeneralCentrePairNow
open Function
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (W)
open PreparedDebtConstructiveNow (S)
open OriginalDirectSixRowsNow (C X row)
open DirectJointCentreNow (s m row_attach)
open DirectCentreCarryNow (centreNum shift_identity)
open OriginalInverseWeightedPhaseNow (weighted_lift weighted_progression)
set_option maxHeartbeats 6000000

/-- Cleared rational centre pair: both normalized centres have the
same binary denominator, and the upper target equals 9*lower-1.
A is the numerator of the LOWER centre in the original x coordinate. -/
def Compatible (wL wU : List Bool) (k A : ℕ) : Prop :=
  wL.length=k ∧ wU.length=k ∧
  centreNum wL=2^k+A ∧ centreNum wU=9*A

/-- Any already compatible coarse residue has arbitrarily precise
whole refinements for this rational centre, not just the example 49/256. -/
theorem centre_phase (q h r k A : ℕ)
    (coarse : (2:ℕ)^(a r+k) ≡ 12*2^k+A [MOD 3^(q+2)]) :
    ∃ j<3^h, ∀ v : ℕ,
      (2:ℕ)^(a (r+3^q*j+3^(q+h)*v)+k) ≡
        12*2^k+A [MOD 3^(q+h+2)] := by
  let z := (2:ℕ)^(a r+k)
  have hz : z%3≠0 := by
    intro h0
    have co : Nat.Coprime z 3 := (by decide : Nat.Coprime 2 3).pow_left _
    have hd : 3∣z := Nat.dvd_of_mod_eq_zero h0
    have h := co.symm.dvd_of_dvd_mul_left (show 3∣z*1 by simpa using hd)
    norm_num at h
  obtain ⟨j,hj,phase⟩ := weighted_lift q h z (12*2^k+A) hz coarse
  refine ⟨j,hj,?_⟩
  intro v
  rw [Nat.mul_assoc 66 (3^q) j] at phase
  have hh := weighted_progression (q+h) z (12*2^k+A) (3^q*j) v phase
  have e : (2:ℕ)^(a (r+3^q*j+3^(q+h)*v)+k)=
      z*2^(66*(3^q*j+3^(q+h)*v)) := by
    dsimp [z]
    rw [←pow_add]
    congr 1
    unfold a
    ring
  rw [e]
  exact hh

/-- Physical realization of ANY compatible pair, once the two
odd-count denominators and the wallet row divisibilities are supplied.
No common-clock assumption and no search. -/
theorem physical_pair (wL wU : List Bool) (k A F t : ℕ)
    (r : Bool) (nL nU DL DU : ℕ)
    (compat : Compatible wL wU k A)
    (hB : F+A=2^k*B t) (hBt : 0<B t)
    (hnL : 1≤nL) (hnU : 1≤nU) (hpL : 0<DL) (hpU : 0<DU)
    (dL : 3^s r∣DL) (dU : 3^s r∣DU)
    (fL : 3^(nL+wL.count true)*DL=F)
    (fU : 3^(nU+wU.count true)*DU=9*F) :
    ∃ zL zU : ℕ,
      (0<C r zL ∧ C r zL%576=row r ∧ C r zL%9=1 ∧ W (C r zL)=81000*C r zL) ∧
      (0<C r zU ∧ C r zU%576=row r ∧ C r zU%9=1 ∧ W (C r zU)=81000*C r zU) ∧
      X r zL=2^m r*(DL*2^nL-1) ∧ X r zU=2^m r*(DU*2^nU-1) ∧
      shortcutStep^[6+m r+nL+k] (C r zL)=B t ∧
      shortcutStep^[6+m r+nU+k] (C r zU)=9*B t-1 := by
  obtain ⟨lenL,lenU,numL,numU⟩ := compat
  obtain ⟨zL,lpos,lres,lu,lf,lX,lhit⟩ := row_attach r nL DL hnL hpL dL
  obtain ⟨zU,upos,ures,uu,uf,uX,uhit⟩ := row_attach r nU DU hnU hpU dU
  have shL := shift_identity wL
  have shU := shift_identity wU
  rw [lenL,numL] at shL
  rw [lenU,numU] at shU
  have pL : 1≤DL*3^nL := Nat.succ_le_of_lt (by positivity)
  have pU : 1≤DU*3^nU := Nat.succ_le_of_lt (by positivity)
  have mL : 3^wL.count true*(DL*3^nL)=F := by
    rw [←fL,pow_add]
    ring
  have mU : 3^wU.count true*(DU*3^nU)=9*F := by
    rw [←fU,pow_add]
    ring
  have lcalc : 3^wL.count true*(DL*3^nL-1)+3^wL.count true=F := by
    calc
      _ = 3^wL.count true*((DL*3^nL-1)+1) := by rw [Nat.mul_add,mul_one]
      _ = _ := by rw [Nat.sub_add_cancel pL]; exact mL
  have ucalc : 3^wU.count true*(DU*3^nU-1)+3^wU.count true=9*F := by
    calc
      _ = 3^wU.count true*((DU*3^nU-1)+1) := by rw [Nat.mul_add,mul_one]
      _ = _ := by rw [Nat.sub_add_cancel pU]; exact mU
  have lb : 3^wL.count true*(DL*3^nL-1)+S wL=2^wL.length*B t := by
    rw [lenL]
    omega
  have ub : 3^wU.count true*(DU*3^nU-1)+S wU=2^wU.length*(9*B t-1) := by
    rw [lenU]
    have H : 1≤9*B t := by omega
    have eq : 2^k*(9*B t-1)+2^k=9*(2^k*B t) := by
      calc
        _ = 2^k*((9*B t-1)+1) := by rw [Nat.mul_add,mul_one]
        _ = _ := by rw [Nat.sub_add_cancel H]; ring
    omega
  have lh := shortcutIterate_of_prescribedWord lb
  have uh := shortcutIterate_of_prescribedWord ub
  rw [lenL] at lh
  rw [lenU] at uh
  refine ⟨zL,zU,⟨lpos,lres,lu,lf⟩,⟨upos,ures,uu,uf⟩,lX,uX,?_,?_⟩
  · rw [show 6+m r+nL+k=k+(6+m r+nL) by omega,iterate_add_apply,lhit,lh]
  · rw [show 6+m r+nU+k=k+(6+m r+nU) by omega,iterate_add_apply,uhit,uh]

#print axioms centre_phase
#print axioms physical_pair
end CollatzConjecture.DirectGeneralCentrePairNow
