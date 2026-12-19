import Collatz.Community.Ledger.MixedPopulationEndpoints
import Collatz.Community.Ledger.MixedPopulationWall
import Collatz.Community.Ledger.ExactGateNinetySevenStrict
import Collatz.Community.Ledger.ExactGateHeightThreeStrict
namespace CollatzConjecture.MixedPopulationGains
open Function EvenCoverActualParent MixedPopulationEndpoints
open ExactEvenGateCriterion (accepts)
set_option exponentiation.threshold 5000
set_option maxRecDepth 9000
set_option maxHeartbeats 1700000

private theorem dimensions {a d v : ℕ} (size : 3*d<2^a) (vpos : 0 < v) :
    2*d < parent a d v ∧ parent a d v+d=2^a*v := by
  have big := Nat.le_mul_of_pos_right (2^a) vpos
  unfold parent;omega

theorem source97 (t i : ℕ) : (b97 t (1+9*i))%1152=1108 ∧
    W (b97 t (1+9*i))=81000*b97 t (1+9*i) ∧ accepts (b97 t (1+9*i))=true := by
  let z:=2^(ExactGateNinetySeven.a t-732)*(1+9*i)
  have form:=MixedPopulationEndpoints.form97 t (1+9*i)
  have phase : z%9=2 := by
    dsimp [z];rw [Nat.mul_mod,ExactGateNinetySeven.cofactor];omega
  rw [form]
  have paid:=ExactGateNinetySevenStrict.all_lifts phase
  obtain ⟨j,row,rem,_⟩:=ExactGateNinetySeven.location97 phase
  exact ⟨by change (SeparatePilotLifts.parent 97 732 z)%1152=1108;rw [row];omega,paid⟩

theorem size97 (t v : ℕ) (pos : 0 < v) :
    2*(SeparatePilotLifts.centre 97) < b97 t v ∧ b97 t v+(SeparatePilotLifts.centre 97)=2^(ExactGateNinetySeven.a t)*v := by
  apply dimensions _ pos
  exact (by decide +kernel : 3*(SeparatePilotLifts.centre 97)<(2:ℕ)^120).trans_le
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold ExactGateNinetySeven.a;omega))

theorem gain97 (t i : ℕ) (small : 1+9*i ≤ 2^(24*t)) :
    b97 t (1+9*i)<2^(1843+90*t) ∧ (b97 t (1+9*i))%1152=1108 ∧
    W (b97 t (1+9*i))=81000*b97 t (1+9*i) ∧
    SeparateWalletCriterion.passes (b97 t (1+9*i))=false ∧ accepts (b97 t (1+9*i))=true := by
  let v:=1+9*i
  have pv : 0 < v := by dsimp [v];omega
  obtain ⟨sz,origin⟩:=size97 t v pv
  obtain ⟨lo,hi⟩:=endpoints97 t v pv
  have exponent : ExactGateNinetySeven.a t+24*t=1843+90*t := by unfold ExactGateNinetySeven.a;omega
  have growth : (2:ℕ)^(ExactGateNinetySeven.a t+24*t)<3^(1745+66*t) := by
    rw [exponent]
    exact MixedPopulationWall.geometric 1843 1745 90 66 t (by decide +kernel) (by decide +kernel)
  obtain ⟨bound,physical⟩:=MixedPopulationWall.wall pv small (by decide : 3≤17)
    (by unfold ExactGateNinetySeven.a;omega : 768≤ExactGateNinetySeven.a t) (by decide +kernel : 0<(SeparatePilotLifts.centre 97)) sz origin lo hi
    (by omega) growth
  rw [exponent] at bound
  obtain ⟨row,fee,yes⟩:=source97 t i
  exact ⟨bound,row,fee,ExactEvenGateCriterion.old_false (B:=b97 t v) (d:=SeparatePilotLifts.centre 97) fee sz (by decide +kernel)
    (fun j hj=>(physical j hj).1) (fun j hj=>(physical j hj).2),yes⟩

theorem source3 (t i : ℕ) : (b3 t (1+9*i))%576=244 ∧
    W (b3 t (1+9*i))=81000*b3 t (1+9*i) ∧ accepts (b3 t (1+9*i))=true := by
  let z:=2^(ExactGateHeightThree.a t-464)*(1+9*i)
  have form:=MixedPopulationEndpoints.form3 t (1+9*i)
  have phase : z%9=8 := by
    dsimp [z];rw [Nat.mul_mod,ExactGateHeightThree.cofactor];omega
  rw [form]
  have paid:=ExactGateHeightThreeStrict.all_lifts phase
  exact ⟨ExactGateHeightThree.phase phase,paid⟩

theorem size3 (t v : ℕ) (pos : 0 < v) :
    2*(ExactGateHeightThree.D) < b3 t v ∧ b3 t v+(ExactGateHeightThree.D)=2^(ExactGateHeightThree.a t)*v := by
  apply dimensions _ pos
  exact (by decide +kernel : 3*(ExactGateHeightThree.D)<(2:ℕ)^120).trans_le
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold ExactGateHeightThree.a;omega))

theorem gain3 (t i : ℕ) (small : 1+9*i ≤ 2^(2*t)) :
    b3 t (1+9*i)<2^(779+8*t) ∧ (b3 t (1+9*i))%576=244 ∧
    W (b3 t (1+9*i))=81000*b3 t (1+9*i) ∧
    SeparateWalletCriterion.passes (b3 t (1+9*i))=false ∧ accepts (b3 t (1+9*i))=true := by
  let v:=1+9*i
  have pv : 0 < v := by dsimp [v];omega
  obtain ⟨sz,origin⟩:=size3 t v pv
  obtain ⟨lo,hi⟩:=endpoints3 t v pv
  have exponent : ExactGateHeightThree.a t+2*t=779+8*t := by unfold ExactGateHeightThree.a;omega
  have growth : (2:ℕ)^(ExactGateHeightThree.a t+2*t)<3^(545+6*t) := by
    rw [exponent]
    exact MixedPopulationWall.geometric 779 545 8 6 t (by decide +kernel) (by decide +kernel)
  obtain ⟨bound,physical⟩:=MixedPopulationWall.wall pv small (by decide : 3≤10)
    (by unfold ExactGateHeightThree.a;omega : 768≤ExactGateHeightThree.a t) (by decide +kernel : 0<(ExactGateHeightThree.D)) sz origin lo hi
    (by omega) growth
  rw [exponent] at bound
  obtain ⟨row,fee,yes⟩:=source3 t i
  exact ⟨bound,row,fee,ExactEvenGateCriterion.old_false (B:=b3 t v) (d:=ExactGateHeightThree.D) fee sz (by decide +kernel)
    (fun j hj=>(physical j hj).1) (fun j hj=>(physical j hj).2),yes⟩

#print axioms source97
#print axioms source3
#print axioms gain97
#print axioms gain3
end CollatzConjecture.MixedPopulationGains
