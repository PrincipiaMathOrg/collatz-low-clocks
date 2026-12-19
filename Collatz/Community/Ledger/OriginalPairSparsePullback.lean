import Collatz.Community.Ledger.OriginalParentReturnWords
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
import Collatz.Community.Ledger.TriplingMersenneSupport

/-! # Three ordinary paired returns on a literal sparse request

Paper request 5411 contains arbitrarily large parents on the forward,
reversed, forward return cylinder. At clock 39 the entire smaller pair
fits the physical tariff of its original parent. -/

namespace CollatzConjecture.OriginalPairSparsePullback

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open FullHorizonOccupancy OriginalParentReturnWords
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport

def row : RequestRay := ⟨512127,497664,5833450,5668704⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem row_mem : row ∈ paperRequests := by
  let decode := fun r : ℕ × ℕ × String => readRows r.1 r.2.1 (unpack r.2.2)
  let c := chunks[84]!
  have i : 84<chunks.length := by decide +kernel
  have cm : c ∈ chunks := by
    dsimp only [c]; rw [getElem!_pos chunks 84 i]; exact List.getElem_mem i
  have entry : (decode c)[33]?=some row := by decide +kernel
  change row ∈ initialRequests ++ chunks.flatMap decode
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨c,cm,List.mem_of_getElem? entry⟩))

def rowParam (u : ℕ) := 4123192095+17179869184*u
def original (u : ℕ) := parent row (rowParam u)
def returned (u : ℕ) := 7531497217+31381059609*u

private theorem coordinates (u : ℕ) :
    original u=23373155527528330+97387593162817536*u ∧
    source row (rowParam u)=2051964271278207+8549802417586176*u := by
  change 5833450+5668704*(4123192095+17179869184*u)=_ ∧
    512127+497664*(4123192095+17179869184*u)=_
  constructor <;> omega

private theorem two_order : (8549802417586176:ℕ).factorization 2=45 := by
  rw [show (8549802417586176:ℕ)=2^45*243 by decide,
    Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,
    Nat.factorization_pow_self (by decide : Nat.Prime 2),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2∣243)]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem prefixes : ∀ i≤(8549802417586176:ℕ).factorization 2,
    2^i≤ shortcutSlope i 2051964271278207 := by
  have check : ∀ i : Fin 46, 2^i.val≤ shortcutSlope i.val 2051964271278207 := by decide +kernel
  intro i hi
  exact check ⟨i,by rw [two_order] at hi;omega⟩

/-- Cofinal genuine original sparse parents in the three-return progression. -/
theorem cofinal (bound : ℕ) : ∃ u, bound<original u ∧ S (original u) := by
  obtain ⟨k,hk,growth⟩ := exists_odd_tail_length
    (Nat.log2 (2051964271278207+2*8549802417586176)+1) bound
  obtain ⟨u,lo,_,alive⟩ := witness_window 2051964271278207 8549802417586176 k
    (by decide) prefixes growth
  have hu : k<u := Nat.lt_two_pow_self.trans_le lo
  have pos := alive.1
  have size : Nat.size (2051964271278207+8549802417586176*u) =
      (2051964271278207+8549802417586176*u).log2+1 := by
    have a := Nat.lt_size.mpr ((Nat.le_log2 pos.ne').mp (le_rfl : _≤_))
    have b := Nat.size_le.mpr ((Nat.log2_lt pos.ne').mp (Nat.lt_succ_self _))
    omega
  refine ⟨u,by rw [(coordinates u).1];omega,?_⟩
  apply sparse_of_request row_mem (by decide)
  · change original u%144=10
    rw [(coordinates u).1];omega
  · rw [(coordinates u).2,size]
    exact (live_iff_drops pos).mp alive

/-- The physical arm order reverses once over the three exact returns.
Both endpoints fit the tariff before the original binary-length horizon. -/
theorem path (u : ℕ) :
    shortcutStep^[39] (original u)=9*returned u-1 ∧
    shortcutStep^[39] (9*original u-1)=returned u ∧
    0<returned u ∧ (returned u)%9=1 ∧ 196609*(9*returned u)<original u ∧
    39≤(original u).log2+1 ∧ (Meet (original u) (9*original u-1) ↔
      Meet (returned u) (9*returned u-1)) := by
  let a := 713292099839+2972033482752*u
  let b := 112845039232+470184984576*u
  let c := 92981447+387420489*u
  have e₁ : physical.parent a=original u := by
    rw [(coordinates u).1];change 3978+32768*a=_; dsimp only [a];omega
  have e₂ : physical.child a=flipped.parent b := by
    change 10+81*a=185+512*b;dsimp only [a,b];omega
  have e₃ : flipped.child b=physical.parent c := by
    change 10+27*b=3978+32768*c;dsimp only [b,c];omega
  have e₄ : physical.child c=returned u := by
    change 10+81*c=7531497217+31381059609*u;dsimp only [c];omega
  have ha := physical.endpoints a
  have hb := flipped.endpoints b
  have hc := physical.endpoints c
  change (shortcutStep^[15] _,shortcutStep^[15] _)=(physical.child a,9*physical.child a-1) at ha
  change (shortcutStep^[9] _,shortcutStep^[9] _)=(9*flipped.child b-1,flipped.child b) at hb
  change (shortcutStep^[15] _,shortcutStep^[15] _)=(physical.child c,9*physical.child c-1) at hc
  rw [e₁,e₂,Prod.mk.injEq] at ha
  rw [e₃,Prod.mk.injEq] at hb
  rw [e₄,Prod.mk.injEq] at hc
  have chain := (physical.meeting_iff a)
  rw [e₁,e₂,flipped.meeting_iff,e₃,physical.meeting_iff,e₄] at chain
  have len : 38≤(original u).log2 := (Nat.le_log2 (by rw [(coordinates u).1];omega)).mpr (by
    rw [(coordinates u).1]; change 274877906944≤_;omega)
  refine ⟨?_,?_,by unfold returned;omega,by unfold returned;omega,?_,by omega,chain⟩
  · rw [show 39=15+(9+15) by decide,iterate_add_apply,iterate_add_apply,ha.1,hb.1,hc.2]
  · rw [show 39=15+(9+15) by decide,iterate_add_apply,iterate_add_apply,ha.2,hb.2,hc.1]
  · rw [(coordinates u).1];unfold returned;omega

#print axioms cofinal
#print axioms path

end CollatzConjecture.OriginalPairSparsePullback
