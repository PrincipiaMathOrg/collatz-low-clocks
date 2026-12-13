import Collatz.Community.Ledger.OriginalTerminalRankOwnership
import Collatz.Community.Ledger.OriginalRowZeroPrimitiveChains
import Collatz.Community.Ledger.OneFamilySparseNeverDrops
import Collatz.Ledger.OddMergerObstruction
import Collatz.Ledger.ShortcutBlockTransport

/-! # Row-zero survival on all five repeatable-chain ownership classes

The additional row of the 328-step interior has a fixed thirteen-step
ordinary word. Its source first drops at the thirteenth step. It cannot
supply sparse membership, so on every one of the five classes sparse
membership is precisely survival of row zero at its full bit horizon.
-/
namespace CollatzConjecture.OriginalTerminalNativeLiveness

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport LeastLiveSourceRank
open OriginalTerminalRankOwnership (Class Interior Mixed zeroRay otherRay modulus)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (RowLive)
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
local notation "T" => shortcutStep
set_option Elab.async false

def Domain (P : ℕ) : Prop := Class P ∨ Interior P ∨ Mixed P

theorem balance (v : ℕ) : 27*source otherRay v+11=128*parent otherRay v := by
  change 27*(563247+497664*v)+11=128*(118810+104976*v)
  omega

/-- Six parent bits fix all thirteen source bits required by the word. -/
theorem source_address {v : ℕ} (phase : parent otherRay v ≡ 58 [MOD 64]) :
    source otherRay v ≡ 2095 [MOD 8192] := by
  have lift := phase.mul_left' 128
  rw [←balance v] at lift
  apply Nat.ModEq.cancel_left_of_coprime (by decide : (8192:ℕ).Coprime 27)
  exact Nat.ModEq.add_right_cancel' 11 (lift.trans
    (by decide +kernel : 128*58 ≡ 27*2095+11 [MOD 8192]))

private theorem shape {x : ℕ} (near : x ≡ 2095 [MOD 8192]) : x=2095+2^13*(x/8192) := by
  have eqn:=Nat.mod_add_div x 8192
  change x%8192=2095 at near
  rw [near] at eqn
  exact eqn.symm

private theorem trace (q : ℕ) : T^[13] (2095+2^13*q)=1679+6561*q := by
  rw [shortcutIterate_add_pow,show T^[13] 2095=1679 by decide +kernel,
    show shortcutSlope 13 2095=6561 by decide +kernel]

theorem clock13 {x : ℕ} (near : x ≡ 2095 [MOD 8192]) :
    T^[13] x=1679+6561*(x/8192) :=
  (congrArg (T^[13]) (shape near)).trans (trace _)

/-- The homogeneous slope and the offset are both exact. -/
theorem affine13 {x : ℕ} (near : x ≡ 2095 [MOD 8192]) :
    8192*T^[13] x=6561*x+9073 ∧ shortcutOddCount 13 x=8 := by
  have eqn:=shape near
  have turn:=clock13 near
  constructor
  · omega
  · apply Nat.pow_right_injective (by decide : 2 ≤ 3)
    change (3:ℕ)^(shortcutOddCount 13 x)=3^8
    rw [←shortcutSlope_eq_three_pow]
    exact ((congrArg (shortcutSlope 13) eqn).trans (shortcutSlope_add_pow 13 2095 _)).trans
      (by decide +kernel : shortcutSlope 13 2095=3^8)

private theorem before : ∀ j : Fin 13, 2095 ≤ T^[j.val] 2095 ∧ 2^j.val ≤ shortcutSlope j.val 2095 :=
  by decide +kernel

/-- The thirteenth tick is the first strict drop on the full source cylinder. -/
theorem first_drop13 {x : ℕ} (near : x ≡ 2095 [MOD 8192]) :
    (∀ j < 13, x ≤ T^[j] x) ∧ 0 < T^[13] x ∧ T^[13] x < x := by
  have eqn:=shape near
  have turn:=clock13 near
  refine ⟨?_,by omega,by omega⟩
  intro j hj
  let q:=2^(13-j)*(x/8192)
  have split : x=2095+2^j*q := by
    dsimp only [q]
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hj.le]
    exact eqn
  have known:=before ⟨j,hj⟩
  exact calc
    x = 2095+2^j*q := split
    _ ≤ T^[j] 2095+shortcutSlope j 2095*q := Nat.add_le_add known.1 (Nat.mul_le_mul_right _ known.2)
    _ = T^[j] x := (shortcutIterate_add_pow j 2095 q).symm.trans (congrArg (T^[j]) split.symm)

theorem other_drop {v : ℕ} (near : Mixed (parent otherRay v)) :
    drops (source otherRay v) (source otherRay v).size (source otherRay v)=true := by
  have parent64 : parent otherRay v ≡ 58 [MOD 64] :=
    (near.of_dvd (by decide : 64∣modulus)).trans (by decide +kernel)
  have cut:=(first_drop13 (source_address parent64)).2
  have thick : 563247 ≤ source otherRay v := Nat.le_add_right .. 
  have room : 13 ≤ (source otherRay v).size := (by decide : 13 ≤ (563247:ℕ).size).trans (Nat.size_le_size thick)
  exact (OneFamilySparseNeverDrops.drops_iff ..).mpr ⟨13,room,cut⟩

/-- Every live request for a parent in the five classes is literally row zero. -/
theorem live_owner {r : RequestRay} {v : ℕ} (mem : r∈paperRequests)
    (near : Domain (parent r v)) (live : drops (source r v) (source r v).size (source r v)=false) : r=zeroRay := by
  rcases near with terminal|interior|mixed
  · exact OriginalTerminalRankOwnership.incident_only_zero mem terminal
  · exact OriginalTerminalRankOwnership.interior_incident_only_zero mem interior
  · rcases OriginalTerminalRankOwnership.mixed_incident mem mixed with own|rfl
    · exact own
    · exact Bool.noConfusion ((other_drop mixed).symm.trans live)

private theorem row_profile {P : ℕ} (near : Domain P) : 154 ≤ P ∧ P%144=10 := by
  have loc : ∃ a, P ≡ a [MOD modulus] ∧ 154 ≤ a ∧ a < modulus ∧ a%144=10 := by
    rcases near with (h|h)|(h|h)|h <;> exact ⟨_,h,by decide +kernel,by decide +kernel,by decide +kernel⟩
  obtain ⟨a,coord,lo,safe,adm⟩:=loc
  have e : P%modulus=a := Eq.trans coord (Nat.mod_eq_of_lt safe)
  exact ⟨lo.trans (e ▸ (Nat.mod_le P modulus)),Eq.trans (coord.of_dvd (by decide : 144∣modulus)) adm⟩

/-- The original Boolean sparse test is equivalent to the native source
surviving its own complete binary-length horizon. -/
theorem on_class_native {P : ℕ} (near : Domain P) : S P ↔ RowLive P := by
  refine ⟨?_,membership (row_profile near).1 (row_profile near).2⟩
  intro s
  obtain ⟨r,mem,v,_,par,_,live⟩:=sparse_iff.mp s
  obtain rfl:=live_owner mem (par.symm ▸ near) live
  have src:=(OriginalTerminalRankOwnership.row_zero_source v).trans (congrArg rowSource par)
  rwa [src] at live

/-- Sparse membership alone determines the actual least-live-source rank,
including on the two-incidence 328-step interior class. -/
theorem tau_eq {P : ℕ} (near : Domain P) (s : S P) : tau Nat.size paperRequests P=4*P-1 := by
  rcases near with terminal|interior|mixed
  · exact OriginalTerminalRankOwnership.tau_eq terminal s
  · exact OriginalTerminalRankOwnership.interior_tau_eq interior s
  · exact OriginalTerminalRankOwnership.mixed_tau_eq mixed ((on_class_native (.inr (.inr mixed))).mp s)

#print axioms affine13
#print axioms first_drop13
#print axioms other_drop
#print axioms on_class_native
#print axioms tau_eq
end CollatzConjecture.OriginalTerminalNativeLiveness
