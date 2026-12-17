import Collatz.Community.Ledger.Row314IndependentUnitFloor
import Collatz.Community.Ledger.Row314DenseBoundedTariffs
import Collatz.Community.Ledger.Row314FloorTowerDenseShells

namespace CollatzConjecture.Row314IndependentDensePayments

open Row314CommonRank (parent Paid)
open Row314IndependentUnitFloor (fee receiver_fee)
open ThreeRow224Price (Live)

theorem unit_ticket (t : ℕ) (phase : t%3^11=95159) :
    fee (82+288*(127+288*t))=1 := by
  have eq : t = 95159+177147*(t/177147) := by
    change t%177147=95159 at phase
    omega
  exact (show fee (82+288*(127+288*t))=fee (Row314IndependentUnitFloor.receiver (t/177147)) by
    unfold Row314IndependentUnitFloor.receiver Row314IndependentUnitFloor.receiverIndex
      Row314IndependentUnitFloor.s parent
    congr 1
    omega).trans (receiver_fee _)

theorem positive (b : ℕ) : 0 < fee b := Row314TwoFamilyPrice.positive _ _ _ _ _ b

/-- Actual stock fee and every scale. No donor-price hypothesis remains. -/
theorem paid (h0 d A : ℕ) (odd : Odd A) :
    ∃ r e : ℕ, ∀ v : ℕ, let h := h0+2^d*A*(r+2^e*v)
      (h%2=0 ∨ h%8=7) → ∀ L : ℕ, Paid (Row314TwoFamilyIndependentFootprints.weight L) h := by
  obtain ⟨r,e,ray⟩ := Row314DenseFloorPayments.both_families positive unit_ticket h0 d A odd
  exact ⟨r,e,fun v fam L => ray v fam L _⟩

/-- Same original tariff after an arbitrary pointed discount with positive
finite multiplier K. The conclusion includes callers inside the discount set. -/
theorem pointed (g h0 d A : ℕ) (odd : Odd A) :
    ∃ r e : ℕ, ∀ v : ℕ, let h := h0+2^d*A*(r+2^e*v)
      (h%2=0 ∨ h%8=7) → ∀ (mark : ℕ → Prop) [DecidablePred mark]
      (L C K : ℕ), 0<K → K≤2^g → Paid (Row314OwnTwoLift.subsetWeight mark L fee C K) h := by
  obtain ⟨r,e,ray⟩ := Row314DenseBoundedTariffs.dense_pointed g h0 d A odd
  exact ⟨r,e,fun v fam mark _ L C K kp bound =>
    ray v fam mark fee L C K kp bound (positive _) unit_ticket⟩

/-- Every prefix of the specified lower-helper shell retains a complete
subprogression of affordable original-stock purchases at every scale. -/
theorem shell (k : ℕ) (hk : 43≤k) :
    ∃ u0 < 2^(k-4), ∃ w0 < 1024, ∀ a p : ℕ, ∃ r e : ℕ, ∀ v L : ℕ,
      let q := a+2^p*(r+2^e*v)
      let h := Row314FloorTowerDenseShells.height k u0 w0 q
      Paid (Row314TwoFamilyIndependentFootprints.weight L) h := by
  obtain ⟨u0,hu,w0,hw,all⟩ := Row314FloorTowerDenseShells.shell_upper k hk
  refine ⟨u0,hu,w0,hw,fun a p => ?_⟩
  obtain ⟨r,e,j,ray⟩ := all a p
  refine ⟨r,e,fun v L => ?_⟩
  let q := a+2^p*(r+2^e*v)
  let h := Row314FloorTowerDenseShells.height k u0 w0 q
  let B := parent h
  let c := shortcutStep^[2*k+1] B
  obtain ⟨cp,small,_,comp,_,ball,_,_,buy⟩ := ray v
  have up : 0 < 2^k*Row314FloorTowerDenseShells.u k u0 w0 q := by
    by_cases pos : 0 < 2^k*Row314FloorTowerDenseShells.u k u0 w0 q
    · exact pos
    · have z : h=0 := by dsimp [h,Row314FloorTowerDenseShells.height]; omega
      change 2*c < parent h at small
      rw [z] at small
      unfold parent at small
      change c%2304=2098 at comp
      omega
  have family : h%8=7 := by
    obtain ⟨i,hi⟩ : ∃ i, k=3+i := ⟨k-3,by omega⟩
    have dv : 8 ∣ 2^k*Row314FloorTowerDenseShells.u k u0 w0 q := by
      refine ⟨2^i*Row314FloorTowerDenseShells.u k u0 w0 q, ?_⟩
      rw [hi,Nat.pow_add,Nat.mul_assoc]
    dsimp [h,Row314FloorTowerDenseShells.height]
    omega
  apply buy
  exact Row314IndependentUnitFloor.order_of_ball (Row314CompFiveTwinAutomaton.comp5_live family)
    (by change c<B; change 2*c<B at small; omega) ball

#print axioms paid
#print axioms pointed
#print axioms shell
end CollatzConjecture.Row314IndependentDensePayments
