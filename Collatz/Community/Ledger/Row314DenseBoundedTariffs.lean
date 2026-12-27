import Collatz.Community.Ledger.Row314DenseFloorPayments
import Collatz.Community.Ledger.Row314DenseFloorShrink
import Collatz.Community.Ledger.Row314OwnTwoLift

namespace CollatzConjecture.Row314DenseBoundedTariffs

open Row314CommonRank (parent Paid)
open ThreeRow224Price (Live)

/-- One subray works simultaneously for every rank whose live callers cost
at least their physical size and whose one literal donor ticket costs at most
the chosen multiple of physical size. The rank need not be a tariff. -/
theorem dense_ranks (g h0 d A : ℕ) (odd : Odd A) :
    ∃ r e : ℕ, ∀ v : ℕ, let h := h0+2^d*A*(r+2^e*v)
      (h%2=0 ∨ h%8=7) → ∀ W : ℕ → ℕ,
      (parent h ≤ W (parent h)) →
      (∀ c : ℕ, Live c → c%2304=2098 →
        (∃ s : ℕ, c=82+288*(127+288*s) ∧ s%3^11=95159) → W c ≤ 2^g*c) →
      Paid W h := by
  obtain ⟨r,e,m,j,ray⟩ := Row314DenseFloorPayments.refine_lower (gain:=2^g)
    (Row314DenseFloorShrink.dense_lower_pow g) h0 d A odd
  refine ⟨r,e,fun v => ?_⟩
  dsimp only
  intro _ W lower upper
  obtain ⟨_,size,_,comp,_,ball,live,_,buy⟩ := ray v
  exact buy W (lt_of_le_of_lt (upper _ live comp ball) (lt_of_lt_of_le size lower))

/-- The same progression is paid at every scale and for all positive fees
bounded on the designated Floor receiver. -/
theorem dense_tariffs (g h0 d A : ℕ) (odd : Odd A) :
    ∃ r e : ℕ, ∀ v : ℕ, let h := h0+2^d*A*(r+2^e*v)
      (h%2=0 ∨ h%8=7) → ∀ (fee : ℕ → ℕ) (L mult : ℕ),
      0 < fee (parent h) →
      (∀ s : ℕ, s%3^11=95159 → fee (82+288*(127+288*s)) ≤ 2^g) →
      Paid (ThreeRow314Price.weight L fee mult) h := by
  obtain ⟨r,e,ray⟩ := dense_ranks g h0 d A odd
  refine ⟨r,e,fun v => ?_⟩
  let h := h0+2^d*A*(r+2^e*v)
  dsimp only
  intro fam fee L mult pos ticket
  have live : Live (parent h) :=
    fam.elim Row314OwnOneTwinVariableClock.own1_live Row314CompFiveTwinAutomaton.comp5_live
  apply ray v fam (ThreeRow314Price.weight L fee mult)
  · rw [ThreeRow314Price.at_open314 live (by unfold parent; omega)]
    exact Nat.le_mul_of_pos_left _ pos
  · intro c clive comp ball
    rw [ThreeRow314Price.at_open314 clive (by omega)]
    obtain ⟨s,addr,cls⟩ := ball
    exact Nat.mul_le_mul_right _ (show fee c ≤ 2^g by rw [addr]; exact ticket s cls)

/-- The pointed discount may select the caller itself. For a unit-priced
receiver, any positive multiplier at most 2^g is absorbed by the achieved
physical contraction; the choice of the discounted set is arbitrary. -/
theorem dense_pointed (g h0 d A : ℕ) (odd : Odd A) :
    ∃ r e : ℕ, ∀ v : ℕ, let h := h0+2^d*A*(r+2^e*v)
      (h%2=0 ∨ h%8=7) → ∀ (mark : ℕ → Prop) [DecidablePred mark]
      (fee : ℕ → ℕ) (L C K : ℕ), 0<K → K≤2^g → 0<fee (parent h) →
      (∀ s : ℕ, s%3^11=95159 → fee (82+288*(127+288*s))=1) →
      Paid (Row314OwnTwoLift.subsetWeight mark L fee C K) h := by
  obtain ⟨r,e,ray⟩ := dense_tariffs g h0 d A odd
  refine ⟨r,e,fun v => ?_⟩
  dsimp only
  intro fam mark inst fee L C K kp bound pos ticket
  apply ray v fam (Row314OwnTwoLift.subsetFee mark fee K) L (K*C)
  · unfold Row314OwnTwoLift.subsetFee
    split <;> first | decide | exact Nat.mul_pos kp pos
  · intro s cls
    unfold Row314OwnTwoLift.subsetFee
    split
    · exact Nat.two_pow_pos g
    · simpa only [ticket s cls,Nat.mul_one] using bound

#print axioms dense_ranks
#print axioms dense_tariffs
#print axioms dense_pointed
end CollatzConjecture.Row314DenseBoundedTariffs
