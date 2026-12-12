import Collatz.Community.Ledger.Row314ShieldFloorDiscount
namespace CollatzConjecture.Row314Unit370Family
open Row314OwnThreeFourFive (Raised)
open ThreeRow224Price (Live)
open Row314OwnOneFullGradeTable (grade)
open Row314MiddleFootprints (Allowed)
open Row314LocalizedFootprints (LowDonors)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

theorem unit_of_donor {c : ℕ} (five : c%2304=2098) (nr : ¬Raised c)
    (d : LowDonors c) : Row314ShieldFloor.price' Allowed c = 1 := by
  rw [Row314ShieldFloor.at_floor (Or.inl d)]
  unfold Row314MiddleRaise.old
  rw [Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega)]
  exact Row314StratifiedPrice.at_floor grade five nr
    (.inl (.inr (.inl d))) (.inl d)

theorem counterexample (t : ℕ) :
    (31129325362+19327352832*t)%288=82 ∧ (31129325362+19327352832*t)%576=370 ∧ Live (31129325362+19327352832*t) ∧
    Row314ShieldFloor.price' Allowed (31129325362+19327352832*t) = 1 ∧
    ∀ A : ℕ → Prop, Row314ShieldFloorDiscount.fee A (31129325362+19327352832*t) = 1 := by
  have p : Row314ShieldFloor.price' Allowed (31129325362+19327352832*t) = 1 := by
    apply unit_of_donor (by omega) (by unfold Raised; omega)
    exact .inr (.inr (.inl (Row314DirectSupport.Donors.gate0 t)))
  refine ⟨by omega, by omega, ?_, p, ?_⟩
  · refine ⟨.inr (.inr ⟨(108087935+67108864*t), by omega, ?_⟩), .inr (by omega)⟩
    rintro (a|b|⟨g,w,e,_⟩)
    · exact (by omega : ¬2^6 ∣ 46+162*((108087935+67108864*t):ℕ)) a
    · exact (by omega : ¬2^7 ∣ 56+216*((108087935+67108864*t):ℕ)) b
    · rw [Nat.add_comm g 11, pow_add, mul_assoc] at e
      omega
  · intro A
    unfold Row314ShieldFloorDiscount.fee Row314InteriorDiscount.fee
    rw [p]
    split <;> first | rfl | decide

#print axioms counterexample
end CollatzConjecture.Row314Unit370Family
