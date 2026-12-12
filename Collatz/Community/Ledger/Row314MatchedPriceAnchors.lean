import Collatz.Community.Ledger.Row314OppositeAnchorNonMergers

namespace CollatzConjecture.Row314MatchedPriceAnchors

open Row314CommonRank (parent Paid Guard)
open Row314OppositeAnchorPayments
open Row314TwoFamilyIndependentFootprints (Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open OriginalPaidRayResidual (Merged)
open private not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual

set_option exponentiation.threshold 2048
set_option maxRecDepth 20000

abbrev one (t : ℕ) := ownOneSource (3^5*t)
abbrev five (t : ℕ) := compFiveSource (3^13*t)

private theorem guard_of {h : ℕ} (lo : ¬64 ∣ 46+162*h) (hi : ¬128 ∣ 56+216*h)
    (rem : (3*parent h)%256 ≠ 278%256) : Guard h := by
  rintro (a|b|⟨g,w,hw,_⟩)
  · exact lo a
  · exact hi b
  · have div : 256 ∣ 4^(g+11) := (show 4^4 ∣ 4^(g+11) from pow_dvd_pow 4 (by omega))
    obtain ⟨k,hk⟩ := div
    change 3*parent h = 278+4^(g+11)*w at hw
    rw [hk,Nat.mul_assoc] at hw
    exact rem (by rw [hw,Nat.add_mul_mod_self_left])

theorem one_guard (t : ℕ) : Guard (one t) := by
  apply guard_of <;> simp only [one,ownOneSource,parent] <;> omega

theorem five_guard (t : ℕ) : Guard (five t) := by
  apply guard_of <;> simp only [five,compFiveSource,parent] <;> omega

theorem one_cuts (t : ℕ) : one t % 32768 ≠ 20871 ∧ ¬Row314CompSixCuts.Six (one t) := by
  constructor
  · unfold one ownOneSource; omega
  · rintro ⟨k,h|h|h|h|h|h⟩ <;> simp only [one,ownOneSource] at h <;> omega

theorem five_cuts (t : ℕ) : five t % 32768 ≠ 20871 ∧ ¬Row314CompSixCuts.Six (five t) := by
  constructor
  · unfold five compFiveSource; omega
  · rintro ⟨k,h|h|h|h|h|h⟩ <;> simp only [five,compFiveSource] at h <;> omega

theorem one_shield (t : ℕ) : Shield (parent (one t)) := by
  have eq : parent (one t) = 169400530+143327232*(37+2^89*t) := by
    unfold one ownOneSource parent; omega
  rw [eq]
  exact Row314CarrySixShield.direct (.ray0 _)

private theorem five_address (t : ℕ) : parent (five t) =
    Row314IndependentUnitFloor.receiver (1622+2^150*t) := by
  simp only [five,compFiveSource,Row314IndependentUnitFloor.receiver,
    Row314IndependentUnitFloor.receiverIndex,Row314IndependentUnitFloor.s,parent]; omega

theorem five_floor (t : ℕ) : Row314StratifiedPrice.Floor LowDonors (parent (five t)) := by
  rw [five_address]; exact Row314IndependentUnitFloor.floor _

theorem five_kept (t : ℕ) (E : ℕ → Prop) : Row314StratifiedPrice.Keep LowDonors Donors (parent (five t)) ∧
    ¬Row314MiddleRaise.Promoted E (parent (five t)) := by
  refine ⟨?_,fun promoted => promoted.2.2.2.1 (five_floor t)⟩
  rw [five_address]; exact Row314IndependentUnitFloor.keep _

theorem one_prices (E : ℕ → Prop) (L t : ℕ) :
    Row314MiddleRaise.weight E L (parent (one t)) = 2^30*parent (one t) ∧
    Row314MiddleRaise.weight E L (parent (ownOneReceiver (3^5*t))) = 2^30*parent (ownOneReceiver (3^5*t)) := by
  have eq : one t = ownOneReceiver (2^10*t) := by unfold one ownOneSource ownOneReceiver; omega
  rw [eq]; exact ⟨ownOne_receiver_weight E L _,ownOne_receiver_weight E L _⟩

theorem five_prices (E : ℕ → Prop) (L t : ℕ) :
    Row314MiddleRaise.weight E L (parent (five t)) = parent (five t) ∧
    Row314MiddleRaise.weight E L (parent (compFiveReceiver (3^13*t))) = parent (compFiveReceiver (3^13*t)) := by
  have eq : five t = compFiveReceiver (2^26*t) := by unfold five compFiveSource compFiveReceiver; omega
  rw [eq]; exact ⟨compFive_receiver_weight E L _,compFive_receiver_weight E L _⟩

/-- A guarded Shield caller and a guarded Kept Floor caller pay using the same fee as their
respective helpers, even though neither caller's own arms ever meet at equal clocks. -/
theorem opposite_pair (E : ℕ → Prop) (L : ℕ) :
    (Paid (Row314MiddleRaise.weight E L) (one 1) ∧ ¬Merged (parent (one 1))) ∧
    (Paid (Row314MiddleRaise.weight E L) (five 1) ∧ ¬Merged (parent (five 1))) := by
  refine ⟨⟨ownOne_positive_paid E L (by decide : 0<3^5*1),?_⟩,
    ⟨compFive_positive_paid E L (by decide : 0<3^13*1),?_⟩⟩
  · apply not_merged_of_phases (s := 594); exact Or.inl (by decide +kernel)
  · apply not_merged_of_phases (s := 996); exact Or.inl (by decide +kernel)

#print axioms one_guard
#print axioms five_kept
#print axioms one_prices
#print axioms five_prices
#print axioms opposite_pair
end CollatzConjecture.Row314MatchedPriceAnchors
