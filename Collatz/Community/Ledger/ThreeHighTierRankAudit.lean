import Collatz.Community.Ledger.ThreeCompanionSevenRank
import Collatz.Community.Ledger.ThreeThreshold181817Pay314

namespace CollatzConjecture.ThreeHighTierRankAudit
open TriplingNineStackedThree
open ThreeCompanionSevenRank (Cheap7 W)
open private full prior_below from Collatz.Community.Ledger.ThreeCompanionSevenRank
open private Cheap from Collatz.Community.Ledger.ThreeAllRowsDropRank

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private theorem fullPrice {b : ℕ} (last : ¬Cheap7 b)
    (mid : ¬ThreeDeepShiftRank.Cheap b) (first : ¬Cheap b) :
    W b=2^240*ThreeHeightFourNineRank.W b := by
  rw [full _ last,ThreeDeepShiftRank.full _ mid,ThreeAllRowsDropRank.W,if_neg first]
  rw [show (2:ℕ)^240=ThreeCompanionSevenRank.K*ThreeDeepShiftRank.K*16777216 by decide +kernel]
  simp only [Nat.mul_assoc]

private theorem notCheap303 {i : ℕ} (h : 2^7 ∣ 272+432*i) :
    ¬Cheap7 (91+144*i) ∧ ¬ThreeDeepShiftRank.Cheap (91+144*i) := by
  have val : 3*(91+144*i)-1=272+432*i := by omega
  constructor
  · rintro (⟨bad,_⟩|⟨_,bad,_,_⟩|⟨bad,_,_,_⟩)
    · omega
    · exact bad (val.symm ▸ h)
    · omega
  · rintro (⟨bad,_⟩|⟨_,bad,_,_⟩|⟨bad,_,_,_⟩)
    · omega
    · exact bad (val.symm ▸ h)
    · omega

private theorem notCheap314 {h : ℕ} (own : 2^6 ∣ 46+162*h) :
    ¬Cheap7 (82+288*h) ∧ ¬ThreeDeepShiftRank.Cheap (82+288*h) := by
  have div : (82+288*h)/288=h := by omega
  constructor
  · rintro (⟨bad,_⟩|⟨bad,_,_,_⟩|⟨_,bad,_,_⟩)
    · omega
    · omega
    · exact bad (by simpa only [div] using own)
  · rintro (⟨bad,_⟩|⟨bad,_,_,_⟩|⟨_,bad,_,_⟩)
    · omega
    · omega
    · exact bad (by simpa only [div] using own)

/-- The whole 303 height-17 family receives all three common-rank lifts. -/
theorem price303 {i : ℕ} (h : 2^17 ∣ 272+432*i) :
    W (91+144*i)=2^240*ThreeHeightFourNineRank.W (91+144*i) := by
  have lo := (notCheap303 ((Nat.pow_dvd_pow 2 (by decide : 7≤17)).trans h))
  apply fullPrice lo.1 lo.2
  rintro (⟨bad,_⟩|⟨_,bad,_,_⟩|seed)
  · omega
  · have high : 2^12 ∣ 272+432*i := (Nat.pow_dvd_pow 2 (by decide : 12≤17)).trans h
    exact bad (by simpa only [show 3*(91+144*i)-1=272+432*i by omega] using high)
  · omega

/-- The earlier row-314 low seed has own height two, so it cannot suppress
any of the three lifts on the whole height-16 family. -/
theorem price314 {h : ℕ} (own : 2^16 ∣ 46+162*h) :
    W (82+288*h)=2^240*ThreeHeightFourNineRank.W (82+288*h) := by
  have lo := (notCheap314 ((Nat.pow_dvd_pow 2 (by decide : 6≤16)).trans own))
  apply fullPrice lo.1 lo.2
  rintro (⟨bad,_⟩|⟨bad,_,_,_⟩|seed)
  · omega
  · omega
  · obtain ⟨z,hz⟩ := own
    change 46+162*h=65536*z at hz
    omega

theorem paid303 {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i : ℕ) (h : 2^17 ∣ 272+432*i)
    (below : TriplingAgreementBelowWith W P (91+144*i)) :
    P (91+144*i) ↔ P (9*(91+144*i)-1) := by
  have lo := (notCheap303 ((Nat.pow_dvd_pow 2 (by decide : 7≤17)).trans h)).1
  obtain ⟨n,eq⟩ := h
  exact ThreeDeepShiftRank.q303_from7 inv i 17 n (by decide) eq
    (prior_below (full _ lo) below)

theorem paid314 {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (own : 2^16 ∣ 46+162*h)
    (below : TriplingAgreementBelowWith W P (82+288*h)) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  have lo := (notCheap314 ((Nat.pow_dvd_pow 2 (by decide : 6≤16)).trans own)).1
  obtain ⟨n,eq⟩ := own
  exact ThreeDeepShiftRank.q314_from6 inv h 16 n (by decide) eq
    (prior_below (full _ lo) below)

#print axioms price303
#print axioms price314
#print axioms paid303
#print axioms paid314
end CollatzConjecture.ThreeHighTierRankAudit
