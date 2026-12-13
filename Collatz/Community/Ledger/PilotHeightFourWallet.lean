import Collatz.Community.Ledger.SeparateWalletCriterion
namespace CollatzConjecture.PilotHeightFourWallet
open Function EvenCoverActualParent TriplingNineStackedThree SeparateWalletCriterion
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

/-- The actual 224 price at even-cover scale one on the pilot index phase. -/
theorem price {i : ℕ} (phase : i%4=3) (height : (56+72*i)%32=16) :
    W (244+288*i)=81000*(244+288*i) := by
  have small : ¬2^19 ∣ 56+72*i := by
    intro d
    obtain ⟨z,hz⟩:=(by decide : (32:ℕ) ∣ 2^19).trans d
    omega
  have base : ThreeExtendedSkipRank.W (244+288*i)=81*(244+288*i) := by
    rw [low224 i small,residueRank_224,ite_eq_right (by omega : i%12≠9)]
  have high : ¬((244+288*i)%288=244 ∧ 2^39 ∣ 56+72*((244+288*i)/288)) := by
    rintro ⟨_,d⟩
    obtain ⟨z,hz⟩:=(by decide : (32:ℕ) ∣ 2^39).trans d
    omega
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right high]
  split <;> rw [base] <;> ring

theorem passes_of_receipts {B i L J : ℕ} (row : B=244+288*i)
    (phase : i%4=3) (height : (56+72*i)%32=16) (l : L≤768) (r : J≤768)
    (low : 0<shortcutStep^[L] B ∧ CommonRankParentTail.budget*shortcutStep^[L] B ≤ 81000*B)
    (hi : 0<shortcutStep^[J] (9*B-1) ∧ CommonRankParentTail.budget*shortcutStep^[J] (9*B-1) ≤ 81000*B) :
    arm B B=true ∧ arm B (9*B-1)=true ∧ passes B=true := by
  have fee : W B=81000*B := row ▸ price phase height
  have costEq : cost=CommonRankParentTail.budget := by decide +kernel
  have a : arm B B=true := (arm_iff _ _).mpr ⟨L,l.trans (le_max_left _ _),low.1,by rw [costEq,fee];exact low.2⟩
  have b : arm B (9*B-1)=true := (arm_iff _ _).mpr ⟨J,r.trans (le_max_left _ _),hi.1,by rw [costEq,fee];exact hi.2⟩
  exact ⟨a,b,Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨a,b⟩))⟩
end CollatzConjecture.PilotHeightFourWallet
