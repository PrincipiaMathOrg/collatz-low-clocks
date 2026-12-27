import Collatz.Community.Ledger.PureRawOddCenteredRealize
import Collatz.Community.Ledger.PureRawInversePhase

namespace CollatzConjecture.PureDyadicSafeOddTransfer
open Function TriplingNineStackedThree
open private prefixIdentities from Collatz.Community.Ledger.PureRawOddCenteredBlocks
open private labelIterate from Collatz.Community.Ledger.PureRawInverseComposition
open private rowPriceOne rowPriceSix from Collatz.Community.Ledger.PureRawInversePhase

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private theorem oddResidue (d k C D : ℕ) (branch : d=1245 ∨ d=1181)
    (eq : (2:ℕ)^(15+k)*D=3^(8+k)*C+PureRawOddCenteredBlocks.intercept d k) :
    C%1024=91 ∨ C%1024=667 := by
  have powDvd (j : ℕ) (enough : 10≤j) : 1024∣(2:ℕ)^j :=
    Nat.pow_dvd_pow 2 enough
  have whole : 1024∣3^(8+k)*C+PureRawOddCenteredBlocks.intercept d k := by
    rw [←eq]
    exact (powDvd (15+k) (by omega)).mul_right D
  have shape : 3^(8+k)*C+PureRawOddCenteredBlocks.intercept d k=
      (9*3^k)*(729*C+d)+5*2^(10+k) := by
    unfold PureRawOddCenteredBlocks.intercept
    rw [pow_add (3:ℕ) 8 k]
    norm_num <;> ring
  rw [shape] at whole
  have scaled := Nat.dvd_sub whole ((powDvd (10+k) (by omega)).mul_left 5)
  rw [Nat.add_sub_cancel] at scaled
  have cop : Nat.Coprime 1024 (9*3^k) := Nat.Coprime.mul_right
    (by decide : Nat.Coprime 1024 9) ((by decide : Nat.Coprime 1024 3).pow_right _)
  have residue := (prefixIdentities d C branch (cop.dvd_of_dvd_mul_left scaled)).1
  rcases branch with rfl|rfl
  · exact Or.inl residue
  · exact Or.inr residue

/-- A direct pair of contacts from a donor below one sixty-fourth of the
parent can be refined by either centered odd block. -/
theorem purchases (B D d k H lowParent highParent lowDonor highDonor : ℕ)
    (parentRow : B%576=244) (smallD : 64*D<B)
    (lower : shortcutStep^[lowDonor] D=shortcutStep^[lowParent] B)
    (upper : shortcutStep^[highDonor] (9*D-1)=shortcutStep^[highParent] (9*B-1))
    (branch : d=1245 ∨ d=1181) (positive : 1≤H)
    (slope : H*2^(15+k)≤64*3^(8+k))
    (fit : PureRawOddCenteredBlocks.intercept d k+3^(8+k)≤2^(15+k)*D)
    (phase : Nat.ModEq (9*3^(8+k)) (2^(15+k)*D)
      (PureRawOddCenteredBlocks.intercept d k+3^(8+k))) :
    ∃ C : ℕ, 0<C ∧ C%288=91 ∧ Zero81RankPurchases.Safe C ∧ H*C<B ∧
      shortcutStep^[lowDonor+(15+k)] (9*C-1)=shortcutStep^[lowParent] B ∧
      shortcutStep^[highDonor+(15+k)] C=shortcutStep^[highParent] (9*B-1) ∧
      ∀ {P : ℕ→Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let M : ℕ := 2^(15+k)
  let G : ℕ := 3^(8+k)
  let J := PureRawOddCenteredBlocks.intercept d k
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' fit).1 phase.symm
  have split : M*D-(J+G)=(9*G)*u := hu
  have sum : (M*D-(J+G))+(J+G)=M*D := Nat.sub_add_cancel fit
  rw [split] at sum
  let C : ℕ := 1+9*u
  have eq : M*D=G*C+J := sum.symm.trans (by dsimp [C]; ring)
  have cpos : 0<C := by dsimp [C]; omega
  have jpos : 0<J := by unfold J PureRawOddCenteredBlocks.intercept; positivity
  have scaled : M*(H*C)<M*(64*D) := calc
    _ = (H*M)*C := by ring
    _ ≤ 64*(G*C) := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right C slope
    _ < 64*(G*C+J) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
    _ = _ := by rw [←eq]; ring
  have shrink : H*C<64*D := by
    by_contra h
    exact (not_le_of_gt scaled) (Nat.mul_le_mul_left M (le_of_not_gt h))
  have size : H*C<B := shrink.trans smallD
  have smaller : C<B :=
    (show C≤H*C by simpa only [one_mul] using Nat.mul_le_mul_right C positive).trans_lt size
  have congruence := oddResidue d k C D branch eq
  have safe := PureRawOddCenteredRealize.safeOfResidue congruence
  have c32 : Nat.ModEq 32 C 91 := by
    have h := Nat.mod_mod_of_dvd C (by decide : 32∣1024)
    rcases congruence with base|base <;> rw [base] at h <;> exact h.symm
  have unit : C%9=1 := by
    unfold C
    rw [Nat.add_mul_mod_self_left]
  have c9 : Nat.ModEq 9 C 91 := unit
  have row : C%288=91 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 9)).mp ⟨c32,c9⟩
  obtain ⟨oddUpper,oddLower⟩ := PureRawOddCenteredBlocks.contacts d k C D branch eq
  have low : shortcutStep^[lowDonor+(15+k)] (9*C-1)=shortcutStep^[lowParent] B := by
    rw [iterate_add_apply,oddLower,lower]
  have high : shortcutStep^[highDonor+(15+k)] C=shortcutStep^[highParent] (9*B-1) := by
    rw [iterate_add_apply,oddUpper,upper]
  refine ⟨C,cpos,row,safe,size,low,high,?_⟩
  intro P inv
  have pl : P (9*C-1) ↔ P B := by
    rw [labelIterate inv (lowDonor+(15+k)) (9*C-1),labelIterate inv lowParent B,low]
  have ph : P C ↔ P (9*B-1) := by
    rw [labelIterate inv (highDonor+(15+k)) C,labelIterate inv highParent (9*B-1),high]
  obtain ⟨w1,w6⟩ := PureEvenRow303Price.bothFees C row safe
  constructor
  · intro below
    have fee : EvenCoverActualParent.W C < EvenCoverActualParent.W B := by
      rw [w1,rowPriceOne B parentRow]
      exact Nat.mul_lt_mul_of_pos_left smaller (by decide)
    exact pl.symm.trans ((below C cpos unit fee).symm.trans ph)
  · intro below
    have fee : ThreeHeightSixRank.W C < ThreeHeightSixRank.W B := by
      rw [w6,rowPriceSix B parentRow]
      calc
        81*C ≤ 4617*C := Nat.mul_le_mul_right _ (by decide)
        _ < 4617*B := Nat.mul_lt_mul_of_pos_left smaller (by decide)
    exact pl.symm.trans ((below C cpos unit fee).symm.trans ph)

#print axioms purchases
end CollatzConjecture.PureDyadicSafeOddTransfer
