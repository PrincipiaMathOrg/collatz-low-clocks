import Collatz.Community.Ledger.Row314BatchPointed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic

/- Private arithmetic and stock floors keep every helper at the original buyer.
   The only public declaration is the actual Batch cardinality bound below. -/

namespace CollatzConjecture.FixedBuyerCardinality

private abbrev Own (c : ℕ) : Prop := c % 576 = 82 ∧ c % 147456 ≠ 65170
private def ownBelow (N : ℕ) : Finset ℕ := (Finset.range N).filter Own
private def unitBelow (N : ℕ) : Finset ℕ := (Finset.range N).filter (fun c => c % 9 = 1)
private def ownCount (N : ℕ) : ℕ := (N+493)/576 - (N+82285)/147456
private def ceilCut (rate N : ℕ) : ℕ := (N+rate-1)/rate
private def envelope (N T : ℕ) : Finset ℕ := ownBelow N ∪ (unitBelow T \ ownBelow T)

private theorem base_card (N : ℕ) :
    ((Finset.range N).filter (fun c => c % 576 = 82)).card = (N+493)/576 := by
  have bij : (Finset.range ((N+493)/576)).card =
      ((Finset.range N).filter (fun c => c % 576 = 82)).card := by
    apply Finset.card_bij (fun k _ => 82+576*k)
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro a ha b hb eq
      omega
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_range] at hc
      refine ⟨c/576, ?_, ?_⟩
      · apply Finset.mem_range.mpr
        omega
      · omega
  simpa only [Finset.card_range] using bij.symm

private theorem excluded_card (N : ℕ) :
    ((Finset.range N).filter (fun c => c % 147456 = 65170)).card =
      (N+82285)/147456 := by
  have bij : (Finset.range ((N+82285)/147456)).card =
      ((Finset.range N).filter (fun c => c % 147456 = 65170)).card := by
    apply Finset.card_bij (fun k _ => 65170+147456*k)
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro a ha b hb eq
      omega
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_range] at hc
      refine ⟨c/147456, ?_, ?_⟩
      · apply Finset.mem_range.mpr
        omega
      · omega
  simpa only [Finset.card_range] using bij.symm

private theorem unit_card (N : ℕ) : (unitBelow N).card = (N+7)/9 := by
  have bij : (Finset.range ((N+7)/9)).card = (unitBelow N).card := by
    apply Finset.card_bij (fun k _ => 1+9*k)
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [unitBelow, Finset.mem_filter, Finset.mem_range]
      omega
    · intro a ha b hb eq
      omega
    · intro c hc
      simp only [unitBelow, Finset.mem_filter, Finset.mem_range] at hc
      refine ⟨c/9, ?_, ?_⟩
      · apply Finset.mem_range.mpr
        omega
      · omega
  simpa only [Finset.card_range] using bij.symm

private theorem own_card (N : ℕ) : (ownBelow N).card = ownCount N := by
  let good := (Finset.range N).filter (fun c => c % 576 = 82)
  let bad := (Finset.range N).filter (fun c => c % 147456 = 65170)
  have subset : bad ⊆ good := by
    intro c hc
    simp only [bad, Finset.mem_filter, Finset.mem_range] at hc
    simp only [good, Finset.mem_filter, Finset.mem_range]
    omega
  have difference : ownBelow N = good \ bad := by
    ext c
    simp only [ownBelow, Own, good, bad, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_range]
    omega
  rw [difference, Finset.card_sdiff_of_subset subset]
  simp only [good, bad, base_card, excluded_card, ownCount]

private theorem own_subset_unit (N : ℕ) : ownBelow N ⊆ unitBelow N := by
  intro c hc
  simp only [ownBelow, Own, Finset.mem_filter, Finset.mem_range] at hc
  simp only [unitBelow, Finset.mem_filter, Finset.mem_range]
  omega

/-- The two sets are disjoint by residue class, even before any cutoff relation is used. -/
private theorem envelope_card (N T : ℕ) :
    (envelope N T).card = ownCount N + ((T+7)/9 - ownCount T) := by
  have disjoint : Disjoint (ownBelow N) (unitBelow T \ ownBelow T) := by
    apply Finset.disjoint_left.mpr
    intro c hc hd
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hd
    have one := (Finset.mem_filter.mp hc).2
    have small := (Finset.mem_filter.mp hu).1
    exact hn (Finset.mem_filter.mpr ⟨small,one⟩)
  rw [envelope, Finset.card_union_of_disjoint disjoint,
    Finset.card_sdiff_of_subset (own_subset_unit T), own_card, unit_card, own_card]

private theorem ceil_covers (rate N : ℕ) (positive : 0 < rate) :
    N ≤ rate * ceilCut rate N := by
  have remainder := Nat.mod_lt (N+rate-1) positive
  have division := Nat.mod_add_div (N+rate-1) rate
  unfold ceilCut
  omega

private theorem below_ceil {rate N c : ℕ} (positive : 0 < rate)
    (small : rate*c < N) : c < ceilCut rate N := by
  by_contra outside
  have atLeast : ceilCut rate N ≤ c := by omega
  have multiplied := Nat.mul_le_mul_left rate atLeast
  have covers := ceil_covers rate N positive
  omega

/-- A bound on any finite set of distinct admissible helpers at one fixed price N. -/
private theorem distinct_helpers_bound
    (W : ℕ → ℕ) (D : ℕ → Prop) (rate N : ℕ) (positive : 0 < rate)
    (support : ∀ c, D c → Own c)
    (discounted_price : ∀ c, D c → W c = c)
    (undiscounted_floor : ∀ c, 0 < c → c % 9 = 1 → ¬D c → rate*c ≤ W c)
    (helpers : Finset ℕ)
    (eligible : ∀ c ∈ helpers, 0 < c ∧ c % 9 = 1 ∧ W c < N) :
    helpers.card ≤ ownCount N +
      ((ceilCut rate N+7)/9 - ownCount (ceilCut rate N)) := by
  classical
  have subset : helpers ⊆ envelope N (ceilCut rate N) := by
    intro c hc
    obtain ⟨pos,row,cheap⟩ := eligible c hc
    have physical : c < N := by
      by_cases disc : D c
      · simpa only [discounted_price c disc] using cheap
      · have lower := undiscounted_floor c pos row disc
        have rateOne : 1 ≤ rate := positive
        have factor : c ≤ rate*c := by
          simpa only [one_mul] using Nat.mul_le_mul_right c rateOne
        exact lt_of_le_of_lt (factor.trans lower) cheap
    by_cases own : Own c
    · apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr physical,own⟩)
    · have notDisc : ¬D c := fun hit => own (support c hit)
      have small := below_ceil positive (lt_of_le_of_lt
        (undiscounted_floor c pos row notDisc) cheap)
      apply Finset.mem_union.mpr
      apply Or.inr
      apply Finset.mem_sdiff.mpr
      constructor
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,row⟩
      · intro hit
        exact own (Finset.mem_filter.mp hit).2
  exact (Finset.card_le_card subset).trans_eq (envelope_card N (ceilCut rate N))

end CollatzConjecture.FixedBuyerCardinality

namespace CollatzConjecture.FixedBuyerTwoRate
open FixedBuyerCardinality

private theorem own_subset_unit (N : ℕ) : ownBelow N ⊆ unitBelow N := by
  intro c hc
  simp only [ownBelow, Own, Finset.mem_filter, Finset.mem_range] at hc
  simp only [unitBelow, Finset.mem_filter, Finset.mem_range]
  omega

private theorem below_ceil {rate N c : ℕ} (positive : 0 < rate)
    (small : rate*c < N) : c < ceilCut rate N := by
  have remainder := Nat.mod_lt (N+rate-1) positive
  have division := Nat.mod_add_div (N+rate-1) rate
  have covers : N ≤ rate * ceilCut rate N := by
    unfold ceilCut
    omega
  by_contra outside
  have atLeast : ceilCut rate N ≤ c := by omega
  have multiplied := Nat.mul_le_mul_left rate atLeast
  omega

private def fiveBelow (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun c => c % 2304 = 2098)
private def fiveCount (N : ℕ) : ℕ := (N+205)/2304
private def twoEnvelope (N F R : ℕ) : Finset ℕ :=
  (ownBelow N ∪ fiveBelow F) ∪ (unitBelow R \ (ownBelow R ∪ fiveBelow R))

private theorem five_card (N : ℕ) : (fiveBelow N).card = fiveCount N := by
  have bij : (Finset.range ((N+205)/2304)).card = (fiveBelow N).card := by
    apply Finset.card_bij (fun k _ => 2098+2304*k)
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [fiveBelow, Finset.mem_filter, Finset.mem_range]
      omega
    · intro a ha b hb eq
      omega
    · intro c hc
      simp only [fiveBelow, Finset.mem_filter, Finset.mem_range] at hc
      refine ⟨c/2304, ?_, ?_⟩
      · apply Finset.mem_range.mpr
        omega
      · omega
  simpa only [Finset.card_range,fiveCount] using bij.symm

private theorem own_five_disjoint (N T : ℕ) : Disjoint (ownBelow N) (fiveBelow T) := by
  apply Finset.disjoint_left.mpr
  intro c hc hd
  simp only [ownBelow, Own, Finset.mem_filter, Finset.mem_range] at hc
  simp only [fiveBelow, Finset.mem_filter, Finset.mem_range] at hd
  omega

private theorem five_subset_unit (N : ℕ) : fiveBelow N ⊆ unitBelow N := by
  intro c hc
  simp only [fiveBelow, Finset.mem_filter, Finset.mem_range] at hc
  simp only [unitBelow, Finset.mem_filter, Finset.mem_range]
  omega

private theorem two_envelope_card (N F R : ℕ) :
    (twoEnvelope N F R).card = ownCount N + fiveCount F +
      ((R+7)/9 - (ownCount R + fiveCount R)) := by
  have contained : ownBelow R ∪ fiveBelow R ⊆ unitBelow R := by
    intro c hc
    rcases Finset.mem_union.mp hc with own | five
    · exact own_subset_unit R own
    · exact five_subset_unit R five
  have disjoint : Disjoint (ownBelow N ∪ fiveBelow F)
      (unitBelow R \ (ownBelow R ∪ fiveBelow R)) := by
    apply Finset.disjoint_left.mpr
    intro c hc hd
    obtain ⟨unit,outside⟩ := Finset.mem_sdiff.mp hd
    have small := (Finset.mem_filter.mp unit).1
    apply outside
    rcases Finset.mem_union.mp hc with own | five
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨small,(Finset.mem_filter.mp own).2⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨small,(Finset.mem_filter.mp five).2⟩))
  have first_card : (ownBelow N ∪ fiveBelow F).card = ownCount N + fiveCount F := by
    rw [Finset.card_union_of_disjoint (own_five_disjoint N F), own_card, five_card]
  have removed_card : (ownBelow R ∪ fiveBelow R).card = ownCount R + fiveCount R := by
    rw [Finset.card_union_of_disjoint (own_five_disjoint R R), own_card, five_card]
  change ((ownBelow N ∪ fiveBelow F) ∪
      (unitBelow R \ (ownBelow R ∪ fiveBelow R))).card = _
  rw [Finset.card_union_of_disjoint disjoint, first_card,
    Finset.card_sdiff_of_subset contained, unit_card, removed_card]

/-- Three disjoint residue classes, all charged at the same unchanged cutoff N. -/
private theorem distinct_helpers_two_rate
    (W : ℕ → ℕ) (rateFive rateRest N : ℕ)
    (fivePositive : 0 < rateFive) (restPositive : 0 < rateRest)
    (physical_floor : ∀ c, 0 < c → c % 9 = 1 → c ≤ W c)
    (five_floor : ∀ c, 0 < c → c % 2304 = 2098 → rateFive*c ≤ W c)
    (rest_floor : ∀ c, 0 < c → c % 9 = 1 → ¬Own c →
      c % 2304 ≠ 2098 → rateRest*c ≤ W c)
    (helpers : Finset ℕ)
    (eligible : ∀ c ∈ helpers, 0 < c ∧ c % 9 = 1 ∧ W c < N) :
    helpers.card ≤ ownCount N + fiveCount (ceilCut rateFive N) +
      ((ceilCut rateRest N+7)/9 -
        (ownCount (ceilCut rateRest N) + fiveCount (ceilCut rateRest N))) := by
  classical
  have subset : helpers ⊆ twoEnvelope N (ceilCut rateFive N) (ceilCut rateRest N) := by
    intro c hc
    obtain ⟨pos,row,cheap⟩ := eligible c hc
    by_cases own : Own c
    · have small := lt_of_le_of_lt (physical_floor c pos row) cheap
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,own⟩))))
    · by_cases five : c % 2304 = 2098
      · have small := below_ceil fivePositive (lt_of_le_of_lt (five_floor c pos five) cheap)
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,five⟩))))
      · have small := below_ceil restPositive (lt_of_le_of_lt (rest_floor c pos row own five) cheap)
        apply Finset.mem_union.mpr
        apply Or.inr
        apply Finset.mem_sdiff.mpr
        constructor
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small,row⟩
        · intro hit
          rcases Finset.mem_union.mp hit with one | fifth
          · exact own (Finset.mem_filter.mp one).2
          · exact five (Finset.mem_filter.mp fifth).2
  exact (Finset.card_le_card subset).trans_eq
    (two_envelope_card N (ceilCut rateFive N) (ceilCut rateRest N))

end CollatzConjecture.FixedBuyerTwoRate

/- Production adapter to the actual saved Batch rank. The small source-derived
   check is recorded separately; this canonical module has not yet been built. -/
namespace CollatzConjecture.Row314BatchStockFloor
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentPointed (fee)
open Row314FootRank (low high factor)
open private old_floor factor_old from Collatz.Community.Ledger.ThreeLowPairRank
open private off_price cap from Collatz.Community.Ledger.ThreeHeightSixFullRank
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

private noncomputable abbrev stock := Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale

private theorem original_rank_floor (c : ℕ) : c ≤ TriplingNineStackedThree.rank c := by
  have positive (k : ℕ) : 0 < TriplingNineStackedThree.weight k := by
    unfold TriplingNineStackedThree.weight
    split <;> decide
  unfold TriplingNineStackedThree.rank
  split
  · exact Nat.le_mul_of_pos_left _ (positive _)
  · exact (Nat.le_mul_of_pos_left c (by decide : 0<152)).trans
      (Nat.le_mul_of_pos_left _ (positive 5))

private theorem old_rank_floor (c : ℕ) : c ≤ ThreeRow303Closed.weight c := by
  classical
  have fp : 0 < ThreeLowPairRank.factor ThreeRow303Closed.budget c := by
    unfold ThreeLowPairRank.factor
    split_ifs <;> first | exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _) | exact Nat.succ_pos _ | decide
  by_cases bottom : TriplingNineStackedThree.Bottom c
  · exact (old_floor c bottom).trans (Nat.le_mul_of_pos_left _ fp)
  · have nc : ¬ThreeCompanionSevenRank.Cheap7 c := by
      rintro (⟨r,_⟩|⟨r,_,_,_⟩|⟨r,_,_,_⟩)
      · exact bottom (Or.inl r)
      · exact bottom (Or.inr (Or.inl r))
      · exact bottom (Or.inr (Or.inr r))
    change c ≤ ThreeLowPairRank.factor ThreeRow303Closed.budget c * ThreeHeightSixRank.W c
    rw [factor_old _ _ (Or.inl nc),off_price c bottom]
    exact (original_rank_floor c).trans
      ((Nat.le_mul_of_pos_left _ (by decide +kernel : 0<cap)).trans
        (Nat.le_mul_of_pos_left _ (by
          exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))))

private theorem live_choices {c : ℕ} (live : Live c) (row : c%288=82)
    (notFive : c%2304≠2098) :
    c%576=82 ∨ c%4608=946 ∨ Row314OwnThreeFourFive.Raised c := by
  by_cases one : c%576=82
  · exact Or.inl one
  by_cases six : c%4608=946
  · exact Or.inr (Or.inl six)
  by_cases raised : Row314OwnThreeFourFive.Raised c
  · exact Or.inr (Or.inr raised)
  have nr3 : c%2304≠1522 := fun h => raised (Or.inl h)
  have nr4 : c%4608≠370 := fun h => raised (Or.inr (Or.inl h))
  have nr5 : c%9216≠2674 := fun h => raised (Or.inr (Or.inr (Or.inl h)))
  rcases live.1 with ⟨k,eq,_⟩ | ⟨i,eq,_,_,_⟩ | ⟨h,eq,guard⟩
  · omega
  · omega
  · have cases : h%32=25 ∨ h%16=11 := by omega
    rcases cases with own | comp
    · exact (guard (Or.inl (by omega))).elim
    · exact (guard (Or.inr (Or.inl (by omega)))).elim

private theorem six_positive (c : ℕ) : 0<Row314CompSixRank.price c := by
  unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
  split_ifs <;> decide

private theorem fee_nonfive {c : ℕ} (live : Live c) (row : c%288=82)
    (notFive : c%2304≠2098) : 2^30 ≤ fee c := by
  classical
  rcases live_choices live row notFive with one | six | raised
  · unfold Row314TwoFamilyIndependentPointed.fee
    rw [Row314TwoFamilyPrice.off_six _ (by omega)]
    unfold Row314FlexiblePrice.price
    rw [if_pos one]
    split
    · exact le_rfl
    · unfold Row314FootRank.factor
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · have noOne : c%576≠82 := by omega
    have nr : ¬Row314OwnThreeFourFive.Raised c := by
      unfold Row314OwnThreeFourFive.Raised; omega
    unfold fee Row314TwoFamilyPrice.price
    split
    · decide
    · rw [Row314FlexiblePrice.at_not_one _ noOne,
        Row314StratifiedPrice.at_noncomp5 _ notFive]
      simp [Row314FootRank.price,nr,six,Row314FootRank.low,Row314CompSixRank.scale]
  · have noOne : c%576≠82 := by unfold Row314OwnThreeFourFive.Raised at raised; omega
    have noSix : c%4608≠946 := by unfold Row314OwnThreeFourFive.Raised at raised; omega
    unfold Row314TwoFamilyIndependentPointed.fee
    rw [Row314TwoFamilyPrice.off_six _ noSix,Row314FlexiblePrice.at_not_one _ noOne,
      Row314StratifiedPrice.at_noncomp5 _ notFive]
    rw [Row314FootRank.price,if_pos raised]
    exact (show 2^30≤high by decide).trans (Nat.le_mul_of_pos_right _ (six_positive c))

private theorem multiplier_lower : 2^30 ≤ Row314TariffBottom.ceiling high := by decide +kernel
private theorem multiplier_positive : 0<Row314TariffBottom.ceiling high :=
  lt_of_lt_of_le (by decide) multiplier_lower

/-- Actual stock floor, including every off-Live and off-bottom branch. -/
private theorem stock_floor (c : ℕ) : c ≤ stock c := by
  classical
  change c ≤ ThreeRow224Price.W
    (ThreeRow314Price.coefficient ThreeRow224Closed.scale fee (Row314TariffBottom.ceiling high))
    (Row314TariffBottom.ceiling high*ThreeRow224Closed.scale^4) c
  by_cases live : Live c
  · rw [ThreeRow224Price.at_live live]
    apply Nat.le_mul_of_pos_left
    unfold ThreeRow314Price.coefficient
    split
    · exact Row314TwoFamilyPrice.positive _ _ _ _ _ c
    · exact Nat.mul_pos multiplier_positive (Nat.pow_pos (by decide))
  · rw [ThreeRow224Price.W,if_neg live]
    exact (old_rank_floor c).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos multiplier_positive (Nat.pow_pos (by decide))))

/-- Only the companion-five residue can have a stock tariff below2^30. -/
private theorem stock_nonfive (c : ℕ) (notFive : c%2304≠2098) : 2^30*c ≤ stock c := by
  classical
  by_cases live : Live c
  · by_cases row : c%288=82
    · rw [show stock c=fee c*c from ThreeRow314Price.at_open314 live row]
      exact Nat.mul_le_mul_right c (fee_nonfive live row notFive)
    · change _ ≤ ThreeRow224Price.W
        (ThreeRow314Price.coefficient ThreeRow224Closed.scale fee (Row314TariffBottom.ceiling high))
        (Row314TariffBottom.ceiling high*ThreeRow224Closed.scale^4) c
      rw [ThreeRow224Price.at_live live]
      simp only [ThreeRow314Price.coefficient,if_neg row]
      exact Nat.mul_le_mul_right c (multiplier_lower.trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
  · change _ ≤ ThreeRow224Price.W
      (ThreeRow314Price.coefficient ThreeRow224Closed.scale fee (Row314TariffBottom.ceiling high))
      (Row314TariffBottom.ceiling high*ThreeRow224Closed.scale^4) c
    rw [ThreeRow224Price.W,if_neg live]
    exact Nat.mul_le_mul
      (multiplier_lower.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))) (old_rank_floor c)

/-- The strict65170mod147456 exclusion is retained, not weakened to a single residue. -/
private theorem discounted_ownone {c : ℕ} (hit : Row314BatchPointed.Discounted c) :
    c%576=82 ∧ c%147456≠65170 := hit.1

private theorem weight_floor (c : ℕ) : c ≤ Row314BatchPointed.weight c := by
  classical
  unfold Row314BatchPointed.weight Row314CostedPointed.weight
  by_cases hit : Row314BatchPointed.Discounted c
  · exact (Row314CostlyTerminalLift.at_discount hit).ge
  · rw [Row314CostlyTerminalLift.at_retained hit]
    exact (stock_floor c).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem retained_floor (c : ℕ) (outside : ¬Row314OwnTwoLift.OwnOne c) :
    Row314CostedPointed.K*c ≤ Row314BatchPointed.weight c := by
  classical
  unfold Row314BatchPointed.weight Row314CostedPointed.weight
  have nd : ¬Row314BatchPointed.Discounted c := fun h => outside h.1
  rw [Row314CostlyTerminalLift.at_retained nd]
  exact Nat.mul_le_mul_left _ (stock_floor c)

private theorem retained_nonfive (c : ℕ) (outside : ¬Row314OwnTwoLift.OwnOne c)
    (notFive : c%2304≠2098) : Row314CostedPointed.K*2^30*c ≤ Row314BatchPointed.weight c := by
  classical
  unfold Row314BatchPointed.weight Row314CostedPointed.weight
  have nd : ¬Row314BatchPointed.Discounted c := fun h => outside h.1
  rw [Row314CostlyTerminalLift.at_retained nd,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (stock_nonfive c notFive)

end CollatzConjecture.Row314BatchStockFloor

namespace CollatzConjecture.Row314BatchHelperCardinality

/-- Bound distinct admissible helper addresses at the unchanged original Batch buyer. -/
theorem distinct_helpers_bound (b : ℕ) (helpers : Finset ℕ)
    (eligible : ∀ c ∈ helpers, 0 < c ∧ c % 9 = 1 ∧
      Row314BatchPointed.weight c < Row314BatchPointed.weight b) :
    let N := Row314BatchPointed.weight b
    let TF := (N + Row314CostedPointed.K - 1) / Row314CostedPointed.K
    let TR := (N + Row314CostedPointed.K * 2^30 - 1) /
      (Row314CostedPointed.K * 2^30)
    helpers.card ≤ ((N+493)/576 - (N+82285)/147456) + (TF+205)/2304 +
      ((TR+7)/9 - (((TR+493)/576 - (TR+82285)/147456) + (TR+205)/2304)) := by
  dsimp only
  have kp : 0 < Row314CostedPointed.K := Nat.succ_pos _
  have rp : 0 < Row314CostedPointed.K * 2^30 :=
    Nat.mul_pos kp (by decide)
  have five : ∀ c, 0 < c → c % 2304 = 2098 →
      Row314CostedPointed.K*c ≤ Row314BatchPointed.weight c := by
    intro c _ phase
    apply Row314BatchStockFloor.retained_floor c
    intro one
    change c % 576 = 82 ∧ c % 147456 ≠ 65170 at one
    omega
  have rest : ∀ c, 0 < c → c % 9 = 1 → ¬FixedBuyerCardinality.Own c →
      c % 2304 ≠ 2098 → Row314CostedPointed.K*2^30*c ≤ Row314BatchPointed.weight c := by
    intro c _ _ outside notFive
    exact Row314BatchStockFloor.retained_nonfive c outside notFive
  simpa only [FixedBuyerCardinality.ownCount, FixedBuyerTwoRate.fiveCount,
    FixedBuyerCardinality.ceilCut] using
    FixedBuyerTwoRate.distinct_helpers_two_rate Row314BatchPointed.weight
      Row314CostedPointed.K (Row314CostedPointed.K*2^30) (Row314BatchPointed.weight b)
      kp rp (fun c _ _ => Row314BatchStockFloor.weight_floor c) five rest helpers eligible

#print axioms distinct_helpers_bound
end CollatzConjecture.Row314BatchHelperCardinality
