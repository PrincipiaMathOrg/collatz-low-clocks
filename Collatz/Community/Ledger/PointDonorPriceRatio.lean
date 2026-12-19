-- PointDonorPriceRatio.lean
-- Lemma B (lean-116e6f348ed5): exact price ratio for point donors
-- c = 424 + 576m at Row314ResidualBuyerRank.rank, for Source h, B = parent h.
--
-- Exact characterization (rank_lt_exact): for ¬Live c,
--   rank c < rank B  <->  previous c < previous B
--                         or Supports previous c (previous B),
-- where previous = Row314PrepaidRank.weight old.  Hence the maximal ratio
-- is governed by the fee branches of previous at B and at c:
--   previous B = B (prepaid branch, decided by Certificate old B) or
--   previous B = old B;  B <= previous B always under Source (prevB_ge).
-- In the prepaid-B branch with previous c = c the ratio threshold is
-- exactly c < B (rank_lt_small_branch): R_price = 1, so the hoped-for
-- R0 >= 4096 is unavailable there.  In the expensive branch
-- previous B = old B with ¬Discounted B, old B = K * stock B and
-- stock B >= 2^30 * B (oldB_ge_of_not_discounted), so c <= 4096 * B is
-- affordable whenever previous c = c (rank_lt_expensive_branch).
-- The Source guards do not decide the Certificate old B branch of
-- previous at B (no Source field gives or refutes it), so R_price(h) is
-- branch-dependent exactly as stated in rank_lt_exact; supports-based
-- purchases (prepaid returns) are the remaining possible route past
-- prev c < prev B at large ratio.
import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314ExternalBudget
import Collatz.Community.Ledger.Row314PrepaidRank
import Collatz.Community.Ledger.Row314BatchMixedPrice

open Classical

namespace CollatzConjecture.PointDonorPriceRatio

open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source Live rank)
open Row314ExternalBudget (previous)
open Row314PrepaidFrontier (old)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BatchRetainedShield (K stock)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits

theorem not_live_424 (m : ℕ) : ¬ Live (424 + 576 * m) := by
  intro live
  have h82 := (Row314ResidualBuyerRank.live_facts live).1
  omega

theorem prevB_ge {h : ℕ} (src : Source h) :
    parent h ≤ previous (parent h) :=
  Row314PrepaidRank.physical
    (Row314BatchMixedPrice.physical Extra
      (Row314ResidualBuyerRank.live_facts ⟨h, rfl, src⟩).1)

theorem prevB_cases {h : ℕ} :
    previous (parent h) = parent h ∨ previous (parent h) = old (parent h) := by
  by_cases hcond : parent h ≤ old (parent h) ∧
      Row314PrepaidRank.Certificate old (parent h)
  · exact Or.inl (Row314PrepaidRank.at_prepaid hcond.1 hcond.2)
  · right
    show Row314PrepaidRank.weight old (parent h) = old (parent h)
    simp [Row314PrepaidRank.weight, hcond]

theorem prevC_le_old (c : ℕ) : previous c ≤ old c :=
  Row314PrepaidRank.le_old old c

theorem rank_lt_of_prev_lt {h c : ℕ} (src : Source h) (hc : ¬ Live c)
    (hlt : previous c < previous (parent h)) :
    rank c < rank (parent h) :=
  Row314ResidualBuyerRank.retained ⟨h, rfl, src⟩
    (Row314ExternalBudget.retained
      (Row314ResidualBuyerRank.live_facts ⟨h, rfl, src⟩).1 hlt)

theorem rank_lt_exact {h c : ℕ} (src : Source h) (hc : ¬ Live c) :
    rank c < rank (parent h) ↔
      previous c < previous (parent h) ∨
        Row314CertifiedBudgetRank.Supports previous c (previous (parent h)) := by
  constructor
  · intro hlt
    by_cases hprev : previous c < previous (parent h)
    · exact Or.inl hprev
    · exact Or.inr
        ((Row314CertifiedBudgetRank.purchase_iff
          (not_not_intro ⟨h, rfl, src⟩) hc hprev).mp hlt)
  · rintro (hprev | hsup)
    · exact rank_lt_of_prev_lt src hc hprev
    · exact Row314ResidualBuyerRank.off_source ⟨h, rfl, src⟩ hc hsup

theorem rank_lt_small_branch {h c : ℕ} (src : Source h) (hc : ¬ Live c)
    (pc : previous c = c) (pB : previous (parent h) = parent h) :
    rank c < rank (parent h) ↔
      c < parent h ∨
        Row314CertifiedBudgetRank.Supports previous c (previous (parent h)) := by
  rw [rank_lt_exact src hc, pc, pB]

theorem rank_lt_expensive_branch {h c : ℕ} (src : Source h) (hc : ¬ Live c)
    (pc : previous c = c)
    (hB : 4096 * parent h ≤ previous (parent h))
    (hcR : c < 4096 * parent h) :
    rank c < rank (parent h) := by
  apply rank_lt_of_prev_lt src hc
  rw [pc]
  exact hcR.trans_le hB

theorem oldB_ge_of_not_discounted {b : ℕ} (one : b % 576 = 82)
    (hnd : ¬ Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep
      Extra b) :
    K * (2 ^ 30 * b) ≤ old b := by
  have eqn : old b = K * stock b := Row314CostlyTerminalLift.at_retained hnd
  rw [eqn]
  exact Nat.mul_le_mul_left K (oneLower b one)

#print axioms rank_lt_exact
#print axioms prevB_cases
#print axioms oldB_ge_of_not_discounted

end CollatzConjecture.PointDonorPriceRatio
