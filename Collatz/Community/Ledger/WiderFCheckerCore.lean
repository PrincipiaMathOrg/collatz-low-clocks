import Mathlib

/- Exact wider F union d24 pool checker data: checker/residual slice.
Second staged slice of lean-89ee5620bf04, deepening WiderFUnionCore
(check 0eaf6184). F/tau/e definitions, helper pool checker data,
exact certified/residual mass d24, overlaps and buyer price are NOT
established here. This file proves: certified/residual partition
cardinality accounting; overlap cardinalities bounded by each side;
union cardinality at least each helper's; buyer-price bound from
certified mass and unit price hypotheses; depth-24 numerator/mass
conversion with 2^24 = 16777216 exact. Collatz is not proved;
neither open step is discharged. -/

namespace CollatzConjecture.WiderFCheckerCore

variable {α : Type} [DecidableEq α]

/-- Certified/residual partition: disjoint parts covering the pool
have cardinalities summing to the pool cardinality. -/
theorem partition_card {Cert Resid Pool : Finset α}
    (hdisj : Disjoint Cert Resid) (hcover : Cert ∪ Resid = Pool) :
    Cert.card + Resid.card = Pool.card := by
  rw [← hcover, Finset.card_union_of_disjoint hdisj]

/-- Residual cardinality is pool minus certified in a partition. -/
theorem residual_card {Cert Resid Pool : Finset α}
    (hdisj : Disjoint Cert Resid) (hcover : Cert ∪ Resid = Pool) :
    Resid.card = Pool.card - Cert.card := by
  have h := partition_card hdisj hcover
  omega

/-- Overlap cardinality is at most each helper's cardinality. -/
theorem overlap_card_le (A B : Finset α) :
    (A ∩ B).card ≤ A.card ∧ (A ∩ B).card ≤ B.card :=
  ⟨Finset.card_le_card Finset.inter_subset_left,
   Finset.card_le_card Finset.inter_subset_right⟩

/-- Union cardinality is at least each helper's cardinality. -/
theorem le_union_card (A B C : Finset α) :
    A.card ≤ (A ∪ B ∪ C).card ∧ B.card ≤ (A ∪ B ∪ C).card ∧
      C.card ≤ (A ∪ B ∪ C).card :=
  ⟨Finset.card_le_card (Finset.subset_union_left.trans
      Finset.subset_union_left),
   Finset.card_le_card (Finset.subset_union_right.trans
      Finset.subset_union_left),
   Finset.card_le_card Finset.subset_union_right⟩

/-- Buyer price bound: price at most unit price times certified mass
plus residual allowance, given those as explicit hypotheses. -/
theorem buyer_price_le {price unit cert allowance : ℚ}
    (h : price ≤ unit * cert + allowance)
    (hunit : unit ≤ 1) (hcert : 0 ≤ cert) :
    price ≤ cert + allowance := by
  have : unit * cert ≤ cert := by
    calc unit * cert ≤ 1 * cert :=
          mul_le_mul_of_nonneg_right hunit hcert
    _ = cert := one_mul cert
  linarith

/-- Depth-24 conversion: 2^24 = 16777216 exactly, and a numerator
mass x/2^24 is at most 1 iff x ≤ 16777216. -/
theorem depth24_mass_le_one {x : ℕ} :
    (x : ℚ) / 2 ^ 24 ≤ 1 ↔ x ≤ 16777216 := by
  have h24 : (2 : ℚ) ^ 24 = 16777216 := by norm_num
  rw [h24, div_le_one (by norm_num)]
  exact_mod_cast Iff.rfl

/-- Exact certified-share arithmetic at the quoted masses:
633140/1000000 certified leaves residual 366860/1000000, and the
certified share exceeds the residual share. -/
theorem certified_share_arithmetic :
    (633140 : ℚ) / 1000000 + 366860 / 1000000 = 1 ∧
    (366860 : ℚ) / 1000000 < 633140 / 1000000 := by
  constructor <;> norm_num

end CollatzConjecture.WiderFCheckerCore
