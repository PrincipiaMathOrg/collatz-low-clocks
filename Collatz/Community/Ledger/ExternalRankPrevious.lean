import Collatz.Community.Ledger.Row314ResidualBuyerRank

/-! # External rank against the previous fee at phase 82

1. `external_lt_iff`: for `B, c ≡ 82 (mod 576)`,
   `External.rank x = 2 * previous x + 1`, hence
   `External.rank c < External.rank B ↔ previous c < previous B`.
2. `rank_lt_iff`: for a `Live` buyer `B'` and any `c`, the residual buyer rank
   satisfies `rank c < rank B' ↔ previous c < previous B' ∨
   (¬ Live c ∧ Supports previous c (previous B'))`.

Meetings, Live membership and rank links on the s18 classes stay unproved.
-/

namespace CollatzConjecture.ExternalRankPrevious

open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Live rank)

theorem external_lt_iff {B c : ℕ} (hB : B % 576 = 82) (hc : c % 576 = 82) :
    Row314ExternalBudget.rank c < Row314ExternalBudget.rank B ↔ previous c < previous B := by
  rw [Row314ExternalBudget.at_height_one hB, Row314ExternalBudget.at_height_one hc]
  omega

theorem rank_lt_iff {B c : ℕ} (live : Live B) :
    rank c < rank B ↔ previous c < previous B ∨
      (¬ Live c ∧ Row314CertifiedBudgetRank.Supports previous c (previous B)) := by
  have caller : ¬ (fun x => ¬ Live x) B := fun h => h live
  have top : rank B = 2 * previous B + 1 := Row314CertifiedBudgetRank.at_protected caller
  by_cases lt : previous c < previous B
  · have h1 : rank c ≤ 2 * previous c + 1 := Row314CertifiedBudgetRank.ceiling _ _ c
    exact ⟨fun _ => Or.inl lt, fun _ => by rw [top]; omega⟩
  · by_cases hc : Live c
    · have own : rank c = 2 * previous c + 1 :=
        Row314CertifiedBudgetRank.at_protected (M := fun x => ¬ Live x) (fun h => h hc)
      rw [own, top]
      constructor
      · intro h; omega
      · rintro (h | ⟨h, _⟩)
        · exact absurd h lt
        · exact absurd hc h
    · rw [Row314CertifiedBudgetRank.purchase_iff caller hc lt]
      exact ⟨fun s => Or.inr ⟨hc, s⟩, fun h => h.elim (fun h' => absurd h' lt) And.right⟩

end CollatzConjecture.ExternalRankPrevious
