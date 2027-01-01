import Collatz.Community.Ledger.ThreeRow303HeightFive
import Collatz.Community.Ledger.Row303HeightFiveFullCover

/-! # Row 303 height 5 removed entirely

`Row303HeightFiveFullCover.pay` (uimspeedrun) pays every cofactor `B = 523 + 576 k` from
`Cheap7` helpers on rows 224 and 314 of size at most `2^34 B`. At the rank
`ThreeRow303HeightFive.W` such helpers are never raised (they are not on row 303), while every
height-5 caller is raised by `K`, so `new_receipt5` prices each helper strictly below the caller.
Hence the whole of row 303 height 5 is paid at that rank, and the criterion of
`ThreeRow303HeightFive` holds with the row-303 clause at `¬ 2^5 ∣ 272 + 432 i`.
-/

namespace CollatzConjecture.ThreeRow303HeightFiveComplete

open TriplingNineStackedThree
open ThreeHeightFourNineRank (Nine)
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates (Height6)
open private new_receipt5 from Collatz.Community.Ledger.ThreeRow303HeightFive

/-- Every cofactor of row 303 height 5 is paid at `ThreeRow303HeightFive.W`. -/
theorem height5_all {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith ThreeRow303HeightFive.W P (523+576*k)) :
    P (523+576*k) ↔ P (9*(523+576*k)-1) :=
  Row303HeightFiveFullCover.pay inv k (fun c cheap row pos unit size => by
    have r : c%288=244 ∨ c%288=82 := row
    exact below c pos unit (new_receipt5 (Or.inr (Or.inl (by omega))) (by omega) (by omega)
      cheap (fun h => by have := h.1; omega) (by omega) size))

/-- The current criterion with all of row 303 height 5 removed: row 303 keeps height 4 only
(off the mark and `Nine`). -/
theorem residue_agreement_iff_remaining {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    ((∀ k, ¬2^8∣56+72*k →
      TriplingAgreementBelowWith ThreeRow303HeightFive.W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
    (∀ i, ¬2^5∣272+432*i → i%576≠76 → ¬Nine (91+144*i) →
      TriplingAgreementBelowWith ThreeRow303HeightFive.W P (91+144*i) →
      (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
    (∀ h, ¬ (2^6∣46+162*h ∨ 2^7∣56+216*h ∨
      ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
      TriplingAgreementBelowWith ThreeRow303HeightFive.W P (82+288*h) →
      (P (82+288*h) ↔ P (9*(82+288*h)-1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
      fun i _ _ _ _ => all _ (by omega) (by omega),
      fun h _ _ => all _ (by omega) (by omega)⟩
  · rintro ⟨row224, row303, row314⟩
    apply (ThreeRow303HeightFive.residue_agreement_iff_remaining inv).mpr
    refine ⟨row224, fun i h6 mark nine _ below => ?_, row314⟩
    by_cases five : 2^5∣272+432*i
    · have h32 : 32∣272+432*i := by simpa using five
      have h64 : ¬64∣272+432*i := by simpa using h6
      have hb : 91+144*i=523+576*(i/4) := by omega
      rw [hb] at below ⊢
      exact height5_all inv _ below
    · exact row303 i five mark nine below

#print axioms height5_all
#print axioms residue_agreement_iff_remaining

end CollatzConjecture.ThreeRow303HeightFiveComplete
