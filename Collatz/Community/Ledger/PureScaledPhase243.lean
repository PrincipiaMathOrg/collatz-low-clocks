import Collatz.Community.Ledger.PureScaledPhaseRefinement
import Collatz.Community.Ledger.PureScaledPhase243Data

namespace CollatzConjecture.PureScaledPhase243
open TriplingNineStackedThree
open PureScaledPhaseBook (Seed raw)
open PureScaledPhase243Data (Valid)
open private fromRaw from Collatz.Community.Ledger.PureScaledPhaseBook

theorem controlled (s r : ℕ) (hr : r<243) :
    PureScaledPhaseRefinement.Controlled s 5 r := by
  obtain ⟨w,label,good,emin,emax,omax,bmax,rate,amp,centre⟩ := PureScaledPhase243Data.existsSeed r hr
  rw [←label]
  exact PureScaledPhaseRefinement.controlled s 5 w good
    ⟨emax,omax,bmax,rate,amp⟩ centre emin (by decide)

theorem bounded (M r N : ℕ) (pos : 0<M) (hr : r<243) :
    ∃ t, N≤t ∧ t<N+2*(3^133*(2*M)^123) ∧ t ≡ r [MOD 243] ∧
      PureVariableOddPayment.SmallReceipt M t :=
  PureScaledPhaseRefinement.bounded M 5 r N pos (fun s => controlled s r hr)

def covered (b : ℕ) : Prop :=
  ∃ r<243, ∃ w : Seed, Valid r w ∧ ∃ h t n : ℕ, 16≤h ∧
    b=(2:ℕ)^(812+66*t)-12 ∧ raw w h t n

theorem pay {b : ℕ} {P : ℕ→Prop} (hit : covered b)
    (inv : ∀ j,P j ↔ P (shortcutStep j))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P b) :
    P b ↔ P (9*b-1) := by
  obtain ⟨r,_,w,valid,h,t,n,h₁,rfl,cert⟩ := hit
  obtain ⟨_,_,_,bill⟩ := fromRaw w h t n valid.2.1 h₁ cert
  exact (bill inv).2 below

theorem criterion {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k, ¬2^8 ∣ 56 + 72 * k → ¬HeightThreeResidualRank.covered k →
        ¬PureCurrentResidualRank.covered k → ¬PureGradeBookAffordability.BookRow (244 + 288 * k) →
        ¬PureVariableOddResidual.covered (244 + 288 * k) →
        ¬PureOddPhaseBook.covered (244 + 288 * k) →
        ¬PureScaledPhaseBounds.covered (244 + 288 * k) →
        ¬covered (244 + 288 * k) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
    (∀ i, ¬2^6 ∣ 272 + 432 * i → i % 576 ≠ 76 →
        ¬ThreeHeightFourNineRank.Nine (91 + 144 * i) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
    (∀ h, ¬ (2^6 ∣ 46 + 162 * h ∨ 2^7 ∣ 56 + 216 * h ∨
        ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧
          (3 ^ (g + 8) * w) % 32 = 19) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  rw [PureScaledPhaseBounds.criterion inv]
  constructor
  · rintro ⟨row,rest⟩
    exact ⟨fun k a b c d e f g _ below => row k a b c d e f g below,rest⟩
  · rintro ⟨row,rest⟩
    refine ⟨?_,rest⟩
    intro k a b c d e f g below
    by_cases hit : covered (244+288*k)
    · exact pay hit inv below
    · exact row k a b c d e f g hit below


#print axioms criterion


#print axioms bounded
end CollatzConjecture.PureScaledPhase243
