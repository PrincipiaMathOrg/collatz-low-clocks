import Collatz.Community.Ledger.WalletClockAlternatives
import Collatz.Community.Ledger.WalletChartFullOriginal
namespace CollatzConjecture.WalletClockOriginalChoices
open WalletChartNaturalPrice (Match W)
open WalletChartAllMembers (Funded)
open WalletCriticalSampleCheck (axis)
open WalletCriticalBookPrices (idx)
open WalletCriticalBookTransfer (Licensed)
open Row314PrepaidFrontier (old)
open Row314PaidCrossed (PaidCrossed)
open WalletLadderWords (C)

theorem two {z R g b₁ j₁ h₁ k₁ u₁ b₂ j₂ h₂ k₂ u₂} (lic:Licensed z R)
    (p₁:Match z b₁ R j₁ h₁ k₁ (u₁:ℕ)) (f₁:Funded z b₁ j₁ h₁ k₁ g)
    (p₂:Match z b₂ R j₂ h₂ k₂ (u₂:ℕ)) (f₂:Funded z b₂ j₂ h₂ k₂ g)
    (lt:j₁<j₂) (gap:j₂-j₁<630138897):
    (2^g*old (C u₁)<old (axis z R) ∨ 2^g*old (C u₂)<old (axis z R)) ∧
      PaidCrossed old (idx z R):=by
  rcases WalletClockAlternatives.two p₁ f₁ p₂ f₂ lt gap with lo|hi
  · have pay:=WalletChartFullOriginal.full p₁ f₁ lic (fun d _ eq=>by simp only [Int.toNat_natCast] at eq;omega)
    exact ⟨Or.inl pay.1,pay.2⟩
  · have pay:=WalletChartFullOriginal.full p₂ f₂ lic (fun d _ eq=>by simp only [Int.toNat_natCast] at eq;omega)
    exact ⟨Or.inr pay.1,pay.2⟩

#print axioms two
end CollatzConjecture.WalletClockOriginalChoices
