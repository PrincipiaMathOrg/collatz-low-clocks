import Collatz.Community.Ledger.HeightOneSmallWallet
import Collatz.Community.Ledger.HeightOneTwoPortBallot

namespace CollatzConjecture.HeightOnePermanentBallot
open FullHorizonOccupancy HeightOneWalletBallot
open private one_port from Collatz.Community.Ledger.HeightOneTwoPortBallot

def surviving (F b : ℕ) : Prop :=
  (∀ m, prefixPass (gate F) m b = true) ∨
  (∀ m, prefixPass (gate (9*F)) m (9*b-1) = true)

/-- An iterate of size at most 256 has its own finite orbit certificate.
Every larger iterate selected here fits the original unpadded budget. -/
theorem original {P : ℕ → Prop} {F b : ℕ}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (fp : 0 < F) (bp : 0 < b)
    (pay : ∀ x, 0 < x → F*x ≤ b → (P x ↔ P 1)) (escaped : ¬ surviving F b) :
    P b ↔ P (9*b-1) := by
  let G := max b (F*256)
  have bG : b ≤ G := le_max_left _ _
  have floor : F*256 ≤ G := le_max_right _ _
  have paid (x : ℕ) (px : 0 < x) (fit : F*x ≤ G) : P x ↔ P 1 := by
    rcases le_total (F*256) b with h | h
    · exact pay x px (by simpa only [G,max_eq_left h] using fit)
    · have sm : F*x ≤ F*256 := by simpa only [G,max_eq_right h] using fit
      exact HeightOneSmallWallet.label inv x px (Nat.le_of_mul_le_mul_left sm fp)
  have lo := one_port inv bp floor (Nat.mul_le_mul_left F bG) paid
    (fun h => escaped (Or.inl h))
  have room : F*(9*b-1) ≤ 9*F*G := calc
    F*(9*b-1) ≤ F*(9*b) := Nat.mul_le_mul_left F (Nat.sub_le _ _)
    _ = 9*F*b := by ring
    _ ≤ 9*F*G := Nat.mul_le_mul_left _ bG
  have hi := one_port inv (by omega : 0 < 9*b-1) floor room paid
    (fun h => escaped (Or.inr h))
  exact lo.trans hi.symm

#print axioms original
end CollatzConjecture.HeightOnePermanentBallot
