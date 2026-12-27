import Collatz.Community.Ledger.HeightOneWalletBallot

namespace CollatzConjecture.HeightOneTwoPortBallot
open Function FullHorizonOccupancy HeightOneWalletBallot

/-- A buyer below the starting-size cutoff, or a physical arm passing every prefix. -/
def Residual (F b : ℕ) : Prop :=
  b < F*256 ∨ (∀ m, prefixPass (gate F) m b = true) ∨
    (∀ m, prefixPass (gate (9*F)) m (9*b-1) = true)

private theorem positive (y m : ℕ) (py : 0 < y) : 0 < shortcutStep^[m] y := by
  induction m generalizing y with
  | zero => exact py
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    simp only [shortcutStep, Nat.even_iff]
    split <;> omega

private theorem one_port {F b y C : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (py : 0 < y) (big : F*256 ≤ b)
    (room : F*y ≤ C*b) (pay : ∀ x, 0 < x → F*x ≤ b → (P x ↔ P 1))
    (escaped : ¬ ∀ m, prefixPass (gate C) m y = true) : P y ↔ P 1 := by
  classical
  obtain ⟨m,hm⟩ := Classical.not_forall.mp escaped
  have miss : prefixPass (gate C) m y = false := by
    have miss_of_ne (v : Bool) (h : v ≠ true) : v = false := by
      cases v with
      | false => rfl
      | true => exact (h rfl).elim
    exact miss_of_ne _ hm
  obtain ⟨j,_,cash⟩ := purchased F b y C m big room miss
  have line (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (inv x).trans (ih (shortcutStep x))
  exact (line j y).trans (pay _ (positive y j py) cash)

theorem original {P : ℕ → Prop} {F b : ℕ}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (pos : 0 < b)
    (pay : ∀ x, 0 < x → F*x ≤ b → (P x ↔ P 1)) (easy : ¬ Residual F b) :
    P b ↔ P (9*b-1) := by
  have big : F*256 ≤ b := le_of_not_gt (fun h => easy (Or.inl h))
  have lo := one_port inv pos big (le_refl (F*b)) pay (fun h => easy (Or.inr (Or.inl h)))
  have room : F*(9*b-1) ≤ (9*F)*b := calc
    F*(9*b-1) ≤ F*(9*b) := Nat.mul_le_mul_left F (Nat.sub_le _ _)
    _ = (9*F)*b := by ring
  have hi := one_port inv (by omega : 0 < 9*b-1) big room pay (fun h => easy (Or.inr (Or.inr h)))
  exact lo.trans hi.symm

#print axioms original
end CollatzConjecture.HeightOneTwoPortBallot
