import Collatz.Community.Ledger.Row314GradedTransport

namespace CollatzConjecture.Row314GradedPaid
open ThreeRow224Price (Live)
open Row314CommonRank (Paid parent)
open Row314StratifiedPrice (gradeCharge highCharge)
set_option exponentiation.threshold 2048

/-- Only ordinary live companion-five helpers can gain rank when graded
support is removed. Their old fee is precisely the graded fee. -/
theorem changes {S A X Y : ℕ → Prop} (G : ℕ → ℕ) (L : ℕ) (sub : ∀ b, Y b → X b) (b : ℕ) :
    Row314FlexiblePrice.weight S A Y G L b=Row314FlexiblePrice.weight S A X G L b ∨
    (Live b ∧ b%2304=2098 ∧ Row314FlexiblePrice.weight S A X G L b=gradeCharge*b ∧
      Row314FlexiblePrice.weight S A Y G L b=highCharge*b) := by
  classical
  by_cases live : Live b ∧ b%288=82
  · simp only [Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 live.1 live.2]
    by_cases five : b%2304=2098
    · have of1 : b%576≠82 := by omega
      rw [Row314FlexiblePrice.at_not_one G of1,Row314FlexiblePrice.at_not_one G of1]
      rcases Row314GradedTransport.price_dichotomy (A:=A) G sub b with e|⟨old,new⟩
      · exact Or.inl (by rw [e])
      exact Or.inr ⟨live.1,five,by rw [old],by rw [new]⟩
    by_cases one : b%576=82
    · exact Or.inl (by simp [Row314FlexiblePrice.price,one])
    rw [Row314FlexiblePrice.at_not_one G one,Row314FlexiblePrice.at_not_one G one,
      Row314StratifiedPrice.at_noncomp5 G five,Row314StratifiedPrice.at_noncomp5 G five]
    exact Or.inl rfl
  exact Or.inl (by simp [Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_protected live])

/-- Pay all old rank-sensitive witnesses below the minimum possible
old rank of a repriced helper, regardless of how the graded class was selected. -/
theorem paid_before_first {S A X Y : ℕ → Prop} (G : ℕ → ℕ) (L : ℕ)
    (sub : ∀ b, Y b → X b) {h : ℕ} (small : Row314FlexiblePrice.weight S A X G L (parent h) ≤ gradeCharge*2098)
    (paid : Paid (Row314FlexiblePrice.weight S A X G L) h) : Paid (Row314FlexiblePrice.weight S A Y G L) h := by
  apply Row314GradedTransport.paid_of_order _ paid
  intro c lt
  have src : Row314FlexiblePrice.weight S A X G L (parent h) ≤ Row314FlexiblePrice.weight S A Y G L (parent h) := by
    rcases changes (S:=S) (A:=A) G L sub (parent h) with e|⟨_,_,old,new⟩
    · exact e.ge
    rw [old,new]
    exact Nat.mul_le_mul_right _ (by decide : gradeCharge≤highCharge)
  rcases changes (S:=S) (A:=A) G L sub c with eq|⟨_,hit,old,_⟩
  · rw [eq]; exact lt.trans_le src
  have lower : 2098≤c := hit ▸ Nat.mod_le c 2304
  rw [old] at lt
  exact (not_lt_of_ge (small.trans (Nat.mul_le_mul_left _ lower)) lt).elim

#print axioms paid_before_first
end CollatzConjecture.Row314GradedPaid
