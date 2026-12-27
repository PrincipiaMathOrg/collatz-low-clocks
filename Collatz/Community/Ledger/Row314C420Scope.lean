import Collatz.Community.Ledger.Row314GradedTransport

namespace CollatzConjecture.Row314C420Scope
open Row314CommonRank (parent Paid)
open ThreeRow224Price (Live)
open Row314StratifiedPrice (Keep gradeCharge highCharge)
set_option exponentiation.threshold 2048

abbrev Trim (X : ℕ → Prop) (b : ℕ) := X b ∧ b%1990656≠969778

theorem keep_off {A X : ℕ → Prop} {b : ℕ} (off : b%1990656≠969778) (hit : Keep A X b) : Keep A (Trim X) b := by
  have base {c : ℕ} (separate : c%1990656≠969778)
      (old : Row314JointPrice.Base (Row314StratifiedPrice.Extra A X) c) :
      Row314JointPrice.Base (Row314StratifiedPrice.Extra A (Trim X)) c := by
    rcases old with foot|floor|x
    · exact Or.inl foot
    · exact Or.inr (Or.inl floor)
    · exact Or.inr (Or.inr ⟨x,separate⟩)
  rcases hit with here|old226|⟨t,e,old4775⟩
  · exact Or.inl (base off here)
  · exact Or.inr (Or.inl old226)
  · exact Or.inr (Or.inr ⟨t,e,base (by unfold Row314JointPrice.parent; omega) old4775⟩)

theorem same_price_off {S A X : ℕ → Prop} (G : ℕ → ℕ) {b : ℕ} (off : b%1990656≠969778) :
    Row314FlexiblePrice.price S A (Trim X) G b=Row314FlexiblePrice.price S A X G b := by
  classical
  have eq : Keep A (Trim X) b ↔ Keep A X b := ⟨Row314GradedTransport.keep_mono (fun _ h => h.1),keep_off off⟩
  simp only [Row314FlexiblePrice.price,Row314StratifiedPrice.price,eq]

theorem alternatives {S A X : ℕ → Prop} (G : ℕ → ℕ) (L : ℕ) (b : ℕ) :
    Row314FlexiblePrice.weight S A (Trim X) G L b=Row314FlexiblePrice.weight S A X G L b ∨
      (b%1990656=969778 ∧ Row314FlexiblePrice.weight S A X G L b=gradeCharge*b ∧
        Row314FlexiblePrice.weight S A (Trim X) G L b=highCharge*b) := by
  classical
  by_cases live : Live b ∧ b%288=82
  · simp only [Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 live.1 live.2]
    by_cases hit : b%1990656=969778
    · have off1 : b%576≠82 := by omega
      rw [Row314FlexiblePrice.at_not_one G off1,Row314FlexiblePrice.at_not_one G off1]
      rcases Row314GradedTransport.price_dichotomy (A:=A) (X:=X) (Y:=Trim X) G (fun _ h => h.1) b with e|⟨old,new⟩
      · exact Or.inl (by rw [e])
      exact Or.inr ⟨hit,by rw [old],by rw [new]⟩
    exact Or.inl (by rw [same_price_off G hit])
  exact Or.inl (by simp [Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_protected live])

/-- Every old certificate carries across when the caller is below the old cost of
the smallest possible newly expensive physical comparison. -/
theorem paid_below_first_change {S A X : ℕ → Prop} (G : ℕ → ℕ) (L : ℕ) {h : ℕ}
    (small : Row314FlexiblePrice.weight S A X G L (parent h) ≤ gradeCharge*969778)
    (paid : Paid (Row314FlexiblePrice.weight S A X G L) h) :
    Paid (Row314FlexiblePrice.weight S A (Trim X) G L) h := by
  apply Row314GradedTransport.paid_of_order _ paid
  intro c lt
  have src : Row314FlexiblePrice.weight S A X G L (parent h) ≤ Row314FlexiblePrice.weight S A (Trim X) G L (parent h) := by
    rcases alternatives (S:=S) (A:=A) (X:=X) G L (parent h) with e|⟨_,old,new⟩
    · exact e.ge
    rw [old,new]
    exact Nat.mul_le_mul_right _ (by decide : gradeCharge≤highCharge)
  rcases alternatives (S:=S) (A:=A) (X:=X) G L c with eq|⟨hit,old,_⟩
  · rw [eq]; exact lt.trans_le src
  have minC : 969778≤c := hit ▸ Nat.mod_le c 1990656
  have minRank := Nat.mul_le_mul_left gradeCharge minC
  rw [old] at lt
  exact (not_lt_of_ge (small.trans minRank) lt).elim

#print axioms paid_below_first_change
end CollatzConjecture.Row314C420Scope
