import Collatz.Community.Ledger.Row314TariffBottom
namespace CollatzConjecture.WalletZeroPrice
open Row314CommonRank (Guard Paid parent)
open OriginalPaidRayResidual (Merged)
theorem bottom (L b : ℕ) : Row314TariffBottom.weight 0 (fun _=>0) L b=0 :=by
  classical
  simp [Row314TariffBottom.weight,Row314TariffBottom.ceiling,ThreeRow314Price.weight,
    ThreeRow224Price.W,ThreeRow314Price.coefficient]

private theorem live82 : ThreeRow224Price.Live 82 :=by
  have g : Guard 0 :=by
    intro bad
    rcases bad with a|b|⟨i,w,eq,_⟩
    · norm_num at a
    · norm_num at b
    · change 3*82=278+4^(i+11)*w at eq;omega
  exact ⟨Or.inr (Or.inr ⟨0,rfl,g⟩),Or.inr rfl⟩

theorem paid {h : ℕ} (pos : 0<h) : Paid (fun _=>0) h ↔ Merged (parent h) :=by
  constructor
  · intro covered
    rcases covered with meet|⟨a,j,k,o,t,_,_,_,lt⟩|⟨c,_,_,lt,_,_⟩|⟨_,lower⟩
    · exact meet
    · exact False.elim (Nat.lt_irrefl _ lt)
    · exact False.elim (Nat.lt_irrefl _ lt)
    · exact False.elim (Nat.lt_irrefl _ (lower 82 live82 rfl (by unfold parent;omega)))
  · exact Or.inl
#print axioms bottom
#print axioms paid
end CollatzConjecture.WalletZeroPrice
