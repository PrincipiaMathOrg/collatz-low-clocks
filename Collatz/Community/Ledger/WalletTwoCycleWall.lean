import Collatz.Community.Ledger.WalletFiniteOwnerClock
namespace CollatzConjecture.WalletTwoCycleWall
open OriginalPaidRayResidual (Merged)
theorem alternate (j : ℕ) : (shortcutStep^[j] 1=1 ∧ shortcutStep^[j] 2=2) ∨
    (shortcutStep^[j] 1=2 ∧ shortcutStep^[j] 2=1) :=by
  induction j with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ j ih =>
    have one : shortcutStep 1=2 :=by decide
    have two : shortcutStep 2=1 :=by decide
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rcases ih with ⟨a,b⟩|⟨a,b⟩
    · apply Or.inr;rw [a,b];exact ⟨one,two⟩
    · apply Or.inl;rw [a,b];exact ⟨two,one⟩
theorem opposite {J B : ℕ} (a : shortcutStep^[J] B=2) (b : shortcutStep^[J] (9*B-1)=1) : ¬Merged B :=by
  rintro ⟨j,meet⟩
  have high := WalletFiniteOwnerClock.later (Nat.le_add_right j J) (b:=B) (show WalletFiniteOwnerClock.AtClock j B from meet)
  dsimp only [WalletFiniteOwnerClock.AtClock] at high
  rw [Function.iterate_add_apply,Function.iterate_add_apply,a,b] at high
  rcases alternate j with ⟨x,y⟩|⟨x,y⟩ <;> omega
theorem first : ¬Merged 15922 := opposite (J:=94) (by decide +kernel) (by decide +kernel)
theorem sharp : ¬Merged 1156402 := opposite (J:=162) (by decide +kernel) (by decide +kernel)
#print axioms first
#print axioms sharp
end CollatzConjecture.WalletTwoCycleWall
