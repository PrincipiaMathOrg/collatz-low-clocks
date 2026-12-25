import Collatz.Community.Ledger.OneFamilySparseAffordableWindow

namespace CollatzConjecture.OneFamilySparseCharacterWindow
abbrev B : ℕ := 6746981069218878450530979039851211282950860504691725906234330
private theorem inconsistent {f : Bool} (yes : f=true) (no : f=false) : False := by
  simp_all


private def factor {test : ℕ → Bool}
    (_ : (∃ j≤203, ∃ y≤B/196609, shortcutStep^[j] y=9*B-1) →
      (List.range 204).any test=true) := test

abbrev eligible := factor (OneFamilySparseAffordableWindow.scan_of_hit
    (A:=B/196609) (U:=9*B-1) (H:=203) (by decide))

def block (g : ℕ) : Bool :=
  (List.range 4).any fun k => eligible (4*g+k)

theorem reject {h g : ℕ} (eq : h/4=g) (no : block g=false) :
    eligible h=false := by
  cases yes : eligible h with
  | false => rfl
  | true =>
    have yes' : block g=true := by
      apply List.any_eq_true.mpr
      refine ⟨h%4,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
      simpa only [show 4*g+h%4=h by omega] using yes
    rw [no] at yes'
    contradiction

end CollatzConjecture.OneFamilySparseCharacterWindow
