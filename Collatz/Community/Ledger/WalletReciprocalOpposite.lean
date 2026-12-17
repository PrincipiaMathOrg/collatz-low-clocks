import Collatz.Community.Ledger.WalletLiteralReciprocal
namespace CollatzConjecture.WalletReciprocalOpposite
set_option maxRecDepth 8000
private theorem swap (j : ℕ) : shortcutStep^[j] 1≠shortcutStep^[j] 2 :=by
  induction j with
  | zero=>decide
  | succ j ih=>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
      show shortcutStep 1=2 by decide,show shortcutStep 2=1 by decide]
    exact Ne.symm ih
private theorem forever (n C : ℕ) (lo : shortcutStep^[C] n=1) (up : shortcutStep^[C] (9*n-1)=2)
    (j : ℕ) : shortcutStep^[j] n≠shortcutStep^[j] (9*n-1) :=by
  intro eq
  have same:=congrArg (shortcutStep^[C]) eq
  change shortcutStep^[C] (shortcutStep^[j] n)=shortcutStep^[C] (shortcutStep^[j] (9*n-1)) at same
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm C j,
    Function.iterate_add_apply,Function.iterate_add_apply,lo,up] at same
  exact swap j same
theorem buyer : ∀ j,shortcutStep^[j] 48466≠shortcutStep^[j] (9*48466-1) :=
  forever 48466 102 (by decide +kernel) (by decide +kernel)
theorem donor : ∀ j,shortcutStep^[j] 327160≠shortcutStep^[j] (9*327160-1) :=
  forever 327160 100 (by decide +kernel) (by decide +kernel)
#print axioms buyer
#print axioms donor
end CollatzConjecture.WalletReciprocalOpposite
