import Mathlib.Tactic
import Collatz.Community.Ledger.ThreeHelperBuy

/-!
# Three helper chain D10 label payment (abstract form)

Part `lean-23ce6e7f0d12`.  Chain of three helpers with label
transport; price/contact facts explicit hypotheses.
-/

namespace CollatzConjecture.ThreeHelperChainD10

open CollatzConjecture CollatzConjecture.ThreeHelperBuy

/-- Contact predicate. -/
def Meets (a b : ℕ) : Prop :=
  ∃ t, shortcutStep^[t] a = shortcutStep^[t] b

/-- Label payment through a three-helper chain. -/
theorem chain_payment {P : ℕ → Prop} (hinv : Inv P)
    {h1 e h3 c : ℕ}
    (hjump1 : Meets h1 e) (hjump2 : Meets e h3)
    (hjump3 : Meets h3 c)
    (hupper1 : Meets (9 * h1 - 1) (9 * e - 1))
    (hupper2 : Meets (9 * e - 1) (9 * h3 - 1))
    (hupper3 : Meets (9 * h3 - 1) (9 * c - 1))
    (hQ : Q P h1) : Q P c := by
  have h1' : Q P e := Q_of_donor hinv hQ hjump1 hupper1
  have h2' : Q P h3 := Q_of_donor hinv h1' hjump2 hupper2
  exact Q_of_donor hinv h2' hjump3 hupper3

theorem d10_factor : (2 : ℕ) ^ 10 = 1024 := by norm_num

theorem chain_length : 3 * 10 = 30 := by norm_num

#print axioms chain_payment

end CollatzConjecture.ThreeHelperChainD10
