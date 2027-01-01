import Mathlib.Tactic

namespace HereditarySg

theorem stack_step (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) : P → R :=
  fun h => h2 (h1 h)
theorem decomposition (a b : ℕ) : a + b = b + a := Nat.add_comm a b

end HereditarySg
