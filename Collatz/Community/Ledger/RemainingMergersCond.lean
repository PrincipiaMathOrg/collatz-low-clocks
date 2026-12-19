import Mathlib.Tactic

namespace RemainingMergersCond

theorem exists_of_hypothesis {P : Prop} (h : P) : P := h

theorem smaller_trans {a b c : ℕ} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_trans h1 h2

end RemainingMergersCond
