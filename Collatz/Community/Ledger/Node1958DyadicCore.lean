import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Node1958DyadicCore

/- Abstract dyadic-family core for lean-068e8176df24
(Node1958 orbit dyadic families and thin donors
formalisation). Proved with premises explicit:
(1) exact affine identity on a dyadic family
    `a + 2^k * t`: an affine map sends it to the dyadic
    family through the image of `a` with scaled slope;
(2) dyadic family members are congruent to `a` mod `2^k`;
(3) a fixed residue class mod `m` is exactly the affine
    family `r + m * t` (thin donor subclass form);
(4) clock budgets compose: clocks bounded by 22 and 22
    compose to a clock bounded by 44.
NOT proved here: identification with node 1958 orbit
representatives, thin Paid/crossed donor subclasses, or
Hard lane3 removal. Collatz is not proved. -/

theorem affine_dyadic (m b a t : ℤ) (k : ℕ) :
    m * (a + 2 ^ k * t) + b = (m * a + b) + 2 ^ k * (m * t) := by
  ring

theorem dyadic_congr (a t k : ℕ) :
    (a + 2 ^ k * t) % 2 ^ k = a % 2 ^ k := by
  exact Nat.add_mul_mod_self_left a (2 ^ k) t

theorem residue_class_family {v r m : ℕ} (_hm : 0 < m)
    (h : v % m = r) : ∃ t, v = r + m * t := by
  refine ⟨v / m, ?_⟩
  have hdm := Nat.div_add_mod v m
  omega

theorem family_residue {r m t : ℕ} (hr : r < m) :
    (r + m * t) % m = r := by
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hr

theorem clock44_compose {c₁ c₂ : ℕ} (h₁ : c₁ ≤ 22)
    (h₂ : c₂ ≤ 22) : c₁ + c₂ ≤ 44 := by omega

end CollatzConjecture.Node1958DyadicCore
