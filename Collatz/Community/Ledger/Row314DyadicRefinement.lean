import Collatz.Community.Ledger.HeightOneDyadicRefinement
import Collatz.Community.Ledger.Row314OriginalPriceWindow

namespace CollatzConjecture.Row314DyadicRefinement
open Row314CriticalOriginal (old)
open HeightOneDyadicRefinement (Bought both_ports)
open private price_floor from Collatz.Community.Ledger.Row314OriginalPriceWindow

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n z : ℕ) :
    P z ↔ P (shortcutStep^[n] z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact (inv z).trans (ih _)

/-- Pay the actual even Three Rows buyer from the two forward exits. -/
theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (funds : Bought 1029 (82+576*t)) (below : Row314CommonRank.Below old P (82+576*t)) :
    ThreeLowPairRank.Q P (82+576*t) := by
  obtain ⟨⟨i, px, lo⟩, ⟨j, py, hi⟩⟩ := funds
  have left := (along inv i (82+576*t)).trans (Row314SignBudget.small inv below px (lo.trans (price_floor t)))
  have right := (along inv j (9*(82+576*t)-1)).trans
    (Row314SignBudget.small inv below py (hi.trans (price_floor t)))
  exact left.trans right.symm

/-- Number of further buyer-parameter bits selected after the s supplied bits. -/
def width (s : ℕ) := 3*(s+6)+3*1029+4

/-- Every positive-stride progression of original even buyer parameters has a whole
    dyadic refinement on which the original comparison holds for every invariant predicate. -/
theorem every_progression (t₀ s d : ℕ) (odd : d%2=1) :
    ∃ r < 2^(width s), ∀ u, let t := t₀+2^s*d*(r+2^(width s)*u)
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        Row314CommonRank.Below old P (82+576*t) → ThreeLowPairRank.Q P (82+576*t) := by
  obtain ⟨r,hr,buys⟩ := both_ports (82+576*t₀) (9*d) (s+6) 1029 (by omega)
    (by simpa [Nat.mul_mod] using odd)
  have size : ((s+6+1029)+(s+6+(s+6+1029)+(1029+4)))=width s := by unfold width; omega
  rw [size] at hr buys
  refine ⟨r,hr,?_⟩
  intro u
  dsimp only
  intro P inv below
  apply original inv _ _ below
  have eqn : 82+576*(t₀+2^s*d*(r+2^width s*u)) =
      82+576*t₀+2^(s+6)*(9*d)*(r+2^width s*u) := by rw [pow_add]; ring
  rw [eqn]
  exact buys u

#print axioms original
#print axioms every_progression
end CollatzConjecture.Row314DyadicRefinement
