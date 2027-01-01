import Mathlib.Tactic

namespace CollatzConjecture.SeedBothHitCovered

theorem covered_of_both_hit {T : ℕ → ℕ} {B : ℕ}
    (Covered : ℕ → Prop)
    (hB : ∃ i, T^[i] B = 1 ∨ T^[i] B = 2)
    (hP : ∃ j, T^[j] (9 * B - 1) = 1 ∨ T^[j] (9 * B - 1) = 2)
    (himp : (∃ i, T^[i] B = 1 ∨ T^[i] B = 2) →
      (∃ j, T^[j] (9 * B - 1) = 1 ∨ T^[j] (9 * B - 1) = 2) →
      Covered B) :
    Covered B := himp hB hP

theorem not_source_of_covered {Source Covered : ℕ → Prop} {B : ℕ}
    (hseed : Source B → ¬ Covered B) (hcov : Covered B) :
    ¬ Source B := fun hs => hseed hs hcov

end CollatzConjecture.SeedBothHitCovered
