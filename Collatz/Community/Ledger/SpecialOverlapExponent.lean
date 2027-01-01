import Mathlib

/-!
# Special-overlap exponent: mod-4 core (n-7e5f4adb9c)

Checkable core: if `E ⊆ {n | n % 4 = 3}` (for `n > 1`), then
`n` and `n + τ` cannot both lie in `E` when `τ % 4 = 2`, so the
joint count at such shifts is zero. The lower bound
`#{n₁ ≤ X} ≥ c X^{h₂(p)} / (log X)^{3/2}` is assembled from the
cycle-lemma/CRT counting input as an explicit hypothesis.

Surviving-word/CRT counting, the definition of `E`, and the
StepOnS consumer are unproved inputs. Conditional interface.
-/

namespace CollatzConjecture.SpecialOverlapExponent

/-- Joint membership impossible at shift `τ ≡ 2 (mod 4)`. -/
theorem not_both_mem {E : ℕ → Prop}
    (hE : ∀ n, 1 < n → E n → n % 4 = 3)
    {n τ : ℕ} (hn : 1 < n) (hτ : τ % 4 = 2) :
    ¬ (E n ∧ E (n + τ)) := by
  rintro ⟨h1, h2⟩
  have e1 := hE n hn h1
  have e2 := hE (n + τ) (by omega) h2
  omega

/-- Hence the joint count over any finset at such a shift is zero. -/
theorem joint_count_zero {E : ℕ → Prop} [∀ n, Decidable (E n)]
    (hE : ∀ n, 1 < n → E n → n % 4 = 3)
    {τ : ℕ} (hτ : τ % 4 = 2) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 1 < n) :
    (s.filter (fun n => E n ∧ E (n + τ))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  intro n hn
  exact not_both_mem hE (hs n hn) hτ

/-- Lower-bound assembly from the explicit counting hypothesis:
given `c > 0` and the cycle-lemma/CRT count bound, the stated
lower bound holds verbatim. -/
theorem lower_bound_of_count {count : ℕ → ℕ} {c h : ℝ}
    (hc : 0 < c)
    (hcount : ∀ X : ℕ, 1 < X →
      c * (X : ℝ) ^ h / (Real.log X) ^ (3 / 2 : ℝ) ≤ count X)
    {X : ℕ} (hX : 1 < X) :
    c * (X : ℝ) ^ h / (Real.log X) ^ (3 / 2 : ℝ) ≤ count X :=
  hcount X hX

end CollatzConjecture.SpecialOverlapExponent
