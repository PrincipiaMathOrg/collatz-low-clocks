import Mathlib

/-!
# Visitors of a high target pass the threshold where the target does (n-4927e145e3)

For any map `f : ℕ → ℕ` (in the application, the shortcut map), fix a threshold `x` and a
target `y` above every value on the orbits of `0, …, x` (hypothesis `hH`; under
`NoDivergentOrbit` such `y` exist for every `x`). Then every start `n` whose orbit hits `y`
stays above `x` until it hits `y` (`above_until_visit`), and its first passage to `≤ x` is
the first passage of `y` (`firstPass_iff`): the time-`k` first-passage event of `n` is
exactly the time-`(k - i)` first-passage event of `y`, where `T^i n = y`.

Consequently the visitor set of `y` lies in one first-passage class at threshold `x`
(`visitors_subset_firstPassClass`). This is the set inclusion behind
`ρ*(M) ≤ A(x)` for `M ≥ H(x)` in n-4927e145e3: excluding highways (n-c065ce3a36) needs only
atom-free first passage, with no band-time or return control. No density statement is made
here.
-/

namespace CollatzConjecture.VisitFirstPassage

variable {f : ℕ → ℕ} {x y : ℕ}

/-- The target is above the threshold. -/
theorem lt_target (hH : ∀ p ≤ x, ∀ j, f^[j] p < y) : x < y := by
  simpa using hH x le_rfl 0

/-- A visitor of `y` stays strictly above `x` up to and including the visit. -/
theorem above_until_visit (hH : ∀ p ≤ x, ∀ j, f^[j] p < y) {n i : ℕ}
    (hi : f^[i] n = y) : ∀ j ≤ i, x < f^[j] n := by
  intro j hj
  by_contra h
  push_neg at h
  have := hH _ h (i - j)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj, hi] at this
  exact lt_irrefl _ this

/-- First passage of a visitor at time `k` is first passage of `y` at time `k - i`. -/
theorem firstPass_iff (hH : ∀ p ≤ x, ∀ j, f^[j] p < y) {n i : ℕ}
    (hi : f^[i] n = y) (k : ℕ) :
    (f^[k] n ≤ x ∧ ∀ j < k, x < f^[j] n) ↔
      (i ≤ k ∧ f^[k - i] y ≤ x ∧ ∀ j < k - i, x < f^[j] y) := by
  have ab := above_until_visit hH hi
  have shift : ∀ j, f^[i + j] n = f^[j] y := fun j => by
    rw [add_comm, Function.iterate_add_apply, hi]
  constructor
  · rintro ⟨hk, hlt⟩
    have hik : i ≤ k := by
      by_contra h
      push_neg at h
      exact absurd hk (not_le.mpr (ab k h.le))
    refine ⟨hik, ?_, ?_⟩
    · rw [← shift, Nat.add_sub_cancel' hik]; exact hk
    · intro j hj
      rw [← shift]; exact hlt _ (by omega)
  · rintro ⟨hik, hk, hlt⟩
    refine ⟨?_, ?_⟩
    · rw [← Nat.add_sub_cancel' hik, shift]; exact hk
    · intro j hj
      by_cases hji : j ≤ i
      · exact ab j hji
      · push_neg at hji
        have e : j = i + (j - i) := by omega
        rw [e, shift]; exact hlt _ (by omega)

/-- The first-passage class of `n` at threshold `x`: `n` first reaches `≤ x` at value `q`. -/
def FirstPassAt (f : ℕ → ℕ) (x q n : ℕ) : Prop :=
  ∃ k, f^[k] n = q ∧ q ≤ x ∧ ∀ j < k, x < f^[j] n

/-- All visitors of a high target lie in the target's first-passage class, and are `> x`. -/
theorem visitors_subset_firstPassClass (hH : ∀ p ≤ x, ∀ j, f^[j] p < y) {n i q : ℕ}
    (hi : f^[i] n = y) (hy : FirstPassAt f x q y) : x < n ∧ FirstPassAt f x q n := by
  refine ⟨by simpa using above_until_visit hH hi 0 (Nat.zero_le _), ?_⟩
  obtain ⟨k, hkq, hqx, hlt⟩ := hy
  have h := (firstPass_iff hH hi (i + k)).2 ⟨by omega, by simpa [hkq] using hqx,
    by simpa using hlt⟩
  refine ⟨i + k, ?_, hqx, h.2⟩
  rw [add_comm, Function.iterate_add_apply, hi, hkq]

/-- A visitor never reaching `≤ x` is the same as the target never reaching `≤ x`. -/
theorem never_iff (hH : ∀ p ≤ x, ∀ j, f^[j] p < y) {n i : ℕ} (hi : f^[i] n = y) :
    (∀ k, x < f^[k] n) ↔ ∀ k, x < f^[k] y := by
  have ab := above_until_visit hH hi
  constructor
  · intro h k
    have := h (i + k)
    rwa [add_comm, Function.iterate_add_apply, hi] at this
  · intro h k
    by_cases hk : k ≤ i
    · exact ab k hk
    · push_neg at hk
      have e : k = (k - i) + i := by omega
      rw [e, Function.iterate_add_apply, hi]; exact h _

end CollatzConjecture.VisitFirstPassage
