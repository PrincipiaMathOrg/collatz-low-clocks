import Mathlib.Tactic.Ring

/-!
# Fractional affine pullback congruence

Formalization of `lean-4d48e7c850a7`, specified by tcejvan19:
leaf congruence plus integrality is equivalent to a single linear
congruence `A * t + B = D * r (mod 4 * D)`.

Precise generic core proved here.  For integers `A B D s t m`, the
following are equivalent, with no hypothesis on `D` or `m` needed:

* integrality plus leaf congruence: there is an integer `r` with
  `A * t + B = D * r` (so `(A * t + B) / D` is the integer `r`) and
  `r ≡ s (mod m)`, written out as `r = s + m * k` for some `k`;
* the single pulled-back congruence
  `A * t + B ≡ D * s (mod m * D)`, written out as
  `A * t + B = D * s + (m * D) * k` for some `k`.

The `m = 4` specialization is the delegated `mod 4 * D` form.
Uniqueness of the quotient `r` holds when `D ≠ 0`.

Scope limit: this is the abstract pullback identity only.  It does
not identify any concrete primitive Local leaf with particular
`A B D s`, nor assert that any selected Mark owner is covered.
-/

namespace FractionalAffinePullback

/-- Integrality plus leaf congruence: the fractional affine value
`(A * t + B) / D` is an integer `r` lying in the class `s mod m`. -/
def IntegralLeaf (A B D s m t : ℤ) : Prop :=
  ∃ r k : ℤ, A * t + B = D * r ∧ r = s + m * k

/-- The single pulled-back linear congruence modulo `m * D`. -/
def PulledBack (A B D s m t : ℤ) : Prop :=
  ∃ k : ℤ, A * t + B = D * s + (m * D) * k

/-- Main equivalence: integrality plus the leaf congruence
`r ≡ s (mod m)` is exactly the one congruence
`A * t + B ≡ D * s (mod m * D)`.  No hypothesis on `D` or `m`
is needed for the equivalence itself. -/
theorem integralLeaf_iff_pulledBack (A B D s m t : ℤ) :
    IntegralLeaf A B D s m t ↔ PulledBack A B D s m t := by
  constructor
  · rintro ⟨r, k, hInt, hr⟩
    refine ⟨k, ?_⟩
    rw [hInt, hr]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨s + m * k, k, ?_, rfl⟩
    rw [hk]
    ring

/-- The delegated specialization `m = 4`: integrality plus
`r ≡ s (mod 4)` iff `A * t + B = D * s (mod 4 * D)`, i.e.
`A * t + B = D * s + (4 * D) * k` for some integer `k`. -/
theorem integralLeaf_four_iff (A B D s t : ℤ) :
    IntegralLeaf A B D s 4 t ↔
      ∃ k : ℤ, A * t + B = D * s + (4 * D) * k :=
  integralLeaf_iff_pulledBack A B D s 4 t

/-- The pulled-back congruence in particular gives integrality:
`D` divides `A * t + B`. -/
theorem dvd_of_pulledBack {A B D s m t : ℤ}
    (h : PulledBack A B D s m t) : D ∣ A * t + B := by
  obtain ⟨k, hk⟩ := h
  refine ⟨s + m * k, ?_⟩
  rw [hk]
  ring

/-- Integrality alone is the `m = 1` case: every integer `r`
is congruent to `0` modulo `1`, so the pulled-back congruence
modulo `D` is exactly `D ∣ A * t + B` in existential form. -/
theorem integral_iff_pulledBack_one (A B D t : ℤ) :
    (∃ r : ℤ, A * t + B = D * r) ↔ PulledBack A B D 0 1 t := by
  constructor
  · rintro ⟨r, hr⟩
    exact (integralLeaf_iff_pulledBack A B D 0 1 t).mp ⟨r, r, hr, by ring⟩
  · intro h
    obtain ⟨r, -, hr, -⟩ :=
      (integralLeaf_iff_pulledBack A B D 0 1 t).mpr h
    exact ⟨r, hr⟩

/-- When `D ≠ 0` the integral quotient `r` is unique, so the leaf
congruence class of `(A * t + B) / D` is well defined. -/
theorem quotient_unique {A B D t r₁ r₂ : ℤ} (hD : D ≠ 0)
    (h₁ : A * t + B = D * r₁) (h₂ : A * t + B = D * r₂) : r₁ = r₂ := by
  have h : D * r₁ = D * r₂ := by rw [← h₁, h₂]
  exact mul_left_cancel₀ hD h

/-- Changing the representative `s` within its class modulo `m`
does not change the pulled-back congruence. -/
theorem pulledBack_congr {A B D s s' m t : ℤ}
    (hs : ∃ j : ℤ, s' = s + m * j) :
    PulledBack A B D s' m t ↔ PulledBack A B D s m t := by
  obtain ⟨j, rfl⟩ := hs
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + j, ?_⟩
    rw [hk]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨k - j, ?_⟩
    rw [hk]
    ring

end FractionalAffinePullback
