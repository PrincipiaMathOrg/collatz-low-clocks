import Mathlib.Tactic.Ring

/-!
Segment unfolding / star reformulation (lean-70b23c63ccb8),
specified by tcejvan19: formalize `2^q * y = 3^j * u + R`
and scale separation.

This is the generic affine-segment layer only.  A segment with
dyadic clock `q`, ternary clock `j`, input `u`, remainder `R`
and output `y` is the equation `2^q * y = 3^j * u + R`.
Proved here:

* bounded-remainder existence: every input has a segment with
  `R < 2^q`;
* scale separation / uniqueness: a remainder window smaller
  than the output coefficient determines the output and the
  remainder, and dually a window smaller than the ternary
  coefficient determines the input and the remainder;
* two-sided slope bounds from a remainder bound;
* composition of segments, with the exact composed remainder;
* star iteration: repeating one segment `n` times is one
  segment with clocks `(n*q, n*j)` and an explicit recursive
  remainder;
* endpoint transfer for a predicate invariant under a step
  function, with the invariance as an explicit `hinv` binder.

Scope: no concrete ray, buyer, helper, price, or callback is
instantiated; neither callback is discharged.
-/

namespace CollatzConjecture
namespace SegmentUnfolding

/-- A dyadic/ternary affine segment: `2^q * y = 3^j * u + R`. -/
def Seg (q j u R y : Nat) : Prop :=
  2 ^ q * y = 3 ^ j * u + R

/-- Abstract scale separation: in `A * x + r = A * x' + r'`,
a remainder window `r, r' < A` determines `x` and `r`. -/
theorem eq_unique_of_window {A x x' r r' : Nat} (_hA : 0 < A)
    (h : A * x + r = A * x' + r') (hr : r < A) (hr' : r' < A) :
    x = x' ∧ r = r' := by
  rcases Nat.lt_trichotomy x x' with hlt | heq | hgt
  · have hle : A * (x + 1) ≤ A * x' :=
      Nat.mul_le_mul_left A hlt
    have hexp : A * (x + 1) = A * x + A := by ring
    omega
  · subst heq
    exact ⟨rfl, by omega⟩
  · have hle : A * (x' + 1) ≤ A * x :=
      Nat.mul_le_mul_left A hgt
    have hexp : A * (x' + 1) = A * x' + A := by ring
    omega

/-- Bounded-remainder existence: every input `u` is the start
of a segment with remainder `R < 2^q`. -/
theorem exists_seg_bounded (q j u : Nat) :
    ∃ y R, Seg q j u R y ∧ R < 2 ^ q := by
  have hA : 0 < 2 ^ q := pow_pos (by norm_num) q
  have hmod : (3 ^ j * u) % 2 ^ q < 2 ^ q :=
    Nat.mod_lt _ hA
  by_cases h0 : (3 ^ j * u) % 2 ^ q = 0
  · refine ⟨(3 ^ j * u) / 2 ^ q, 0, ?_, by omega⟩
    have hdvd : 2 ^ q ∣ 3 ^ j * u := Nat.dvd_of_mod_eq_zero h0
    have hmul : 2 ^ q * ((3 ^ j * u) / 2 ^ q) = 3 ^ j * u :=
      Nat.mul_div_cancel' hdvd
    unfold Seg
    omega
  · refine ⟨(3 ^ j * u) / 2 ^ q + 1,
      2 ^ q - (3 ^ j * u) % 2 ^ q, ?_, by omega⟩
    have hdiv : 2 ^ q * ((3 ^ j * u) / 2 ^ q)
        + (3 ^ j * u) % 2 ^ q = 3 ^ j * u :=
      Nat.div_add_mod _ _
    have hexp : 2 ^ q * ((3 ^ j * u) / 2 ^ q + 1)
        = 2 ^ q * ((3 ^ j * u) / 2 ^ q) + 2 ^ q := by ring
    unfold Seg
    omega

/-- Output uniqueness at separated scale: two segments with
the same clocks and input and remainders `< 2^q` have the
same output and remainder. -/
theorem output_unique_of_bounded {q j u R R' y y' : Nat}
    (h : Seg q j u R y) (h' : Seg q j u R' y')
    (hR : R < 2 ^ q) (hR' : R' < 2 ^ q) :
    y = y' ∧ R = R' := by
  have hA : 0 < 2 ^ q := pow_pos (by norm_num) q
  unfold Seg at h h'
  have huniq := @eq_unique_of_window (2 ^ q) y y' R' R hA (by omega) hR' hR
  exact ⟨huniq.1, huniq.2.symm⟩

/-- Input uniqueness at separated scale: two segments with
the same clocks and output and remainders `< 3^j` have the
same input and remainder. -/
theorem input_unique_of_bounded {q j u u' R R' y : Nat}
    (h : Seg q j u R y) (h' : Seg q j u' R' y)
    (hR : R < 3 ^ j) (hR' : R' < 3 ^ j) :
    u = u' ∧ R = R' := by
  have hA : 0 < 3 ^ j := pow_pos (by norm_num) j
  unfold Seg at h h'
  exact @eq_unique_of_window (3 ^ j) u u' R R' hA (by omega) hR hR'

/-- Two-sided slope bounds from a remainder bound `R ≤ C`. -/
theorem slope_bounds {q j u R y C : Nat}
    (h : Seg q j u R y) (hR : R ≤ C) :
    3 ^ j * u ≤ 2 ^ q * y ∧ 2 ^ q * y ≤ 3 ^ j * u + C := by
  unfold Seg at h
  omega

/-- Composition of segments, with exact composed remainder
`3^j₂ * R₁ + 2^q₁ * R₂`. -/
theorem compose {q₁ j₁ q₂ j₂ u R₁ R₂ y z : Nat}
    (h₁ : Seg q₁ j₁ u R₁ y) (h₂ : Seg q₂ j₂ y R₂ z) :
    Seg (q₁ + q₂) (j₁ + j₂) u (3 ^ j₂ * R₁ + 2 ^ q₁ * R₂) z := by
  unfold Seg at h₁ h₂ ⊢
  have key : 2 ^ q₁ * (2 ^ q₂ * z)
      = 3 ^ j₂ * (2 ^ q₁ * y) + 2 ^ q₁ * R₂ := by
    rw [h₂]; ring
  rw [h₁] at key
  rw [pow_add, pow_add]
  ring_nf
  ring_nf at key
  have hcomm : (u * 3 ^ j₂) * 3 ^ j₁ = (u * 3 ^ j₁) * 3 ^ j₂ := by
    ring
  omega

/-- Remainder of the `n`-fold star (iteration) of one segment
with clocks `(q, j)` and remainder `R`. -/
def starRem (q j R : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 3 ^ j * starRem q j R n + 2 ^ (n * q) * R

/-- Star reformulation: repeating one segment `n` times is a
single segment with clocks `(n * q, n * j)` and remainder
`starRem q j R n`. -/
theorem seg_iterate {q j R : Nat} {y : Nat → Nat}
    (h : ∀ n, Seg q j (y n) R (y (n + 1))) (n : Nat) :
    Seg (n * q) (n * j) (y 0) (starRem q j R n) (y n) := by
  induction n with
  | zero => simp [Seg, starRem]
  | succ n ih =>
      have hc := compose ih (h n)
      have hq : n * q + q = (n + 1) * q := by ring
      have hj : n * j + j = (n + 1) * j := by ring
      rw [hq, hj] at hc
      simpa [starRem] using hc

/-- Endpoint transfer: a predicate invariant under a step
function `T` (explicit `hinv` binder) takes the same value
at the start and after `k` steps. -/
theorem invariant_iterate {P : Nat → Prop} {T : Nat → Nat}
    (hinv : ∀ n, P n ↔ P (T n)) (k u : Nat) :
    P u ↔ P (T^[k] u) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hinv _)

/-- A segment realized by `k` steps of `T` transfers an
invariant predicate from input to output. -/
theorem seg_endpoint_transfer {P : Nat → Prop} {T : Nat → Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    {q j u R y k : Nat} (_hseg : Seg q j u R y)
    (hy : y = T^[k] u) :
    P u ↔ P y := by
  rw [hy]
  exact invariant_iterate hinv k u

end SegmentUnfolding
end CollatzConjecture
