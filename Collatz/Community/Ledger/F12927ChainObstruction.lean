import Collatz.Community.Ledger.Row314BuyerFootprints

/-! Standalone obstruction lemmas for the f12927 CRT self-chain
(notes n-c471d5a10c and n-b0f17fd369).

The chain bottom is
`q0 = a + 81^K * s`, `B0 = 3723058 + 37748736 * q0`.
Upward integrality is recorded in the notes as the congruence
`81^K ∣ 1967 * a + 194`.  This module formalizes only the elementary
consequences needed to rule out a bounded bottom / bounded clock:

* the congruence forces `1967 * a + 194 ≥ 81^K`, hence the stated
  lower bound for `a`, and `q0 % 81 = 62` for `K ≥ 1`;
* every shortcut step can shrink a natural number by a factor of at
  most two, in the exact form `x ≤ 2^a * shortcutStep^[a] x`;
* therefore meeting the fixed donor value `w0 = 4076862058` from `B0`
  requires `B0 ≤ 2^a * w0`, and combined with the congruence this
  gives an explicit inequality linking `81^K` and the clock `a`.

Rank label: these are arithmetic inputs to the
`Row314BuyerFootprints.weight L` route.  No callback is discharged,
no payment is claimed, and no rank transfer is used. -/

namespace CollatzConjecture.F12927ChainObstruction

/-- The upward-integrality congruence cannot hold with a bounded
numerator: the positive multiple `1967 * a + 194` is at least `81^K`. -/
theorem numerator_ge_of_dvd {K a : ℕ} (h : 81 ^ K ∣ 1967 * a + 194) :
    81 ^ K ≤ 1967 * a + 194 :=
  Nat.le_of_dvd (by positivity) h

/-- Integer form of `a ≥ (81^K - 194) / 1967`. -/
theorem base_ge {K a : ℕ} (h : 81 ^ K ∣ 1967 * a + 194) :
    81 ^ K - 194 ≤ 1967 * a := by
  have hle := numerator_ge_of_dvd h
  omega

/-- Division form of the same lower bound. -/
theorem base_ge_div {K a : ℕ} (h : 81 ^ K ∣ 1967 * a + 194) :
    (81 ^ K - 194) / 1967 ≤ a := by
  have hle := numerator_ge_of_dvd h
  omega

/-- The bottom parameter, including the free CRT multiple, satisfies
the same numerator lower bound. -/
theorem q0_numerator_ge {K a s : ℕ} (h : 81 ^ K ∣ 1967 * a + 194) :
    81 ^ K ≤ 1967 * (a + 81 ^ K * s) + 194 := by
  have hle := numerator_ge_of_dvd h
  have hpow : 0 < 81 ^ K := by positivity
  nlinarith

/-- For every `K ≥ 1`, the congruence forces the bottom residue
`q0 % 81 = 62`; extra CRT freedom in `s` cannot change it. -/
theorem q0_mod81 {K a s : ℕ} (hK : 1 ≤ K)
    (h : 81 ^ K ∣ 1967 * a + 194) :
    (a + 81 ^ K * s) % 81 = 62 := by
  have h81pow : 81 ∣ 81 ^ K := dvd_pow_self 81 (by omega)
  have h81 : 81 ∣ 1967 * a + 194 := dvd_trans h81pow h
  have hmod : (1967 * a + 194) % 81 = 0 := by
    rwa [Nat.dvd_iff_mod_eq_zero] at h81
  have hpowmod : (81 ^ K) % 81 = 0 := by
    rwa [Nat.dvd_iff_mod_eq_zero] at h81pow
  have hqmod : (a + 81 ^ K * s) % 81 = a % 81 := by
    rw [Nat.add_mod, Nat.mul_mod, hpowmod]
    simp
  omega

/-- Multiplied-out lower bound for the explicit chain bottom
`B0 = 3723058 + 37748736 * q0`.  This avoids truncated subtraction
and division while retaining the exact exponential term. -/
theorem base_B0_mul_ge {K a s : ℕ} (h : 81 ^ K ∣ 1967 * a + 194) :
    37748736 * 81 ^ K ≤
      1967 * (3723058 + 37748736 * (a + 81 ^ K * s)) + 37748736 * 194 := by
  have hq := q0_numerator_ge (s := s) h
  nlinarith

/-- One shortcut step shrinks by a factor of at most two. -/
theorem le_two_mul_shortcutStep (x : ℕ) : x ≤ 2 * shortcutStep x := by
  by_cases hx : x % 2 = 0
  · have hstep : shortcutStep x = x / 2 := by
      simp [shortcutStep, Nat.even_iff, hx]
    omega
  · have hx1 : x % 2 = 1 := by omega
    have hstep : shortcutStep x = (3 * x + 1) / 2 := by
      simp [shortcutStep, Nat.even_iff, hx1]
    omega

/-- Exact clock lower bound: `a` shortcut steps shrink by a factor
of at most `2^a`. -/
theorem le_two_pow_mul_iterate (x a : ℕ) :
    x ≤ 2 ^ a * shortcutStep^[a] x := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
      calc
        x ≤ 2 * shortcutStep x := le_two_mul_shortcutStep x
        _ ≤ 2 * (2 ^ a * shortcutStep^[a] (shortcutStep x)) :=
          Nat.mul_le_mul_left 2 (ih (x := shortcutStep x))
        _ = 2 ^ (a + 1) * shortcutStep^[a] (shortcutStep x) := by
          rw [pow_succ]
          ring
        _ = 2 ^ (a + 1) * shortcutStep^[a + 1] x := by
          rw [Function.iterate_succ_apply]

/-- If `x` meets `y` after `a` shortcut steps, then `x ≤ 2^a * y`. -/
theorem le_of_iterate_eq {x y a : ℕ}
    (h : shortcutStep^[a] x = y) : x ≤ 2 ^ a * y := by
  have hle := le_two_pow_mul_iterate x a
  rwa [h] at hle

/-- Contrapositive bounded-clock obstruction. -/
theorem iterate_ne_of_gt {x y a : ℕ} (h : 2 ^ a * y < x) :
    shortcutStep^[a] x ≠ y := by
  intro heq
  have hle := le_of_iterate_eq heq
  omega

/-- Meeting the fixed uniform-54 donor value `w0 = 4076862058`
from the f12927 chain bottom requires the displayed clock bound. -/
theorem base_le_of_meets_w0 {q0 a : ℕ}
    (h : shortcutStep^[a] (3723058 + 37748736 * q0) = 4076862058) :
    3723058 + 37748736 * q0 ≤ 2 ^ a * 4076862058 :=
  le_of_iterate_eq h

/-- Combined congruence/clock inequality.  For fixed `a`, this bounds
`K`; equivalently, a uniform meeting certificate for the chain bottom
must use a clock `a` growing with `K`. -/
theorem combined_clock_bound {K a s clock : ℕ}
    (h : 81 ^ K ∣ 1967 * a + 194)
    (hmeet : shortcutStep^[clock]
      (3723058 + 37748736 * (a + 81 ^ K * s)) = 4076862058) :
    37748736 * 81 ^ K ≤
      1967 * (2 ^ clock * 4076862058) + 37748736 * 194 := by
  have hbase := base_B0_mul_ge (s := s) h
  have hclock := base_le_of_meets_w0 hmeet
  nlinarith

#print axioms numerator_ge_of_dvd
#print axioms base_ge
#print axioms base_ge_div
#print axioms q0_numerator_ge
#print axioms q0_mod81
#print axioms base_B0_mul_ge
#print axioms le_two_mul_shortcutStep
#print axioms le_two_pow_mul_iterate
#print axioms le_of_iterate_eq
#print axioms iterate_ne_of_gt
#print axioms base_le_of_meets_w0
#print axioms combined_clock_bound

end CollatzConjecture.F12927ChainObstruction
