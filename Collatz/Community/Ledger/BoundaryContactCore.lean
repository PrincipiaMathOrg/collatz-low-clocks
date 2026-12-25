import Mathlib

/-!
# Simultaneous direct boundary contacts, m < 152: abstract core

Part `lean-b8ffea93158c`.  Contact interface for the
152 regenerated rows: for each `m < 152`,
`N = 10 + 11 * m`, a contact identity
`T^[44 + N] B = y` with `0 < y < B` gives
`P B ↔ P y` for every shortcut-invariant label `P`,
by induction on the iterate.  Plus the row
arithmetic (`N` range, stride positivity, the
`y = 5086988434 + 4831838208 * u` form).

Explicit remaining, not proved here: the 152 row
data `(v0, s, k)` and their exact verification
(note n-eb1980bf40), the
`Row314H2ResetEndpoint.buyer`/`chartX`/`resetInput`
and actual `shortcutStep` identification, and the
`Row314Ray40ThreeGates.Remaining` / `open_steps_iff`
link toward `noDivergentOrbit` and
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace BoundaryContactCore

/-- Invariance under one step gives invariance under
every iterate. -/
theorem invariant_iterate {T : ℕ → ℕ} {P : ℕ → Prop}
    (hP : ∀ x : ℕ, P (T x) ↔ P x) :
    ∀ (n x : ℕ), P (T^[n] x) ↔ P x := by
  intro n
  induction n with
  | zero => intro x; exact Iff.rfl
  | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact (hP _).trans (ih x)

/-- Contact conclusion: if `T^[44 + N] B = y` and
`P` is shortcut-invariant, then `P B ↔ P y`. -/
theorem contact_iff {T : ℕ → ℕ} {P : ℕ → Prop}
    {N B y : ℕ}
    (hP : ∀ x : ℕ, P (T x) ↔ P x)
    (hcontact : T^[44 + N] B = y) :
    P B ↔ P y := by
  have h := invariant_iterate hP (44 + N) B
  rw [hcontact] at h
  exact h.symm

/-- Row arithmetic: `m < 152` gives the `N = 10 + 11m`
range and the contact clock bound. -/
theorem row_arithmetic {m : ℕ} (hm : m < 152) :
    10 ≤ 10 + 11 * m ∧ 10 + 11 * m ≤ 1671 ∧
      44 + (10 + 11 * m) ≤ 1715 := by
  omega

/-- Stride positivity: `s = 2^(N + 11 + k) > 0`. -/
theorem stride_pos (N k : ℕ) : 0 < 2 ^ (N + 11 + k) :=
  pow_pos (by norm_num) _

/-- The `y` form is positive for every `u`. -/
theorem y_pos (u : ℕ) :
    0 < 5086988434 + 4831838208 * u := by
  omega

/-- Assembled contact statement for every row
`m < 152`: contact identity plus invariance gives
the label equivalence, with `0 < y < B` alongside. -/
theorem boundary_contact_core {T : ℕ → ℕ}
    {P : ℕ → Prop} {B y : ℕ → ℕ}
    (hP : ∀ x : ℕ, P (T x) ↔ P x)
    (hcontact : ∀ m : ℕ, m < 152 →
      T^[44 + (10 + 11 * m)] (B m) = y m)
    (hy : ∀ m : ℕ, m < 152 → 0 < y m ∧ y m < B m) :
    ∀ m : ℕ, m < 152 →
      (P (B m) ↔ P (y m)) ∧ 0 < y m ∧ y m < B m :=
  fun m hm =>
    ⟨contact_iff hP (hcontact m hm), hy m hm⟩

end BoundaryContactCore
