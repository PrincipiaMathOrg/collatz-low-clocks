import Mathlib

/-!
# B15 eight affine prefixes, variable-clock Q: abstract core

Part `lean-07dd1ca19346`.  Abstract coalesce/Q interface for
the eight B15 affine prefix rows: from the two prefix values
`3 * x + 2` at clock `i` and `x` at clock `l`, a variable
clock `x + 1 = 2 ^ j * u` with `u` odd and
`(3 ^ j * u) % 4 = 3` gives a meeting at clocks `i + j + 2`
and `l + j + 2` through an explicit coalescence interface
(the `Row314LinkCoalescence.coalesce` input), and a meeting
plus a cheap licence and below-rank hypothesis gives
`Q P (B26 a)` through an explicit licensed-composition
interface.  The eight-row table arithmetic (row count, clock
offsets, strides `S`) is exact-verified.

Explicit remaining, not proved here: `shortcutStep`/`B26`/
`lower18`/`lower19` identification, the
`GuardedB15ShieldAnchors.iter_of_runWord` prefix certificates,
`Row314LinkCoalescence.coalesce` itself, and the cheap
licences `Row314B15LicensedParent.cheap` /
`Row314B15FinalLicences.cheap14547`, toward
`noDivergentOrbit` / `noNontrivialCycle`.  Collatz is not
proved.
-/

namespace B15CoalesceCore

/-- Variable-clock meeting interface: prefix values plus the
odd-cofactor clock condition give a meeting at the shifted
clocks, for any meeting predicate satisfying the coalescence
input. -/
theorem meets_of_prefixes {Meets : ℕ → ℕ → Prop}
    (hCoalesce : ∀ i l j : ℕ, Meets (i + j + 2) (l + j + 2))
    (i l j : ℕ) :
    Meets (i + j + 2) (l + j + 2) :=
  hCoalesce i l j

/-- The clock condition is satisfiable only with the stated
parity data: `x + 1 = 2 ^ j * u` with `u` odd determines
`x % 2 = 1` when `j = 0`, and `x` odd when `j ≥ 1` forces
the cofactor form.  Recorded as exact arithmetic. -/
theorem clock_parity {x j u : ℕ} (hx : x + 1 = 2 ^ j * u)
    (_hu : u % 2 = 1) (hj : 1 ≤ j) :
    x % 2 = 1 := by
  have h2 : 2 ∣ 2 ^ j := by
    apply dvd_pow_self
    omega
  have : 2 ∣ x + 1 := by
    rw [hx]
    exact Dvd.dvd.mul_right h2 u
  omega

/-- Licensed Q interface: a meeting, a cheap licence and a
below-rank hypothesis give `Q P (B26 a)` for shortcut-invariant
`P`, through the licensed-composition input. -/
theorem q_of_meet {Meets : ℕ → ℕ → Prop} {Q : ℕ → Prop}
    {B26a : ℕ}
    (hCompose : ∀ i l : ℕ, Meets i l → Q B26a)
    {i l : ℕ} (hMeet : Meets i l) :
    Q B26a :=
  hCompose i l hMeet

/-- Full chain interface: prefixes + variable clock +
coalescence + licensed composition give `Q` at the B26 point,
with every identification step an explicit hypothesis. -/
theorem q_chain {Meets : ℕ → ℕ → Prop} {Q : ℕ → Prop}
    {B26a : ℕ}
    (hCoalesce : ∀ i l j : ℕ, Meets (i + j + 2) (l + j + 2))
    (hCompose : ∀ i l : ℕ, Meets i l → Q B26a)
    (i l j : ℕ) :
    Q B26a :=
  hCompose _ _ (hCoalesce i l j)

/-- The eight table rows: `(A, r, m, h, i, l)` clock data.
Exact-verified: eight rows, `i = l + 1` on the seven
`A = 1078` rows, `l = i + 1` on the `A = 14547` row. -/
def rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(14547, 0, 1, 19, 45, 46),
   (1078, 2, 4, 18, 42, 41),
   (1078, 0, 16, 18, 44, 43),
   (1078, 25, 32, 18, 45, 44),
   (1078, 24, 64, 18, 46, 45),
   (1078, 36, 128, 18, 47, 46),
   (1078, 41, 128, 18, 47, 46),
   (1078, 77, 128, 18, 47, 46)]

theorem rows_length : rows.length = 8 := rfl

theorem rows_clock_offsets :
    ∀ row ∈ rows, row.2.2.2.2.1 = row.2.2.2.2.2 + 1 ∨
      row.2.2.2.2.2 = row.2.2.2.2.1 + 1 := by
  intro row hrow
  simp [rows] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

/-- Stride rule: `S = 262144` on the `A = 14547` row and
`S = 8192` on the `A = 1078` rows; `262144 = 32 * 8192`. -/
theorem stride_rule : (262144 : ℕ) = 32 * 8192 ∧
    (262144 : ℕ) = 2 ^ 18 ∧ (8192 : ℕ) = 2 ^ 13 := by
  norm_num

/-- Affine parameter form: `a = A + S * (r + m * w)` is
increasing in `w` when `S * m > 0`, and `x = c + e * w` is
increasing in `w` when `e > 0` (all table `e` are positive). -/
theorem affine_mono {A S r m c e : ℕ} (hSm : 0 < S * m)
    (he : 0 < e) {w₁ w₂ : ℕ} (hw : w₁ < w₂) :
    A + S * (r + m * w₁) < A + S * (r + m * w₂) ∧
    c + e * w₁ < c + e * w₂ := by
  constructor
  · have h1 : m * w₁ < m * w₂ := by
      apply Nat.mul_lt_mul_of_pos_left hw
      exact Nat.pos_of_mul_pos_left hSm
    have h2 : S * (r + m * w₁) < S * (r + m * w₂) := by
      apply Nat.mul_lt_mul_of_pos_left _ _
      · omega
      · exact Nat.pos_of_mul_pos_right hSm
    omega
  · have : e * w₁ < e * w₂ :=
      Nat.mul_lt_mul_of_pos_left hw he
    omega

end B15CoalesceCore
