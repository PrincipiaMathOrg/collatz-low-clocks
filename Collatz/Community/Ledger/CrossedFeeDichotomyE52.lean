import Mathlib.Tactic

namespace CrossedFeeDichotomyE52

/-- First-odd landing affine map on the crossed window: `beta ↦ (3*beta+1)/2`,
sending `-1/3 ↦ 0` and `0 ↦ 1/2`. -/
def landing (beta : ℚ) : ℚ := (3 * beta + 1) / 2

theorem landing_neg_third : landing (-1 / 3) = 0 := by
  unfold landing; norm_num

theorem landing_zero : landing 0 = 1 / 2 := by
  unfold landing; norm_num

/-- For crossed `beta ∈ [-1/3, 0]`, the first odd lands in `[0, 1/2]`. -/
theorem landing_mem {beta : ℚ} (h1 : -1 / 3 ≤ beta) (h2 : beta ≤ 0) :
    0 ≤ landing beta ∧ landing beta ≤ 1 / 2 := by
  unfold landing
  constructor <;> linarith

/-- Interior positivity: for `-1/3 < beta < 0`, landing is in `(0, 1/2)`. -/
theorem landing_interior {beta : ℚ} (h1 : -1 / 3 < beta) (h2 : beta < 0) :
    0 < landing beta ∧ landing beta < 1 / 2 := by
  unfold landing
  constructor <;> linarith

/-- Fee dichotomy on the crossed window: endpoint phase-dead cases
`beta = -1/3` (landing 0) or `beta = 0` (landing 1/2), or interior
positivity. -/
theorem crossed_dichotomy {beta : ℚ} (h1 : -1 / 3 ≤ beta) (h2 : beta ≤ 0) :
    (beta = -1 / 3 ∧ landing beta = 0) ∨
    (beta = 0 ∧ landing beta = 1 / 2) ∨
    (0 < landing beta ∧ landing beta < 1 / 2) := by
  rcases eq_or_lt_of_le h1 with h | h
  · left
    exact ⟨h.symm, by rw [← h]; exact landing_neg_third⟩
  rcases eq_or_lt_of_le h2 with h' | h'
  · right; left
    exact ⟨h', by rw [h']; exact landing_zero⟩
  · right; right
    exact landing_interior h h'

/-- `r ≤ 2` crossed cases are exactly `r = 0, 1, 2`. -/
theorem r_le_two_cases {r : ℕ} (hr : r ≤ 2) :
    r = 0 ∨ r = 1 ∨ r = 2 := by omega

/-- Fee65 window interface: under the explicit hypotheses that fee65 is
empty on `e49..e52` and Middle first occurs at `e53`, there is no fee65
in the window and 53 is the first Middle index. -/
theorem fee65_window_first_middle {Fee65 Middle : ℕ → Prop}
    (hempty : ∀ e : ℕ, 49 ≤ e → e ≤ 52 → ¬ Fee65 e)
    (hmiddle : Middle 53)
    (hfirst : ∀ e : ℕ, e < 53 → ¬ Middle e) :
    (∀ e : ℕ, 49 ≤ e → e ≤ 52 → ¬ Fee65 e) ∧
    Middle 53 ∧ ∀ e : ℕ, e < 53 → ¬ Middle e :=
  ⟨hempty, hmiddle, hfirst⟩

/-- Zero-arm exclusion interface: if the zero arm requires an interior
landing (explicit hypothesis) and `beta` is an endpoint, the zero arm
is excluded. -/
theorem zero_arm_excluded_at_endpoints {beta : ℚ} {ZeroArm : Prop}
    (hreq : ZeroArm → 0 < landing beta ∧ landing beta < 1 / 2)
    (hend : beta = -1 / 3 ∨ beta = 0) :
    ¬ ZeroArm := by
  intro hz
  obtain ⟨hpos, hlt⟩ := hreq hz
  rcases hend with rfl | rfl
  · rw [landing_neg_third] at hpos; exact lt_irrefl 0 hpos
  · rw [landing_zero] at hlt; norm_num at hlt

end CrossedFeeDichotomyE52
