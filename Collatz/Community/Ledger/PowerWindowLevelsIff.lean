import Mathlib

/-!
# The power-window line as the union of all dyadic levels

For any predicate `R`, `R` holds on the whole line `7570 + 147456 n` iff it holds at `7570`
and at every level point `d j t = 7570 + 9·2^j(2t+1)` with `j ≥ 14` (write `n = 2^a(2t+1)`).

With `R := ThreeLowPairRank.Q ReachesOne`, `PowerTwoFiftySixthRank.line_iff` composes with
`levels_iff` to `(NoNontrivialCycle ∧ NoDivergentOrbit) ↔ (R 7570 ∧ ∀ j ≥ 14, ∀ t, R (d j t))`.
(That composition is not stated here because importing `PowerTwoFiftySixthRank` exceeds the
build server's 900 s import limit.) So the DYADIC LIFT target "one theorem for every level
j ≥ 14" is equivalent to both open steps, not a finite saving.
-/
namespace CollatzConjecture.PowerWindowLevelsIff

/-- The level-`j` point of the dyadic lift. -/
def d (j t : ℕ) : ℕ := 7570 + 9 * 2 ^ j * (2 * t + 1)

theorem d_eq_line (a t : ℕ) : d (14 + a) t = 7570 + 147456 * (2 ^ a * (2 * t + 1)) := by
  unfold d; rw [pow_add]; ring

theorem line_eq_d {n : ℕ} (hn : n ≠ 0) :
    ∃ a t, 7570 + 147456 * n = d (14 + a) t := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  obtain ⟨t, rfl⟩ := hm
  exact ⟨a, t, (d_eq_line a t).symm⟩

theorem levels_iff (R : ℕ → Prop) :
    (∀ n, R (7570 + 147456 * n)) ↔ (R 7570 ∧ ∀ j, 14 ≤ j → ∀ t, R (d j t)) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun j hj t => ?_⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [d_eq_line]; exact h _
  · rintro ⟨h0, h⟩ n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h0
    obtain ⟨a, t, e⟩ := line_eq_d hn.ne'
    rw [e]; exact h _ (by omega) t

end CollatzConjecture.PowerWindowLevelsIff
