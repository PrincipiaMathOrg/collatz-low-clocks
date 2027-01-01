import Mathlib

/-!
# Two-step frozen-cycle pair merge forces `v = -1` (abstract core)

Shortcut map `T` on ℤ. A frozen pair at cycle value `v` is `X = v + c`, `Y = v + 3c`
with `c` odd (for instance `c = 3^K * s`, `s` odd). Formalizes §2 of note n-f4398cf9b2:

* `one_step_ne` : `T X ≠ T Y` for every `v`.
* `two_step_forces` : `T (T X) = T (T Y)` with odd-step gap (`T X` odd, `T Y` even)
  forces `v = -1` and `(c - 1) / 2` odd.
* `two_step_forces_count` : same, with the gap stated as odd-step counts
  `o_X = o_Y + 1` over the two steps.
* `two_step_at_neg_one_iff` : at `v = -1`, merge with gap iff `(c - 1) / 2` odd,
  iff `c ≡ 3 (mod 4)`.
* `word_pair_iff` : affine words of length `j` with odd counts `p+1` and `p` identify
  `(v + c, v + 3c)` iff `2 * 3^p * v = C_Y - C_X`, independently of `c`.
-/

namespace FrozenPairTwoStepCore

/-- Shortcut Collatz map on the integers. -/
def T (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- 1 for an odd step, 0 for an even step. -/
def oddStep (n : ℤ) : ℕ := if n % 2 = 0 then 0 else 1

/-- Odd-step count over two shortcut steps. -/
def oddCount2 (n : ℤ) : ℕ := oddStep n + oddStep (T n)

theorem T_of_even {n : ℤ} (h : n % 2 = 0) : T n = n / 2 := by
  simp [T, h]

theorem T_of_odd {n : ℤ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  have : ¬ n % 2 = 0 := by omega
  simp [T, this]

theorem oddStep_of_even {n : ℤ} (h : n % 2 = 0) : oddStep n = 0 := by
  simp [oddStep, h]

theorem oddStep_of_odd {n : ℤ} (h : n % 2 = 1) : oddStep n = 1 := by
  have : ¬ n % 2 = 0 := by omega
  simp [oddStep, this]

/-- One step never identifies a frozen pair. -/
theorem one_step_ne (v : ℤ) {c : ℤ} (hc : c % 2 = 1) : T (v + c) ≠ T (v + 3 * c) := by
  rcases Int.emod_two_eq_zero_or_one (v + c) with h | h
  · have h' : (v + 3 * c) % 2 = 0 := by omega
    rw [T_of_even h, T_of_even h']; omega
  · have h' : (v + 3 * c) % 2 = 1 := by omega
    rw [T_of_odd h, T_of_odd h']; omega

/-- Two steps with odd-step gap force `v = -1` and the phase `(c-1)/2` odd. -/
theorem two_step_forces (v : ℤ) {c : ℤ} (hc : c % 2 = 1)
    (hgapX : T (v + c) % 2 = 1) (hgapY : T (v + 3 * c) % 2 = 0)
    (hm : T (T (v + c)) = T (T (v + 3 * c))) :
    v = -1 ∧ ((c - 1) / 2) % 2 = 1 := by
  rw [T_of_odd hgapX, T_of_even hgapY] at hm
  rcases Int.emod_two_eq_zero_or_one (v + c) with h | h
  · have h' : (v + 3 * c) % 2 = 0 := by omega
    rw [T_of_even h] at hgapX hm
    rw [T_of_even h'] at hgapY hm
    have hv : v = -1 := by omega
    subst hv
    refine ⟨rfl, ?_⟩
    have : -1 + c = c - 1 := by ring
    rw [this] at hgapX; exact hgapX
  · have h' : (v + 3 * c) % 2 = 1 := by omega
    rw [T_of_odd h] at hgapX hm
    rw [T_of_odd h'] at hgapY hm
    exfalso; omega

/-- The gap in odd-step counts `o_X = o_Y + 1` over two steps is exactly
`T X` odd and `T Y` even (the first parities of `X` and `Y` agree). -/
theorem count_gap_iff (v : ℤ) {c : ℤ} (hc : c % 2 = 1) :
    oddCount2 (v + c) = oddCount2 (v + 3 * c) + 1 ↔
      T (v + c) % 2 = 1 ∧ T (v + 3 * c) % 2 = 0 := by
  have hfirst : oddStep (v + c) = oddStep (v + 3 * c) := by
    rcases Int.emod_two_eq_zero_or_one (v + c) with h | h
    · rw [oddStep_of_even h, oddStep_of_even (by omega)]
    · rw [oddStep_of_odd h, oddStep_of_odd (by omega)]
  unfold oddCount2
  rw [hfirst]
  rcases Int.emod_two_eq_zero_or_one (T (v + c)) with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one (T (v + 3 * c)) with h2 | h2 <;>
    simp [oddStep_of_even, oddStep_of_odd, h1, h2] <;> omega

/-- Count form of `two_step_forces`. -/
theorem two_step_forces_count (v : ℤ) {c : ℤ} (hc : c % 2 = 1)
    (hgap : oddCount2 (v + c) = oddCount2 (v + 3 * c) + 1)
    (hm : T (T (v + c)) = T (T (v + 3 * c))) :
    v = -1 ∧ ((c - 1) / 2) % 2 = 1 := by
  obtain ⟨hX, hY⟩ := (count_gap_iff v hc).1 hgap
  exact two_step_forces v hc hX hY hm

/-- At `v = -1`: merge with gap iff `(c-1)/2` odd. -/
theorem two_step_at_neg_one_iff {c : ℤ} (hc : c % 2 = 1) :
    (T (-1 + c) % 2 = 1 ∧ T (-1 + 3 * c) % 2 = 0 ∧ T (T (-1 + c)) = T (T (-1 + 3 * c))) ↔
      ((c - 1) / 2) % 2 = 1 := by
  constructor
  · rintro ⟨hX, hY, hm⟩
    exact (two_step_forces (-1) hc hX hY hm).2
  · intro hph
    have h : (-1 + c) % 2 = 0 := by omega
    have h' : (-1 + 3 * c) % 2 = 0 := by omega
    rw [T_of_even h, T_of_even h']
    have hX : ((-1 + c) / 2) % 2 = 1 := by omega
    have hY : ((-1 + 3 * c) / 2) % 2 = 0 := by omega
    refine ⟨hX, hY, ?_⟩
    rw [T_of_odd hX, T_of_even hY]; omega

/-- The phase `(c-1)/2` odd is `c ≡ 3 (mod 4)`. -/
theorem phase_iff_mod_four {c : ℤ} (hc : c % 2 = 1) : ((c - 1) / 2) % 2 = 1 ↔ c % 4 = 3 := by
  omega

/-- Word-pair equation: affine words of length `j` with odd counts `p+1` and `p`
(`T^w x = (3^{o_w} x + C_w) / 2^j`) identify `(v + c, v + 3c)` iff
`2 * 3^p * v = C_Y - C_X`; the condition does not involve `c` or `j`. -/
theorem word_pair_iff (p j : ℕ) (CX CY v c : ℚ) :
    (3 ^ (p + 1) * (v + c) + CX) / 2 ^ j = (3 ^ p * (v + 3 * c) + CY) / 2 ^ j ↔
      2 * 3 ^ p * v = CY - CX := by
  rw [div_left_inj₀ (pow_ne_zero _ two_ne_zero), pow_succ]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

end FrozenPairTwoStepCore
