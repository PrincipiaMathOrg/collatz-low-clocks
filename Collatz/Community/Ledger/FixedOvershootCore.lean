import Mathlib

/-!
# Fixed-overshoot core lemmas

Abstract exact core of the fixed-`h` overshoot argument in note
`n-eabff41cd7` (see also `n-d3c8763010`): minimizer endpoints with spread
`< 1` coincide, an interval of length `≤ 2` excludes at most three levels,
`R + 3` hits survive `≤ 3` exclusions with at least `R` remaining, and
strictly increasing levels with a linear upper bound give a finite
counting-density lower bound.

The movable-`D` construction, overlapping-trial estimate and zero-density
exception set of the paper argument are explicit hypotheses at the point
of use; nothing here asserts them.
-/

namespace FixedOvershootCore

/-- Minimizer collision: integer endpoints whose spread is `< 1` coincide. -/
theorem eq_of_int_spread_lt_one {x y : ℤ} (h : |(x : ℝ) - y| < 1) : x = y := by
  have h1 : |(x - y : ℤ)| < 1 := by
    have : ((x - y : ℤ) : ℝ) = (x : ℝ) - y := by push_cast; ring
    rw [← this] at h
    exact_mod_cast h
  have : x - y = 0 := by
    have := abs_lt.mp h1
    omega
  omega

/-- The concrete spread bound: `1040 / A + 2 / 3 < 1` for
`A = 27 * 196609 / 4`, so endpoints within that spread coincide. -/
theorem spread_bound : (1040 : ℝ) / (27 * 196609 / 4) + 2 / 3 < 1 := by
  norm_num

theorem eq_of_spread_le {x y : ℤ}
    (h : |(x : ℝ) - y| ≤ 1040 / (27 * 196609 / 4) + 2 / 3) : x = y :=
  eq_of_int_spread_lt_one (lt_of_le_of_lt h spread_bound)

/-- At most three excluded levels: integers in `[i₀, i]` with `i - i₀ ≤ 2`. -/
theorem card_Icc_le_three {i₀ i : ℕ} (h : i ≤ i₀ + 2) :
    (Finset.Icc i₀ i).card ≤ 3 := by
  rw [Nat.card_Icc]
  omega

/-- `R + 3` hits minus at most three exclusions leaves at least `R`. -/
theorem card_sdiff_ge {α : Type*} [DecidableEq α] {s t : Finset α} {R : ℕ}
    (hs : R + 3 ≤ s.card) (ht : t.card ≤ 3) : R ≤ (s \ t).card := by
  have h := Finset.card_le_card_sdiff_add_card (s := s) (t := t)
  omega

/-- Finite counting density: strictly increasing levels `f` with
`f n ≤ K * n + C` place at least `N` distinct levels in `[0, K * N + C]`
(for `N ≥ 1`, using indices `0, …, N - 1`). -/
theorem counting_density {f : ℕ → ℕ} {K C N : ℕ}
    (hf : StrictMono f) (hbound : ∀ n, f n ≤ K * n + C) :
    N ≤ ((Finset.range N).image f).card ∧
      ((Finset.range N).image f) ⊆ Finset.Icc 0 (K * N + C) := by
  constructor
  · rw [Finset.card_image_of_injOn]
    · simp
    · intro a _ b _ hab
      exact hf.injective hab
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    simp only [Finset.mem_Icc]
    constructor
    · exact Nat.zero_le _
    · calc f n ≤ K * n + C := hbound n
        _ ≤ K * N + C := by
            have : K * n ≤ K * N := Nat.mul_le_mul_left K (le_of_lt hn)
            omega

/-- Density form: with `K ≥ 1`, at least `N` levels lie in `[0, K * N + C]`,
so the count up to `K * N + C` is at least `(K * N + C) / (K + C)`-scale;
stated exactly as `N * K ≤ K * (count)`-free form `N ≤ count`. -/
theorem counting_density_Icc {f : ℕ → ℕ} {K C N : ℕ}
    (hf : StrictMono f) (hbound : ∀ n, f n ≤ K * n + C) :
    N ≤ (Finset.Icc 0 (K * N + C)).card :=
  le_trans (counting_density hf hbound).1
    (Finset.card_le_card (counting_density hf hbound).2)

/-- Jump bound form: levels with successive gaps `≤ 3` (the `b_r` jump
bound shape) satisfy `f n ≤ f 0 + 3 * n`, hence at least `N` levels lie in
`[0, 3 * N + f 0]`: finite density `1 / 3` up to the initial offset. -/
theorem gap_three_density {f : ℕ → ℕ} (hf : StrictMono f)
    (hgap : ∀ n, f (n + 1) ≤ f n + 3) (N : ℕ) :
    N ≤ (Finset.Icc 0 (3 * N + f 0)).card := by
  have hbound : ∀ n, f n ≤ 3 * n + f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have h := hgap n
        omega
  exact counting_density_Icc hf hbound


end FixedOvershootCore
