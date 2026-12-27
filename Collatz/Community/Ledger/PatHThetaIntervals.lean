import Mathlib

/-!
# The `pat_h` theta-interval characterization

Formalizes the arithmetic lemma of note `n-ec6d10e70d` (consumer:
pattern-law regeneration, exit0 timing `n-7cd3607c14`).  With
`p = log_3 2` and `bmin L = ⌊L * p⌋ + 1` for integer `L`, the
increment pattern

  `(bmin (n+t) - bmin (n+t-1))_{t=1..4}`

depends only on the phase `θ = {n * p}` (fractional part), and is

* `0101` for `θ ∈ [0, 2 - 3p)`,
* `0110` for `θ ∈ [2 - 3p, 1 - p)`,
* `1010` for `θ ∈ [1 - p, 3 - 4p)`,
* `1011` for `θ ∈ [3 - 4p, 2 - 2p)`,
* `1101` for `θ ∈ [2 - 2p, 1)`.

The whole characterization, including the breakpoint order
`0 < 2 - 3p < 1 - p < 3 - 4p < 2 - 2p < 1`, follows from the two
bounds `1/2 < p < 2/3` alone; for `p = log_3 2` those bounds are
`log 3 < log 4` and `log 8 < log 9`.  The abstract-`p` form is
proved first, then specialized to `Real.logb 3 2`.

Nothing here proves Collatz; S cover / StepOnS, pointwise `Q(B)`,
callbacks and ChartAsk remain open.
-/

namespace PatHThetaIntervals

/-- `bmin L = ⌊L * p⌋ + 1` for integer `L`. -/
noncomputable def bmin (p : ℝ) (L : ℤ) : ℤ := ⌊(L : ℝ) * p⌋ + 1

/-- The length-4 increment pattern at phase `θ`:
`⌊θ + t*p⌋ - ⌊θ + (t-1)*p⌋` for `t = 1, 2, 3, 4`. -/
noncomputable def pat (p θ : ℝ) : List ℤ :=
  [⌊θ + p⌋ - ⌊θ⌋,
   ⌊θ + 2 * p⌋ - ⌊θ + p⌋,
   ⌊θ + 3 * p⌋ - ⌊θ + 2 * p⌋,
   ⌊θ + 4 * p⌋ - ⌊θ + 3 * p⌋]

private lemma floor_eq {x : ℝ} {z : ℤ}
    (h1 : (z : ℝ) ≤ x) (h2 : x < (z : ℝ) + 1) : ⌊x⌋ = z := by
  rw [Int.floor_eq_iff]
  exact ⟨h1, h2⟩

/-- Breakpoint order from `1/2 < p < 2/3` alone. -/
theorem breakpoints_order {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 2 / 3) :
    0 < 2 - 3 * p ∧ 2 - 3 * p < 1 - p ∧ 1 - p < 3 - 4 * p ∧
      3 - 4 * p < 2 - 2 * p ∧ 2 - 2 * p < 1 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The five theta intervals and their patterns, for any `p` with
`1/2 < p < 2/3` and any phase `θ ∈ [0, 1)`.  Intervals are
left-closed, right-open, exactly as in `n-ec6d10e70d`. -/
theorem pat_cases {p θ : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 2 / 3)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (θ < 2 - 3 * p ∧ pat p θ = [0, 1, 0, 1]) ∨
    (2 - 3 * p ≤ θ ∧ θ < 1 - p ∧ pat p θ = [0, 1, 1, 0]) ∨
    (1 - p ≤ θ ∧ θ < 3 - 4 * p ∧ pat p θ = [1, 0, 1, 0]) ∨
    (3 - 4 * p ≤ θ ∧ θ < 2 - 2 * p ∧ pat p θ = [1, 0, 1, 1]) ∨
    (2 - 2 * p ≤ θ ∧ pat p θ = [1, 1, 0, 1]) := by
  have f0 : ⌊θ⌋ = 0 :=
    floor_eq (by simpa using hθ0) (by simpa using hθ1)
  rcases lt_or_ge θ (2 - 3 * p) with h | h
  · -- θ ∈ [0, 2-3p): floors 0,0,1,1,2
    refine Or.inl ⟨h, ?_⟩
    have f1 : ⌊θ + p⌋ = 0 :=
      floor_eq (by simp; linarith) (by simp; linarith)
    have f2 : ⌊θ + 2 * p⌋ = 1 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    have f3 : ⌊θ + 3 * p⌋ = 1 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    have f4 : ⌊θ + 4 * p⌋ = 2 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    simp [pat, f0, f1, f2, f3, f4]
  rcases lt_or_ge θ (1 - p) with h2 | h2
  · -- θ ∈ [2-3p, 1-p): floors 0,0,1,2,2
    refine Or.inr (Or.inl ⟨h, h2, ?_⟩)
    have f1 : ⌊θ + p⌋ = 0 :=
      floor_eq (by simp; linarith) (by simp; linarith)
    have f2 : ⌊θ + 2 * p⌋ = 1 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    have f3 : ⌊θ + 3 * p⌋ = 2 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    have f4 : ⌊θ + 4 * p⌋ = 2 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    simp [pat, f0, f1, f2, f3, f4]
  rcases lt_or_ge θ (3 - 4 * p) with h3 | h3
  · -- θ ∈ [1-p, 3-4p): floors 0,1,1,2,2
    refine Or.inr (Or.inr (Or.inl ⟨h2, h3, ?_⟩))
    have f1 : ⌊θ + p⌋ = 1 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    have f2 : ⌊θ + 2 * p⌋ = 1 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    have f3 : ⌊θ + 3 * p⌋ = 2 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    have f4 : ⌊θ + 4 * p⌋ = 2 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    simp [pat, f0, f1, f2, f3, f4]
  rcases lt_or_ge θ (2 - 2 * p) with h4 | h4
  · -- θ ∈ [3-4p, 2-2p): floors 0,1,1,2,3
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, ?_⟩)))
    have f1 : ⌊θ + p⌋ = 1 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    have f2 : ⌊θ + 2 * p⌋ = 1 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    have f3 : ⌊θ + 3 * p⌋ = 2 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    have f4 : ⌊θ + 4 * p⌋ = 3 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    simp [pat, f0, f1, f2, f3, f4]
  · -- θ ∈ [2-2p, 1): floors 0,1,2,2,3
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, ?_⟩)))
    have f1 : ⌊θ + p⌋ = 1 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    have f2 : ⌊θ + 2 * p⌋ = 2 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    have f3 : ⌊θ + 3 * p⌋ = 2 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    have f4 : ⌊θ + 4 * p⌋ = 3 :=
      floor_eq (by norm_num; linarith) (by norm_num; linarith)
    simp [pat, f0, f1, f2, f3, f4]

/-- Floor at phase plus `k * p` is the floor at `n + k` shifted by
`⌊n * p⌋`: the phase really is all that matters. -/
theorem floor_fract_add (p : ℝ) (n k : ℤ) :
    ⌊Int.fract ((n : ℝ) * p) + (k : ℝ) * p⌋
      = ⌊((n + k : ℤ) : ℝ) * p⌋ - ⌊(n : ℝ) * p⌋ := by
  have heq : Int.fract ((n : ℝ) * p) + (k : ℝ) * p
      = ((n + k : ℤ) : ℝ) * p - (⌊(n : ℝ) * p⌋ : ℝ) := by
    rw [Int.fract]
    push_cast
    ring
  rw [heq]
  have hsub : ((n + k : ℤ) : ℝ) * p - (⌊(n : ℝ) * p⌋ : ℝ)
      = ((n + k : ℤ) : ℝ) * p + ((-⌊(n : ℝ) * p⌋ : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hsub, Int.floor_eq_iff]
  constructor
  · push_cast
    have h := Int.floor_le (((n : ℝ) + (k : ℝ)) * p)
    linarith
  · push_cast
    have h := Int.lt_floor_add_one (((n : ℝ) + (k : ℝ)) * p)
    linarith

/-- The `bmin` increment pattern at `n` equals `pat` at the phase
`θ = {n * p}`. -/
theorem bmin_increments_eq_pat (p : ℝ) (n : ℤ) :
    [bmin p (n + 1) - bmin p n,
     bmin p (n + 2) - bmin p (n + 1),
     bmin p (n + 3) - bmin p (n + 2),
     bmin p (n + 4) - bmin p (n + 3)]
      = pat p (Int.fract ((n : ℝ) * p)) := by
  have h1 := floor_fract_add p n 1
  have h2 := floor_fract_add p n 2
  have h3 := floor_fract_add p n 3
  have h4 := floor_fract_add p n 4
  have h0 : ⌊Int.fract ((n : ℝ) * p)⌋ = 0 :=
    Int.floor_fract _
  simp only [bmin, pat]
  rw [h0]
  norm_num at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  omega

/-- `1/2 < log_3 2 < 2/3`, from `log 3 < log 4` and
`log 8 < log 9`. -/
theorem logb_three_two_bounds :
    1 / 2 < Real.logb 3 2 ∧ Real.logb 3 2 < 2 / 3 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h34 : Real.log 3 < 2 * Real.log 2 := by
    have h : Real.log 3 < Real.log 4 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : Real.log ((2 : ℝ) ^ 2) = 2 * Real.log 2 := by
        rw [Real.log_pow]; norm_num
      norm_num at this ⊢
      exact this
    linarith
  have h89 : 3 * Real.log 2 < 2 * Real.log 3 := by
    have h : Real.log 8 < Real.log 9 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      have : Real.log ((2 : ℝ) ^ 3) = 3 * Real.log 2 := by
        rw [Real.log_pow]; norm_num
      norm_num at this ⊢
      exact this
    have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
      have : Real.log ((3 : ℝ) ^ 2) = 2 * Real.log 3 := by
        rw [Real.log_pow]; norm_num
      norm_num at this ⊢
      exact this
    linarith
  constructor
  · rw [Real.logb, lt_div_iff₀ hlog3]
    linarith
  · rw [Real.logb, div_lt_iff₀ hlog3]
    linarith

/-- The goal statement at `p = log_3 2`: for every integer `n`, with
`θ = {n * p}`, the `bmin` increment pattern is one of the five
patterns, selected by the theta interval. -/
theorem bmin_pattern_logb_three_two (n : ℤ) :
    let p := Real.logb 3 2
    let θ := Int.fract ((n : ℝ) * p)
    (θ < 2 - 3 * p ∧
      [bmin p (n + 1) - bmin p n, bmin p (n + 2) - bmin p (n + 1),
       bmin p (n + 3) - bmin p (n + 2), bmin p (n + 4) - bmin p (n + 3)]
        = [0, 1, 0, 1]) ∨
    (2 - 3 * p ≤ θ ∧ θ < 1 - p ∧
      [bmin p (n + 1) - bmin p n, bmin p (n + 2) - bmin p (n + 1),
       bmin p (n + 3) - bmin p (n + 2), bmin p (n + 4) - bmin p (n + 3)]
        = [0, 1, 1, 0]) ∨
    (1 - p ≤ θ ∧ θ < 3 - 4 * p ∧
      [bmin p (n + 1) - bmin p n, bmin p (n + 2) - bmin p (n + 1),
       bmin p (n + 3) - bmin p (n + 2), bmin p (n + 4) - bmin p (n + 3)]
        = [1, 0, 1, 0]) ∨
    (3 - 4 * p ≤ θ ∧ θ < 2 - 2 * p ∧
      [bmin p (n + 1) - bmin p n, bmin p (n + 2) - bmin p (n + 1),
       bmin p (n + 3) - bmin p (n + 2), bmin p (n + 4) - bmin p (n + 3)]
        = [1, 0, 1, 1]) ∨
    (2 - 2 * p ≤ θ ∧
      [bmin p (n + 1) - bmin p n, bmin p (n + 2) - bmin p (n + 1),
       bmin p (n + 3) - bmin p (n + 2), bmin p (n + 4) - bmin p (n + 3)]
        = [1, 1, 0, 1]) := by
  intro p θ
  obtain ⟨hp1, hp2⟩ := logb_three_two_bounds
  have hpat := pat_cases (p := p) (θ := θ) hp1 hp2
    (Int.fract_nonneg _) (Int.fract_lt_one _)
  have hinc : [bmin p (n + 1) - bmin p n, bmin p (n + 2) - bmin p (n + 1),
      bmin p (n + 3) - bmin p (n + 2), bmin p (n + 4) - bmin p (n + 3)]
      = pat p θ := bmin_increments_eq_pat p n
  rcases hpat with ⟨h, hp⟩ | ⟨h, h', hp⟩ | ⟨h, h', hp⟩ |
    ⟨h, h', hp⟩ | ⟨h, hp⟩
  · exact Or.inl ⟨h, by rw [hinc, hp]⟩
  · exact Or.inr (Or.inl ⟨h, h', by rw [hinc, hp]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, h', by rw [hinc, hp]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h', by rw [hinc, hp]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by rw [hinc, hp]⟩)))

end PatHThetaIntervals
