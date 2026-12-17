import Mathlib

namespace CollatzConjecture.PairBlockPackage

/-! Pair-block persistence package (delegate lean-d49a5fe5eec9; source
thinking-f pair-block persistence note, script
audit/verify_thinking_f_pair_block_persistence.py).

AUDIT CORRECTION to delegate part (a) as stated: for `α ∈ (1/2,1)`,
`c = 1 - α`, `θ' = {θ + α}`:
* "θ ≤ c implies θ' > c" is FALSE at `θ = c`: then `θ + α = 1`, `θ' = 0`.
  Correct form: `θ < c` implies `θ' > c`, and `θ = c` gives `θ' = 0`
  (so a low slot at exactly `c` is followed by `0`, then by `α > c`).
* "no three consecutive θ > c" is FALSE for `α` near `1`:
  `α = 9/10`, `θ = 19/20` gives `19/20, 17/20, 3/4`, all `> c = 1/10`.
  Correct form needs `α ≤ 2/3` (the application has `α = {4p} ≈ 0.523`).
The corrected exact forms are proved below; the false forms are not
claimed. Parts (b), (c), (d) are as delegated, with the exact sequence
form in (c) stated in the theorem. -/

section Phase

variable {α θ : ℝ}

/-- (a1, corrected) No low-low, strict form: `θ < c` implies `θ' > c`. -/
theorem fract_add_gt_of_lt (hα : 1 / 2 < α) (hα1 : α < 1)
    (hθ0 : 0 ≤ θ) (hθ : θ < 1 - α) :
    1 - α < Int.fract (θ + α) := by
  have h1 : θ + α < 1 := by linarith
  have h2 : (0 : ℝ) ≤ θ + α := by linarith
  rw [Int.fract_eq_self.mpr ⟨h2, h1⟩]
  linarith

/-- (a1') Boundary case: `θ = c` gives `θ' = 0`, refuting the
non-strict no-low-low form. -/
theorem fract_add_eq_zero_of_eq (hθ : θ = 1 - α) :
    Int.fract (θ + α) = 0 := by
  have : θ + α = 1 := by rw [hθ]; ring
  rw [this]
  simp [Int.fract]

/-- (a2) Two consecutive high slots iff `θ > 2 - 2α` (for `θ ∈ [0,1)`). -/
theorem two_high_iff (hα : 1 / 2 < α) (hα1 : α < 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (1 - α < θ ∧ 1 - α < Int.fract (θ + α)) ↔ 2 - 2 * α < θ := by
  constructor
  · rintro ⟨h1, h2⟩
    have hfloor : ⌊θ + α⌋ = 1 := by
      rw [Int.floor_eq_iff]
      constructor <;> simp only [Int.cast_one] <;> linarith
    rw [Int.fract, hfloor] at h2
    simp only [Int.cast_one] at h2
    linarith
  · intro h
    have h1 : 1 - α < θ := by linarith
    have hfloor : ⌊θ + α⌋ = 1 := by
      rw [Int.floor_eq_iff]
      constructor <;> simp only [Int.cast_one] <;> linarith
    refine ⟨h1, ?_⟩
    rw [Int.fract, hfloor]
    simp only [Int.cast_one]
    linarith

/-- (a3, corrected) No three consecutive high slots, under the necessary
extra hypothesis `α ≤ 2/3`. -/
theorem not_three_high (hα : 1 / 2 < α) (hα2 : α ≤ 2 / 3)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ¬ (1 - α < θ ∧ 1 - α < Int.fract (θ + α)
        ∧ 1 - α < Int.fract (Int.fract (θ + α) + α)) := by
  rintro ⟨h1, h2, h3⟩
  have hα1 : α < 1 := by linarith
  have hθ : 2 - 2 * α < θ :=
    (two_high_iff hα hα1 hθ0 hθ1).mp ⟨h1, h2⟩
  have hfloor : ⌊θ + α⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> simp only [Int.cast_one] <;> linarith
  have hθ' : Int.fract (θ + α) = θ + α - 1 := by
    rw [Int.fract, hfloor]; simp
  rw [hθ'] at h3
  have hfloor2 : ⌊θ + α - 1 + α⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> simp only [Int.cast_one] <;> linarith
  rw [Int.fract, hfloor2] at h3
  simp only [Int.cast_one] at h3
  linarith

end Phase

section FloorTelescope

/-- (b1) Floor telescoping over steps of `4` in the argument. -/
theorem floor_telescope (p : ℝ) (T N : ℕ) :
    ∑ n ∈ Finset.range N,
        (⌊p * ((T : ℝ) + 4 * n + 4)⌋ - ⌊p * ((T : ℝ) + 4 * n)⌋)
      = ⌊p * ((T : ℝ) + 4 * N)⌋ - ⌊p * (T : ℝ)⌋ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (T : ℝ) + 4 * (N + 1 : ℕ) = (T : ℝ) + 4 * N + 4 := by
      push_cast; ring
    rw [h1]
    ring

/-- (b2) When `4p ∈ (2,3)`, each increment is `2` or `3`, and the count
of `3`-increments satisfies `|#{n < N : increment = 3} - {4p} * N| < 1`,
where `{4p} = 4p - 2` on this range. -/
theorem count_three_close (p : ℝ) (T N : ℕ)
    (hp2 : 2 < 4 * p) (hp3 : 4 * p < 3) :
    |((Finset.filter
        (fun n : ℕ => ⌊p * ((T : ℝ) + 4 * n + 4)⌋
                    - ⌊p * ((T : ℝ) + 4 * n)⌋ = 3)
        (Finset.range N)).card : ℝ) - Int.fract (4 * p) * N| < 1 := by
  have hinc : ∀ n : ℕ,
      ⌊p * ((T : ℝ) + 4 * n + 4)⌋ - ⌊p * ((T : ℝ) + 4 * n)⌋ = 2
        ∨ ⌊p * ((T : ℝ) + 4 * n + 4)⌋ - ⌊p * ((T : ℝ) + 4 * n)⌋ = 3 := by
    intro n
    set x := p * ((T : ℝ) + 4 * n) with hx
    have hstep : p * ((T : ℝ) + 4 * n + 4) = x + 4 * p := by
      rw [hx]; ring
    rw [hstep]
    have h1 : (⌊x + 4 * p⌋ : ℝ) ≤ x + 4 * p := Int.floor_le _
    have h2 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
    have h3 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le _
    have h4 : x + 4 * p < ⌊x + 4 * p⌋ + 1 := Int.lt_floor_add_one _
    have hlt : ⌊x + 4 * p⌋ - ⌊x⌋ < 4 := by
      by_contra hcon
      push_neg at hcon
      have : (4 : ℝ) ≤ ⌊x + 4 * p⌋ - ⌊x⌋ := by exact_mod_cast hcon
      push_cast at this
      linarith
    have hgt : 1 < ⌊x + 4 * p⌋ - ⌊x⌋ := by
      by_contra hcon
      push_neg at hcon
      have : (⌊x + 4 * p⌋ : ℝ) - ⌊x⌋ ≤ 1 := by exact_mod_cast hcon
      push_cast at this
      linarith
    omega
  have hsumZ : (∑ n ∈ Finset.range N,
        (⌊p * ((T : ℝ) + 4 * n + 4)⌋ - ⌊p * ((T : ℝ) + 4 * n)⌋))
      = 2 * (N : ℤ) + ((Finset.filter
          (fun n : ℕ => ⌊p * ((T : ℝ) + 4 * n + 4)⌋
                      - ⌊p * ((T : ℝ) + 4 * n)⌋ = 3)
          (Finset.range N)).card : ℤ) := by
    have hcong : (∑ n ∈ Finset.range N,
          (⌊p * ((T : ℝ) + 4 * n + 4)⌋ - ⌊p * ((T : ℝ) + 4 * n)⌋))
        = ∑ n ∈ Finset.range N, ((2 : ℤ) +
            if ⌊p * ((T : ℝ) + 4 * n + 4)⌋
                - ⌊p * ((T : ℝ) + 4 * n)⌋ = 3 then 1 else 0) :=
      Finset.sum_congr rfl (fun n _ => by
        rcases hinc n with h | h <;> simp [h])
    rw [hcong, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      Finset.sum_boole]
    simp [nsmul_eq_mul, mul_comm]
  have hsum : ((∑ n ∈ Finset.range N,
        (⌊p * ((T : ℝ) + 4 * n + 4)⌋ - ⌊p * ((T : ℝ) + 4 * n)⌋) : ℤ) : ℝ)
      = 2 * N + ((Finset.filter
          (fun n : ℕ => ⌊p * ((T : ℝ) + 4 * n + 4)⌋
                      - ⌊p * ((T : ℝ) + 4 * n)⌋ = 3)
          (Finset.range N)).card : ℝ) := by
    rw [hsumZ]
    push_cast
    ring
  have hfract : Int.fract (4 * p) = 4 * p - 2 := by
    rw [Int.fract]
    have hfloor : ⌊4 * p⌋ = 2 := by
      rw [Int.floor_eq_iff]
      constructor <;> norm_num <;> linarith
    rw [hfloor]; norm_num
  rw [hfract]
  have htele := floor_telescope p T N
  have hcard : ((Finset.filter
        (fun n : ℕ => ⌊p * ((T : ℝ) + 4 * n + 4)⌋
                    - ⌊p * ((T : ℝ) + 4 * n)⌋ = 3)
        (Finset.range N)).card : ℝ)
      = (⌊p * ((T : ℝ) + 4 * N)⌋ : ℝ) - ⌊p * (T : ℝ)⌋ - 2 * N := by
    have h := hsum
    rw [htele] at h
    push_cast at h
    linarith [h]
  rw [hcard]
  have e1 : (⌊p * ((T : ℝ) + 4 * N)⌋ : ℝ) ≤ p * ((T : ℝ) + 4 * N) :=
    Int.floor_le _
  have e2 : p * ((T : ℝ) + 4 * N)
      < ⌊p * ((T : ℝ) + 4 * N)⌋ + 1 := Int.lt_floor_add_one _
  have e3 : (⌊p * (T : ℝ)⌋ : ℝ) ≤ p * T := Int.floor_le _
  have e4 : p * (T : ℝ) < ⌊p * (T : ℝ)⌋ + 1 := Int.lt_floor_add_one _
  rw [abs_lt]
  constructor <;> nlinarith [e1, e2, e3, e4]

end FloorTelescope

section PairComposition

/-- (c1) Pair composition bound. -/
theorem one_sub_mul_one_sub_le_exp {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1 - a) * (1 - b) ≤ Real.exp (-(a + b)) := by
  have h1 : 1 - a ≤ Real.exp (-a) := by
    have h := Real.add_one_le_exp (-a)
    linarith
  have h2 : 1 - b ≤ Real.exp (-b) := by
    have h := Real.add_one_le_exp (-b)
    linarith
  calc (1 - a) * (1 - b) ≤ Real.exp (-a) * Real.exp (-b) :=
        mul_le_mul h1 h2 (by linarith) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(a + b)) := by
        rw [← Real.exp_add]; congr 1; ring

/-- (c2) Exact sequence form proved: if every pair sum is at least
`δ > 0`, the product over `N` pairs decays at least geometrically,
`∏_{k<N} (1 - a_{2k})(1 - a_{2k+1}) ≤ exp (-(δ * N))`. -/
theorem pair_product_le_exp (a : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hpair : ∀ k, δ ≤ a (2 * k) + a (2 * k + 1)) (N : ℕ) :
    ∏ k ∈ Finset.range N, (1 - a (2 * k)) * (1 - a (2 * k + 1))
      ≤ Real.exp (-(δ * N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ]
    have hterm : (1 - a (2 * N)) * (1 - a (2 * N + 1)) ≤ Real.exp (-δ) := by
      refine le_trans
        (one_sub_mul_one_sub_le_exp (ha _).1 (ha _).2 (ha _).1 (ha _).2) ?_
      apply Real.exp_le_exp.mpr
      have := hpair N
      linarith
    have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.range N,
        (1 - a (2 * k)) * (1 - a (2 * k + 1)) :=
      Finset.prod_nonneg (fun k _ =>
        mul_nonneg (by linarith [(ha (2 * k)).2])
          (by linarith [(ha (2 * k + 1)).2]))
    have hexp : Real.exp (-(δ * ((N + 1 : ℕ) : ℝ)))
        = Real.exp (-(δ * N)) * Real.exp (-δ) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    exact mul_le_mul ih hterm
      (mul_nonneg (by linarith [(ha (2 * N)).2])
        (by linarith [(ha (2 * N + 1)).2]))
      (le_trans hprod_nonneg ih)

end PairComposition

section PhiJensen

/-- (d) Jensen pair form for `φ(g) = a * g / (1 - (1 - a) * g)`,
`a ∈ (0,1)`, on `[0,1]`, with the exact gap identity. -/
theorem phi_jensen_pair {a g₁ g₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg₁0 : 0 ≤ g₁) (hg₁1 : g₁ ≤ 1) (hg₂0 : 0 ≤ g₂) (hg₂1 : g₂ ≤ 1) :
    a * ((g₁ + g₂) / 2) / (1 - (1 - a) * ((g₁ + g₂) / 2))
      ≤ (a * g₁ / (1 - (1 - a) * g₁) + a * g₂ / (1 - (1 - a) * g₂)) / 2 := by
  have hd : ∀ g : ℝ, g ≤ 1 → 0 < 1 - (1 - a) * g := by
    intro g hg
    nlinarith [mul_le_mul_of_nonneg_left hg (by linarith : (0:ℝ) ≤ 1 - a)]
  have h1 := hd g₁ hg₁1
  have h2 := hd g₂ hg₂1
  have hm := hd ((g₁ + g₂) / 2) (by linarith)
  have hgap : (a * g₁ / (1 - (1 - a) * g₁)
        + a * g₂ / (1 - (1 - a) * g₂)) / 2
      - a * ((g₁ + g₂) / 2) / (1 - (1 - a) * ((g₁ + g₂) / 2))
      = a * (1 - a) * (g₁ - g₂) ^ 2
        / (4 * (1 - (1 - a) * g₁) * (1 - (1 - a) * g₂)
            * (1 - (1 - a) * ((g₁ + g₂) / 2))) := by
    have e1 : (1 : ℝ) - (1 - a) * g₁ ≠ 0 := ne_of_gt h1
    have e2 : (1 : ℝ) - (1 - a) * g₂ ≠ 0 := ne_of_gt h2
    have em : (1 : ℝ) - (1 - a) * ((g₁ + g₂) / 2) ≠ 0 := ne_of_gt hm
    have e4 : (4 : ℝ) * (1 - (1 - a) * g₁) * (1 - (1 - a) * g₂)
        * (1 - (1 - a) * ((g₁ + g₂) / 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) e1) e2) em
    rw [div_add_div _ _ e1 e2, div_div,
      div_sub_div _ _ (mul_ne_zero (mul_ne_zero e1 e2) (by norm_num)) em,
      div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (mul_ne_zero e1 e2) (by norm_num)) em) e4]
    ring
  have hnonneg : 0 ≤ a * (1 - a) * (g₁ - g₂) ^ 2
      / (4 * (1 - (1 - a) * g₁) * (1 - (1 - a) * g₂)
          * (1 - (1 - a) * ((g₁ + g₂) / 2))) :=
    div_nonneg
      (by positivity)
      (by positivity)
  linarith [hgap ▸ hnonneg]

end PhiJensen

#print axioms fract_add_gt_of_lt
#print axioms fract_add_eq_zero_of_eq
#print axioms two_high_iff
#print axioms not_three_high
#print axioms floor_telescope
#print axioms count_three_close
#print axioms one_sub_mul_one_sub_le_exp
#print axioms pair_product_le_exp
#print axioms phi_jensen_pair

end CollatzConjecture.PairBlockPackage
