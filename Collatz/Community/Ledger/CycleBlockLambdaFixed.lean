import Mathlib

/-!
# Fixed `r`: the block bound `Λ < C_r e^{-c_r k}` (n-40252f00a3)

Part lean-1dd328b0daa5. Real setting of n-40252f00a3: blocks indexed by `i : ℕ` (periodic with
period `r`), block `i` has `L i` ones and `t i` drops of total `B i`, `k_i = L i + t i`,
`s_i = L i + B i`, `α_i = 3 ^ k_i / 2 ^ s_i`, and `u (i + 1) = α_i * u i + ε i`.
Hypotheses: `u i ≥ 8`, `u i ≥ 2 ^ (L i + 1)`, `0 ≤ ε i < 2`, `B i ≥ 2 t i`, `t i ≥ 1`,
`u (i + r) = u i`. (The note's `ε ≥ 1/2` and `L ≥ 1` are not needed.)

With `ρ = log 3 / log 2`, `b = log (4/3)`:
* `block_lower`: `log u_i > (b/2) k_i + (log 12)/2`.
* `block_upper`: `log u_{i+1} < ρ log u_i - log (3/2)`.
* `fixed_r_lambda`: `s log 2 - k log 3 < C_r e^{-c_r k}` with
  `c_r = (b/2)(ρ-1)/(ρ^r-1)` and `C_r = (8r/3) exp (-r log 12 (ρ-1)/(2(ρ^r-1)))`.
The only facts about logarithms used are `0 < log 2 < log 3 < 2 log 2`.
-/

namespace CollatzConjecture.CycleBlockLambdaFixed

theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem log_two_lt_log_three : Real.log 2 < Real.log 3 :=
  Real.log_lt_log (by norm_num) (by norm_num)

theorem log_three_lt : Real.log 3 < 2 * Real.log 2 := by
  have h : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  linarith

theorem log_twelve : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast
  ring

theorem log_four_thirds : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

theorem log_three_halves : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
  Real.log_div (by norm_num) (by norm_num)

theorem log_six : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_alpha_mul {u : ℝ} (hu : 0 < u) (ℓ t B : ℕ) :
    Real.log ((3 : ℝ) ^ (ℓ + t) / 2 ^ (ℓ + B) * u) =
      ((ℓ : ℝ) + t) * Real.log 3 - ((ℓ : ℝ) + B) * Real.log 2 + Real.log u := by
  rw [Real.log_mul (ne_of_gt (div_pos (by positivity) (by positivity))) hu.ne',
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- **Lower bound for a block start**: `log u > (b/2) k + (log 12)/2`. -/
theorem block_lower {u u' ε : ℝ} {ℓ t B : ℕ} (hu' : 8 ≤ u') (huL : (2 : ℝ) ^ (ℓ + 1) ≤ u)
    (hstep : u' = (3 : ℝ) ^ (ℓ + t) / 2 ^ (ℓ + B) * u + ε) (hε2 : ε < 2) (hB : 2 * t ≤ B) :
    Real.log (4 / 3) / 2 * ((ℓ : ℝ) + t) + Real.log 12 / 2 < Real.log u := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) huL
  have h6 : (6 : ℝ) < (3 : ℝ) ^ (ℓ + t) / 2 ^ (ℓ + B) * u := by linarith
  have hl6 := Real.log_lt_log (by norm_num) h6
  rw [log_alpha_mul hu0, log_six] at hl6
  have hlL := Real.log_le_log (by positivity) huL
  rw [Real.log_pow] at hlL
  push_cast at hlL
  have hBr : (2 : ℝ) * t ≤ B := by exact_mod_cast hB
  have h1 := mul_le_mul_of_nonneg_right hBr log_two_pos'.le
  rw [log_four_thirds, log_twelve]
  linarith

/-- **Growth of `log u` along a block**: `log u' < ρ log u - log (3/2)`. -/
theorem block_upper {u u' ε : ℝ} {ℓ t B : ℕ} (hu8 : 8 ≤ u) (huL : (2 : ℝ) ^ (ℓ + 1) ≤ u)
    (hstep : u' = (3 : ℝ) ^ (ℓ + t) / 2 ^ (ℓ + B) * u + ε) (hε0 : 0 ≤ ε) (hε2 : ε < 2)
    (hB : 2 * t ≤ B) (ht : 1 ≤ t) :
    Real.log u' < Real.log 3 / Real.log 2 * Real.log u - Real.log (3 / 2) := by
  have hp2 := log_two_pos'
  have hp23 := log_two_lt_log_three
  have hp3 := log_three_lt
  have hu0 : (0 : ℝ) < u := by linarith
  have hρp : Real.log 3 / Real.log 2 * Real.log 2 = Real.log 3 := div_mul_cancel₀ _ hp2.ne'
  have hρ1 : 1 < Real.log 3 / Real.log 2 := by rw [lt_div_iff₀ hp2]; linarith
  have hlL := Real.log_le_log (by positivity) huL
  rw [Real.log_pow] at hlL
  push_cast at hlL
  have hBr : (2 : ℝ) * t ≤ B := by exact_mod_cast hB
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h1 := mul_le_mul_of_nonneg_right hBr hp2.le
  have h2 : 0 ≤ ((t : ℝ) - 1) * (2 * Real.log 2 - Real.log 3) :=
    mul_nonneg (by linarith) (by linarith)
  have hℓ : (ℓ : ℝ) * Real.log 2 ≤ Real.log u - Real.log 2 := by linarith
  have h3 := mul_le_mul_of_nonneg_right hℓ
    (show (0 : ℝ) ≤ Real.log 3 / Real.log 2 - 1 by linarith)
  have h4 : (ℓ : ℝ) * Real.log 3 = (ℓ : ℝ) * Real.log 2 * (Real.log 3 / Real.log 2) := by
    rw [mul_assoc, mul_comm (Real.log 2), hρp]
  have hla : Real.log ((3 : ℝ) ^ (ℓ + t) / 2 ^ (ℓ + B) * u) ≤
      Real.log 3 / Real.log 2 * Real.log u - Real.log 2 := by
    rw [log_alpha_mul hu0]
    linarith
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (ℓ + t) / 2 ^ (ℓ + B) * u :=
    mul_pos (div_pos (by positivity) (by positivity)) hu0
  have hE : (3 : ℝ) ^ (ℓ + t) / 2 ^ (ℓ + B) * u ≤
      Real.exp (Real.log 3 / Real.log 2 * Real.log u) / 2 := by
    calc (3 : ℝ) ^ (ℓ + t) / 2 ^ (ℓ + B) * u
        = Real.exp (Real.log ((3 : ℝ) ^ (ℓ + t) / 2 ^ (ℓ + B) * u)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (Real.log 3 / Real.log 2 * Real.log u - Real.log 2) := Real.exp_le_exp.mpr hla
      _ = Real.exp (Real.log 3 / Real.log 2 * Real.log u) / 2 := by
        rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have h27 : 27 ≤ Real.exp (Real.log 3 / Real.log 2 * Real.log u) := by
    have hl8 := Real.log_le_log (by norm_num) hu8
    have e8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    have hx : 3 * Real.log 3 ≤ Real.log 3 / Real.log 2 * Real.log u := by
      have := mul_le_mul_of_nonneg_left (show 3 * Real.log 2 ≤ Real.log u by linarith)
        (show (0 : ℝ) ≤ Real.log 3 / Real.log 2 by linarith)
      linarith
    have e27 : Real.exp (3 * Real.log 3) = 27 := by
      rw [show (3 : ℝ) * Real.log 3 = ((3 : ℕ) : ℝ) * Real.log 3 by norm_num, Real.exp_nat_mul,
        Real.exp_log (by norm_num)]
      norm_num
    rw [← e27]
    exact Real.exp_le_exp.mpr hx
  have hu'pos : 0 < u' := by rw [hstep]; linarith
  have hlt : u' < 2 / 3 * Real.exp (Real.log 3 / Real.log 2 * Real.log u) := by
    rw [hstep]; linarith
  have hl := Real.log_lt_log hu'pos hlt
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_div (by norm_num) (by norm_num)] at hl
  rw [log_three_halves]
  linarith

/-- A sum over one period of a periodic function does not depend on the starting point. -/
theorem sum_rotate (f : ℕ → ℝ) (r : ℕ) (hper : ∀ i, f (i + r) = f i) (j : ℕ) :
    ∑ n ∈ Finset.range r, f (j + n) = ∑ n ∈ Finset.range r, f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Finset.sum_range_succ (fun n => f (j + n)) r
    have h2 := Finset.sum_range_succ' (fun n => f (j + n)) r
    simp only [add_zero] at h1 h2
    have e : ∀ n, j + 1 + n = j + (n + 1) := fun n => by ring
    simp only [e]
    rw [← ih]
    have := hper j
    linarith

/-- **Fixed-`r` block bound** (n-40252f00a3): `s log 2 - k log 3 < C_r e^{-c_r k}`. -/
theorem fixed_r_lambda (r : ℕ) (hr : 0 < r) (u ε : ℕ → ℝ) (L t B : ℕ → ℕ)
    (hu8 : ∀ i, 8 ≤ u i) (huL : ∀ i, (2 : ℝ) ^ (L i + 1) ≤ u i)
    (hstep : ∀ i, u (i + 1) = (3 : ℝ) ^ (L i + t i) / 2 ^ (L i + B i) * u i + ε i)
    (hε0 : ∀ i, 0 ≤ ε i) (hε2 : ∀ i, ε i < 2)
    (hB : ∀ i, 2 * t i ≤ B i) (ht : ∀ i, 1 ≤ t i) (hper : ∀ i, u (i + r) = u i) :
    ((∑ i ∈ Finset.range r, (L i + B i) : ℕ) : ℝ) * Real.log 2 -
        ((∑ i ∈ Finset.range r, (L i + t i) : ℕ) : ℝ) * Real.log 3 <
      8 * r / 3 *
        Real.exp (-(r * Real.log 12 * (Real.log 3 / Real.log 2 - 1) /
          (2 * ((Real.log 3 / Real.log 2) ^ r - 1)))) *
        Real.exp (-(Real.log (4 / 3) / 2 * (Real.log 3 / Real.log 2 - 1) /
          ((Real.log 3 / Real.log 2) ^ r - 1)) *
          ((∑ i ∈ Finset.range r, (L i + t i) : ℕ) : ℝ)) := by
  have hp2 := log_two_pos'
  have hp23 := log_two_lt_log_three
  have hlow : ∀ i, Real.log (4 / 3) / 2 * ((L i : ℝ) + t i) + Real.log 12 / 2 <
      Real.log (u i) :=
    fun i => block_lower (hu8 (i + 1)) (huL i) (hstep i) (hε2 i) (hB i)
  have hup : ∀ i, Real.log (u (i + 1)) <
      Real.log 3 / Real.log 2 * Real.log (u i) - Real.log (3 / 2) :=
    fun i => block_upper (hu8 i) (huL i) (hstep i) (hε0 i) (hε2 i) (hB i) (ht i)
  have hρ1 : 1 < Real.log 3 / Real.log 2 := by rw [lt_div_iff₀ hp2]; linarith
  have hu0 : ∀ i, 0 < u i := fun i => by linarith [hu8 i]
  have hA : ∀ i, 0 < (3 : ℝ) ^ (L i + t i) / 2 ^ (L i + B i) * u i :=
    fun i => mul_pos (div_pos (by positivity) (by positivity)) (hu0 i)
  -- `Λ` as a sum of block terms
  have hterm_eq : ∀ i, Real.log (u (i + 1) / ((3 : ℝ) ^ (L i + t i) / 2 ^ (L i + B i) * u i)) =
      (Real.log (u (i + 1)) - Real.log (u i)) -
        (((L i : ℝ) + t i) * Real.log 3 - ((L i : ℝ) + B i) * Real.log 2) := by
    intro i
    rw [Real.log_div (hu0 (i + 1)).ne' (hA i).ne', log_alpha_mul (hu0 i)]
    ring
  have hur : u r = u 0 := by
    have := hper 0
    rwa [zero_add] at this
  have hsub := Finset.sum_range_sub (fun i => Real.log (u i)) r
  try dsimp only at hsub
  have hΛ : ((∑ i ∈ Finset.range r, (L i + B i) : ℕ) : ℝ) * Real.log 2 -
      ((∑ i ∈ Finset.range r, (L i + t i) : ℕ) : ℝ) * Real.log 3 =
      ∑ i ∈ Finset.range r,
        Real.log (u (i + 1) / ((3 : ℝ) ^ (L i + t i) / 2 ^ (L i + B i) * u i)) := by
    rw [Finset.sum_congr rfl (fun i _ => hterm_eq i), Finset.sum_sub_distrib, hsub, hur,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    push_cast
    ring
  rw [hΛ]
  -- lower bound on the sum of `log u_i`
  have hsumlow : Real.log (4 / 3) / 2 * ((∑ i ∈ Finset.range r, (L i + t i) : ℕ) : ℝ) +
      r * (Real.log 12 / 2) < ∑ i ∈ Finset.range r, Real.log (u i) := by
    have h := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
      (fun i (_ : i ∈ Finset.range r) => hlow i)
    have e : ∑ i ∈ Finset.range r, (Real.log (4 / 3) / 2 * ((L i : ℝ) + t i) + Real.log 12 / 2) =
        Real.log (4 / 3) / 2 * ((∑ i ∈ Finset.range r, (L i + t i) : ℕ) : ℝ) +
          r * (Real.log 12 / 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      push_cast
      ring
    linarith
  have hrot : ∀ j, ∑ n ∈ Finset.range r, Real.log (u (j + n)) =
      ∑ n ∈ Finset.range r, Real.log (u n) := by
    intro j
    have h := sum_rotate (fun i => Real.log (u i)) r
      (fun i => by show Real.log (u (i + r)) = Real.log (u i); rw [hper i]) j
    try dsimp only at h
    exact h
  generalize hρdef : Real.log 3 / Real.log 2 = ρ at hup hρ1 ⊢
  have hρ0 : 0 < ρ := by linarith
  have hchain : ∀ j n, Real.log (u (j + n)) ≤ ρ ^ n * Real.log (u j) := by
    intro j n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hup (j + n)
      have ha : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
      have hm := mul_le_mul_of_nonneg_left ih hρ0.le
      rw [show j + (n + 1) = j + n + 1 by ring, pow_succ]
      linarith
  have hρr : 1 < ρ ^ r := one_lt_pow₀ hρ1 (by omega)
  have hG : 0 < (ρ ^ r - 1) / (ρ - 1) := div_pos (by linarith) (by linarith)
  obtain ⟨W, hW⟩ : ∃ W, W = (Real.log (4 / 3) / 2 *
      ((∑ i ∈ Finset.range r, (L i + t i) : ℕ) : ℝ) + r * (Real.log 12 / 2)) /
      ((ρ ^ r - 1) / (ρ - 1)) := ⟨_, rfl⟩
  have hV : ∀ j, W < Real.log (u j) := by
    intro j
    rw [hW, div_lt_iff₀ hG]
    have h1 := Finset.sum_le_sum (fun n (_ : n ∈ Finset.range r) => hchain j n)
    rw [← Finset.sum_mul, geom_sum_eq (ne_of_gt hρ1), hrot j] at h1
    linarith
  -- each block term is below `(8/3) e^{-W}`
  have hT : ∀ i, Real.log (u (i + 1) / ((3 : ℝ) ^ (L i + t i) / 2 ^ (L i + B i) * u i)) <
      8 / 3 * Real.exp (-W) := by
    intro i
    have hA' := hA i
    have hui := hu0 (i + 1)
    have hq : 0 < u (i + 1) / ((3 : ℝ) ^ (L i + t i) / 2 ^ (L i + B i) * u i) := div_pos hui hA'
    have hl := Real.log_le_sub_one_of_pos hq
    have he2 := hε2 i
    have he0 := hε0 i
    have hu8' := hu8 (i + 1)
    have hAe : (3 : ℝ) ^ (L i + t i) / 2 ^ (L i + B i) * u i = u (i + 1) - ε i := by
      have := hstep i
      linarith
    have hb : u (i + 1) / ((3 : ℝ) ^ (L i + t i) / 2 ^ (L i + B i) * u i) - 1 <
        8 / 3 / u (i + 1) := by
      rw [div_sub_one hA'.ne', div_lt_div_iff₀ hA' hui, hAe]
      nlinarith [mul_pos (sub_pos.mpr he2) (show (0 : ℝ) < 8 / 3 + u (i + 1) by linarith)]
    have hinv : (u (i + 1))⁻¹ = Real.exp (-Real.log (u (i + 1))) := by
      rw [Real.exp_neg, Real.exp_log hui]
    have hexp : 8 / 3 / u (i + 1) < 8 / 3 * Real.exp (-W) := by
      rw [div_eq_mul_inv, hinv]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg (hV (i + 1)))) (by norm_num)
    linarith
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
    (fun i (_ : i ∈ Finset.range r) => hT i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hρm : ρ - 1 ≠ 0 := by linarith
  have hρr' : ρ ^ r - 1 ≠ 0 := by linarith
  have eW : Real.exp (-W) =
      Real.exp (-(r * Real.log 12 * (ρ - 1) / (2 * (ρ ^ r - 1)))) *
        Real.exp (-(Real.log (4 / 3) / 2 * (ρ - 1) / (ρ ^ r - 1)) *
          ((∑ i ∈ Finset.range r, (L i + t i) : ℕ) : ℝ)) := by
    rw [← Real.exp_add, hW]
    congr 1
    field_simp
    ring
  rw [eW] at hsum
  linarith

#print axioms block_lower
#print axioms block_upper
#print axioms fixed_r_lambda

end CollatzConjecture.CycleBlockLambdaFixed
