import Collatz.Community.Ledger.AdjSqrtDilation

/-!
# A power saving for one dilation from the octave rate `k^(1/2+δ)`

Rate form of `AdjSqrtDilation.dilation_count` (part lean-15b24a1b4fab, step S2).

Suppose `FinDefect g D₀` and every octave `[2^k, 2^(k+1))` with `k ≥ k₀` contains at most
`C · 2^k / k^(1/2+δ)` adjacent changes `g y ≠ g (y+1)`, with `0 < δ ≤ 1`. Then
`dilation_rate` gives `K` and `h₀` such that for `h ≥ h₀` and `16^h ≤ Z`

  `#{x < Z : g x ≠ g (3^h x / 4^h)} ≤ K · h^(-δ/4) · Z`.

Proof. `octave_theta` turns the rate into the uniform octave constant
`θ = C / k₁^(1/2+δ)` above `k₁`. Apply `dilation_count` with `k₁ = h - T`,
`m = ⌊h^(δ/8)⌋₊`, `T = m (⌊√h⌋ + 1)` and `D = m^4`. Then `T² ≥ m² h`, so the Hoeffding term is
at most `4 e^{-m²} ≤ 4/m²`; the Markov term is `40/m²`; `k₁ ≥ h/2` gives
`θ ≤ 4 C / (√h · h^δ)` while `6T + (2T+1)(D+1) ≤ 24 m^5 √h`, so the fixed-dilation term is
`O(h^(5δ/8 - δ))`; and `(D₀+1) 4^h ≤ (D₀+1) Z / 4^h`. With `u = h^(δ/8)`, `u < 2m`, every
term is `O(u^(-2)) = O(h^(-δ/4))`. The side conditions `5T ≤ h` (hence `3^(h+T) ≤ 4^h`),
`max k₀ 1 ≤ h - T` and `(D+1) 4^h ≤ 16^h` hold once `u ≥ 3` and `h ≥ 2(k₀+1)`.

This is one label-blind step towards `collatz_of_adjChanges_sqrt_saving`; by itself it proves
neither `noNontrivialCycle` nor `noDivergentOrbit`.
-/

namespace CollatzConjecture.AdjSqrtRate

open Finset CollatzConjecture.AffineCriterion CollatzConjecture.AdjSqrtDilation

/-- The octave hypothesis with rate `k^(1/2+δ)` gives a uniform octave constant above `k₁`. -/
theorem octave_theta {g : ℕ → Bool} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) {k₀ : ℕ}
    (hadj : ∀ k ≥ k₀, (adjCount g (2 ^ k) (2 ^ (k + 1)) : ℝ)
      ≤ C * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ))
    (k₁ : ℕ) (hk : max k₀ 1 ≤ k₁) :
    ∀ k ≥ k₁, (adjCount g (2 ^ k) (2 ^ (k + 1)) : ℝ) ≤ (C / (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ)) * 2 ^ k := by
  intro k hk'
  have hk0 : k₀ ≤ k := le_trans (le_trans (le_max_left _ _) hk) hk'
  have hk1 : (1 : ℝ) ≤ k₁ := by exact_mod_cast le_trans (le_max_right _ _) hk
  have hkk : (k₁ : ℝ) ≤ k := by exact_mod_cast hk'
  have hp : (0 : ℝ) ≤ 1 / 2 + δ := by linarith
  have hpos : 0 < (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ) := Real.rpow_pos_of_pos (by linarith) _
  have hle : (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤ (k : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
    Real.rpow_le_rpow (by linarith) hkk hp
  calc (adjCount g (2 ^ k) (2 ^ (k + 1)) : ℝ) ≤ C * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
        hadj k hk0
    _ ≤ C * 2 ^ k / (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
        div_le_div_of_nonneg_left (by positivity) hpos hle
    _ = (C / (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ)) * 2 ^ k := by ring

/-! ### The four terms of `dilation_count` -/

/-- `5T ≤ h` gives `3^(h+T) ≤ 4^h`, since `3^6 = 729 ≤ 1024 = 4^5`. -/
theorem three_pow_le_four_pow {h T : ℕ} (h5T : 5 * T ≤ h) : 3 ^ (h + T) ≤ 4 ^ h := by
  by_contra hcon
  have hlt : 4 ^ h < 3 ^ (h + T) := not_le.mp hcon
  have h5 : (4 ^ h) ^ 5 < (3 ^ (h + T)) ^ 5 := Nat.pow_lt_pow_left hlt (by norm_num)
  have e1 : (4 ^ h) ^ 5 = 1024 ^ h := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (3 ^ (h + T)) ^ 5 ≤ 729 ^ h := by
    rw [← pow_mul]
    calc 3 ^ ((h + T) * 5) ≤ 3 ^ (6 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 729 ^ h := by rw [pow_mul]; norm_num
  have e3 : 729 ^ h ≤ 1024 ^ h := Nat.pow_le_pow_left (by norm_num) h
  exact lt_irrefl _ (h5.trans_le (e2.trans (e3.trans e1.ge)))

/-- The fixed-dilation factor for `T = m (s+1)`, `D = m^4`. -/
theorem factor_le {m s T D : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hT : T = m * (s + 1))
    (hD : D = m ^ 4) : 6 * T + (2 * T + 1) * (D + 1) ≤ 24 * m ^ 5 * s := by
  have hms : 0 < m * s := Nat.mul_pos (by omega) (by omega)
  have hT2 : T ≤ 2 * (m * s) := by
    have := Nat.mul_le_mul_left m hs
    rw [hT]; linarith
  have hA : 2 * T + 1 ≤ 5 * (m * s) := by omega
  have hm4 : 0 < m ^ 4 := pow_pos (by omega) 4
  have hB : D + 1 ≤ 2 * m ^ 4 := by rw [hD]; omega
  have hAB : (2 * T + 1) * (D + 1) ≤ 5 * (m * s) * (2 * m ^ 4) := Nat.mul_le_mul hA hB
  have hm5 : m * s ≤ m ^ 5 * s := Nat.mul_le_mul_right s (Nat.le_self_pow (by norm_num) m)
  have hC6 : 6 * T ≤ 12 * (m ^ 5 * s) := by omega
  calc 6 * T + (2 * T + 1) * (D + 1) ≤ 12 * (m ^ 5 * s) + 5 * (m * s) * (2 * m ^ 4) :=
        add_le_add hC6 hAB
    _ = 22 * m ^ 5 * s := by ring
    _ ≤ 24 * m ^ 5 * s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))

/-- The Hoeffding term: `T² ≥ m² h` gives `4 e^{-T²/h} ≤ 4/m² ≤ 16/U²` when `U ≤ 2m`. -/
theorem exp_term_le {m T h : ℕ} {U : ℝ} (hUpos : 0 < U) (hU2m : U ^ 2 ≤ 4 * (m : ℝ) ^ 2)
    (hh : 0 < h) (hTm : m ^ 2 * h ≤ T ^ 2) :
    4 * Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ)) ≤ 16 * (U ^ 2)⁻¹ := by
  have hTm' : (m : ℝ) ^ 2 * h ≤ (T : ℝ) ^ 2 := by exact_mod_cast hTm
  have h2h : (0 : ℝ) < ((2 * h : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * h by omega)
  have hexp1 : -2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ) ≤ -((m : ℝ) ^ 2) := by
    rw [div_le_iff₀ h2h]
    push_cast
    linarith
  set E := Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hEm : E * (m : ℝ) ^ 2 ≤ 1 := by
    have e1 : E ≤ Real.exp (-((m : ℝ) ^ 2)) := Real.exp_le_exp.mpr hexp1
    have e2 : (m : ℝ) ^ 2 ≤ Real.exp ((m : ℝ) ^ 2) := by
      have := Real.add_one_le_exp ((m : ℝ) ^ 2); linarith
    have e3 : Real.exp (-((m : ℝ) ^ 2)) * Real.exp ((m : ℝ) ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    calc E * (m : ℝ) ^ 2 ≤ Real.exp (-((m : ℝ) ^ 2)) * Real.exp ((m : ℝ) ^ 2) :=
          mul_le_mul e1 e2 (by positivity) (Real.exp_pos _).le
      _ = 1 := e3
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hUpos 2)]
  have := mul_le_mul_of_nonneg_left hU2m hE0.le
  linarith

/-- The Markov term: `40/√(m^4) = 40/m² ≤ 160/U²` when `U ≤ 2m`. -/
theorem sqrt_term_le {m D : ℕ} {U : ℝ} (hm : 0 < m) (hUpos : 0 < U)
    (hU2m : U ^ 2 ≤ 4 * (m : ℝ) ^ 2) (hD : D = m ^ 4) :
    40 / Real.sqrt D ≤ 160 * (U ^ 2)⁻¹ := by
  have hsD : Real.sqrt (D : ℝ) = (m : ℝ) ^ 2 := by
    rw [hD]; push_cast
    rw [show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsD, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (pow_pos hUpos 2)]
  linarith

/-- The octave constant against the scale: `θ · s · h^δ ≤ 4C` for `s ≤ √h`, `h ≤ 2 k₁`. -/
theorem theta_bound {h k₁ s : ℕ} {C δ θ U : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hh : 0 < h) (hk₁ : 1 ≤ k₁) (h2k : h ≤ 2 * k₁) (hs : (s : ℝ) ≤ Real.sqrt h)
    (hU8 : U ^ 8 = (h : ℝ) ^ δ) (hθ : θ = C / (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    θ * ((s : ℝ) * U ^ 8) ≤ 4 * C := by
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hk₁r : (1 : ℝ) ≤ k₁ := by exact_mod_cast hk₁
  have hkpos : 0 < (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ) := Real.rpow_pos_of_pos (by linarith) _
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg hC hkpos.le
  have hθk : θ * (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ) = C := by
    rw [hθ]; exact div_mul_cancel₀ C hkpos.ne'
  have hhp : (h : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤ 4 * (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
    have h2k' : (h : ℝ) ≤ 2 * k₁ := by exact_mod_cast h2k
    have hp0 : (0 : ℝ) ≤ 1 / 2 + δ := by linarith
    have h24 : (2 : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤ 4 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by rw [Real.rpow_two]; norm_num
    calc (h : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤ (2 * (k₁ : ℝ)) ^ ((1 : ℝ) / 2 + δ) :=
          Real.rpow_le_rpow hhpos.le h2k' hp0
      _ = (2 : ℝ) ^ ((1 : ℝ) / 2 + δ) * (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 4 * (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ) := mul_le_mul_of_nonneg_right h24 hkpos.le
  have hsqrt : Real.sqrt h * U ^ 8 = (h : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
    rw [Real.rpow_add hhpos, Real.sqrt_eq_rpow, hU8]
  calc θ * ((s : ℝ) * U ^ 8) ≤ θ * (Real.sqrt h * U ^ 8) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity)) hθ0
    _ = θ * (h : ℝ) ^ ((1 : ℝ) / 2 + δ) := by rw [hsqrt]
    _ ≤ θ * (4 * (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ)) := mul_le_mul_of_nonneg_left hhp hθ0
    _ = 4 * (θ * (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ)) := by ring
    _ = 4 * C := by rw [hθk]

/-- The fixed-dilation term: `24 θ (6T + (2T+1)(D+1)) ≤ 2304 C / U²`. -/
theorem adj_term_le {m s T D : ℕ} {θ C U : ℝ} (hθ0 : 0 ≤ θ) (hU1 : 1 ≤ U)
    (hm_le : (m : ℝ) ≤ U) (hθs : θ * ((s : ℝ) * U ^ 8) ≤ 4 * C)
    (hG : 6 * T + (2 * T + 1) * (D + 1) ≤ 24 * m ^ 5 * s) :
    24 * θ * (6 * (T : ℝ) + (2 * (T : ℝ) + 1) * ((D : ℝ) + 1)) ≤ 2304 * C * (U ^ 2)⁻¹ := by
  have hUpos : 0 < U := by linarith
  have hG' : 6 * (T : ℝ) + (2 * (T : ℝ) + 1) * ((D : ℝ) + 1) ≤ 24 * U ^ 5 * s := by
    have h1 : 6 * (T : ℝ) + (2 * (T : ℝ) + 1) * ((D : ℝ) + 1) ≤ 24 * (m : ℝ) ^ 5 * s := by
      exact_mod_cast hG
    have h2 : (m : ℝ) ^ 5 ≤ U ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 5
    have h3 : 24 * (m : ℝ) ^ 5 * s ≤ 24 * U ^ 5 * s :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have hU78 : U ^ 7 ≤ U ^ 8 := pow_le_pow_right₀ hU1 (by norm_num)
  have hθs0 : 0 ≤ θ * s := mul_nonneg hθ0 (Nat.cast_nonneg _)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hUpos 2)]
  calc 24 * θ * (6 * (T : ℝ) + (2 * (T : ℝ) + 1) * ((D : ℝ) + 1)) * U ^ 2
      ≤ 24 * θ * (24 * U ^ 5 * s) * U ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG' (by positivity))
          (by positivity)
    _ = 576 * ((θ * s) * U ^ 7) := by ring
    _ ≤ 576 * ((θ * s) * U ^ 8) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU78 hθs0) (by norm_num)
    _ = 576 * (θ * ((s : ℝ) * U ^ 8)) := by ring
    _ ≤ 576 * (4 * C) := mul_le_mul_of_nonneg_left hθs (by norm_num)
    _ = 2304 * C := by ring

/-- The small-`x` term: `(D₀+1) 4^h ≤ (D₀+1) Z / U²` when `U² ≤ h` and `16^h ≤ Z`. -/
theorem first_term_le {h Z D₀ : ℕ} {U : ℝ} (hUpos : 0 < U) (hU2h : U ^ 2 ≤ (h : ℝ))
    (hZ : 16 ^ h ≤ Z) :
    ((D₀ : ℝ) + 1) * 4 ^ h ≤ ((D₀ : ℝ) + 1) * (U ^ 2)⁻¹ * Z := by
  have hh4 : h < 4 ^ h :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by norm_num) h)
  have a2 : (h : ℝ) ≤ (4 : ℝ) ^ h := by exact_mod_cast hh4.le
  have hZr : (16 : ℝ) ^ h ≤ Z := by exact_mod_cast hZ
  have h4U : (4 : ℝ) ^ h * U ^ 2 ≤ Z := by
    calc (4 : ℝ) ^ h * U ^ 2 ≤ (4 : ℝ) ^ h * (4 : ℝ) ^ h :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (16 : ℝ) ^ h := by rw [← mul_pow]; norm_num
      _ ≤ Z := hZr
  have h4w : (4 : ℝ) ^ h ≤ Z * (U ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hUpos 2)]; exact h4U
  calc ((D₀ : ℝ) + 1) * 4 ^ h ≤ ((D₀ : ℝ) + 1) * (Z * (U ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h4w (by positivity)
    _ = ((D₀ : ℝ) + 1) * (U ^ 2)⁻¹ * Z := by ring

/-! ### The rate -/

/-- **Dilation rate.** A power saving in `h` for one dilation `x ↦ 3^h x / 4^h`. -/
theorem dilation_rate {g : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect g D₀) {C δ : ℝ} (hC : 0 ≤ C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {k₀ : ℕ}
    (hadj : ∀ k ≥ k₀, (adjCount g (2 ^ k) (2 ^ (k + 1)) : ℝ)
      ≤ C * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ h₀ : ℕ, ∀ h ≥ h₀, ∀ Z : ℕ, 16 ^ h ≤ Z →
      (((range Z).filter (fun x => g x ≠ g (3 ^ h * x / 4 ^ h))).card : ℝ)
        ≤ K * (h : ℝ) ^ (-(δ / 4)) * Z := by
  refine ⟨(D₀ : ℝ) + 1 + 176 + 2304 * C, by positivity, ?_⟩
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (δ / 8)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨h₀, hh₀⟩ := Filter.eventually_atTop.mp
    ((htend.eventually_ge_atTop 3).and (Filter.eventually_ge_atTop (2 * (k₀ + 1))))
  refine ⟨h₀, fun h hh Z hZ => ?_⟩
  obtain ⟨hU3', hhk⟩ := hh₀ h hh
  have hU3'' : (3 : ℝ) ≤ (h : ℝ) ^ (δ / 8) := hU3'
  -- the scale `U = h^(δ/8)`
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = (h : ℝ) ^ (δ / 8) := ⟨_, rfl⟩
  have hU3 : (3 : ℝ) ≤ U := by rw [hUdef]; exact hU3''
  have hUpos : 0 < U := by linarith
  have hh0 : 0 < h := by omega
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh0
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh0
  have hU8 : U ^ 8 = (h : ℝ) ^ δ := by
    rw [hUdef, ← Real.rpow_natCast, ← Real.rpow_mul hhpos.le]
    congr 1; push_cast; ring
  have hU2 : (h : ℝ) ^ (δ / 4) = U ^ 2 := by
    rw [hUdef, ← Real.rpow_natCast, ← Real.rpow_mul hhpos.le]
    congr 1; push_cast; ring
  have hneg : (h : ℝ) ^ (-(δ / 4)) = (U ^ 2)⁻¹ := by
    rw [Real.rpow_neg hhpos.le, hU2]
  have hU8h : U ^ 8 ≤ h := by
    rw [hU8]
    calc (h : ℝ) ^ δ ≤ (h : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 hδ1
      _ = h := Real.rpow_one _
  -- `m = ⌊U⌋₊` and `s = ⌊√h⌋`
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌊U⌋₊ := ⟨_, rfl⟩
  have hm_le : (m : ℝ) ≤ U := by rw [hmdef]; exact Nat.floor_le hUpos.le
  have hm_lt : U < m + 1 := by rw [hmdef]; exact Nat.lt_floor_add_one U
  have hm3 : 3 ≤ m := by rw [hmdef]; exact Nat.le_floor (by exact_mod_cast hU3)
  have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hUm : U ≤ 2 * m := by linarith
  have hU2m : U ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
    have := mul_le_mul hUm hUm hUpos.le (by positivity)
    linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = Nat.sqrt h := ⟨_, rfl⟩
  have hs_le : s * s ≤ h := by rw [hsdef]; exact Nat.sqrt_le h
  have hs_lt : h < (s + 1) * (s + 1) := by rw [hsdef]; exact Nat.lt_succ_sqrt h
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0] at hs_lt; omega
    · exact h0
  have hs_real : (s : ℝ) ≤ Real.sqrt h := by rw [hsdef]; exact Real.nat_sqrt_le_real_sqrt
  have hsr1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hs_lt_r : (h : ℝ) < ((s : ℝ) + 1) * ((s : ℝ) + 1) := by exact_mod_cast hs_lt
  have hU4s : U ^ 4 < 2 * s := by
    by_contra hcon
    have hcon' : 2 * (s : ℝ) ≤ U ^ 4 := not_lt.mp hcon
    have h1 := mul_le_mul hcon' hcon' (by positivity) (by positivity)
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * s + 1) (by linarith : (0 : ℝ) ≤ s - 1)
    linarith
  have hU27 : (27 : ℝ) ≤ U ^ 3 := by
    calc (27 : ℝ) = 3 ^ 3 := by norm_num
      _ ≤ U ^ 3 := pow_le_pow_left₀ (by norm_num) hU3 3
  have h10U : 10 * U ≤ s := by
    have := mul_le_mul_of_nonneg_left hU27 hUpos.le
    linarith
  have h10m : 10 * m ≤ s := by
    have : (10 * m : ℝ) ≤ s := by linarith
    exact_mod_cast this
  -- the parameters `T = m (s+1)`, `D = m^4`, `k₁ = h - T`
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = m * (s + 1) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = m ^ 4 := ⟨_, rfl⟩
  have h5T : 5 * T ≤ h := by
    have a1 := Nat.mul_le_mul_right s h10m
    have a2 := Nat.mul_le_mul_left m hs1
    rw [hTdef]; linarith
  have hT0 : 0 < T := by rw [hTdef]; exact Nat.mul_pos (by omega) (by omega)
  have hTh : T ≤ h := by omega
  have hD0 : 0 < D := by rw [hDdef]; exact pow_pos (by omega) 4
  have hm4h : m ^ 4 ≤ h := by
    have h1 : (m : ℝ) ^ 4 ≤ U ^ 4 := pow_le_pow_left₀ (by positivity) hm_le 4
    have h2 : U ^ 4 ≤ U ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : ((m ^ 4 : ℕ) : ℝ) ≤ h := by push_cast; linarith
    exact_mod_cast this
  have hh4 : h < 4 ^ h :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by norm_num) h)
  have hDZ : (D + 1) * 4 ^ h ≤ Z := by
    calc (D + 1) * 4 ^ h ≤ 4 ^ h * 4 ^ h := Nat.mul_le_mul_right _ (by omega)
      _ = 16 ^ h := by rw [← mul_pow]; norm_num
      _ ≤ Z := hZ
  obtain ⟨k₁, hk₁def⟩ : ∃ k₁ : ℕ, k₁ = h - T := ⟨_, rfl⟩
  have hk1 : max k₀ 1 ≤ k₁ := by omega
  have h2k : h ≤ 2 * k₁ := by omega
  -- the octave constant `θ`
  have hoct := octave_theta hC hδ hadj k₁ hk1
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = C / (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ) := ⟨_, rfl⟩
  rw [← hθdef] at hoct
  have hθ0 : 0 ≤ θ := by
    rw [hθdef]; exact div_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hθs := theta_bound hC hδ hδ1 hh0 (show 1 ≤ k₁ by omega) h2k hs_real hU8 hθdef
  -- apply `dilation_count` and bound its four terms
  have hdc := dilation_count hg hθ0 hoct h T D Z hT0 hTh (three_pow_le_four_pow h5T)
    hk₁def.le hD0 hDZ
  have hE := exp_term_le hUpos hU2m hh0 (show m ^ 2 * h ≤ T ^ 2 by
    rw [hTdef, mul_pow]; exact Nat.mul_le_mul_left _ (by rw [sq]; exact hs_lt.le))
  have hF := sqrt_term_le (show 0 < m by omega) hUpos hU2m hDdef
  have hGr := adj_term_le hθ0 (by linarith : (1 : ℝ) ≤ U) hm_le hθs
    (factor_le (show 1 ≤ m by omega) hs1 hTdef hDdef)
  have hT1 := first_term_le (D₀ := D₀) hUpos (show U ^ 2 ≤ (h : ℝ) by
    have : U ^ 2 ≤ U ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith) hZ
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have hsum := add_le_add (add_le_add hE hF) hGr
  rw [hneg]
  calc (((range Z).filter (fun x => g x ≠ g (3 ^ h * x / 4 ^ h))).card : ℝ)
      ≤ _ := hdc
    _ ≤ ((D₀ : ℝ) + 1) * (U ^ 2)⁻¹ * Z
          + Z * (16 * (U ^ 2)⁻¹ + 160 * (U ^ 2)⁻¹ + 2304 * C * (U ^ 2)⁻¹) :=
        add_le_add hT1 (mul_le_mul_of_nonneg_left hsum hZ0)
    _ = ((D₀ : ℝ) + 1 + 176 + 2304 * C) * (U ^ 2)⁻¹ * Z := by ring

#print axioms octave_theta
#print axioms dilation_rate

end CollatzConjecture.AdjSqrtRate
