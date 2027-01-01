import Mathlib.Tactic

namespace WStrictness

/-- Iterate an affine letter step `n` times. -/
def iter (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, v => v
  | n + 1, v => iter f n (f v)

theorem iter_succ (f : ℝ → ℝ) (n : ℕ) (v : ℝ) : iter f (n + 1) v = iter f n (f v) := rfl

/-- Letter steps: `v ↦ (3^q v + c_t)/2`, `q = 1` for `D, E`; `c_t = c` for `C, D`,
`c_t = -2` for `A, E`. -/
noncomputable def stepA (v : ℝ) : ℝ := v / 2 - 1
noncomputable def stepC (c v : ℝ) : ℝ := v / 2 + c / 2
noncomputable def stepD (c v : ℝ) : ℝ := (3 * v + c) / 2
noncomputable def stepE (v : ℝ) : ℝ := (3 * v - 2) / 2

theorem iter_stepA (a : ℕ) (v : ℝ) :
    iter stepA a v = (1 / 2 : ℝ) ^ a * v - 2 * (1 - (1 / 2 : ℝ) ^ a) := by
  induction a generalizing v with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter_succ, ih]
    simp only [stepA]
    rw [pow_succ]
    ring

theorem iter_stepC (c : ℝ) (g : ℕ) (v : ℝ) :
    iter (stepC c) g v = (1 / 2 : ℝ) ^ g * v + c * (1 - (1 / 2 : ℝ) ^ g) := by
  induction g generalizing v with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter_succ, ih]
    simp only [stepC]
    rw [pow_succ]
    ring

theorem iter_stepD (c : ℝ) (d : ℕ) (v : ℝ) :
    iter (stepD c) d v = (3 / 2 : ℝ) ^ d * v + c * ((3 / 2 : ℝ) ^ d - 1) := by
  induction d generalizing v with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter_succ, ih]
    simp only [stepD]
    rw [pow_succ]
    ring

theorem iter_stepE (e : ℕ) (v : ℝ) :
    iter stepE e v = (3 / 2 : ℝ) ^ e * v - 2 * ((3 / 2 : ℝ) ^ e - 1) := by
  induction e generalizing v with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter_succ, ih]
    simp only [stepE]
    rw [pow_succ]
    ring

/-- `beta` of the block order `C^g D^d E^e A^a` starting from `v₀ = 0`,
with counts `a = r - s`, `g = s + δ`, `d = k - s`, `e = s`. -/
noncomputable def betaCDEA (c : ℝ) (δ r k s : ℕ) : ℝ :=
  iter stepA (r - s) (iter stepE s (iter (stepD c) (k - s) (iter (stepC c) (s + δ) 0)))

noncomputable def betaACDE (c : ℝ) (δ r k s : ℕ) : ℝ :=
  iter stepE s (iter (stepD c) (k - s) (iter (stepC c) (s + δ) (iter stepA (r - s) 0)))

noncomputable def betaDEAC (c : ℝ) (δ r k s : ℕ) : ℝ :=
  iter (stepC c) (s + δ) (iter stepA (r - s) (iter stepE s (iter (stepD c) (k - s) 0)))

noncomputable def betaEACD (c : ℝ) (δ r k s : ℕ) : ℝ :=
  iter (stepD c) (k - s) (iter (stepC c) (s + δ) (iter stepA (r - s) (iter stepE s 0)))

/-- Closed forms.  With `X = 2⁻ᵃ`, `Y = 2^{-(s+δ)}`, `U = (3/2)^d`, `V = (3/2)^s`:
`DA = ACDE(s) - CDEA(s)`, `DD = DEAC(s) - CDEA(s)`. -/
theorem diffs (c : ℝ) (δ r k s : ℕ) (hsr : s ≤ r) (hsk : s ≤ k) :
    betaACDE c δ r k s - betaCDEA c δ r k s =
      ((1 / 2 : ℝ) ^ (r - s) - 1) *
        ((3 / 2 : ℝ) ^ (k - s) * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + δ) * c
          + 2 * (3 / 2 : ℝ) ^ (k - s) * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + δ)
          - 2 * (3 / 2 : ℝ) ^ (k - s) * (3 / 2 : ℝ) ^ s * c
          + (3 / 2 : ℝ) ^ s * c + 2 * (3 / 2 : ℝ) ^ s - 4)
    ∧ betaDEAC c δ r k s - betaCDEA c δ r k s =
      ((1 / 2 : ℝ) ^ (s + δ) - 1) *
        (2 * (3 / 2 : ℝ) ^ (k - s) * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (r - s) * c
          - (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (r - s) * c
          - 2 * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (r - s)
          + 4 * (1 / 2 : ℝ) ^ (r - s) - c - 2) := by
  simp only [betaACDE, betaCDEA, betaDEAC, iter_stepA, iter_stepC, iter_stepD, iter_stepE]
  constructor <;> ring

/-- `DM = ACDE(r) - CDEA(s)` closed form, for `s ≤ r ≤ k`.
With `W = (3/2)^(r-s)`: `DM = (1-X)(2UVc+4) - V(W-X)(c+2)`. -/
theorem diffM (c : ℝ) (δ r k s : ℕ) (hsr : s ≤ r) (hrk : r ≤ k) :
    betaACDE c δ r k r - betaCDEA c δ r k s =
      (1 - (1 / 2 : ℝ) ^ (r - s)) *
          (2 * (3 / 2 : ℝ) ^ (k - s) * (3 / 2 : ℝ) ^ s * c + 4)
        - (3 / 2 : ℝ) ^ s * ((3 / 2 : ℝ) ^ (r - s) - (1 / 2 : ℝ) ^ (r - s)) * (c + 2) := by
  have h1 : r - r = 0 := Nat.sub_self r
  have h2 : k - r + (r - s) = k - s := by omega
  have h3 : r + δ = (s + δ) + (r - s) := by omega
  have h4 : r = s + (r - s) := by omega
  simp only [betaACDE, betaCDEA, iter_stepA, iter_stepC, iter_stepD, iter_stepE, h1]
  have h5 : (3 / 2 : ℝ) ^ r = (3 / 2 : ℝ) ^ s * (3 / 2 : ℝ) ^ (r - s) := by
    rw [← pow_add]; congr 1
  have h6 : (1 / 2 : ℝ) ^ (r + δ) = (1 / 2 : ℝ) ^ (s + δ) * (1 / 2 : ℝ) ^ (r - s) := by
    rw [← pow_add]; congr 1
  have h7 : (3 / 2 : ℝ) ^ (k - r) = (3 / 2 : ℝ) ^ (k - s) / (3 / 2 : ℝ) ^ (r - s) := by
    rw [eq_div_iff (by positivity), ← pow_add]
    congr 1
  rw [h5, h6, h7]
  field_simp
  ring

/-- `c` is CDEA-winning at `δ`: some tuple `(s, a, d)` whose CDEA value
strictly beats every partner `ACDE/DEAC/EACD` at `σ ≤ min (s+a) (s+d)`. -/
def Win (δ : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ c < 2 ∧ ∃ s a d : ℕ, ∀ σ : ℕ, σ ≤ min (s + a) (s + d) →
    betaACDE c δ (s + a) (s + d) σ < betaCDEA c δ (s + a) (s + d) s
    ∧ betaDEAC c δ (s + a) (s + d) σ < betaCDEA c δ (s + a) (s + d) s
    ∧ betaEACD c δ (s + a) (s + d) σ < betaCDEA c δ (s + a) (s + d) s

/-- `thr δ = sup W_δ`. -/
noncomputable def thr (δ : ℕ) : ℝ := sSup {c | Win δ c}

theorem four_mul_pow_le (a : ℕ) (ha : 1 ≤ a) :
    4 * (3 / 2 : ℝ) ^ a ≤ 3 ^ a + 3 := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h3 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith [ih, h3, pow_pos (show (0:ℝ) < 3 / 2 by norm_num) n]

set_option maxHeartbeats 3200000 in
/-- Upper bound: winning `c` at `δ ≥ 4` satisfies `2^δ c < 800/2023`. -/
theorem win_upper {δ : ℕ} (hδ : 4 ≤ δ) {c : ℝ} (hwin : Win δ c) :
    (2 : ℝ) ^ δ * c < 800 / 2023 := by
  obtain ⟨hcpos, hc2, s, a, d, hbeat⟩ := hwin
  have hsa : s + a - s = a := by omega
  have hsd : s + d - s = d := by omega
  obtain ⟨hDAf, hDDf⟩ := diffs c δ (s + a) (s + d) s (by omega) (by omega)
  rw [hsa, hsd] at hDAf hDDf
  set X : ℝ := (1 / 2) ^ a with hXdef
  set Y : ℝ := (1 / 2) ^ (s + δ) with hYdef
  set U : ℝ := (3 / 2) ^ d with hUdef
  set V : ℝ := (3 / 2) ^ s with hVdef
  set W : ℝ := (3 / 2) ^ a with hWdef
  have hXpos : 0 < X := by positivity
  have hYpos : 0 < Y := by positivity
  have hUpos : 0 < U := by positivity
  have hVpos : 0 < V := by positivity
  have hWpos : 0 < W := by positivity
  have hDAneg : betaACDE c δ (s + a) (s + d) s - betaCDEA c δ (s + a) (s + d) s < 0 := by
    have h := (hbeat s (by omega)).1; linarith
  have hDDneg : betaDEAC c δ (s + a) (s + d) s - betaCDEA c δ (s + a) (s + d) s < 0 := by
    have h := (hbeat s (by omega)).2.1; linarith
  have ha1 : 1 ≤ a := by
    by_contra h
    push_neg at h
    have : a = 0 := by omega
    subst this
    have hX1 : X = 1 := by rw [hXdef]; norm_num
    rw [hX1] at hDAf
    simp at hDAf
    simp only [add_zero] at hDAneg
    linarith
  have hXlt : X < 1 := by
    rw [hXdef]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hYlt : Y < 1 := by
    rw [hYdef]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hXle : X ≤ 1 / 2 := by
    rw [hXdef]
    calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha1
      _ = 1 / 2 := by norm_num
  have hprod : 1 < X * U * V * Y := by
    by_contra hle
    push_neg at hle
    have hwid : X * (betaACDE c δ (s + a) (s + d) s - betaCDEA c δ (s + a) (s + d) s) / (1 - X)
        + (betaDEAC c δ (s + a) (s + d) s - betaCDEA c δ (s + a) (s + d) s) / (1 - Y)
        = (c + 2) * (1 - X * U * V * Y) := by
      rw [hDAf, hDDf]; field_simp; ring
    have h1 : X * (betaACDE c δ (s + a) (s + d) s - betaCDEA c δ (s + a) (s + d) s) / (1 - X) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hXpos hDAneg) (by linarith)
    have h2 : (betaDEAC c δ (s + a) (s + d) s - betaCDEA c δ (s + a) (s + d) s) / (1 - Y) < 0 :=
      div_neg_of_neg_of_pos hDDneg (by linarith)
    have h3 : 0 ≤ (c + 2) * (1 - X * U * V * Y) := by positivity
    linarith
  have had : a ≤ d := by
    by_contra h
    push_neg at h
    have hXU : X * U < 3 / 4 := by
      rw [hXdef, hUdef]
      have h1 : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d
          = (3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d) := by
        have : a = d + (a - d) := by omega
        conv_lhs => rw [this, pow_add]
        have hrw : (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d) * (3 / 2 : ℝ) ^ d
            = ((1 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ d) * (1 / 2 : ℝ) ^ (a - d) := by ring
        rw [hrw, ← mul_pow]
        norm_num
      rw [h1]
      have h2 : (3 / 4 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h3 : (1 / 2 : ℝ) ^ (a - d) ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ (a - d) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 2 := by norm_num
      nlinarith [pow_pos (show (0:ℝ) < 3 / 4 by norm_num) d,
        pow_pos (show (0:ℝ) < 1 / 2 by norm_num) (a - d)]
    have hVY : V * Y ≤ 1 / 16 := by
      rw [hVdef, hYdef, pow_add]
      have h1 : (3 / 2 : ℝ) ^ s * ((1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ δ)
          = (3 / 4 : ℝ) ^ s * (1 / 2 : ℝ) ^ δ := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      rw [h1]
      have h2 : (3 / 4 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h3 : (1 / 2 : ℝ) ^ δ ≤ 1 / 16 := by
        calc (1 / 2 : ℝ) ^ δ ≤ (1 / 2 : ℝ) ^ 4 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hδ
          _ = 1 / 16 := by norm_num
      nlinarith [pow_pos (show (0:ℝ) < 3 / 4 by norm_num) s,
        pow_pos (show (0:ℝ) < 1 / 2 by norm_num) δ]
    have : X * U * V * Y = (X * U) * (V * Y) := by ring
    rw [this] at hprod
    have hmul : (X * U) * (V * Y) < 3 / 4 * (1 / 16) :=
      mul_lt_mul hXU hVY (by positivity) (by norm_num)
    linarith [hprod, hmul]
  have hDMneg : betaACDE c δ (s + a) (s + d) (s + a) - betaCDEA c δ (s + a) (s + d) s < 0 := by
    have h := (hbeat (s + a) (by omega)).1; linarith
  have hDMf := diffM c δ (s + a) (s + d) s (by omega) (by omega)
  rw [hsa, hsd] at hDMf
  -- s = 0, 1 never win
  have hs2 : 2 ≤ s := by
    by_contra hs
    push_neg at hs
    -- DD and DM root comparison
    have hQ : 0 < c * (2 * V * X * U - 1 - V * X) - (2 - 4 * X + 2 * V * X) := by
      have hDD : betaDEAC c δ (s + a) (s + d) s - betaCDEA c δ (s + a) (s + d) s
          = (Y - 1) * (c * (2 * V * X * U - 1 - V * X) - (2 - 4 * X + 2 * V * X)) := by
        rw [hDDf]; ring
      rw [hDD] at hDDneg
      have : (0:ℝ) < 1 - Y := by linarith
      nlinarith [hDDneg, this]
    have hnumDD : 0 < 2 - 4 * X + 2 * V * X := by
      have : 0 < V * X := mul_pos hVpos hXpos
      linarith
    have hdenDD : 0 < 2 * V * X * U - 1 - V * X := by
      by_contra h
      push_neg at h
      nlinarith [hQ, hnumDD, hcpos, mul_nonpos_of_nonpos_of_nonneg h hcpos.le]
    have hDM : betaACDE c δ (s + a) (s + d) (s + a) - betaCDEA c δ (s + a) (s + d) s
        = c * (2 * U * V * (1 - X) - V * (W - X)) - (2 * V * (W - X) - 4 * (1 - X)) := by
      rw [hDMf]; ring
    rw [hDM] at hDMneg
    have hWX : W * X = (3 / 4 : ℝ) ^ a := by
      rw [hWdef, hXdef, ← mul_pow]; norm_num
    have hdenDM : 0 < 2 * U * V * (1 - X) - V * (W - X) := by
      have hUW : W ≤ U := by
        rw [hWdef, hUdef]; exact pow_le_pow_right₀ (by norm_num) had
      have hWge : (3 / 2 : ℝ) ≤ W := by
        rw [hWdef]
        calc (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ 1 := by norm_num
          _ ≤ (3 / 2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha1
      have hWXle : W * X ≤ 3 / 4 := by
        rw [hWX]
        calc (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) ha1
          _ = 3 / 4 := by norm_num
      nlinarith [hUW, hWge, hWXle, hVpos, hXpos, hXlt,
        mul_pos hVpos (sub_pos.mpr hXlt)]
    have hD : 0 ≤ (2 - 4 * X + 2 * V * X) * (2 * U * V * (1 - X) - V * (W - X))
        - (2 * V * (W - X) - 4 * (1 - X)) * (2 * V * X * U - 1 - V * X) := by
      interval_cases s
      · simp [hVdef] at *
        have hU1 : (1:ℝ) ≤ U := by
          rw [hUdef]; exact one_le_pow₀ (by norm_num)
        have hWX1 : W * X ≤ 1 := by
          rw [hWX]; exact pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [hU1, hWX1, hWpos, hXpos, mul_nonneg (sub_nonneg.mpr hU1) (sub_nonneg.mpr hWX1)]
      · have hV : V = 3 / 2 := by rw [hVdef]; norm_num
        rw [hV]
        have hU1 : (1:ℝ) ≤ U := by
          rw [hUdef]; exact one_le_pow₀ (by norm_num)
        have hE : (1:ℝ) / 4 ≤ 2 + X - 3 * (W * X) := by
          rw [hWX]
          by_cases haeq : a = 1
          · subst haeq; simp [hXdef]; norm_num
          · have ha2 : 2 ≤ a := by omega
            have h1 : (3 / 4 : ℝ) ^ a ≤ 9 / 16 := by
              calc (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 2 :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
                _ = 9 / 16 := by norm_num
            linarith [hXpos]
        nlinarith [hU1, hE, mul_nonneg (by linarith : (0:ℝ) ≤ 3 * U - 2) (by linarith : (0:ℝ) ≤ 2 + X - 3 * (W * X) - 1 / 4)]
    nlinarith [hQ, hDMneg, hdenDD, hdenDM, hD,
      mul_lt_mul_of_pos_right hQ hdenDM,
      mul_lt_mul_of_pos_right hDMneg hdenDD]
  -- s ≥ 2: DA bound
  set z : ℝ := Y * U with hzdef
  have hzpos : 0 < z := mul_pos hYpos hUpos
  have hzgt : 1 / (X * V) < z := by
    rw [hzdef]
    rw [div_lt_iff₀ (mul_pos hXpos hVpos)]
    have : X * U * V * Y = (X * V) * (Y * U) := by ring
    linarith [hprod]
  have hDAform : betaACDE c δ (s + a) (s + d) s - betaCDEA c δ (s + a) (s + d) s
      = (1 - X) * (V * (2 * U - z - 1) * c + 4 - 2 * V - 2 * z * V) := by
    rw [hDAf, hzdef]; ring
  rw [hDAform] at hDAneg
  have hVge : (9 / 4 : ℝ) ≤ V := by
    rw [hVdef]
    calc (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs2
  have hUge : (3 / 2 : ℝ) ≤ U := by
    rw [hUdef]
    calc (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ 1 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
  have hzle : z ≤ U / 64 := by
    rw [hzdef, hYdef, pow_add]
    have h1 : (1 / 2 : ℝ) ^ s ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hs2
        _ = 1 / 4 := by norm_num
    have h2 : (1 / 2 : ℝ) ^ δ ≤ 1 / 16 := by
      calc (1 / 2 : ℝ) ^ δ ≤ (1 / 2 : ℝ) ^ 4 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hδ
        _ = 1 / 16 := by norm_num
    have hmul : (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ δ ≤ 1 / 64 := by
      calc (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ δ ≤ (1 / 4 : ℝ) * (1 / 16) :=
            mul_le_mul h1 h2 (pow_nonneg (by norm_num) δ) (by norm_num)
        _ = 1 / 64 := by norm_num
    nlinarith [hUpos, hmul]
  have hcoeff : 0 < V * (2 * U - z - 1) := by
    apply mul_pos hVpos
    linarith [hzle, hUge]
  have hcbound : c < (2 + 2 * z - 4 / V) / (2 * U - z - 1) := by
    have h1 : V * (2 * U - z - 1) * c < 2 * V + 2 * z * V - 4 := by
      have h2 : V * (2 * U - z - 1) * c + 4 - 2 * V - 2 * z * V < 0 := by
        have h3 : (0:ℝ) < 1 - X := by linarith
        nlinarith [hDAneg, h3]
      linarith
    rw [lt_div_iff₀ (by linarith [hzle, hUge] : (0:ℝ) < 2 * U - z - 1)]
    have hVne : V ≠ 0 := ne_of_gt hVpos
    field_simp
    nlinarith [h1, hVpos]
  -- scaled f(z) decreasing, bound at z₀ = 1/(X V)
  set e : ℝ := (1 / 2 : ℝ) ^ δ with hedef
  have hepos : 0 < e := by positivity
  have hele : e ≤ 1 / 16 := by
    rw [hedef]
    calc (1 / 2 : ℝ) ^ δ ≤ (1 / 2 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hδ
      _ = 1 / 16 := by norm_num
  have hUeq : U = z * (2 : ℝ) ^ (s + δ) := by
    have hYeq : Y = 1 / (2 : ℝ) ^ (s + δ) := by
      rw [hYdef, div_pow]; norm_num
    rw [hzdef, hYeq]
    field_simp
  have hXeq : X = 1 / (2 : ℝ) ^ a := by rw [hXdef, div_pow]; norm_num
  have hfbound : (2 : ℝ) ^ δ * c
      < (2 - 4 / V + 2 * (1 / (X * V))) / ((2 : ℝ) ^ (s + 1) * (1 / (X * V)) - (1 / (X * V) + 1) * e) := by
    have hA : (0:ℝ) < 2 - 4 / V := by
      rw [sub_pos, div_lt_iff₀ hVpos]
      linarith [hVge]
    have hB : (8:ℝ) ≤ (2 : ℝ) ^ (s + 1) := by
      calc (8:ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ (s + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hBz : (2 : ℝ) ^ (s + 1) * z = 2 * e * U := by
      have hYeq : Y = e / (2 : ℝ) ^ s := by
        rw [hYdef, hedef, pow_add, div_pow]
        field_simp
        ring
      rw [hzdef, hYeq]
      field_simp
      rw [pow_add]
      ring
    have hden1 : (0:ℝ) < (2 : ℝ) ^ (s + 1) * z - (z + 1) * e := by
      rw [hBz]
      nlinarith [mul_pos hepos (show (0:ℝ) < 2 * U - z - 1 by linarith [hzle, hUge])]
    have hden0 : (0:ℝ) < (2 : ℝ) ^ (s + 1) * (1 / (X * V)) - (1 / (X * V) + 1) * e := by
      have hz0pos : 0 < 1 / (X * V) := by positivity
      have hBz0 : 64 / 9 ≤ (2 : ℝ) ^ (s + 1) * (1 / (X * V)) := by
        have h1X : (2:ℝ) ≤ 1 / X := by
          rw [hXeq]
          field_simp
          calc (2:ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha1
        have hBV : 32 / 9 ≤ (2 : ℝ) ^ (s + 1) / V := by
          have heq : (2 : ℝ) ^ (s + 1) / V = 2 * (4 / 3 : ℝ) ^ s := by
            have h43V : (4 / 3 : ℝ) ^ s * V = (2 : ℝ) ^ s := by
              rw [hVdef, ← mul_pow]; norm_num
            rw [div_eq_iff hVpos.ne']
            have h2seq : (2 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ s := by
              rw [pow_add]; norm_num; ring
            have h43V' : (4 / 3 : ℝ) ^ s * (3 / 2 : ℝ) ^ s = (2 : ℝ) ^ s := h43V
            linear_combination h2seq - 2 * h43V'
          rw [heq]
          have h43 : (4 / 3 : ℝ) ^ 2 ≤ (4 / 3 : ℝ) ^ s :=
            pow_le_pow_right₀ (by norm_num) hs2
          nlinarith [h43]
        have heq : (2 : ℝ) ^ (s + 1) * (1 / (X * V)) = ((2 : ℝ) ^ (s + 1) / V) * (1 / X) := by
          field_simp
        rw [heq]
        nlinarith [mul_le_mul hBV h1X (by norm_num) (by positivity)]
      nlinarith [hBz0, hz0pos, hB, hele, hepos,
        mul_pos hz0pos (show (0:ℝ) < (2 : ℝ) ^ (s + 1) - e - 7 by linarith)]
    have hscaled : (2 : ℝ) ^ δ * c < (2 - 4 / V + 2 * z) / ((2 : ℝ) ^ (s + 1) * z - (z + 1) * e) := by
      rw [lt_div_iff₀ hden1]
      have h2δ : (2 : ℝ) ^ δ = 1 / e := by
        rw [hedef, div_pow]; norm_num
      have hc1 : c * (2 * U - z - 1) < 2 + 2 * z - 4 / V := by
        rw [lt_div_iff₀ (by linarith [hzle, hUge] : (0:ℝ) < 2 * U - z - 1)] at hcbound
        linarith [hcbound]
      rw [hUeq] at hc1
      have hpow : (2 : ℝ) ^ (s + δ) = (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ δ / 2 := by
        rw [pow_add, pow_add]; ring
      rw [hpow] at hc1
      have h2δpos : (0:ℝ) < (2 : ℝ) ^ δ := by positivity
      have he2 : (2 : ℝ) ^ δ * e = 1 := by
        rw [hedef, div_pow]; simp
      have hgoal_eq : (2 : ℝ) ^ δ * c * ((2 : ℝ) ^ (s + 1) * z - (z + 1) * e)
          = c * ((2 : ℝ) ^ (s + 1) * z * (2 : ℝ) ^ δ - (z + 1)) := by
        linear_combination -c * (z + 1) * he2
      rw [hgoal_eq]
      ring_nf at hc1 ⊢
      linarith [hc1]
    refine lt_of_lt_of_le hscaled ?_
    rw [div_le_div_iff₀ hden1 hden0]
    have hz0 : (1:ℝ) / (X * V) ≤ z := le_of_lt hzgt
    nlinarith [hz0, hA, hB, hele, hzpos,
      mul_nonneg (sub_nonneg.mpr hz0)
        (show (0:ℝ) ≤ (2 - 4 / V) * ((2 : ℝ) ^ (s + 1) - e) + 2 * e by
          apply add_nonneg _ (by linarith)
          exact mul_nonneg hA.le (by linarith))]
  -- evaluate f(z₀) in cases a = 1, a ≥ 2
  have hz0eq : 1 / (X * V) = (2 : ℝ) ^ a / V := by
    rw [hXeq]; field_simp
  rw [hz0eq] at hfbound
  by_cases haeq : a = 1
  · subst haeq
    simp at hfbound
    have h1 : (2 - 4 / V + 2 * (2 / V)) / ((2 : ℝ) ^ (s + 1) * (2 / V) - (2 / V + 1) * e)
        = 2 * V / ((2 : ℝ) ^ (s + 2) - (2 + V) * e) := by
      field_simp
      ring_nf
    rw [h1] at hfbound
    refine lt_of_lt_of_le hfbound ?_
    have hVratio : V ≤ 9 / 64 * (2 : ℝ) ^ (s + 2) := by
      have h43 : (16 / 9 : ℝ) ≤ (4 / 3 : ℝ) ^ s := by
        calc (16 / 9 : ℝ) = (4 / 3 : ℝ) ^ 2 := by norm_num
          _ ≤ (4 / 3 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs2
      have heq : (4 / 3 : ℝ) ^ s * V = (2 : ℝ) ^ s := by
        rw [hVdef, ← mul_pow]; norm_num
      have heq2 : (2 : ℝ) ^ (s + 2) = 4 * (2 : ℝ) ^ s := by
        rw [pow_add]; norm_num; ring
      nlinarith [mul_le_mul_of_nonneg_right h43 hVpos.le, heq, heq2, hVpos]
    have hden : (0:ℝ) < (2 : ℝ) ^ (s + 2) - (2 + V) * e := by
      have h2s : (16:ℝ) ≤ (2 : ℝ) ^ (s + 2) := by
        calc (16:ℝ) = (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (2 : ℝ) ^ (s + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [h2s, hVratio, hele, hepos, hVpos]
    rw [div_le_iff₀ hden]
    have h2s : (0:ℝ) < (2 : ℝ) ^ s := by positivity
    have h2s16 : (16:ℝ) ≤ (2 : ℝ) ^ (s + 2) := by
      calc (16:ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (s + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [hVratio, h2s16, hele, hepos, hVpos]
  · have ha2 : 2 ≤ a := by omega
    refine lt_of_lt_of_le hfbound ?_
    have hfeq : (2 - 4 / V + 2 * ((2 : ℝ) ^ a / V))
        / ((2 : ℝ) ^ (s + 1) * ((2 : ℝ) ^ a / V) - ((2 : ℝ) ^ a / V + 1) * e)
        = (2 * V - 4 + (2 : ℝ) ^ (a + 1)) / ((2 : ℝ) ^ (s + a + 1) - ((2 : ℝ) ^ a + V) * e) := by
      field_simp
      ring_nf
    rw [hfeq]
    set T : ℝ := (2 : ℝ) ^ (s + a + 1) with hTdef
    have hTpos : 0 < T := by positivity
    have hnum : 2 * V - 4 + (2 : ℝ) ^ (a + 1) ≤ 25 / 64 * T := by
      have h1 : 2 * V ≤ 9 / 64 * T := by
        rw [hTdef, hVdef]
        have h43 : (3 / 4 : ℝ) ^ s ≤ 9 / 16 := by
          calc (3 / 4 : ℝ) ^ s ≤ (3 / 4 : ℝ) ^ 2 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hs2
            _ = 9 / 16 := by norm_num
        have h2a : (1 / 2 : ℝ) ^ a ≤ 1 / 4 := by
          calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 2 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ha2
            _ = 1 / 4 := by norm_num
        have heq : (2 : ℝ) ^ (s + a + 1) = 2 * 2 ^ s * 2 ^ a := by
          rw [pow_add, pow_add]; ring
        rw [heq]
        have h2s : (0:ℝ) < (2 : ℝ) ^ s := by positivity
        have h2a' : (0:ℝ) < (2 : ℝ) ^ a := by positivity
        have hVeq : (3 / 2 : ℝ) ^ s = (3 / 4 : ℝ) ^ s * (2 : ℝ) ^ s := by
          rw [← mul_pow]; norm_num
        rw [hVeq]
        have h2a4 : (4:ℝ) ≤ (2 : ℝ) ^ a := by
          calc (4:ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha2
        nlinarith [mul_le_mul_of_nonneg_right h43 h2s.le,
          mul_le_mul_of_nonneg_left h2a4 h2s.le, h2s]
      have h2 : (2 : ℝ) ^ (a + 1) ≤ 1 / 4 * T := by
        rw [hTdef]
        have heq : (2 : ℝ) ^ (s + a + 1) = (2 : ℝ) ^ (a + 1) * (2 : ℝ) ^ s := by
          rw [← pow_add]; congr 1; ring
        rw [heq]
        have h2s : (4:ℝ) ≤ (2 : ℝ) ^ s := by
          calc (4:ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs2
        have h2a1 : (0:ℝ) < (2 : ℝ) ^ (a + 1) := by positivity
        nlinarith [h2s, h2a1]
      linarith
    have hden : 2023 / 2048 * T ≤ T - ((2 : ℝ) ^ a + V) * e := by
      have h1 : ((2 : ℝ) ^ a + V) * e ≤ 25 / 2048 * T := by
        have h2 : (2 : ℝ) ^ a ≤ 1 / 8 * T := by
          rw [hTdef]
          have heq : (2 : ℝ) ^ (s + a + 1) = (2 : ℝ) ^ a * (2 : ℝ) ^ (s + 1) := by
            rw [← pow_add]; congr 1; ring
          rw [heq]
          have h2s : (8:ℝ) ≤ (2 : ℝ) ^ (s + 1) := by
            calc (8:ℝ) = (2 : ℝ) ^ 3 := by norm_num
              _ ≤ (2 : ℝ) ^ (s + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h2a : (0:ℝ) < (2 : ℝ) ^ a := by positivity
          nlinarith [h2s, h2a]
        have h3 : V ≤ 9 / 128 * T := by
          rw [hTdef, hVdef]
          have h43 : (3 / 4 : ℝ) ^ s ≤ 9 / 16 := by
            calc (3 / 4 : ℝ) ^ s ≤ (3 / 4 : ℝ) ^ 2 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hs2
              _ = 9 / 16 := by norm_num
          have heq : (2 : ℝ) ^ (s + a + 1) = 2 * 2 ^ s * 2 ^ a := by
            rw [pow_add, pow_add]; ring
          rw [heq]
          have h2s : (0:ℝ) < (2 : ℝ) ^ s := by positivity
          have h2a : (4:ℝ) ≤ (2 : ℝ) ^ a := by
            calc (4:ℝ) = (2 : ℝ) ^ 2 := by norm_num
              _ ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha2
          have hVeq : (3 / 2 : ℝ) ^ s = (3 / 4 : ℝ) ^ s * (2 : ℝ) ^ s := by
            rw [← mul_pow]; norm_num
          rw [hVeq]
          nlinarith [mul_le_mul_of_nonneg_right h43 h2s.le,
            mul_le_mul_of_nonneg_left h2a h2s.le, h2s]
        nlinarith [h2, h3, hele, hepos, hTpos]
      linarith
    have hdenpos : (0:ℝ) < T - ((2 : ℝ) ^ a + V) * e := by
      linarith [hden, hTpos]
    rw [div_le_iff₀ hdenpos]
    nlinarith [hnum, hden, hTpos]

set_option maxHeartbeats 6400000 in
/-- Lower bound: some winning `c` at `δ ≥ 4` exceeds `(5/24) 2^-δ`
(main tuple `s = 2, a = 1`, `d` minimal with `z = (3/2)^d 2^{-(δ+2)} > 8/9`). -/
theorem win_lower {δ : ℕ} (hδ : 4 ≤ δ) :
    ∃ c : ℝ, Win δ c ∧ 5 / 24 / (2 : ℝ) ^ δ < c := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, 8 / 9 * (2 : ℝ) ^ (δ + 2) < (3 / 2 : ℝ) ^ d := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8 / 9 * (2 : ℝ) ^ (δ + 2))
      (show (1:ℝ) < 3 / 2 by norm_num)
    exact ⟨n, hn⟩
  classical
  have hex : ∃ d : ℕ, 8 / 9 * (2 : ℝ) ^ (δ + 2) < (3 / 2 : ℝ) ^ d := ⟨d, hd⟩
  set d₀ := Nat.find hex with hd₀def
  have hd₀ : 8 / 9 * (2 : ℝ) ^ (δ + 2) < (3 / 2 : ℝ) ^ d₀ := Nat.find_spec hex
  have hd₀min : ∀ m < d₀, ¬ 8 / 9 * (2 : ℝ) ^ (δ + 2) < (3 / 2 : ℝ) ^ m :=
    fun m hm => Nat.find_min hex hm
  set U : ℝ := (3 / 2 : ℝ) ^ d₀ with hUdef
  set z : ℝ := U / (2 : ℝ) ^ (δ + 2) with hzdef
  set e : ℝ := (1 / 2 : ℝ) ^ δ with hedef
  have hUpos : 0 < U := by positivity
  have h2δ : (0:ℝ) < (2 : ℝ) ^ δ := by positivity
  have hz1 : 8 / 9 < z := by
    rw [hzdef, lt_div_iff₀ (by positivity)]
    have := hd₀
    rw [hUdef] at this ⊢
    linarith [this]
  have hd₀1 : 1 ≤ d₀ := by
    by_contra h
    push_neg at h
    have hd0eq : d₀ = 0 := by omega
    have hU1 : U = 1 := by rw [hUdef, hd0eq]; norm_num
    rw [hU1] at hd₀
    have h1 : (64:ℝ) ≤ (2 : ℝ) ^ (δ + 2) := by
      calc (64:ℝ) = (2 : ℝ) ^ 6 := by norm_num
        _ ≤ (2 : ℝ) ^ (δ + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [hd₀, h1]
  have hz2 : z ≤ 4 / 3 := by
    have hprev := hd₀min (d₀ - 1) (by omega)
    push_neg at hprev
    have hUeq : U = 3 / 2 * (3 / 2 : ℝ) ^ (d₀ - 1) := by
      rw [hUdef, ← pow_succ']
      congr 1
      omega
    rw [hzdef, div_le_iff₀ (by positivity)]
    rw [hUeq]
    have hmul := mul_le_mul_of_nonneg_left hprev (show (0:ℝ) ≤ 3 / 2 by norm_num)
    ring_nf at hmul
    ring_nf
    linarith [hmul]
  have hUge : 512 / 9 ≤ U := by
    have h1 : (64:ℝ) ≤ (2 : ℝ) ^ (δ + 2) := by
      calc (64:ℝ) = (2 : ℝ) ^ 6 := by norm_num
        _ ≤ (2 : ℝ) ^ (δ + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hzU : z * (2 : ℝ) ^ (δ + 2) = U := by
      rw [hzdef]; field_simp
    nlinarith [hz1, h1, hzU, h2δ]
  have hzU : U = 4 * z * (2 : ℝ) ^ δ := by
    rw [hzdef]
    field_simp
    rw [pow_add]
    ring
  have hze : z = U * e / 4 := by
    rw [hzdef, hedef, div_pow]
    field_simp
    rw [pow_add]
    ring
  set lo : ℝ := 1 / (U - 17 / 18) with hlodef
  set cDA : ℝ := (2 * z + 2 / 9) / (2 * U - z - 1) with hcDAdef
  set cDM : ℝ := 10 / (9 * (U - 1)) with hcDMdef
  set hi : ℝ := min cDA cDM with hidef
  have hU1 : (1:ℝ) < U := by linarith [hUge]
  have hlo_pos : 0 < lo := by
    rw [hlodef]
    exact div_pos one_pos (by linarith)
  have hhi_lo : lo < hi := by
    rw [hidef, lt_min_iff]
    constructor
    · rw [hlodef, hcDAdef, div_lt_div_iff₀ (by linarith) (by linarith [hUge, hz2])]
      nlinarith [hz1, hUge, mul_pos (sub_pos.mpr hz1) (show (0:ℝ) < 2 * U - 8 / 9 by linarith)]
    · rw [hlodef, hcDMdef, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith [hUge]
  have hhi_scaled : 5 / 24 / (2 : ℝ) ^ δ < hi := by
    rw [hidef, lt_min_iff]
    constructor
    · rw [hcDAdef, div_lt_div_iff₀ h2δ (by linarith [hUge, hz2])]
      rw [hzU] at *
      nlinarith [hz1, hz2, h2δ, mul_nonneg (sub_nonneg.mpr hz2) h2δ.le]
    · rw [hcDMdef, div_lt_div_iff₀ h2δ (by linarith)]
      rw [hzU] at *
      nlinarith [hz1, hz2, h2δ]
  obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt hhi_lo hhi_scaled)
  have hclo : lo < c := lt_of_le_of_lt (le_max_left _ _) hc1
  have hcscaled : 5 / 24 / (2 : ℝ) ^ δ < c := lt_of_le_of_lt (le_max_right _ _) hc1
  have hchi : c < hi := hc2
  have hcDA : c < cDA := lt_of_lt_of_le hchi (min_le_left _ _)
  have hcDM : c < cDM := lt_of_lt_of_le hchi (min_le_right _ _)
  have hcpos : 0 < c := lt_trans hlo_pos hclo
  have hc2' : c < 2 := by
    have : cDM ≤ 10 / 503 := by
      rw [hcDMdef, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [hUge]
    linarith [hcDM, this]
  -- polynomial forms of the window bounds
  have hlo' : 1 < c * (U - 17 / 18) := by
    rw [hlodef] at hclo
    exact (div_lt_iff₀ (by linarith : (0:ℝ) < U - 17 / 18)).mp hclo
  have hcDA' : c * (2 * U - z - 1) < 2 * z + 2 / 9 := by
    rw [hcDAdef, lt_div_iff₀ (by linarith [hUge, hz2] : (0:ℝ) < 2 * U - z - 1)] at hcDA
    linarith [hcDA]
  have hcDM' : 9 * c * (U - 1) < 10 := by
    rw [hcDMdef, lt_div_iff₀ (by linarith : (0:ℝ) < 9 * (U - 1))] at hcDM
    nlinarith [hcDM]
  have hUc : U * c < 5120 / 4527 := by
    have h1 : U * c < 10 * U / (9 * (U - 1)) := by
      rw [lt_div_iff₀ (by linarith : (0:ℝ) < 9 * (U - 1))]
      nlinarith [hcDM', hUpos]
    have h2 : 10 * U / (9 * (U - 1)) ≤ 5120 / 4527 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [hUge]
    linarith
  have hc02 : c < 1 / 50 := by
    have : c < 10 / 503 := by
      have h1 : cDM ≤ 10 / 503 := by
        rw [hcDMdef, div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith [hUge]
      linarith [hcDM, h1]
    linarith
  have hUc1 : 1 + 17 * c / 18 < U * c := by nlinarith [hlo']
  refine ⟨c, ⟨hcpos, hc2', 2, 1, d₀, ?_⟩, hcscaled⟩
  intro σ hσ
  have hσ3 : σ ≤ 3 := by
    have : min (2 + 1) (2 + d₀) = 3 := by omega
    omega
  have hUeq2 : (3 / 2 : ℝ) ^ d₀ = U := rfl
  have heeq : (1 / 2 : ℝ) ^ δ = e := rfl
  have hU3 : (3 / 2 : ℝ) ^ (2 + d₀ - 3) = U * 2 / 3 := by
    have h1 : 2 + d₀ - 3 = d₀ - 1 := by omega
    rw [h1, hUdef]
    have h2 : (3 / 2 : ℝ) ^ d₀ = 3 / 2 * (3 / 2 : ℝ) ^ (d₀ - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h2]; ring
  interval_cases σ <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [betaACDE, betaDEAC, betaEACD, betaCDEA,
      iter_stepA, iter_stepC, iter_stepD, iter_stepE] <;>
    norm_num [pow_add, hUeq2, heeq, hU3] <;>
    field_simp <;>
    nlinarith [hz1, hz2, hUge, hlo', hcDA', hcDM', hUc, hc02, hUc1, hcpos, hUpos, hze, hzU,
      mul_pos hcpos (show (0:ℝ) < z by linarith),
      mul_pos hUpos (show (0:ℝ) < U * c - 1 - 17 * c / 18 by linarith),
      mul_pos (show (0:ℝ) < 36 * U ^ 2 - 36 * U * z - 34 * U + 35 * z by nlinarith [hUge, hz2])
        (show (0:ℝ) < c * (U - 17 / 18) - 1 by linarith),
      mul_lt_mul_of_pos_left hc02 (show (0:ℝ) < z by linarith),
      mul_lt_mul_of_pos_left hUc (show (0:ℝ) < z by linarith)]

/-- Scaled threshold bounds for `δ ≥ 4`: `5/24 < 2^δ thr δ ≤ 800/2023`. -/
theorem thr_bounds {δ : ℕ} (hδ : 4 ≤ δ) :
    5 / 24 / (2 : ℝ) ^ δ < thr δ ∧ thr δ ≤ 800 / 2023 / (2 : ℝ) ^ δ := by
  obtain ⟨c₀, hwin₀, hc₀⟩ := win_lower hδ
  have hbdd : BddAbove {c | Win δ c} := ⟨2, fun c hc => le_of_lt hc.2.1⟩
  constructor
  · exact lt_of_lt_of_le hc₀ (le_csSup hbdd hwin₀)
  · apply csSup_le ⟨c₀, hwin₀⟩
    intro c hc
    have h := win_upper hδ hc
    rw [le_div_iff₀ (by positivity : (0:ℝ) < (2 : ℝ) ^ δ)]
    linarith [h]

/-- `thr` is strictly decreasing at `δ ≥ 4`, and with the inclusion
`W_{δ+1} ⊆ W_δ` the inclusion is proper. -/
theorem thr_strict {δ : ℕ} (hδ : 4 ≤ δ)
    (hincl : ∀ c : ℝ, Win (δ + 1) c → Win δ c) :
    thr (δ + 1) < thr δ ∧ ∃ c : ℝ, Win δ c ∧ ¬ Win (δ + 1) c := by
  obtain ⟨hlo, hhi⟩ := thr_bounds hδ
  obtain ⟨hlo1, hhi1⟩ := thr_bounds (show 4 ≤ δ + 1 by omega)
  have h2δ : (0:ℝ) < (2 : ℝ) ^ δ := by positivity
  have hstrict : thr (δ + 1) < thr δ := by
    have hpow : (2 : ℝ) ^ (δ + 1) = 2 * (2 : ℝ) ^ δ := by rw [pow_add]; norm_num; ring
    rw [hpow] at hhi1
    have h1 : 800 / 2023 / (2 * (2 : ℝ) ^ δ) < 5 / 24 / (2 : ℝ) ^ δ := by
      rw [div_lt_div_iff₀ (by positivity) h2δ]
      nlinarith [h2δ]
    linarith [hhi1, h1, hlo]
  refine ⟨hstrict, ?_⟩
  obtain ⟨c₀, hwin₀, hc₀⟩ := win_lower hδ
  have hbdd : BddAbove {c | Win δ c} := ⟨2, fun c hc => le_of_lt hc.2.1⟩
  by_contra hcon
  push_neg at hcon
  have hle : thr δ ≤ thr (δ + 1) := by
    apply csSup_le ⟨c₀, hwin₀⟩
    intro c hc
    have hc1 : Win (δ + 1) c := hcon c hc
    exact le_csSup ⟨2, fun x hx => le_of_lt hx.2.1⟩ hc1
  linarith [hstrict, hle]

end WStrictness
