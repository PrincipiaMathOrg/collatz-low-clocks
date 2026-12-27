import Mathlib.Tactic

namespace CollatzConjecture.GammaKThresholds

/-- Finite-`k` Gamma from n-aea10b1451. Pure rational arithmetic;
identification with any concrete excess/persistence data is a caller
hypothesis, not established here. -/
noncomputable def Gamma (k : ℕ) : ℝ :=
  1 / (1 - (549 / 2500 + 1049 / (8000 * k)) * 317 / 200)

theorem denom_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 - (549 / 2500 + 1049 / (8000 * (k : ℝ))) * 317 / 200 := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : (1049:ℝ) / (8000 * k) ≤ 1049 / 8000 := by
    rw [div_le_div_iff_of_pos_left (by norm_num) (by positivity)
      (by norm_num : (0:ℝ) < 8000)]
    nlinarith [hkpos, show (1:ℝ) ≤ k by exact_mod_cast hk]
  nlinarith [h1]

theorem gamma_antitone {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) :
    Gamma n ≤ Gamma m := by
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm
  have hnpos : (0:ℝ) < n := by exact_mod_cast (le_trans hm h)
  have hfrac : (1049:ℝ) / (8000 * n) ≤ 1049 / (8000 * m) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : (m:ℝ) ≤ n := by exact_mod_cast h
    nlinarith [this]
  unfold Gamma
  apply one_div_le_one_div_of_le (denom_pos hm)
  nlinarith [hfrac]

theorem gamma_lt_1534_iff {k : ℕ} (hk : 1 ≤ k) :
    Gamma k < 1534 / 1000 ↔ 4776 ≤ k := by
  constructor
  · intro h
    by_contra hlt
    have hle : Gamma 4775 ≤ Gamma k := gamma_antitone hk (by omega)
    have hv : (1534 / 1000 : ℝ) ≤ Gamma 4775 := by norm_num [Gamma]
    linarith
  · intro h
    have hle : Gamma k ≤ Gamma 4776 := gamma_antitone (by norm_num) h
    have hv : Gamma 4776 < (1534 / 1000 : ℝ) := by norm_num [Gamma]
    linarith

theorem gamma_lt_154_iff {k : ℕ} (hk : 1 ≤ k) :
    Gamma k < 154 / 100 ↔ 81 ≤ k := by
  constructor
  · intro h
    by_contra hlt
    have hle : Gamma 80 ≤ Gamma k := gamma_antitone hk (by omega)
    have hv : (154 / 100 : ℝ) ≤ Gamma 80 := by norm_num [Gamma]
    linarith
  · intro h
    have hle : Gamma k ≤ Gamma 81 := gamma_antitone (by norm_num) h
    have hv : Gamma 81 < (154 / 100 : ℝ) := by norm_num [Gamma]
    linarith

theorem gamma_lt_155_iff {k : ℕ} (hk : 1 ≤ k) :
    Gamma k < 155 / 100 ↔ 31 ≤ k := by
  constructor
  · intro h
    by_contra hlt
    have hle : Gamma 30 ≤ Gamma k := gamma_antitone hk (by omega)
    have hv : (155 / 100 : ℝ) ≤ Gamma 30 := by norm_num [Gamma]
    linarith
  · intro h
    have hle : Gamma k ≤ Gamma 31 := gamma_antitone (by norm_num) h
    have hv : Gamma 31 < (155 / 100 : ℝ) := by norm_num [Gamma]
    linarith

theorem gamma_lt_15339_iff {k : ℕ} (hk : 1 ≤ k) :
    Gamma k < 15339 / 10000 ↔ 204016 ≤ k := by
  constructor
  · intro h
    by_contra hlt
    have hle : Gamma 204015 ≤ Gamma k := gamma_antitone hk (by omega)
    have hv : (15339 / 10000 : ℝ) ≤ Gamma 204015 := by norm_num [Gamma]
    linarith
  · intro h
    have hle : Gamma k ≤ Gamma 204016 := gamma_antitone (by norm_num) h
    have hv : Gamma 204016 < (15339 / 10000 : ℝ) := by norm_num [Gamma]
    linarith

end CollatzConjecture.GammaKThresholds
