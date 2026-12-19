import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsFactor

/- Companion to TwoThetaEpsFactor (lean-e4e3bab9656a):
positivity and xEps<1 packaging for the a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-18; e4e3 landed 4d69bdd3. -/

theorem sEps_pos {θ : ℝ} (hx : xEps θ < 1) (d : ℕ) :
    0 < sEps θ d := by
  unfold sEps
  apply mul_pos (by positivity)
  exact div_pos (xEps_pos θ) (by linarith)

theorem fAEps_pos {θ ρ : ℝ} (hρ : 0 < ρ) (hx : xEps θ < 1) :
    0 < fAEps θ ρ := by
  unfold fAEps
  apply add_pos
  · apply mul_pos (div_pos (by linarith) hρ)
    exact add_pos (add_pos (sEps_pos hx 1) (sEps_pos hx 2))
      (sEps_pos hx 3)
  · exact div_pos (by positivity) hρ

theorem fDEps_pos {θ ρ : ℝ} (hρ : 0 < ρ) (hx : xEps θ < 1) :
    0 < fDEps θ ρ := by
  unfold fDEps
  apply add_pos
  · exact mul_pos (by linarith) (sEps_pos hx 4)
  · exact mul_pos hρ (by positivity)

theorem xEps_43_lt_one : xEps (4 / 3) < 1 := by
  have hx0 : (1 / 3) * (3 / 2 : ℝ) ^ (4 / 3 : ℝ)
      ≤ 5724 / 10000 := by
    apply le_of_lt
    apply lt_of_pow_lt_eps (n := 3) (by norm_num)
    rw [x0_pow_three]
    norm_num
  have h := xEps_le_of_x0_le hx0 (by norm_num)
  have hle : (5724 / 10000 : ℝ) * (5003 / 5000)
      ≤ 57275 / 100000 := by norm_num
  linarith

theorem xEps_116_lt_one : xEps (11 / 6) < 1 := by
  have hx0 : (1 / 3) * (3 / 2 : ℝ) ^ (11 / 6 : ℝ)
      ≤ 7010 / 10000 := by
    apply le_of_lt
    apply lt_of_pow_lt_eps (n := 6) (by norm_num)
    rw [x0_pow_six]
    norm_num
  have h := xEps_le_of_x0_le hx0 (by norm_num)
  have hle : (7010 / 10000 : ℝ) * (5003 / 5000)
      ≤ 70143 / 100000 := by norm_num
  linarith

theorem factor_eps_43_pos_lt_one :
    0 < fAEps (4 / 3) 5 ∧ fAEps (4 / 3) 5 < 1
      ∧ 0 < fDEps (4 / 3) 5 ∧ fDEps (4 / 3) 5 < 1 :=
  ⟨fAEps_pos (by norm_num) xEps_43_lt_one, factor_eps_43.1,
    fDEps_pos (by norm_num) xEps_43_lt_one, factor_eps_43.2⟩

theorem factor_eps_116_pos_lt_one :
    0 < fAEps (11 / 6) (35 / 4) ∧ fAEps (11 / 6) (35 / 4) < 1
      ∧ 0 < fDEps (11 / 6) (35 / 4)
      ∧ fDEps (11 / 6) (35 / 4) < 1 :=
  ⟨fAEps_pos (by norm_num) xEps_116_lt_one, factor_eps_116.1,
    fDEps_pos (by norm_num) xEps_116_lt_one, factor_eps_116.2⟩
