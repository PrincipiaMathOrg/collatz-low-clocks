import Mathlib
import Collatz.Community.Ledger.EpeakPiecewiseK

/-!
# E_peak piecewise-K pair forms, theta, saturation (abstract core)

Pair closed forms from n-f7b8b7f894, with `f_5 = -19/54 + 31K/8`
(the printed `-7/27` is an arithmetic slip, per the landed
`EpeakPiecewiseK`). Gap-line identification, the finite-scan
theta range `(1.49, 1.52)` (scan `s = 16..64`, not an all-`s`
theorem), and the saturation identification are explicit
consumer hypotheses, not proved here. No Q(B)/ChartAsk claim.
-/

namespace EpeakPairForms

open EpeakPiecewiseK

/-- Explicit active lines `j = 0..5` (imported, restated). -/
theorem f_lines (K : ℝ) :
    f 0 K = 5/8 ∧ f 1 K = 1/4 + K/8 ∧ f 2 K = 3*K/8 ∧
    f 3 K = -1/6 + 7*K/8 ∧ f 4 K = -5/18 + 15*K/8 ∧
    f 5 K = -19/54 + 31*K/8 :=
  ⟨f_val_0 K, f_val_1 K, f_val_2 K, f_val_3 K, f_val_4 K, f_val_5 K⟩

/-- Breakpoints `3^(1-j)` for `j = 0..5`. -/
theorem breakpoints :
    (3 : ℝ) ^ (1 - (0 : ℤ)) = 3 ∧ (3 : ℝ) ^ (1 - (1 : ℤ)) = 1 ∧
    (3 : ℝ) ^ (1 - (2 : ℤ)) = 1/3 ∧ (3 : ℝ) ^ (1 - (3 : ℤ)) = 1/9 ∧
    (3 : ℝ) ^ (1 - (4 : ℤ)) = 1/27 ∧ (3 : ℝ) ^ (1 - (5 : ℤ)) = 1/81 := by
  norm_num

/-- Pair slope/intercept quantities (abstract parameters). -/
structure PairData where
  Uc : ℝ
  K : ℝ
  V : ℝ
  T : ℝ
  Y : ℝ
  Yc : ℝ
  P : ℝ
  j : ℤ
  fj : ℝ

namespace PairData

noncomputable def aA (p : PairData) : ℝ :=
  -3 * p.Uc / 2 - 1/4 - p.K / 4 + p.K * (2 : ℝ) ^ (p.j - 2)
    + (3/2 : ℝ) ^ (2 - p.j)

noncomputable def bA (p : PairData) : ℝ := 4 * p.fj + 3/2 - 3 / p.V

noncomputable def bD (p : PairData) : ℝ :=
  p.bA - (4 * p.fj + 2 - (2 + p.T) / p.V)

noncomputable def aD (p : PairData) : ℝ :=
  p.aA + (2 * p.Uc - p.K / 2 + p.K / 4 - p.K * (2 : ℝ) ^ (p.j - 2)
    - (3/2 : ℝ) ^ (2 - p.j) - (1 - p.Y) / p.V + p.Yc * p.P / (4 * p.V))

theorem bA_sub_bD (p : PairData) :
    p.bA - p.bD = 4 * p.fj + 2 - (2 + p.T) / p.V := by
  unfold bD; ring

theorem aD_sub_aA (p : PairData) :
    p.aD - p.aA = 2 * p.Uc - p.K / 2 + p.K / 4
      - p.K * (2 : ℝ) ^ (p.j - 2) - (3/2 : ℝ) ^ (2 - p.j)
      - (1 - p.Y) / p.V + p.Yc * p.P / (4 * p.V) := by
  unfold aD; ring

/-- Simplified `aD`: the `K`-power and `(3/2)`-power terms cancel. -/
theorem aD_eq (p : PairData) :
    p.aD = p.Uc / 2 - 1/4 - p.K / 2 - (1 - p.Y) / p.V
      + p.Yc * p.P / (4 * p.V) := by
  unfold aD aA; ring

theorem aA_neg (p : PairData) (hUc : 4 ≤ p.Uc) (hK : 0 ≤ p.K)
    (hterm : p.K * (2 : ℝ) ^ (p.j - 2) + (3/2 : ℝ) ^ (2 - p.j) ≤ 5) :
    p.aA < 0 := by
  unfold aA; linarith

theorem aD_pos (p : PairData) (hUc : 5 ≤ p.Uc) (hK : p.K ≤ 3)
    (hY : (1 - p.Y) / p.V ≤ 1 / 4) (hP : 0 ≤ p.Yc * p.P / (4 * p.V)) :
    0 < p.aD := by
  rw [aD_eq]; linarith

/-- Pair crossing value (scaled by `1/4`, matching `bA = 4 f_j + ...`). -/
noncomputable def epair (p : PairData) : ℝ :=
  (p.aD * p.bA - p.aA * p.bD) / (4 * (p.aD - p.aA))

/-- Theta deficit `theta_j = (f_j - Epair_j) * V`, by definition;
the finite-scan range is a consumer hypothesis below. -/
noncomputable def theta (p : PairData) : ℝ := (p.fj - p.epair) * p.V

theorem epair_eq (p : PairData) (hV : p.V ≠ 0) :
    p.epair = p.fj - p.theta / p.V := by
  unfold theta; field_simp; ring

/-- Finite-scan theta range (explicit hypothesis, scan range only)
gives the pair upper bound `Epair_j ≤ f_j - 1.49/V`. -/
theorem epair_le_of_theta (p : PairData) (hV : 0 < p.V)
    (hlo : 149 / 100 < p.theta) (hhi : p.theta < 152 / 100) :
    p.fj - (152 / 100) / p.V < p.epair ∧
    p.epair < p.fj - (149 / 100) / p.V := by
  rw [epair_eq p (ne_of_gt hV)]
  constructor <;> gcongr <;> linarith [hlo, hhi]

/-- Saturation: explicit identification hypothesis gives
`|Epair_0 - E_inf| < 2/Uc`. -/
theorem saturation (epair0 einf Uc δ : ℝ) (hUc : 0 < Uc)
    (hid : epair0 = einf + δ) (hδ : |δ| < 2 / Uc) :
    |epair0 - einf| < 2 / Uc := by
  rw [hid]; simpa using hδ

end PairData

end EpeakPairForms
