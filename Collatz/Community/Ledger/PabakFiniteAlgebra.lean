import Mathlib

/-! [lean-g] PABAK/PI-BI/OR-Yule/FM/phi-Scott finite algebra
(thinking-f consumer). Abstract finite algebra only; persistence,
gamma, StepOnS NOT established. Table entries (a,b,c,d), N=a+b+c+d.
sens = a/(a+c), spec = d/(b+d), ppv = a/(a+b). -/

namespace PabakFiniteAlgebra

noncomputable section

def po (a b c d : ℝ) : ℝ := (a + d) / (a + b + c + d)
def pe (a b c d : ℝ) : ℝ :=
  ((a + b) * (a + c) + (c + d) * (b + d)) / (a + b + c + d) ^ 2
def kappa (a b c d : ℝ) : ℝ := (po a b c d - pe a b c d) / (1 - pe a b c d)
def pabak (a b c d : ℝ) : ℝ := 2 * po a b c d - 1
def prevIndex (a b c d : ℝ) : ℝ := (a - d) / (a + b + c + d)
def biasIndex (a b c d : ℝ) : ℝ := (b - c) / (a + b + c + d)
def oddsRatio (a b c d : ℝ) : ℝ := a * d / (b * c)
def yuleQ (a b c d : ℝ) : ℝ :=
  (oddsRatio a b c d - 1) / (oddsRatio a b c d + 1)
def yuleY (a b c d : ℝ) : ℝ :=
  (Real.sqrt (oddsRatio a b c d) - 1) / (Real.sqrt (oddsRatio a b c d) + 1)
def sens (a b c d : ℝ) : ℝ := a / (a + c)
def spec (a b c d : ℝ) : ℝ := d / (b + d)
def ppv (a b c d : ℝ) : ℝ := a / (a + b)
def phiSq (a b c d : ℝ) : ℝ :=
  (a * d - b * c) ^ 2 / ((a + b) * (c + d) * (a + c) * (b + d))
def phi (a b c d : ℝ) : ℝ :=
  (a * d - b * c) / Real.sqrt ((a + b) * (c + d) * (a + c) * (b + d))
def scottPe (a b c d : ℝ) : ℝ :=
  ((a + b + (a + c)) / (2 * (a + b + c + d))) ^ 2
    + ((c + d + (b + d)) / (2 * (a + b + c + d))) ^ 2
def scottPi (a b c d : ℝ) : ℝ :=
  (po a b c d - scottPe a b c d) / (1 - scottPe a b c d)

/-- Balanced table 45/5/5/45. -/
theorem bal : po 45 5 5 45 = 9 / 10 ∧ pe 45 5 5 45 = 1 / 2
    ∧ kappa 45 5 5 45 = 4 / 5 ∧ pabak 45 5 5 45 = 4 / 5
    ∧ phiSq 45 5 5 45 = 16 / 25 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [po, pe, kappa, pabak, phiSq]

/-- Skew table 85/5/5/5: same po/PABAK, kappa drops, PI = 4/5. -/
theorem skew : po 85 5 5 5 = 9 / 10 ∧ pe 85 5 5 5 = 41 / 50
    ∧ kappa 85 5 5 5 = 4 / 9 ∧ pabak 85 5 5 5 = 4 / 5
    ∧ prevIndex 85 5 5 5 = 4 / 5 ∧ biasIndex 85 5 5 5 = 0
    ∧ phiSq 85 5 5 5 = 16 / 81 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [po, pe, kappa, pabak, prevIndex, biasIndex, phiSq]

/-- Bias table 45/10/0/45. -/
theorem bias : prevIndex 45 10 0 45 = 0 ∧ biasIndex 45 10 0 45 = 1 / 10
    ∧ pe 45 10 0 45 = 99 / 200 ∧ kappa 45 10 0 45 = 81 / 101
    ∧ phiSq 45 10 0 45 = 81 / 121 ∧ scottPi 45 10 0 45 = 4 / 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [prevIndex, biasIndex, pe, kappa, po, phiSq, scottPi, scottPe]

theorem phi_bias : phi 45 10 0 45 = 9 / 11 := by
  have h : Real.sqrt ((45 + 10 : ℝ) * (0 + 45) * (45 + 0) * (10 + 45))
      = 2475 := by
    rw [show ((45 + 10 : ℝ) * (0 + 45) * (45 + 0) * (10 + 45))
        = 2475 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [phi, h]

/-- OR = 81, Yule Q = 40/41, Y = 4/5 for both 9/1/1/9 and 18/2/1/9;
    second table sens = 18/19, spec = 9/11. -/
theorem or_yule : oddsRatio 9 1 1 9 = 81 ∧ yuleQ 9 1 1 9 = 40 / 41
    ∧ oddsRatio 18 2 1 9 = 81 ∧ yuleQ 18 2 1 9 = 40 / 41
    ∧ sens 18 2 1 9 = 18 / 19 ∧ spec 18 2 1 9 = 9 / 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [oddsRatio, yuleQ, sens, spec]

theorem yuleY_of_or81 {a b c d : ℝ} (h : oddsRatio a b c d = 81) :
    yuleY a b c d = 4 / 5 := by
  have hs : Real.sqrt (oddsRatio a b c d) = 9 := by
    rw [h, show (81 : ℝ) = 9 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [yuleY, hs]

theorem yuleY_tables : yuleY 9 1 1 9 = 4 / 5 ∧ yuleY 18 2 1 9 = 4 / 5 := by
  constructor
  · exact yuleY_of_or81 (by norm_num [oddsRatio])
  · exact yuleY_of_or81 (by norm_num [oddsRatio])

/-- Fowlkes-Mallows squared and F1 at ppv = 1/12, sens = 9/10. -/
theorem fm_f1 : (1 / 12 : ℝ) * (9 / 10) = 3 / 40
    ∧ 2 * (1 / 12 : ℝ) * (9 / 10) / (1 / 12 + 9 / 10) = 9 / 59 := by
  constructor <;> norm_num

/-- Generic: PABAK depends only on po; equal po gives equal PABAK
    even when kappa differs (bal vs skew above). -/
theorem pabak_eq_of_po_eq {a b c d a' b' c' d' : ℝ}
    (h : po a b c d = po a' b' c' d') :
    pabak a b c d = pabak a' b' c' d' := by
  unfold pabak; rw [h]

end

end PabakFiniteAlgebra
