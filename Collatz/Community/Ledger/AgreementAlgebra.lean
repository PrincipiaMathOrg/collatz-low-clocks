import Mathlib

/- AC1/BP/Cohen-Scott/kappa_max/Krippendorff finite algebra
(lean-de3526e11bf9). Abstract rational algebra only;
persistence/gamma/StepOnS NOT claimed. Krippendorff values are
stated in explicit Do/De ratio form (source Do/De not pinned in
delegate), not as a definition-derived computation. -/

namespace AgreementAlgebra

def ac1 (po q : ℚ) : ℚ := (po - 2 * q * (1 - q)) / (1 - 2 * q * (1 - q))
def kappa (po pe : ℚ) : ℚ := (po - pe) / (1 - pe)
def bp (po k : ℚ) : ℚ := (po - 1 / k) / (1 - 1 / k)
def peCohen (a b : ℚ) : ℚ := a * b + (1 - a) * (1 - b)
def peScott (a b : ℚ) : ℚ := ((a + b) / 2) ^ 2 + ((2 - a - b) / 2) ^ 2
def alpha (dObs de : ℚ) : ℚ := 1 - dObs / de

theorem ac1_skew : ac1 (9/10) (9/10) = 36/41 ∧
    kappa (9/10) (peCohen (9/10) (9/10)) = 4/9 := by
  unfold ac1 kappa peCohen; norm_num

theorem ac1_balanced : ac1 (9/10) (1/2) = 4/5 := by
  unfold ac1; norm_num

theorem bp_values : bp (3/5) 2 = 1/5 ∧ bp (3/5) 3 = 2/5 ∧
    bp (9/10) 2 = 4/5 := by
  unfold bp; norm_num

theorem scott_sub_cohen (a b : ℚ) :
    peScott a b - peCohen a b = (a - b) ^ 2 / 2 := by
  unfold peScott peCohen; ring

theorem bias_example :
    kappa (9/10) (peCohen (9/20) (11/20)) = 81/101 ∧
    kappa (9/10) (peScott (9/20) (11/20)) = 4/5 ∧
    (81/101 : ℚ) > 4/5 ∧ (81/101 : ℚ) < 1 := by
  unfold kappa peCohen peScott; norm_num

theorem max_po_formula (p1 p2 : ℚ) (h : p1 ≤ p2) :
    1 - |p1 - p2| = 1 - (p2 - p1) := by
  rw [abs_of_nonpos (by linarith)]; ring

theorem bias_attains_max :
    1 - |(9/20 : ℚ) - 11/20| = 9/10 ∧
    kappa (9/10) (peCohen (9/20) (11/20)) = 81/101 := by
  unfold kappa peCohen; norm_num [abs_of_nonpos]

theorem alpha_bias {dObs de : ℚ} (hde : de ≠ 0)
    (h : dObs / de = 199/1000) : alpha dObs de = 801/1000 := by
  unfold alpha; rw [h]; norm_num

theorem alpha_skew {dObs de : ℚ} (hde : de ≠ 0)
    (h : dObs / de = 199/360) : alpha dObs de = 161/360 := by
  unfold alpha; rw [h]; norm_num

end AgreementAlgebra
