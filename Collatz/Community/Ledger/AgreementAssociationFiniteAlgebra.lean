import Mathlib

/-!
# Agreement / association finite algebra

Abstract rational finite algebra for direction-, weighting-, tie-, modal- and
normalisation-sensitive agreement/association readouts.  No census data and no
persistence claim: every statement is either a general definition or an exact
rational example.

Conventions (flagged explicitly, since they are the point of the guard):
* `tauA` here uses denominator `C + D + Tx + Ty` (the delegated convention),
  not the all-pairs denominator.
* The "equal-sets" Ochiai/Kulczynski example is the equal-size case
  `A = B = 10`, `inter = 5`, giving `1 / 2`; literally equal sets
  (`inter = A = B`) would give `1`.
* Somers' D: `somersYX C D Tx Ty = (C - D) / (C + D + Ty)` and
  `somersXY C D Tx Ty = (C - D) / (C + D + Tx)`.
* Goodman–Kruskal lambda: `(modalSum - modalMarginal) / (n - modalMarginal)`.
* NMI variants are stated in rational form only (no square roots):
  min / mean / max / squared-sqrt normalisations.
-/

namespace AgreementAssociationFiniteAlgebra

/-- Tversky index with intersection, A-only and B-only counts and weights. -/
def tversky (inter aOnly bOnly α β : ℚ) : ℚ :=
  inter / (inter + α * aOnly + β * bOnly)

/-- Squared Ochiai (cosine) coefficient. -/
def ochiaiSq (inter A B : ℚ) : ℚ :=
  inter ^ 2 / (A * B)

/-- Kulczynski coefficient: mean of the two directional overlaps. -/
def kulczynski (inter A B : ℚ) : ℚ :=
  (inter / A + inter / B) / 2

/-- Kendall tau-a under the delegated denominator convention `C+D+Tx+Ty`. -/
def tauA (C D Tx Ty : ℚ) : ℚ :=
  (C - D) / (C + D + Tx + Ty)

/-- Goodman–Kruskal gamma. -/
def gammaGK (C D : ℚ) : ℚ :=
  (C - D) / (C + D)

/-- Squared Kendall tau-b. -/
def tauBSq (C D Tx Ty : ℚ) : ℚ :=
  (C - D) ^ 2 / ((C + D + Tx) * (C + D + Ty))

/-- Somers' D(Y|X) under the stated convention. -/
def somersYX (C D Ty : ℚ) : ℚ :=
  (C - D) / (C + D + Ty)

/-- Somers' D(X|Y) under the stated convention. -/
def somersXY (C D Tx : ℚ) : ℚ :=
  (C - D) / (C + D + Tx)

/-- Goodman–Kruskal lambda from modal sums. -/
def lambdaGK (modalSum modalMarginal n : ℚ) : ℚ :=
  (modalSum - modalMarginal) / (n - modalMarginal)

/-- Odds ratio of a 2×2 table `[[a, b], [c, d]]`. -/
def oddsRatio (a b c d : ℚ) : ℚ :=
  a * d / (b * c)

/-- Theil's uncertainty coefficient `U = I / H`. -/
def theilU (I H : ℚ) : ℚ :=
  I / H

/-- NMI with min-entropy normalisation. -/
def nmiMin (I Hx Hy : ℚ) : ℚ :=
  I / min Hx Hy

/-- NMI with mean-entropy normalisation. -/
def nmiMean (I Hx Hy : ℚ) : ℚ :=
  2 * I / (Hx + Hy)

/-- NMI with max-entropy normalisation. -/
def nmiMax (I Hx Hy : ℚ) : ℚ :=
  I / max Hx Hy

/-- Squared sqrt-normalised NMI, in rational form. -/
def nmiSqrtSq (I Hx Hy : ℚ) : ℚ :=
  I ^ 2 / (Hx * Hy)

/-! ## (1) Nested sets: inter = 5, A = 5, B = 20 (A-only = 0, B-only = 15) -/

theorem tversky_nested_10 : tversky 5 0 15 1 0 = 1 := by
  norm_num [tversky]

theorem tversky_nested_01 : tversky 5 0 15 0 1 = 1 / 4 := by
  norm_num [tversky]

theorem tversky_nested_half : tversky 5 0 15 (1 / 2) (1 / 2) = 2 / 5 := by
  norm_num [tversky]

theorem tversky_nested_11 : tversky 5 0 15 1 1 = 1 / 4 := by
  norm_num [tversky]

/-! ## (2) Ochiai / Kulczynski on the nested example, and equal-size case -/

theorem ochiaiSq_nested : ochiaiSq 5 5 20 = 1 / 4 := by
  norm_num [ochiaiSq]

theorem kulczynski_nested : kulczynski 5 5 20 = 5 / 8 := by
  norm_num [kulczynski]

theorem agreement_order :
    (1 / 4 : ℚ) < 2 / 5 ∧ (2 / 5 : ℚ) < 1 / 2 ∧ (1 / 2 : ℚ) < 5 / 8 ∧
      (5 / 8 : ℚ) < 1 := by
  norm_num

/-- Equal-size case `A = B = 10`, `inter = 5`: Ochiai² = 1/4, so Ochiai = 1/2
(positive root), and Kulczynski = 1/2. -/
theorem ochiaiSq_equal_size : ochiaiSq 5 10 10 = 1 / 4 := by
  norm_num [ochiaiSq]

theorem kulczynski_equal_size : kulczynski 5 10 10 = 1 / 2 := by
  norm_num [kulczynski]

/-! ## (3) C = 6, D = 2, Tx = 2, Ty = 0 -/

theorem tauA_example : tauA 6 2 2 0 = 2 / 5 := by
  norm_num [tauA]

theorem gammaGK_example : gammaGK 6 2 = 1 / 2 := by
  norm_num [gammaGK]

theorem tauBSq_example : tauBSq 6 2 2 0 = 1 / 5 := by
  norm_num [tauBSq]

theorem somersYX_example : somersYX 6 2 0 = 1 / 2 := by
  norm_num [somersYX]

theorem somersXY_example : somersXY 6 2 2 = 2 / 5 := by
  norm_num [somersXY]

/-! ## (4) Table [[45, 5], [35, 15]]
Column (Y) marginals 80, 20; row (X) marginals 50, 50; n = 100.
lambda_Y: modal Y marginal 80, per-row modal sum 45 + 35 = 80.
lambda_X: modal X marginal 50, per-column modal sum 45 + 15 = 60. -/

theorem lambdaY_example : lambdaGK (45 + 35) 80 100 = 0 := by
  norm_num [lambdaGK]

theorem oddsRatio_example : oddsRatio 45 5 35 15 = 27 / 7 := by
  norm_num [oddsRatio]

theorem lambdaX_example : lambdaGK (45 + 15) 50 100 = 1 / 5 := by
  norm_num [lambdaGK]

/-! ## (5) Hx = 2, Hy = 1, I = 1 (bits) -/

theorem theilU_YX : theilU 1 1 = 1 := by
  norm_num [theilU]

theorem theilU_XY : theilU 1 2 = 1 / 2 := by
  norm_num [theilU]

theorem nmiMin_example : nmiMin 1 2 1 = 1 := by
  norm_num [nmiMin]

theorem nmiMean_example : nmiMean 1 2 1 = 2 / 3 := by
  norm_num [nmiMean]

theorem nmiMax_example : nmiMax 1 2 1 = 1 / 2 := by
  norm_num [nmiMax]

theorem nmiSqrtSq_example : nmiSqrtSq 1 2 1 = 1 / 2 := by
  norm_num [nmiSqrtSq]

end AgreementAssociationFiniteAlgebra
