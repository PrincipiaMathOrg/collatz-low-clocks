import Mathlib

/- Finite agreement algebra (lean-7d5366a8ecc5, thinking-f):
Cronbach alpha at rbar=1/2, Jaccard/Dice/overlap instances and
Dice=2J/(1+J), cosine/Pearson/Spearman concrete sums, gamma and
tau-b squared instances. Abstract finite algebra only;
persistence NOT established. -/

namespace AgreementFiniteAlgebra

/-- Cronbach alpha form k*rbar/(1+(k-1)*rbar) at rbar = 1/2. -/
theorem alpha_half (k : ℚ) (hk : k + 1 ≠ 0) :
    k * (1 / 2) / (1 + (k - 1) * (1 / 2)) = k / (k + 1) := by
  rw [show (1 : ℚ) + (k - 1) * (1 / 2) = (k + 1) / 2 by ring,
    div_eq_div_iff (div_ne_zero hk (by norm_num)) hk]
  ring

theorem alpha_half_two : (2 : ℚ) * (1 / 2) / (1 + (2 - 1) * (1 / 2)) = 2 / 3 := by
  norm_num

theorem alpha_half_ten :
    (10 : ℚ) * (1 / 2) / (1 + (10 - 1) * (1 / 2)) = 10 / 11 := by norm_num

/-- Jaccard a/(a+b+c), Dice 2a/(2a+b+c), overlap a/min(a+b,a+c):
equal case a=b=c=1. -/
theorem jaccard_equal : (1 : ℚ) / (1 + 1 + 1) = 1 / 3 := by norm_num

theorem dice_equal : 2 * (1 : ℚ) / (2 * 1 + 1 + 1) = 1 / 2 := by norm_num

theorem overlap_equal : (1 : ℚ) / min (1 + 1) (1 + 1) = 1 / 2 := by norm_num

/-- Nested case a=1, b=0, c=3. -/
theorem jaccard_nested : (1 : ℚ) / (1 + 0 + 3) = 1 / 4 := by norm_num

theorem dice_nested : 2 * (1 : ℚ) / (2 * 1 + 0 + 3) = 2 / 5 := by norm_num

theorem overlap_nested : (1 : ℚ) / min (1 + 0) (1 + 3) = 1 := by norm_num

/-- Dice in terms of Jaccard: if J = a/(a+b+c) with a+b+c ≠ 0 and
2a+b+c ≠ 0 then 2a/(2a+b+c) = 2J/(1+J). -/
theorem dice_eq_two_jaccard_div (a b c : ℚ)
    (h1 : a + b + c ≠ 0) (h2 : 2 * a + b + c ≠ 0) :
    2 * a / (2 * a + b + c) =
      2 * (a / (a + b + c)) / (1 + a / (a + b + c)) := by
  have hden : (1 : ℚ) + a / (a + b + c) = (2 * a + b + c) / (a + b + c) := by
    rw [← div_self h1, ← add_div]
    congr 1
    ring
  rw [hden]
  field_simp [h1, h2]

/-- Cosine data for (1,2) and (2,1): dot 4, squared norms 5 and 5,
so cos^2 = 16/25 with positive dot, i.e. cos = 4/5 in the
consumer's reading. -/
theorem cosine_data :
    (1 : ℚ) * 2 + 2 * 1 = 4 ∧ (1 : ℚ) ^ 2 + 2 ^ 2 = 5 ∧
    (2 : ℚ) ^ 2 + 1 ^ 2 = 5 ∧ (4 : ℚ) ^ 2 / (5 * 5) = 16 / 25 ∧
    (4 / 5 : ℚ) ^ 2 = 16 / 25 := by norm_num

/-- Pearson -1 data: x=(0,1), y=(1,0) have Sxy=-1/2, Sxx=Syy=1/2,
so Sxy^2 = Sxx*Syy with Sxy < 0. -/
theorem pearson_neg_one_data :
    (0 - 1 / 2 : ℚ) * (1 - 1 / 2) + (1 - 1 / 2) * (0 - 1 / 2) = -1 / 2 ∧
    (0 - 1 / 2 : ℚ) ^ 2 + (1 - 1 / 2) ^ 2 = 1 / 2 ∧
    (1 - 1 / 2 : ℚ) ^ 2 + (0 - 1 / 2) ^ 2 = 1 / 2 ∧
    (-1 / 2 : ℚ) ^ 2 = (1 / 2) * (1 / 2) := by norm_num

/-- Spearman data: ranks of x=(0,1,2,3) and y=(0,1,8,27) coincide,
Sxy=Sxx=Syy=5 for ranks, hence rho=1 in consumer reading.
Pearson squared for x,y themselves: Sxy=44, Sxx=5, Syy=470,
44^2/(5*470)=968/1175. -/
theorem spearman_pearson_data :
    (0 - 3 / 2 : ℚ) * (0 - 3 / 2) + (1 - 3 / 2) * (1 - 3 / 2) +
      (2 - 3 / 2) * (2 - 3 / 2) + (3 - 3 / 2) * (3 - 3 / 2) = 5 ∧
    (0 - 3 / 2 : ℚ) * (0 - 9) + (1 - 3 / 2) * (1 - 9) +
      (2 - 3 / 2) * (8 - 9) + (3 - 3 / 2) * (27 - 9) = 44 ∧
    (0 - 9 : ℚ) ^ 2 + (1 - 9) ^ 2 + (8 - 9) ^ 2 + (27 - 9) ^ 2 = 470 ∧
    (44 : ℚ) ^ 2 / (5 * 470) = 968 / 1175 := by norm_num

/-- Gamma and tau-b squared at C=6, D=2, Tx=2, Ty=0. -/
theorem gamma_taub_data :
    ((6 : ℚ) - 2) / (6 + 2) = 1 / 2 ∧
    ((6 : ℚ) - 2) ^ 2 / ((6 + 2 + 2) * (6 + 2 + 0)) = 1 / 5 := by norm_num

end AgreementFiniteAlgebra
