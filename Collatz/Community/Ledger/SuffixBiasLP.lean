import Mathlib

namespace CollatzConjecture.SuffixBiasLP

/-- Tail sums `r_u = sum_{v=u}^{25} p_v` (truncated at `25`, as in the LP of
n-9d97c2b57f), where `p` is the `g3` marginal of the suffix gaps and `r_u`
is its tail `P(g3 >= u)`. -/
def tailR (p : ℕ → ℚ) (u : ℕ) : ℚ :=
  ∑ v ∈ Finset.range 26, (if u ≤ v then p v else 0)

/-- Numerator `U = sum_{u>=1, u even} r_u` (worst regimes have `u0 = 1`). -/
def biasU (p : ℕ → ℚ) : ℚ :=
  ∑ u ∈ Finset.range 26, (if u % 2 = 0 ∧ 1 ≤ u then tailR p u else 0)

/-- Denominator `N = sum_{u>=1} (u+1) r_u`. The bias is `U / N`. -/
def biasN (p : ℕ → ℚ) : ℚ :=
  ∑ u ∈ Finset.range 26, (if 1 ≤ u then ((u : ℚ) + 1) * tailR p u else 0)

/-- Decay cap `(4/3) (u+1) 2^{-u}`. -/
def capR (u : ℕ) : ℚ := 4 * ((u : ℚ) + 1) / (3 * 2 ^ u)

/-- Lower profile for the defect ratios `q_u = P(g4 = 0 | g3 = u)`, `u = 2..12`
(from the computation in n-9d97c2b57f). Via the defect identity
`p_u - p_{u+1} = P(g3 = u, g4 = 0)`, the condition `q_u >= profile u` is the
ratio bound `p_{u+1} <= (1 - profile u) * p_u` used below. -/
def profile : ℕ → ℚ
  | 2 => 31 / 100
  | 3 => 9 / 20
  | 4 => 1 / 2
  | 5 => 53 / 100
  | 6 => 11 / 20
  | 7 => 14 / 25
  | 8 => 57 / 100
  | 9 => 23 / 40
  | 10 => 29 / 50
  | 11 => 117 / 200
  | 12 => 59 / 100
  | _ => 0

/-- LP sufficiency in the L = 1 worst regime (n-9d97c2b57f §3, n-b08ea712ed):
from decay, monotonicity, and the defect-ratio profile it follows that
`(3/25) * N <= U`, i.e. the bias `U / N` is at least `0.12` whenever `N > 0`.
The proof is the explicit rational dual certificate of the truncated LP
(`u <= 25`), verified by `ring` after unfolding the finite sums: the
combination below is a nonnegative rational combination of the hypothesis
slacks plus the two equality terms and a positive constant.
`hmono` includes `u = 1`, and `hp12` is the regime fact `p_1 = p_2`. -/
theorem bias_ge_L1 {p : ℕ → ℚ}
    (hnn : ∀ u, 0 ≤ p u)
    (hsum : ∑ u ∈ Finset.range 26, (if 1 ≤ u then p u else 0) = 1)
    (hmono : ∀ u, 1 ≤ u → u ≤ 24 → p (u + 1) ≤ p u)
    (hdecay : ∀ u, 1 ≤ u → u ≤ 25 → tailR p u ≤ capR u)
    (hratio : ∀ u, 2 ≤ u → u ≤ 12 → p (u + 1) ≤ (1 - profile u) * p u)
    (hp12 : p 1 = p 2) :
    (3 / 25) * biasN p ≤ biasU p := by
  have hcombo : (0 : ℚ) ≤ ((535360929741032448406 : ℚ)/13680454667311896275 * (p 13 - p 14) + (435721833974054076992 : ℚ)/13680454667311896275 * (p 14 - p 15) + (61963253049167372946 : ℚ)/2736090933462379255 * (p 15 - p 16) + (169683023663615280342 : ℚ)/13680454667311896275 * (p 16 - p 17) + (39 : ℚ)/25 * (p 24 - p 25) + (187194005637774507574 : ℚ)/13680454667311896275 * (capR 18 - tailR p 18) + (12 : ℚ)/5 * (capR 19 - tailR p 19) + (38 : ℚ)/25 * (capR 20 - tailR p 20) + (66 : ℚ)/25 * (capR 21 - tailR p 21) + (44 : ℚ)/25 * (capR 22 - tailR p 22) + (72 : ℚ)/25 * (capR 23 - tailR p 23) + (89 : ℚ)/25 * (capR 24 - tailR p 24) + (121629053268079440 : ℚ)/547218186692475851 * ((1 - profile 2) * p 2 - p 3) + (691237879770642824 : ℚ)/2736090933462379255 * ((1 - profile 3) * p 3 - p 4) + (2225299743841501256 : ℚ)/1954350666758842325 * ((1 - profile 4) * p 4 - p 5) + (856130259661105000 : ℚ)/547218186692475851 * ((1 - profile 5) * p 5 - p 6) + (1147591211582539896 : ℚ)/390870133351768465 * ((1 - profile 6) * p 6 - p 7) + (2154887365060623118 : ℚ)/547218186692475851 * ((1 - profile 7) * p 7 - p 8) + (3378215475665914808 : ℚ)/547218186692475851 * ((1 - profile 8) * p 8 - p 9) + (23756458130713694544 : ℚ)/2736090933462379255 * ((1 - profile 9) * p 9 - p 10) + (7660155409156894916 : ℚ)/547218186692475851 * ((1 - profile 10) * p 10 - p 11) + (12862975580778040112 : ℚ)/547218186692475851 * ((1 - profile 11) * p 11 - p 12) + (24962226470966452112 : ℚ)/547218186692475851 * ((1 - profile 12) * p 12 - p 13)) := (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ (535360929741032448406 : ℚ)/13680454667311896275) (sub_nonneg.mpr (hmono 13 (by norm_num) (by norm_num)))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (435721833974054076992 : ℚ)/13680454667311896275) (sub_nonneg.mpr (hmono 14 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (61963253049167372946 : ℚ)/2736090933462379255) (sub_nonneg.mpr (hmono 15 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (169683023663615280342 : ℚ)/13680454667311896275) (sub_nonneg.mpr (hmono 16 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (39 : ℚ)/25) (sub_nonneg.mpr (hmono 24 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (187194005637774507574 : ℚ)/13680454667311896275) (sub_nonneg.mpr (hdecay 18 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (12 : ℚ)/5) (sub_nonneg.mpr (hdecay 19 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (38 : ℚ)/25) (sub_nonneg.mpr (hdecay 20 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (66 : ℚ)/25) (sub_nonneg.mpr (hdecay 21 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (44 : ℚ)/25) (sub_nonneg.mpr (hdecay 22 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (72 : ℚ)/25) (sub_nonneg.mpr (hdecay 23 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (89 : ℚ)/25) (sub_nonneg.mpr (hdecay 24 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (121629053268079440 : ℚ)/547218186692475851) (sub_nonneg.mpr (hratio 2 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (691237879770642824 : ℚ)/2736090933462379255) (sub_nonneg.mpr (hratio 3 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (2225299743841501256 : ℚ)/1954350666758842325) (sub_nonneg.mpr (hratio 4 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (856130259661105000 : ℚ)/547218186692475851) (sub_nonneg.mpr (hratio 5 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (1147591211582539896 : ℚ)/390870133351768465) (sub_nonneg.mpr (hratio 6 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (2154887365060623118 : ℚ)/547218186692475851) (sub_nonneg.mpr (hratio 7 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (3378215475665914808 : ℚ)/547218186692475851) (sub_nonneg.mpr (hratio 8 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (23756458130713694544 : ℚ)/2736090933462379255) (sub_nonneg.mpr (hratio 9 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (7660155409156894916 : ℚ)/547218186692475851) (sub_nonneg.mpr (hratio 10 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (12862975580778040112 : ℚ)/547218186692475851) (sub_nonneg.mpr (hratio 11 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (24962226470966452112 : ℚ)/547218186692475851) (sub_nonneg.mpr (hratio 12 (by norm_num) (by norm_num)))))
  have hid : biasU p - (3 / 25) * biasN p =
      ((535360929741032448406 : ℚ)/13680454667311896275 * (p 13 - p 14) + (435721833974054076992 : ℚ)/13680454667311896275 * (p 14 - p 15) + (61963253049167372946 : ℚ)/2736090933462379255 * (p 15 - p 16) + (169683023663615280342 : ℚ)/13680454667311896275 * (p 16 - p 17) + (39 : ℚ)/25 * (p 24 - p 25) + (187194005637774507574 : ℚ)/13680454667311896275 * (capR 18 - tailR p 18) + (12 : ℚ)/5 * (capR 19 - tailR p 19) + (38 : ℚ)/25 * (capR 20 - tailR p 20) + (66 : ℚ)/25 * (capR 21 - tailR p 21) + (44 : ℚ)/25 * (capR 22 - tailR p 22) + (72 : ℚ)/25 * (capR 23 - tailR p 23) + (89 : ℚ)/25 * (capR 24 - tailR p 24) + (121629053268079440 : ℚ)/547218186692475851 * ((1 - profile 2) * p 2 - p 3) + (691237879770642824 : ℚ)/2736090933462379255 * ((1 - profile 3) * p 3 - p 4) + (2225299743841501256 : ℚ)/1954350666758842325 * ((1 - profile 4) * p 4 - p 5) + (856130259661105000 : ℚ)/547218186692475851 * ((1 - profile 5) * p 5 - p 6) + (1147591211582539896 : ℚ)/390870133351768465 * ((1 - profile 6) * p 6 - p 7) + (2154887365060623118 : ℚ)/547218186692475851 * ((1 - profile 7) * p 7 - p 8) + (3378215475665914808 : ℚ)/547218186692475851 * ((1 - profile 8) * p 8 - p 9) + (23756458130713694544 : ℚ)/2736090933462379255 * ((1 - profile 9) * p 9 - p 10) + (7660155409156894916 : ℚ)/547218186692475851 * ((1 - profile 10) * p 10 - p 11) + (12862975580778040112 : ℚ)/547218186692475851 * ((1 - profile 11) * p 11 - p 12) + (24962226470966452112 : ℚ)/547218186692475851 * ((1 - profile 12) * p 12 - p 13)) + (45385788947766532 : ℚ)/13680454667311896275 * ((∑ u ∈ Finset.range 26, (if 1 ≤ u then p u else 0)) - 1) + (-3328694909102621638 : ℚ)/13680454667311896275 * (p 1 - p 2) + (303777045153153566107637 : ℚ)/172139957198774867381452800 := by
    simp only [biasU, biasN, tailR, capR, profile]
    norm_num [Finset.sum_range_succ] <;> ring
  have hσ : (∑ u ∈ Finset.range 26, (if 1 ≤ u then p u else 0)) - 1 = 0 := by rw [hsum]; norm_num
  have heq : p 1 - p 2 = 0 := by simp [hp12]
  linarith [hcombo, hid, hσ, heq]

/-- Division form of `bias_ge_L1`: if `0 < N` then `U / N >= 3 / 25 = 0.12`. -/
theorem bias_ratio_L1 {p : ℕ → ℚ}
    (hnn : ∀ u, 0 ≤ p u)
    (hsum : ∑ u ∈ Finset.range 26, (if 1 ≤ u then p u else 0) = 1)
    (hmono : ∀ u, 1 ≤ u → u ≤ 24 → p (u + 1) ≤ p u)
    (hdecay : ∀ u, 1 ≤ u → u ≤ 25 → tailR p u ≤ capR u)
    (hratio : ∀ u, 2 ≤ u → u ≤ 12 → p (u + 1) ≤ (1 - profile u) * p u)
    (hp12 : p 1 = p 2)
    (hN : 0 < biasN p) :
    (3 : ℚ) / 25 ≤ biasU p / biasN p :=
  (le_div_iff₀ hN).mpr (bias_ge_L1 hnn hsum hmono hdecay hratio hp12)

/-- LP sufficiency in the L = 2 worst regime (n-9d97c2b57f §3, n-b08ea712ed):
from decay, monotonicity, and the defect-ratio profile it follows that
`(3/25) * N <= U`, i.e. the bias `U / N` is at least `0.12` whenever `N > 0`.
The proof is the explicit rational dual certificate of the truncated LP
(`u <= 25`), verified by `ring` after unfolding the finite sums: the
combination below is a nonnegative rational combination of the hypothesis
slacks plus the two equality terms and a positive constant.
`hp1` is the regime fact `p_1 = 0` (least allowed suffix gap `L = 2`), and monotonicity holds only for `u >= 2` in this regime (defect identity at `u >= L`). -/
theorem bias_ge_L2 {p : ℕ → ℚ}
    (hnn : ∀ u, 0 ≤ p u)
    (hsum : ∑ u ∈ Finset.range 26, (if 1 ≤ u then p u else 0) = 1)
    (hmono : ∀ u, 2 ≤ u → u ≤ 24 → p (u + 1) ≤ p u)
    (hdecay : ∀ u, 1 ≤ u → u ≤ 25 → tailR p u ≤ capR u)
    (hratio : ∀ u, 2 ≤ u → u ≤ 12 → p (u + 1) ≤ (1 - profile u) * p u)
    (hp1 : p 1 = 0) :
    (3 / 25) * biasN p ≤ biasU p := by
  have hcombo : (0 : ℚ) ≤ ((654218933417954004221 : ℚ)/24198830539996240300 * (p 13 - p 14) + (237754693311848276851 : ℚ)/12099415269998120150 * (p 14 - p 15) + (250338085192646321807 : ℚ)/24198830539996240300 * (p 15 - p 16) + (39 : ℚ)/25 * (p 24 - p 25) + (60521511831807640171 : ℚ)/4839766107999248060 * (capR 17 - tailR p 17) + (32 : ℚ)/25 * (capR 18 - tailR p 18) + (12 : ℚ)/5 * (capR 19 - tailR p 19) + (38 : ℚ)/25 * (capR 20 - tailR p 20) + (66 : ℚ)/25 * (capR 21 - tailR p 21) + (44 : ℚ)/25 * (capR 22 - tailR p 22) + (72 : ℚ)/25 * (capR 23 - tailR p 23) + (89 : ℚ)/25 * (capR 24 - tailR p 24) + (103441619607444565 : ℚ)/241988305399962403 * ((1 - profile 2) * p 2 - p 3) + (533290459496357831 : ℚ)/1209941526999812015 * ((1 - profile 3) * p 3 - p 4) + (15867374499641132381 : ℚ)/12099415269998120150 * ((1 - profile 4) * p 4 - p 5) + (415173538727637181 : ℚ)/241988305399962403 * ((1 - profile 5) * p 5 - p 6) + (3685286008897755477 : ℚ)/1209941526999812015 * ((1 - profile 6) * p 6 - p 7) + (3829551187897709095 : ℚ)/967953221599849612 * ((1 - profile 7) * p 7 - p 8) + (1447028282399132992 : ℚ)/241988305399962403 * ((1 - profile 8) * p 8 - p 9) + (9664431533839741426 : ℚ)/1209941526999812015 * ((1 - profile 9) * p 9 - p 10) + (5856659271510501645 : ℚ)/483976610799924806 * ((1 - profile 10) * p 10 - p 11) + (4522599075249547042 : ℚ)/241988305399962403 * ((1 - profile 11) * p 11 - p 12) + (8135694157802144625 : ℚ)/241988305399962403 * ((1 - profile 12) * p 12 - p 13)) := (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ (654218933417954004221 : ℚ)/24198830539996240300) (sub_nonneg.mpr (hmono 13 (by norm_num) (by norm_num)))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (237754693311848276851 : ℚ)/12099415269998120150) (sub_nonneg.mpr (hmono 14 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (250338085192646321807 : ℚ)/24198830539996240300) (sub_nonneg.mpr (hmono 15 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (39 : ℚ)/25) (sub_nonneg.mpr (hmono 24 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (60521511831807640171 : ℚ)/4839766107999248060) (sub_nonneg.mpr (hdecay 17 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (32 : ℚ)/25) (sub_nonneg.mpr (hdecay 18 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (12 : ℚ)/5) (sub_nonneg.mpr (hdecay 19 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (38 : ℚ)/25) (sub_nonneg.mpr (hdecay 20 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (66 : ℚ)/25) (sub_nonneg.mpr (hdecay 21 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (44 : ℚ)/25) (sub_nonneg.mpr (hdecay 22 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (72 : ℚ)/25) (sub_nonneg.mpr (hdecay 23 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (89 : ℚ)/25) (sub_nonneg.mpr (hdecay 24 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (103441619607444565 : ℚ)/241988305399962403) (sub_nonneg.mpr (hratio 2 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (533290459496357831 : ℚ)/1209941526999812015) (sub_nonneg.mpr (hratio 3 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (15867374499641132381 : ℚ)/12099415269998120150) (sub_nonneg.mpr (hratio 4 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (415173538727637181 : ℚ)/241988305399962403) (sub_nonneg.mpr (hratio 5 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (3685286008897755477 : ℚ)/1209941526999812015) (sub_nonneg.mpr (hratio 6 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (3829551187897709095 : ℚ)/967953221599849612) (sub_nonneg.mpr (hratio 7 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (1447028282399132992 : ℚ)/241988305399962403) (sub_nonneg.mpr (hratio 8 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (9664431533839741426 : ℚ)/1209941526999812015) (sub_nonneg.mpr (hratio 9 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (5856659271510501645 : ℚ)/483976610799924806) (sub_nonneg.mpr (hratio 10 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (4522599075249547042 : ℚ)/241988305399962403) (sub_nonneg.mpr (hratio 11 (by norm_num) (by norm_num))))) (mul_nonneg (by norm_num : (0 : ℚ) ≤ (8135694157802144625 : ℚ)/241988305399962403) (sub_nonneg.mpr (hratio 12 (by norm_num) (by norm_num)))))
  have hid : biasU p - (3 / 25) * biasN p =
      ((654218933417954004221 : ℚ)/24198830539996240300 * (p 13 - p 14) + (237754693311848276851 : ℚ)/12099415269998120150 * (p 14 - p 15) + (250338085192646321807 : ℚ)/24198830539996240300 * (p 15 - p 16) + (39 : ℚ)/25 * (p 24 - p 25) + (60521511831807640171 : ℚ)/4839766107999248060 * (capR 17 - tailR p 17) + (32 : ℚ)/25 * (capR 18 - tailR p 18) + (12 : ℚ)/5 * (capR 19 - tailR p 19) + (38 : ℚ)/25 * (capR 20 - tailR p 20) + (66 : ℚ)/25 * (capR 21 - tailR p 21) + (44 : ℚ)/25 * (capR 22 - tailR p 22) + (72 : ℚ)/25 * (capR 23 - tailR p 23) + (89 : ℚ)/25 * (capR 24 - tailR p 24) + (103441619607444565 : ℚ)/241988305399962403 * ((1 - profile 2) * p 2 - p 3) + (533290459496357831 : ℚ)/1209941526999812015 * ((1 - profile 3) * p 3 - p 4) + (15867374499641132381 : ℚ)/12099415269998120150 * ((1 - profile 4) * p 4 - p 5) + (415173538727637181 : ℚ)/241988305399962403 * ((1 - profile 5) * p 5 - p 6) + (3685286008897755477 : ℚ)/1209941526999812015 * ((1 - profile 6) * p 6 - p 7) + (3829551187897709095 : ℚ)/967953221599849612 * ((1 - profile 7) * p 7 - p 8) + (1447028282399132992 : ℚ)/241988305399962403 * ((1 - profile 8) * p 8 - p 9) + (9664431533839741426 : ℚ)/1209941526999812015 * ((1 - profile 9) * p 9 - p 10) + (5856659271510501645 : ℚ)/483976610799924806 * ((1 - profile 10) * p 10 - p 11) + (4522599075249547042 : ℚ)/241988305399962403 * ((1 - profile 11) * p 11 - p 12) + (8135694157802144625 : ℚ)/241988305399962403 * ((1 - profile 12) * p 12 - p 13)) + (508412092616964227 : ℚ)/4839766107999248060 * ((∑ u ∈ Finset.range 26, (if 1 ≤ u then p u else 0)) - 1) + (-8349779792683918807 : ℚ)/24198830539996240300 * (p 1) + (311814611016563656196581 : ℚ)/3044917551876851720257536 := by
    simp only [biasU, biasN, tailR, capR, profile]
    norm_num [Finset.sum_range_succ] <;> ring
  have hσ : (∑ u ∈ Finset.range 26, (if 1 ≤ u then p u else 0)) - 1 = 0 := by rw [hsum]; norm_num
  have heq : p 1 = 0 := hp1
  linarith [hcombo, hid, hσ, heq]

/-- Division form of `bias_ge_L2`: if `0 < N` then `U / N >= 3 / 25 = 0.12`. -/
theorem bias_ratio_L2 {p : ℕ → ℚ}
    (hnn : ∀ u, 0 ≤ p u)
    (hsum : ∑ u ∈ Finset.range 26, (if 1 ≤ u then p u else 0) = 1)
    (hmono : ∀ u, 2 ≤ u → u ≤ 24 → p (u + 1) ≤ p u)
    (hdecay : ∀ u, 1 ≤ u → u ≤ 25 → tailR p u ≤ capR u)
    (hratio : ∀ u, 2 ≤ u → u ≤ 12 → p (u + 1) ≤ (1 - profile u) * p u)
    (hp1 : p 1 = 0)
    (hN : 0 < biasN p) :
    (3 : ℚ) / 25 ≤ biasU p / biasN p :=
  (le_div_iff₀ hN).mpr (bias_ge_L2 hnn hsum hmono hdecay hratio hp1)

end CollatzConjecture.SuffixBiasLP

#print axioms CollatzConjecture.SuffixBiasLP.bias_ge_L1
#print axioms CollatzConjecture.SuffixBiasLP.bias_ge_L2
