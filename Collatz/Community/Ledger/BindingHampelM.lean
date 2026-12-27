import Mathlib.Tactic

namespace CollatzConjecture.BindingHampelM

/-- SplitMu510 binding dictionary, integer-scaled (`cs = 100*C`,
`R = 1049/40`): Hampel root = mean, exact-rational M-estimator sign
brackets, shorth/LMS degeneracy from the lag-18 translation, moments
and interquartile means. Abstract finite algebra only; persistence,
Gamma and coverage (`lean-647421c29819`) are NOT established here. -/
def cs : List ℤ := [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225, -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422, 608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069, 2314, 2373, 2559, 2618]

/-- Lower half `g1` (s ≤ 16), integer-scaled. -/
def g1 : List ℤ := [-2441, -2137, -1892, -1588, -1284, -1039, -735, -490, -186, 59, 363, 608, 912, 1216, 1461, 1765, 2010, 2314, 2559]

/-- Upper half `g2` (s ≥ 17), integer-scaled; `g2 = g1 + 59` elementwise. -/
def g2 : List ℤ := [-2382, -2078, -1833, -1529, -1225, -980, -676, -431, -127, 118, 422, 667, 971, 1275, 1520, 1824, 2069, 2373, 2618]

/-- The dictionary as rationals. -/
def C : List ℚ := cs.map (fun n : ℤ => (n : ℚ) / 100)

/-- Median absolute deviation datum. -/
def MAD : ℚ := 1343 / 100

theorem dictionary : cs.length = 38 ∧ cs.sum = 4071 ∧
    cs.Pairwise (· ≤ ·) ∧ g1.length = 19 ∧ g2.length = 19 ∧
    g2 = g1.map (· + 59) ∧ cs[18]? = some 59 ∧ cs[19]? = some 118 := by
  decide

/-- Lag translations and gap counts (integer-scaled): lag-18 gap `2500`
at all 20 positions, lag-32 gap `4451`, lag-36 gap `5000`; gaps
`59` x19 (even indices), `245` x10, `186` x8. -/
theorem lags_gaps :
    List.zipWith (· - ·) (cs.drop 18) cs = List.replicate 20 2500 ∧
    List.zipWith (· - ·) (cs.drop 32) cs = List.replicate 6 4451 ∧
    List.zipWith (· - ·) (cs.drop 36) cs = [5000, 5000] ∧
    ((List.zipWith (· - ·) cs.tail cs).filter (fun x => x = 59)).length = 19 ∧
    ((List.zipWith (· - ·) cs.tail cs).filter (fun x => x = 245)).length = 10 ∧
    ((List.zipWith (· - ·) cs.tail cs).filter (fun x => x = 186)).length = 8 := by
  decide

/-- Shorth: every 19-window has width `2500` (i.e. 25), midpoints
(`200 * midpoint`) listed, from `-2382` to `684`; 20-window widths
listed, minimum `2559` attained exactly at even windows. -/
theorem shorth :
    List.zipWith (· + ·) (cs.drop 18) cs = [-2382, -2264, -1774, -1656, -1284, -1166, -676, -558, -68, 50, 422, 540, 1030, 1148, 1520, 1638, 2128, 2246, 2618, 2736] ∧
    List.zipWith (· - ·) (cs.drop 19) cs = [2559, 2745, 2559, 2686, 2559, 2745, 2559, 2745, 2559, 2686, 2559, 2745, 2559, 2686, 2559, 2745, 2559, 2686, 2559] := by
  decide

/-- Interquartile mean and midmeans (integer-scaled sums):
half-weight `C[9], C[28]` weight 19 gives `413/380`;
`C[9:29]` mean `2183/2000`; `C[10:28]` mean `649/600`. -/
theorem iqm : cs[9]? = some (-1225) ∧ cs[28]? = some 1461 ∧
    (cs.drop 10 |>.take 18).sum = 1947 ∧
    (cs.drop 9 |>.take 20).sum = 2183 ∧
    ((-(1225 : ℚ) / 2 + 1947 + 1461 / 2) / 100) / 19 = 413 / 380 ∧
    (1947 : ℚ) / 1800 = 649 / 600 := by
  refine ⟨by decide, by decide, by decide, by decide, by norm_num,
    by norm_num⟩

/-- Power sums of the integer-scaled dictionary and halves. -/
theorem power_sums :
    (cs.map (· ^ 2)).sum = 88596175 ∧ (cs.map (· ^ 3)).sum = 27587327793 ∧
    (cs.map (· ^ 4)).sum = 373126362519475 ∧
    g1.sum = 1475 ∧ (g1.map (· ^ 2)).sum = 44177993 ∧
    (g1.map (· ^ 3)).sum = 9874258703 ∧ (g1.map (· ^ 4)).sum = 184935946968905 ∧
    g2.sum = 2596 ∧ (g2.map (· ^ 2)).sum = 44418182 ∧
    (g2.map (· ^ 3)).sum = 17713069090 ∧ (g2.map (· ^ 4)).sum = 188190415550570 := by
  decide

/-- Central moments from the power sums: `m2 = 3350081609/14440000`,
`m3 < 0`, `skew^2 ∈ (34,36)/10^6`, kurtosis in `(17962,17963)/10000`,
`9/5 - kurtosis ∈ (37,38)/10000`. Halves (identical by translation)
have the listed `m2, m3, m4` and kurtosis in `(17953,17954)/10000`. -/
theorem moments :
    (88596175 : ℚ) / (38 * 10000) - (4071 / 3800) ^ 2
      = 3350081609 / 14440000 ∧
    (27587327793 : ℚ) / (38 * 1000000)
      - 3 * (4071 / 3800) * (88596175 / (38 * 10000))
      + 2 * (4071 / 3800) ^ 3 = -71619637971 / 3429500000 ∧
    (373126362519475 : ℚ) / (38 * 100000000)
      - 4 * (4071 / 3800) * (27587327793 / (38 * 1000000))
      + 6 * (4071 / 3800) ^ 2 * (88596175 / (38 * 10000))
      - 3 * (4071 / 3800) ^ 4 = 20159448926280342929 / 208513600000000 := by
  norm_num

theorem moment_bounds :
    (34 : ℚ) / 1000000
      < (-71619637971 / 3429500000) ^ 2 / (3350081609 / 14440000) ^ 3 ∧
    (-71619637971 / 3429500000 : ℚ) ^ 2 / (3350081609 / 14440000) ^ 3
      < 36 / 1000000 ∧
    (17962 : ℚ) / 10000
      < (20159448926280342929 / 208513600000000)
        / (3350081609 / 14440000) ^ 2 ∧
    (20159448926280342929 / 208513600000000 : ℚ)
        / (3350081609 / 14440000) ^ 2 < 17963 / 10000 ∧
    (37 : ℚ) / 10000 < 9 / 5
      - (20159448926280342929 / 208513600000000)
        / (3350081609 / 14440000) ^ 2 ∧
    9 / 5 - (20159448926280342929 / 208513600000000 : ℚ)
        / (3350081609 / 14440000) ^ 2 < 38 / 10000 ∧
    (17953 : ℚ) / 10000
      < (125838735766212907 / 1303210000000)
        / (418603121 / 1805000) ^ 2 ∧
    (125838735766212907 / 1303210000000 : ℚ)
        / (418603121 / 1805000) ^ 2 < 17954 / 10000 := by
  norm_num

/-- Half central moments (both halves, by the `+59` translation). -/
theorem half_moments :
    (44177993 : ℚ) / (19 * 10000) - (59 / 76) ^ 2 = 418603121 / 1805000 ∧
    (44418182 : ℚ) / (19 * 10000) - (649 / 475) ^ 2
      = 418603121 / 1805000 := by
  norm_num

/-- Hampel(2,4,8) psi. -/
def psiHampel (u : ℚ) : ℚ :=
  if |u| ≤ 2 then u
  else if |u| ≤ 4 then (if 0 ≤ u then 2 else -2)
  else if |u| ≤ 8 then (if 0 ≤ u then (8 - |u|) / 2 else -((8 - |u|) / 2))
  else 0

lemma sum_sub_div (l : List ℚ) (t c : ℚ) :
    (l.map (fun x => (x - t) / c)).sum = (l.sum - l.length * t) / c := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      rw [← add_div]
      congr 1
      push_cast
      ring

/-- On `[21/20, 11/10]` every `|u| < 2`, so the Hampel psi-sum is
exactly `(sum C - 38t)/MAD`; root exactly at the mean `4071/3800`,
signs `81/1343` at `21/20` and `-109/1343` at `11/10`.
Also `max |x - mean| = 96829/3800` (integer-scaled check). -/
theorem hampel (t : ℚ) (ht1 : 21 / 20 ≤ t) (ht2 : t ≤ 11 / 10) :
    (C.map (fun x => psiHampel ((x - t) / MAD))).sum
      = (4071 / 100 - 38 * t) / MAD := by
  have hsum : C.sum = 4071 / 100 := by norm_num [C, cs]
  have hlen : C.length = 38 := by decide
  have key : ∀ x ∈ C, psiHampel ((x - t) / MAD) = (x - t) / MAD := by
    intro x hx
    unfold C at hx
    simp only [List.mem_map] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    have hb : (-2441 : ℤ) ≤ n ∧ n ≤ 2618 :=
      (by decide : ∀ m : ℤ, m ∈ cs → -2441 ≤ m ∧ m ≤ 2618) n hn
    unfold psiHampel
    rw [if_pos]
    rw [abs_le]
    unfold MAD
    have hb1 : (-2441 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hb.1
    have hb2 : (n : ℚ) ≤ 2618 := by exact_mod_cast hb.2
    constructor <;> linarith
  have hmap : C.map (fun x => psiHampel ((x - t) / MAD))
      = C.map (fun x => (x - t) / MAD) :=
    List.map_congr_left key
  rw [hmap, sum_sub_div, hsum, hlen]
  norm_num

theorem hampel_root_signs :
    (C.map (fun x => psiHampel ((x - 4071 / 3800) / MAD))).sum = 0 ∧
    (C.map (fun x => psiHampel ((x - 21 / 20) / MAD))).sum = 81 / 1343 ∧
    (C.map (fun x => psiHampel ((x - 11 / 10) / MAD))).sum
      = -109 / 1343 ∧
    (∀ n ∈ cs, |3800 * (n : ℚ) / 100 - 4071| ≤ 96829) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hampel _ (by norm_num) (by norm_num)]; norm_num [MAD]
  · rw [hampel _ (by norm_num) (by norm_num)]; norm_num [MAD]
  · rw [hampel _ (by norm_num) (by norm_num)]; norm_num [MAD]
  · intro n hn
    have hb : (-2441 : ℤ) ≤ n ∧ n ≤ 2618 :=
      (by decide : ∀ m : ℤ, m ∈ cs → -2441 ≤ m ∧ m ≤ 2618) n hn
    rw [abs_le]
    have hb1 : (-2441 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hb.1
    have hb2 : (n : ℚ) ≤ 2618 := by exact_mod_cast hb.2
    constructor <;> linarith

/-- Cauchy psi, `c = 477/200`. -/
def psiCauchy (u : ℚ) : ℚ := u / (1 + (u / (477 / 200)) ^ 2)

/-- Tukey bisquare psi, `c = 937/200`. -/
def psiTukey (u : ℚ) : ℚ :=
  if |u| ≤ 937 / 200 then u * (1 - (u / (937 / 200)) ^ 2) ^ 2 else 0

/-- Geman--McClure psi, `c = 2`. -/
def psiGM (u : ℚ) : ℚ := u / (1 + (u / 2) ^ 2) ^ 2

/-- Fair psi, `c = 7/5`. -/
def psiFair (u : ℚ) : ℚ := u / (1 + |u| / (7 / 5))

/-- Exact-rational M-estimator sign brackets with `u = (x - t)/MAD`:
Cauchy and Tukey positive at `27/25`, negative at `109/100`;
Geman--McClure positive at `107/100`, negative at `27/25`;
Fair positive at `53/50`, negative at `107/100`. -/
theorem m_brackets :
    0 < (C.map (fun x => psiCauchy ((x - 27 / 25) / MAD))).sum ∧
    (C.map (fun x => psiCauchy ((x - 109 / 100) / MAD))).sum < 0 ∧
    0 < (C.map (fun x => psiTukey ((x - 27 / 25) / MAD))).sum ∧
    (C.map (fun x => psiTukey ((x - 109 / 100) / MAD))).sum < 0 ∧
    0 < (C.map (fun x => psiGM ((x - 107 / 100) / MAD))).sum ∧
    (C.map (fun x => psiGM ((x - 27 / 25) / MAD))).sum < 0 ∧
    0 < (C.map (fun x => psiFair ((x - 53 / 50) / MAD))).sum ∧
    (C.map (fun x => psiFair ((x - 107 / 100) / MAD))).sum < 0 := by
  decide +kernel

/-- LMS attainment: at each of the ten listed `t = k/200`, the
19th and 20th smallest squared residuals (integer-scaled by `40000`)
both equal `6548481`, i.e. median-squared-residual `6548481/40000`. -/
theorem lms_attainment :
    ∀ k ∈ ([-2323, -1715, -1225, -617, -9, 481, 1089, 1579, 2187,
      2677] : List ℤ),
      ((cs.map (fun n => (2 * n - k) ^ 2)).insertionSort (· ≤ ·))[18]?
        = some 6548481 ∧
      ((cs.map (fun n => (2 * n - k) ^ 2)).insertionSort (· ≤ ·))[19]?
        = some 6548481 := by
  decide +kernel

/-- Matching lower bound: every 20-window has width at least
`2559/100`, and any interval lengths `u, v ≥ 0` with `u + v ≥ 2559/100`
satisfy `(u^2 + v^2)/2 ≥ 6548481/40000`. With the order-statistic
packaging (19 closest points in an interval of length `√r19 + √r20`)
this bounds the LMS objective below by the attained value. -/
theorem lms_lower :
    (∀ w ∈ List.zipWith (· - ·) (cs.drop 19) cs, 2559 ≤ w) ∧
    ∀ u v : ℚ, 0 ≤ u → 0 ≤ v → 2559 / 100 ≤ u + v →
      6548481 / 40000 ≤ (u ^ 2 + v ^ 2) / 2 := by
  refine ⟨by decide, ?_⟩
  intro u v hu hv huv
  nlinarith [sq_nonneg (u - v), sq_nonneg (u + v - 2559 / 100),
    mul_nonneg hu hv]


end CollatzConjecture.BindingHampelM
