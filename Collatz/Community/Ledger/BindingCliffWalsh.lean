import Mathlib

/-!
Abstract exact-rational finite algebra for the SplitMu510 binding dictionary
`c(s,A) = 25*A - (549/100)*s`, `s = 8..25`, `A = 0..s`, `|c| <= 1049/40`.
Entries below are scaled by 100: `(s, A, 100*c)`.
This is dictionary arithmetic only: no Collatz instantiation, no census,
persistence, Gamma or coverage claim (coverage is lean-647421c29819).
Corrections to the part text, exact-verified before drafting:
the stated quartiles `-1411/200, 228/25` are the type-7 quartiles of the
Walsh averages, not of the sorted values (whose type-7 quartiles are
`-2357/200, 2829/200`); consequently the sorted-value midhinge is `59/50`
and trimean `413/400`, not `227/400` / `581/800` as stated.
The undefined "Cliff deltas" in the part text are not formalized.
-/

namespace BindingCliffWalsh

/-- Binding entries `(s, A, 100*c(s,A))` in `(s,A)` order. -/
def entries : List (ℕ × ℕ × ℤ) :=
  [(8,1,-1892),(8,2,608),(9,1,-2441),(9,2,59),(9,3,2559),(10,2,-490),
   (10,3,2010),(11,2,-1039),(11,3,1461),(12,2,-1588),(12,3,912),
   (13,2,-2137),(13,3,363),(14,3,-186),(14,4,2314),(15,3,-735),
   (15,4,1765),(16,3,-1284),(16,4,1216),(17,3,-1833),(17,4,667),
   (18,3,-2382),(18,4,118),(18,5,2618),(19,4,-431),(19,5,2069),
   (20,4,-980),(20,5,1520),(21,4,-1529),(21,5,971),(22,4,-2078),
   (22,5,422),(23,5,-127),(23,6,2373),(24,5,-676),(24,6,1824),
   (25,5,-1225),(25,6,1275)]

/-- Sorted scaled values `100*c`. -/
def sorted100 : List ℤ :=
  [-2441,-2382,-2137,-2078,-1892,-1833,-1588,-1529,-1284,-1225,-1039,
   -980,-735,-676,-490,-431,-186,-127,59,118,363,422,608,667,912,971,
   1216,1275,1461,1520,1765,1824,2010,2069,2314,2373,2559,2618]

theorem entries_length : entries.length = 38 := by decide

/-- Every entry satisfies the defining formula and the binding bound,
    and the scaled values are exactly the sorted list. -/
theorem entries_spec :
    (entries.all fun e => 2500 * (e.2.1 : ℤ) - 549 * (e.1 : ℤ) = e.2.2
      ∧ 40 * |e.2.2| ≤ 104900) = true := by decide

theorem sorted100_perm : (entries.map fun e => e.2.2).Perm sorted100 := by decide

theorem sum100 : sorted100.sum = 4071 := by decide
theorem sumsq100 : (sorted100.map fun x => x * x).sum = 88596175 := by decide

/-- Mean `4071/3800`. -/
theorem mean_eq : (sorted100.sum : ℚ) / (100 * 38) = 4071 / 3800 := by
  rw [sum100]; norm_num

theorem pos_neg :
    (entries.filter fun e => 0 < e.2.2).length = 20 ∧
    ((entries.filter fun e => 0 < e.2.2).map fun e => e.2.2).sum = 27124 ∧
    (entries.filter fun e => e.2.2 < 0).length = 18 ∧
    ((entries.filter fun e => e.2.2 < 0).map fun e => e.2.2).sum = -23053 := by
  decide

/-- Sign-stratum means `6781/500` (20 positive) and `-23053/1800` (18 negative). -/
theorem sign_means : (27124 : ℚ) / (100 * 20) = 6781 / 500 ∧
    (-23053 : ℚ) / (100 * 18) = -23053 / 1800 := by norm_num

theorem parity_sums :
    ((entries.filter fun e => e.2.1 % 2 = 1).map fun e => e.2.2).sum = 2124 ∧
    ((entries.filter fun e => e.2.1 % 2 = 0).map fun e => e.2.2).sum = 1947 ∧
    ((entries.filter fun e => e.1 % 2 = 1).map fun e => e.2.2).sum = 2065 ∧
    ((entries.filter fun e => e.1 % 2 = 0).map fun e => e.2.2).sum = 2006 := by
  decide

/-- Eta-squared values from the exact group sums above:
    sign, joint parity, `A % 2`, `s % 2`.  With total sum `4071`, total
    sum of squares `88596175` (scaled), `SS_total = 88596175 - 4071^2/38`
    in scaled units; each eta-squared is `SS_between / SS_total`. -/
theorem eta_squared :
    ((27124 : ℚ)^2 / 20 + (-23053 : ℚ)^2 / 18 - 4071^2 / 38) /
      (88596175 - 4071^2 / 38) = 112644412658 / 150753672405 ∧
    ((2124 : ℚ)^2 / 20 + 1947^2 / 18 - 4071^2 / 38) /
      (88596175 - 4071^2 / 38) = 6962 / 16750408045 ∧
    ((2065 : ℚ)^2 / 19 + 2006^2 / 19 - 4071^2 / 38) /
      (88596175 - 4071^2 / 38) = 3481 / 3350081609 := by
  norm_num

/-- Joint-parity group sums (scaled): `(s%2,A%2)` groups
    `(0,1):10, (0,0):9, (1,1):10, (1,0):9`. -/
theorem joint_parity_sums :
    ((entries.filter fun e => e.1 % 2 = 0 ∧ e.2.1 % 2 = 1).map fun e => e.2.2).sum = 1062 ∧
    ((entries.filter fun e => e.1 % 2 = 0 ∧ e.2.1 % 2 = 0).map fun e => e.2.2).sum = 944 ∧
    ((entries.filter fun e => e.1 % 2 = 1 ∧ e.2.1 % 2 = 1).map fun e => e.2.2).sum = 1062 ∧
    ((entries.filter fun e => e.1 % 2 = 1 ∧ e.2.1 % 2 = 0).map fun e => e.2.2).sum = 1003 := by
  decide

theorem eta_joint :
    ((1062 : ℚ)^2 / 10 + 944^2 / 9 + 1062^2 / 10 + 1003^2 / 9 - 4071^2 / 38) /
      (88596175 - 4071^2 / 38) = 393353 / 150753672405 := by norm_num

/-- Walsh pair sums `100*(c_i + c_j)`, `i ≤ j`: 741 pairs, sign split
    391 positive / 350 negative / 0 zero. -/
def walshSums : List ℤ :=
  (List.range 38).flatMap fun i =>
    (List.range (38 - i)).map fun k => sorted100.getD i 0 + sorted100.getD (i + k) 0

set_option maxRecDepth 10000 in
theorem walsh_counts :
    walshSums.length = 741 ∧
    (walshSums.filter fun x => 0 < x).length = 391 ∧
    (walshSums.filter fun x => x < 0).length = 350 ∧
    (walshSums.filter fun x => x = 0).length = 0 := by decide

set_option maxRecDepth 10000 in
/-- Walsh order statistics pinned by exact pair counts:
    179 pair sums `< -1411` and 8 equal (type-7 first quartile index 185),
    368 `< 236` and 16 equal (median index 370, HL pseudomedian `59/50`),
    552 `< 1824` and 7 equal (third quartile index 555, value `228/25`). -/
theorem walsh_order_stats :
    (walshSums.filter fun x => x < -1411).length = 179 ∧
    (walshSums.filter fun x => x = -1411).length = 8 ∧
    (walshSums.filter fun x => x < 236).length = 368 ∧
    (walshSums.filter fun x => x = 236).length = 16 ∧
    (walshSums.filter fun x => x < 1824).length = 552 ∧
    (walshSums.filter fun x => x = 1824).length = 7 := by decide

theorem median_mean_hl : (177 : ℚ) / 200 < (4071 : ℚ) / 3800 ∧ (4071 : ℚ) / 3800 < 59 / 50 := by
  constructor <;> norm_num

/-- Probability-weighted-moment numerators `W_r = Σ_i C(i,r) * (100*c_(i))`. -/
theorem pwm_numerators :
    ((List.range 38).map fun i => sorted100.getD i 0).sum = 4071 ∧
    ((List.range 38).map fun i : ℕ => (i : ℤ) * sorted100.getD i 0).sum = 709758 ∧
    ((List.range 38).map fun i => ((i * (i - 1) / 2 : ℕ) : ℤ) * sorted100.getD i 0).sum
      = 12316919 ∧
    ((List.range 38).map fun i => ((i * (i - 1) * (i - 2) / 6 : ℕ) : ℤ)
      * sorted100.getD i 0).sum = 127685391 := by decide

/-- L-moments `l1..l4` and ratios `tau3, tau4` from the PWM numerators:
    `b_r = W_r / (100 * 38 * C(37,r))`, `l1=b0`, `l2=2b1-b0`,
    `l3=6b2-6b1+b0`, `l4=20b3-30b2+12b1-b0`. -/
theorem l_moments :
    (4071 : ℚ) / (100 * 38) = (4071 : ℚ) / 3800 ∧
    2 * ((709758 : ℚ) / (100 * 38 * 37)) - (4071 : ℚ) / (100 * 38) = (1268889 : ℚ) / 140600 ∧
    6 * ((12316919 : ℚ) / (100 * 38 * 666)) - 6 * ((709758 : ℚ) / (100 * 38 * 37))
      + (4071 : ℚ) / (100 * 38) = -(1711 : ℚ) / 105450 ∧
    20 * ((127685391 : ℚ) / (100 * 38 * 7770)) - 30 * ((12316919 : ℚ) / (100 * 38 * 666))
      + 12 * ((709758 : ℚ) / (100 * 38 * 37)) - (4071 : ℚ) / (100 * 38)
      = -(12767 : ℚ) / 1476300 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem tau_ratios :
    (-1711 : ℚ) / 105450 / (1268889 / 140600) = -6844 / 3806667 ∧
    (-12767 : ℚ) / 1476300 / (1268889 / 140600) = -25534 / 26646669 := by
  norm_num

/-- Sorted gaps (scaled): `59` nineteen times, `186` eight times,
    `245` ten times; total `5059`. -/
def gaps100 : List ℤ :=
  (List.range 37).map fun i => sorted100.getD (i + 1) 0 - sorted100.getD i 0

theorem gap_counts :
    (gaps100.filter fun x => x = 59).length = 19 ∧
    (gaps100.filter fun x => x = 186).length = 8 ∧
    (gaps100.filter fun x => x = 245).length = 10 ∧
    gaps100.sum = 5059 := by decide

/-- Midrange and median both `177/200`; type-7 quartiles of the sorted
    values `-2357/200, 2829/200`, hence midhinge `59/50`, trimean `413/400`
    (correcting the part text; see header). -/
theorem centre_stats :
    ((-2441 : ℚ) / 100 + 2618 / 100) / 2 = 177 / 200 ∧
    ((-2357 : ℚ) / 200 + 2829 / 200) / 2 = 59 / 50 ∧
    ((-2357 : ℚ) / 200 + 2 * (177 / 200) + 2829 / 200) / 4 = 413 / 400 := by
  norm_num

/-- Type-7 deciles of the sorted values, exact, as integer numerators:
    `decile10 i = 10 * (scaled decile i)`, index `h = 37*i/10`,
    linear interpolation between order statistics. -/
def decile10 (i : ℕ) : ℤ :=
  let lo := 37 * i / 10
  let frac : ℤ := ((37 * i) % 10 : ℕ)
  (10 - frac) * sorted100.getD lo 0 + frac * sorted100.getD (lo + 1) 0

theorem deciles :
    (List.range 11).map decile10 =
    [-24410, -19478, -14310, -9555, -4428, 885, 6198, 11915, 16670, 21425,
      26180] := by
  decide

/-- Sign runs in `(s,A)` order: 36 runs; the only same-sign adjacencies
    are `(9,2)->(9,3)` and `(18,4)->(18,5)`. -/
theorem sign_runs :
    ((List.range 37).filter fun i =>
      (0 < (entries.getD i (0,0,0)).2.2) = (0 < (entries.getD (i+1) (0,0,0)).2.2)).length
      = 2 ∧
    (entries.getD 3 (0,0,0)).1 = 9 ∧ (entries.getD 4 (0,0,0)).1 = 9 ∧
    (entries.getD 21 (0,0,0)).1 = 18 ∧ (entries.getD 22 (0,0,0)).1 = 18 := by
  decide

end BindingCliffWalsh
