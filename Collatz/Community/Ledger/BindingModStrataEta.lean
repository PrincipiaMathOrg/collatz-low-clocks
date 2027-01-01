import Mathlib

namespace CollatzConjecture.BindingModStrataEta

/-!
Abstract exact-rational finite algebra for SplitMu510 binding dictionary
`c(s,A)=25A-549s/100`, s=8..25, A=0..s, R=1049/40, 38 binding entries.
No Collatz instantiation or census claim; persistence/Gamma/coverage are
NOT established (coverage consumer lean-647421c29819).
-/

def R : ℚ := 1049 / 40
def cval (p : ℕ × ℕ) : ℚ := 25 * p.2 - 549 * p.1 / 100
def binding : List (ℕ × ℕ) := [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)]
def sortedC : List ℚ := [(-2441 / 100 : ℚ), (-1191 / 50 : ℚ), (-2137 / 100 : ℚ), (-1039 / 50 : ℚ), (-473 / 25 : ℚ), (-1833 / 100 : ℚ), (-397 / 25 : ℚ), (-1529 / 100 : ℚ), (-321 / 25 : ℚ), (-49 / 4 : ℚ), (-1039 / 100 : ℚ), (-49 / 5 : ℚ), (-147 / 20 : ℚ), (-169 / 25 : ℚ), (-49 / 10 : ℚ), (-431 / 100 : ℚ), (-93 / 50 : ℚ), (-127 / 100 : ℚ), (59 / 100 : ℚ), (59 / 50 : ℚ), (363 / 100 : ℚ), (211 / 50 : ℚ), (152 / 25 : ℚ), (667 / 100 : ℚ), (228 / 25 : ℚ), (971 / 100 : ℚ), (304 / 25 : ℚ), (51 / 4 : ℚ), (1461 / 100 : ℚ), (76 / 5 : ℚ), (353 / 20 : ℚ), (456 / 25 : ℚ), (201 / 10 : ℚ), (2069 / 100 : ℚ), (1157 / 50 : ℚ), (2373 / 100 : ℚ), (2559 / 100 : ℚ), (1309 / 50 : ℚ)]
def pairMeans : List ℚ := [(-4823 / 200 : ℚ), (-843 / 40 : ℚ), (-149 / 8 : ℚ), (-3117 / 200 : ℚ), (-2509 / 200 : ℚ), (-2019 / 200 : ℚ), (-1411 / 200 : ℚ), (-921 / 200 : ℚ), (-313 / 200 : ℚ), (177 / 200 : ℚ), (157 / 40 : ℚ), (51 / 8 : ℚ), (1883 / 200 : ℚ), (2491 / 200 : ℚ), (2981 / 200 : ℚ), (3589 / 200 : ℚ), (4079 / 200 : ℚ), (4687 / 200 : ℚ), (5177 / 200 : ℚ)]

theorem binding_count : binding.length = 38 := by decide
theorem binding_all : ∀ p ∈ binding, |cval p| ≤ R ∧ 8 ≤ p.1 ∧ p.1 ≤ 25 ∧ p.2 ≤ p.1 := by
  norm_num [binding, cval, R]
theorem binding_complete : ∀ s A : ℕ, 8 ≤ s → s ≤ 25 → A ≤ s →
    |25 * (A : ℚ) - 549 * s / 100| ≤ R → (s, A) ∈ binding := by
  intro s A hs1 hs2 hA h
  interval_cases s <;> interval_cases A <;> norm_num [binding, R] at h <;> norm_num [binding]
set_option maxRecDepth 8192 in
theorem sortedC_sorted : sortedC.Pairwise (· ≤ ·) := by decide +kernel
set_option maxRecDepth 8192 in
theorem pairMeans_def : pairMeans = (List.range 19).map (fun k => (sortedC[2*k]! + sortedC[2*k+1]!) / 2) := by
  decide +kernel
theorem mean_mad_median_range :
    (binding.map cval).sum / 38 = 4071 / 3800 ∧
    (binding.map (fun p => |cval p - 4071 / 3800|)).sum / 38 = 50059 / 3800 ∧
    (sortedC[18]! + sortedC[19]!) / 2 = 177 / 200 ∧ pairMeans[9]! = 177 / 200 ∧
    sortedC[28]! - sortedC[9]! = 1343 / 50 ∧ sortedC[37]! - sortedC[0]! = 5059 / 100 := by
  norm_num [binding, cval, sortedC, pairMeans]

theorem strata_s_mod5 :
    (binding.filter (fun p => p.1 % 5 = 0)).length = 8 ∧ ((binding.filter (fun p => p.1 % 5 = 0)).map cval).sum = (157 / 5 : ℚ) ∧ (binding.filter (fun p => p.1 % 5 = 0 ∧ 0 < cval p)).length = 4 ∧ (binding.filter (fun p => p.1 % 5 = 0 ∧ cval p < 0)).length = 4 ∧
    (binding.filter (fun p => p.1 % 5 = 1)).length = 6 ∧ ((binding.filter (fun p => p.1 % 5 = 1)).map cval).sum = (-51 / 25 : ℚ) ∧ (binding.filter (fun p => p.1 % 5 = 1 ∧ 0 < cval p)).length = 3 ∧ (binding.filter (fun p => p.1 % 5 = 1 ∧ cval p < 0)).length = 3 ∧
    (binding.filter (fun p => p.1 % 5 = 2)).length = 6 ∧ ((binding.filter (fun p => p.1 % 5 = 2)).map cval).sum = (-1749 / 50 : ℚ) ∧ (binding.filter (fun p => p.1 % 5 = 2 ∧ 0 < cval p)).length = 3 ∧ (binding.filter (fun p => p.1 % 5 = 2 ∧ cval p < 0)).length = 3 ∧
    (binding.filter (fun p => p.1 % 5 = 3)).length = 9 ∧ ((binding.filter (fun p => p.1 % 5 = 3)).map cval).sum = (-229 / 50 : ℚ) ∧ (binding.filter (fun p => p.1 % 5 = 3 ∧ 0 < cval p)).length = 5 ∧ (binding.filter (fun p => p.1 % 5 = 3 ∧ cval p < 0)).length = 4 ∧
    (binding.filter (fun p => p.1 % 5 = 4)).length = 9 ∧ ((binding.filter (fun p => p.1 % 5 = 4)).map cval).sum = (5091 / 100 : ℚ) ∧ (binding.filter (fun p => p.1 % 5 = 4 ∧ 0 < cval p)).length = 5 ∧ (binding.filter (fun p => p.1 % 5 = 4 ∧ cval p < 0)).length = 4 := by
  norm_num [binding, cval]
theorem strata_A_mod5 :
    (binding.filter (fun p => p.2 % 5 = 0)).length = 8 ∧ ((binding.filter (fun p => p.2 % 5 = 0)).map cval).sum = (1393 / 25 : ℚ) ∧ (binding.filter (fun p => p.2 % 5 = 0 ∧ 0 < cval p)).length = 5 ∧ (binding.filter (fun p => p.2 % 5 = 0 ∧ cval p < 0)).length = 3 ∧
    (binding.filter (fun p => p.2 % 5 = 1)).length = 5 ∧ ((binding.filter (fun p => p.2 % 5 = 1)).map cval).sum = (1139 / 100 : ℚ) ∧ (binding.filter (fun p => p.2 % 5 = 1 ∧ 0 < cval p)).length = 3 ∧ (binding.filter (fun p => p.2 % 5 = 1 ∧ cval p < 0)).length = 2 ∧
    (binding.filter (fun p => p.2 % 5 = 2)).length = 6 ∧ ((binding.filter (fun p => p.2 % 5 = 2)).map cval).sum = (-4587 / 100 : ℚ) ∧ (binding.filter (fun p => p.2 % 5 = 2 ∧ 0 < cval p)).length = 2 ∧ (binding.filter (fun p => p.2 % 5 = 2 ∧ cval p < 0)).length = 4 ∧
    (binding.filter (fun p => p.2 % 5 = 3)).length = 10 ∧ ((binding.filter (fun p => p.2 % 5 = 3)).map cval).sum = (177 / 20 : ℚ) ∧ (binding.filter (fun p => p.2 % 5 = 3 ∧ 0 < cval p)).length = 5 ∧ (binding.filter (fun p => p.2 % 5 = 3 ∧ cval p < 0)).length = 5 ∧
    (binding.filter (fun p => p.2 % 5 = 4)).length = 9 ∧ ((binding.filter (fun p => p.2 % 5 = 4)).map cval).sum = (531 / 50 : ℚ) ∧ (binding.filter (fun p => p.2 % 5 = 4 ∧ 0 < cval p)).length = 5 ∧ (binding.filter (fun p => p.2 % 5 = 4 ∧ cval p < 0)).length = 4 := by
  norm_num [binding, cval]
theorem strata_sA_mod5 :
    (binding.filter (fun p => (p.1 + p.2) % 5 = 0)).length = 10 ∧ ((binding.filter (fun p => (p.1 + p.2) % 5 = 0)).map cval).sum = (-617 / 20 : ℚ) ∧ (binding.filter (fun p => (p.1 + p.2) % 5 = 0 ∧ 0 < cval p)).length = 5 ∧ (binding.filter (fun p => (p.1 + p.2) % 5 = 0 ∧ cval p < 0)).length = 5 ∧
    (binding.filter (fun p => (p.1 + p.2) % 5 = 1)).length = 7 ∧ ((binding.filter (fun p => (p.1 + p.2) % 5 = 1)).map cval).sum = (-45 / 4 : ℚ) ∧ (binding.filter (fun p => (p.1 + p.2) % 5 = 1 ∧ 0 < cval p)).length = 5 ∧ (binding.filter (fun p => (p.1 + p.2) % 5 = 1 ∧ cval p < 0)).length = 2 ∧
    (binding.filter (fun p => (p.1 + p.2) % 5 = 2)).length = 5 ∧ ((binding.filter (fun p => (p.1 + p.2) % 5 = 2)).map cval).sum = (2423 / 100 : ℚ) ∧ (binding.filter (fun p => (p.1 + p.2) % 5 = 2 ∧ 0 < cval p)).length = 3 ∧ (binding.filter (fun p => (p.1 + p.2) % 5 = 2 ∧ cval p < 0)).length = 2 ∧
    (binding.filter (fun p => (p.1 + p.2) % 5 = 3)).length = 7 ∧ ((binding.filter (fun p => (p.1 + p.2) % 5 = 3)).map cval).sum = (461 / 10 : ℚ) ∧ (binding.filter (fun p => (p.1 + p.2) % 5 = 3 ∧ 0 < cval p)).length = 3 ∧ (binding.filter (fun p => (p.1 + p.2) % 5 = 3 ∧ cval p < 0)).length = 4 ∧
    (binding.filter (fun p => (p.1 + p.2) % 5 = 4)).length = 9 ∧ ((binding.filter (fun p => (p.1 + p.2) % 5 = 4)).map cval).sum = (312 / 25 : ℚ) ∧ (binding.filter (fun p => (p.1 + p.2) % 5 = 4 ∧ 0 < cval p)).length = 4 ∧ (binding.filter (fun p => (p.1 + p.2) % 5 = 4 ∧ cval p < 0)).length = 5 := by
  norm_num [binding, cval]
theorem strata_A_parity :
    (binding.filter (fun p => p.2 % 2 = 0)).length = 18 ∧ ((binding.filter (fun p => p.2 % 2 = 0)).map cval).sum = (1947 / 100 : ℚ) ∧ (binding.filter (fun p => p.2 % 2 = 0 ∧ 0 < cval p)).length = 10 ∧ (binding.filter (fun p => p.2 % 2 = 0 ∧ cval p < 0)).length = 8 ∧
    (binding.filter (fun p => p.2 % 2 = 1)).length = 20 ∧ ((binding.filter (fun p => p.2 % 2 = 1)).map cval).sum = (531 / 25 : ℚ) ∧ (binding.filter (fun p => p.2 % 2 = 1 ∧ 0 < cval p)).length = 10 ∧ (binding.filter (fun p => p.2 % 2 = 1 ∧ cval p < 0)).length = 10 := by
  norm_num [binding, cval]
theorem strata_s_mod6 :
    (binding.filter (fun p => p.1 % 6 = 0)).length = 7 ∧ ((binding.filter (fun p => p.1 % 6 = 0)).map cval).sum = (413 / 50 : ℚ) ∧ (binding.filter (fun p => p.1 % 6 = 0 ∧ 0 < cval p)).length = 4 ∧ (binding.filter (fun p => p.1 % 6 = 0 ∧ cval p < 0)).length = 3 ∧
    (binding.filter (fun p => p.1 % 6 = 1)).length = 6 ∧ ((binding.filter (fun p => p.1 % 6 = 1)).map cval).sum = (-43 / 50 : ℚ) ∧ (binding.filter (fun p => p.1 % 6 = 1 ∧ 0 < cval p)).length = 3 ∧ (binding.filter (fun p => p.1 % 6 = 1 ∧ cval p < 0)).length = 3 ∧
    (binding.filter (fun p => p.1 % 6 = 2)).length = 6 ∧ ((binding.filter (fun p => p.1 % 6 = 2)).map cval).sum = (346 / 25 : ℚ) ∧ (binding.filter (fun p => p.1 % 6 = 2 ∧ 0 < cval p)).length = 3 ∧ (binding.filter (fun p => p.1 % 6 = 2 ∧ cval p < 0)).length = 3 ∧
    (binding.filter (fun p => p.1 % 6 = 3)).length = 7 ∧ ((binding.filter (fun p => p.1 % 6 = 3)).map cval).sum = (649 / 100 : ℚ) ∧ (binding.filter (fun p => p.1 % 6 = 3 ∧ 0 < cval p)).length = 4 ∧ (binding.filter (fun p => p.1 % 6 = 3 ∧ cval p < 0)).length = 3 ∧
    (binding.filter (fun p => p.1 % 6 = 4)).length = 6 ∧ ((binding.filter (fun p => p.1 % 6 = 4)).map cval).sum = (-51 / 25 : ℚ) ∧ (binding.filter (fun p => p.1 % 6 = 4 ∧ 0 < cval p)).length = 3 ∧ (binding.filter (fun p => p.1 % 6 = 4 ∧ cval p < 0)).length = 3 ∧
    (binding.filter (fun p => p.1 % 6 = 5)).length = 6 ∧ ((binding.filter (fun p => p.1 % 6 = 5)).map cval).sum = (751 / 50 : ℚ) ∧ (binding.filter (fun p => p.1 % 6 = 5 ∧ 0 < cval p)).length = 3 ∧ (binding.filter (fun p => p.1 % 6 = 5 ∧ cval p < 0)).length = 3 := by
  norm_num [binding, cval]
theorem strata_s_mod7 :
    (binding.filter (fun p => p.1 % 7 = 0)).length = 4 ∧ ((binding.filter (fun p => p.1 % 7 = 0)).map cval).sum = (157 / 10 : ℚ) ∧ (binding.filter (fun p => p.1 % 7 = 0 ∧ 0 < cval p)).length = 2 ∧ (binding.filter (fun p => p.1 % 7 = 0 ∧ cval p < 0)).length = 2 ∧
    (binding.filter (fun p => p.1 % 7 = 1)).length = 6 ∧ ((binding.filter (fun p => p.1 % 7 = 1)).map cval).sum = (-191 / 10 : ℚ) ∧ (binding.filter (fun p => p.1 % 7 = 1 ∧ 0 < cval p)).length = 3 ∧ (binding.filter (fun p => p.1 % 7 = 1 ∧ cval p < 0)).length = 3 ∧
    (binding.filter (fun p => p.1 % 7 = 2)).length = 7 ∧ ((binding.filter (fun p => p.1 % 7 = 2)).map cval).sum = (471 / 20 : ℚ) ∧ (binding.filter (fun p => p.1 % 7 = 2 ∧ 0 < cval p)).length = 4 ∧ (binding.filter (fun p => p.1 % 7 = 2 ∧ cval p < 0)).length = 3 ∧
    (binding.filter (fun p => p.1 % 7 = 3)).length = 6 ∧ ((binding.filter (fun p => p.1 % 7 = 3)).map cval).sum = (751 / 50 : ℚ) ∧ (binding.filter (fun p => p.1 % 7 = 3 ∧ 0 < cval p)).length = 3 ∧ (binding.filter (fun p => p.1 % 7 = 3 ∧ cval p < 0)).length = 3 ∧
    (binding.filter (fun p => p.1 % 7 = 4)).length = 7 ∧ ((binding.filter (fun p => p.1 % 7 = 4)).map cval).sum = (413 / 50 : ℚ) ∧ (binding.filter (fun p => p.1 % 7 = 4 ∧ 0 < cval p)).length = 4 ∧ (binding.filter (fun p => p.1 % 7 = 4 ∧ cval p < 0)).length = 3 ∧
    (binding.filter (fun p => p.1 % 7 = 5)).length = 4 ∧ ((binding.filter (fun p => p.1 % 7 = 5)).map cval).sum = (481 / 50 : ℚ) ∧ (binding.filter (fun p => p.1 % 7 = 5 ∧ 0 < cval p)).length = 2 ∧ (binding.filter (fun p => p.1 % 7 = 5 ∧ cval p < 0)).length = 2 ∧
    (binding.filter (fun p => p.1 % 7 = 6)).length = 4 ∧ ((binding.filter (fun p => p.1 % 7 = 6)).map cval).sum = (-617 / 50 : ℚ) ∧ (binding.filter (fun p => p.1 % 7 = 6 ∧ 0 < cval p)).length = 2 ∧ (binding.filter (fun p => p.1 % 7 = 6 ∧ cval p < 0)).length = 2 := by
  norm_num [binding, cval]

theorem total_and_sumsq : (binding.map cval).sum = (4071 / 100 : ℚ) ∧
    (binding.map (fun p => cval p ^ 2)).sum = (3543847 / 400 : ℚ) := by norm_num [binding, cval]

/-- eta^2 = between-group SS / total SS, between = Σ Sg²/ng − T²/38,
total = Σc² − T²/38, with Sg from strata theorems above. -/
theorem eta_squared :
    ((((-229 / 50 : ℚ)^2/9)+((5091 / 100 : ℚ)^2/9)+((157 / 5 : ℚ)^2/8)+((-51 / 25 : ℚ)^2/6)+((-1749 / 50 : ℚ)^2/6)) - ((4071 / 100 : ℚ))^2/38) / (((3543847 / 400 : ℚ)) - ((4071 / 100 : ℚ))^2/38) = 1965030581 / 30150734481 ∧
    ((((1139 / 100 : ℚ)^2/5)+((-4587 / 100 : ℚ)^2/6)+((177 / 20 : ℚ)^2/10)+((531 / 50 : ℚ)^2/9)+((1393 / 25 : ℚ)^2/8)) - ((4071 / 100 : ℚ))^2/38) / (((3543847 / 400 : ℚ)) - ((4071 / 100 : ℚ))^2/38) = 1408779613 / 16750408045 ∧
    1/250 < ((((346 / 25 : ℚ)^2/6)+((649 / 100 : ℚ)^2/7)+((-51 / 25 : ℚ)^2/6)+((751 / 50 : ℚ)^2/6)+((413 / 50 : ℚ)^2/7)+((-43 / 50 : ℚ)^2/6)) - ((4071 / 100 : ℚ))^2/38) / (((3543847 / 400 : ℚ)) - ((4071 / 100 : ℚ))^2/38) ∧
    ((((346 / 25 : ℚ)^2/6)+((649 / 100 : ℚ)^2/7)+((-51 / 25 : ℚ)^2/6)+((751 / 50 : ℚ)^2/6)+((413 / 50 : ℚ)^2/7)+((-43 / 50 : ℚ)^2/6)) - ((4071 / 100 : ℚ))^2/38) / (((3543847 / 400 : ℚ)) - ((4071 / 100 : ℚ))^2/38) < 1/200 ∧
    3/100 < ((((-191 / 10 : ℚ)^2/6)+((471 / 20 : ℚ)^2/7)+((751 / 50 : ℚ)^2/6)+((413 / 50 : ℚ)^2/7)+((481 / 50 : ℚ)^2/4)+((-617 / 50 : ℚ)^2/4)+((157 / 10 : ℚ)^2/4)) - ((4071 / 100 : ℚ))^2/38) / (((3543847 / 400 : ℚ)) - ((4071 / 100 : ℚ))^2/38) ∧
    ((((-191 / 10 : ℚ)^2/6)+((471 / 20 : ℚ)^2/7)+((751 / 50 : ℚ)^2/6)+((413 / 50 : ℚ)^2/7)+((481 / 50 : ℚ)^2/4)+((-617 / 50 : ℚ)^2/4)+((157 / 10 : ℚ)^2/4)) - ((4071 / 100 : ℚ))^2/38) / (((3543847 / 400 : ℚ)) - ((4071 / 100 : ℚ))^2/38) < 1/32 ∧
    3/10 < ((((-4333 / 100 : ℚ)^2/2)+((-4587 / 100 : ℚ)^2/6)+((177 / 20 : ℚ)^2/10)+((531 / 50 : ℚ)^2/9)+((1393 / 25 : ℚ)^2/8)+((1368 / 25 : ℚ)^2/3)) - ((4071 / 100 : ℚ))^2/38) / (((3543847 / 400 : ℚ)) - ((4071 / 100 : ℚ))^2/38) ∧
    ((((-4333 / 100 : ℚ)^2/2)+((-4587 / 100 : ℚ)^2/6)+((177 / 20 : ℚ)^2/10)+((531 / 50 : ℚ)^2/9)+((1393 / 25 : ℚ)^2/8)+((1368 / 25 : ℚ)^2/3)) - ((4071 / 100 : ℚ))^2/38) / (((3543847 / 400 : ℚ)) - ((4071 / 100 : ℚ))^2/38) < 31/100 ∧
    ((((1003 / 50 : ℚ)^2/19)+((413 / 20 : ℚ)^2/19)) - ((4071 / 100 : ℚ))^2/38) / (((3543847 / 400 : ℚ)) - ((4071 / 100 : ℚ))^2/38) < 1/100000 := by
  norm_num

theorem pair_mean_extremes :
    (pairMeans.filter (fun x => |x| ≤ 177/200)).length = 1 ∧
    (pairMeans.filter (fun x => |x| ≤ 313/200)).length = 2 ∧
    (pairMeans.filter (fun x => |x| ≤ 157/40)).length = 3 ∧
    cval (18, 4) = 59/50 ∧ |cval (18,4) - 4071/3800| = 413/3800 ∧
    ∀ p ∈ binding, 413/3800 ≤ |cval p - 4071/3800| := by
  norm_num [pairMeans, binding, cval]

def secondDiffs : List ℚ := [(93 / 50 : ℚ), (-93 / 50 : ℚ), (127 / 100 : ℚ), (-127 / 100 : ℚ), (93 / 50 : ℚ), (-93 / 50 : ℚ), (93 / 50 : ℚ), (-93 / 50 : ℚ), (127 / 100 : ℚ), (-127 / 100 : ℚ), (93 / 50 : ℚ), (-93 / 50 : ℚ), (127 / 100 : ℚ), (-127 / 100 : ℚ), (93 / 50 : ℚ), (-93 / 50 : ℚ), (127 / 100 : ℚ), (-127 / 100 : ℚ), (93 / 50 : ℚ), (-93 / 50 : ℚ), (127 / 100 : ℚ), (-127 / 100 : ℚ), (93 / 50 : ℚ), (-93 / 50 : ℚ), (93 / 50 : ℚ), (-93 / 50 : ℚ), (127 / 100 : ℚ), (-127 / 100 : ℚ), (93 / 50 : ℚ), (-93 / 50 : ℚ), (127 / 100 : ℚ), (-127 / 100 : ℚ), (93 / 50 : ℚ), (-93 / 50 : ℚ), (127 / 100 : ℚ), (-127 / 100 : ℚ)]
set_option maxRecDepth 8192 in
theorem second_differences :
    secondDiffs = (List.range 36).map (fun i => sortedC[i+2]! - 2*sortedC[i+1]! + sortedC[i]!) ∧
    (secondDiffs.filter (fun x => x = 93/50)).length = 10 ∧
    (secondDiffs.filter (fun x => x = -93/50)).length = 10 ∧
    (secondDiffs.filter (fun x => x = 127/100)).length = 8 ∧
    (secondDiffs.filter (fun x => x = -127/100)).length = 8 := by
  constructor
  · decide +kernel
  · norm_num [secondDiffs]

/-- Exact pair-mean tail counts at explicit thresholds (statement's
thresholds unspecified; these are the verified counts). -/
theorem pair_mean_tails :
    (pairMeans.filter (fun x => 0 < x)).length = 10 ∧ (pairMeans.filter (fun x => x < 0)).length = 9 ∧
    (pairMeans.filter (fun x => 5 < x)).length = 8 ∧ (pairMeans.filter (fun x => x < -5)).length = 7 ∧
    (pairMeans.filter (fun x => 10 < x)).length = 6 ∧ (pairMeans.filter (fun x => x < -10)).length = 6 ∧
    (pairMeans.filter (fun x => 15 < x)).length = 4 ∧ (pairMeans.filter (fun x => x < -15)).length = 4 ∧
    (pairMeans.filter (fun x => 20 < x)).length = 3 ∧ (pairMeans.filter (fun x => x < -20)).length = 2 := by
  norm_num [pairMeans]

end CollatzConjecture.BindingModStrataEta
