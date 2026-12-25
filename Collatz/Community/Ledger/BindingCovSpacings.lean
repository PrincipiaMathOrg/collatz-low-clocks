import Mathlib

namespace CollatzConjecture.BindingCovSpacings

/-!
Abstract finite algebra for the SplitMu510 binding dictionary
`c(s,A) = 25A - 549s/100`, `R = 1049/40`, 38 binding entries.
Consumer `lean-647421c29819`; persistence and coverage are NOT
established here. Integer scaling `C = 100c` is used where noted.
-/

def R : ℚ := 1049 / 40

def cval (p : ℕ × ℕ) : ℚ := 25 * p.2 - 549 * p.1 / 100

def Cval (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1

def binding : List (ℕ × ℕ) := [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)]

def mean (f : ℕ × ℕ → ℚ) : ℚ := (binding.map f).sum / 38

def cov (f g : ℕ × ℕ → ℚ) : ℚ :=
  (binding.map (fun p => (f p - mean f) * (g p - mean g))).sum / 38

def sf (p : ℕ × ℕ) : ℚ := p.1

def af (p : ℕ × ℕ) : ℚ := p.2

theorem binding_count : binding.length = 38 := by decide

theorem means : mean sf = 621 / 38 ∧ mean af = 69 / 19 ∧ mean cval = 4071 / 3800 := by
  norm_num [mean, binding, sf, af, cval]

theorem cov_regression :
    cov sf af = 4423 / 722 ∧ cov sf sf = 39009 / 1444 ∧ cov af af = 635 / 361 ∧
    cov sf af / cov sf sf = 8846 / 39009 ∧
    (cov sf af) ^ 2 / (cov sf sf * cov af af) = 19562929 / 24770715 ∧
    cov sf cval = 699059 / 144400 ∧
    (cov sf cval) ^ 2 / (cov sf sf * cov cval cval) = 488683485481 / 130683333485481 ∧
    (cov sf cval) ^ 2 / (cov sf sf * cov cval cval) < 1 / 250 ∧
    cov af cval = 746773 / 72200 ∧
    (cov af cval) ^ 2 / (cov af af * cov cval cval) = 557669913529 / 2127301821715 ∧
    1 / 4 < (cov af cval) ^ 2 / (cov af af * cov cval cval) := by
  norm_num [cov, mean, binding, sf, af, cval]

/-- Sorted integer-scaled values `C = 100c`. -/
def sortedC : List ℤ :=
  [-2441, -2382, -2137, -2078, -1892, -1833, -1588, -1529, -1284, -1225,
   -1039, -980, -735, -676, -490, -431, -186, -127, 59, 118, 363, 422,
   608, 667, 912, 971, 1216, 1275, 1461, 1520, 1765, 1824, 2010, 2069,
   2314, 2373, 2559, 2618]

def gapsC : List ℤ :=
  (sortedC.zip sortedC.tail).map (fun q => q.2 - q.1)

set_option maxRecDepth 8192 in
theorem sortedC_perm : (binding.map Cval).Perm sortedC := by
  decide

theorem sortedC_chain : sortedC.Pairwise (· ≤ ·) := by
  decide

-- Sorted gaps (scaled by 100): min = median = 59, max = 245,
-- mean 5059/37 scaled, i.e. 5059/3700 unscaled; 10 gaps > 200,
-- none > 250 or < 50. Median is the 19th of 37 gaps.
set_option maxRecDepth 8192 in
theorem gaps_stats :
    gapsC.length = 37 ∧ 59 ∈ gapsC ∧ 245 ∈ gapsC ∧
    gapsC.sum = 5059 ∧ (gapsC.filter (fun g => 200 < g)).length = 10 ∧
    (∀ g ∈ gapsC, 50 ≤ g ∧ g ≤ 250) ∧
    (gapsC.filter (fun g => g = 59)).length = 19 ∧
    (gapsC.filter (fun g => g = 186)).length = 8 ∧
    (gapsC.filter (fun g => g = 245)).length = 10 := by
  decide

def signs : List ℤ := binding.map (fun p => if 0 < Cval p then 1 else -1)

theorem sign_runs :
    signs.length = 38 ∧
    ((signs.zip signs.tail).filter (fun q => q.1 ≠ q.2)).length + 1 = 36 := by
  decide

-- Lag-1 autocorrelation, integer-scaled: deviations c - mean c are
-- (38 * Cval - 4071) / 3800, so the ratio is the integer ratio below.
set_option maxRecDepth 8192 in
theorem lag1 :
    ((binding.zip binding.tail).map
      (fun q => (38 * Cval q.1 - 4071) * (38 * Cval q.2 - 4071))).sum
      = -67932385097 ∧
    (binding.map (fun p => (38 * Cval p - 4071) ^ 2)).sum = 127303101142 ∧
    (-67932385097 : ℚ) / 127303101142 = -67932385097 / 127303101142 ∧
    (-11 / 20 : ℚ) < (-67932385097 : ℚ) / 127303101142 ∧
    (-67932385097 : ℚ) / 127303101142 < -1 / 2 := by
  refine ⟨by decide, by decide, rfl, by norm_num, by norm_num⟩

set_option maxRecDepth 65536 in
theorem pair_mean_abs :
    ((binding.product binding).map (fun q => |Cval q.1 - Cval q.2|)).sum = 2537778 ∧
    (2537778 : ℚ) / (100 * 1444) = 1268889 / 72200 := by
  refine ⟨by decide, by norm_num⟩

theorem parity_strata :
    (binding.filter (fun p => p.1 % 2 = 0)).length = 19 ∧
    ((binding.filter (fun p => p.1 % 2 = 0)).filter (fun p => 0 < Cval p)).length = 10 ∧
    ((binding.filter (fun p => p.1 % 2 = 0)).map cval).sum = 1003 / 50 ∧
    (binding.filter (fun p => p.1 % 2 = 1)).length = 19 ∧
    ((binding.filter (fun p => p.1 % 2 = 1)).filter (fun p => 0 < Cval p)).length = 10 ∧
    ((binding.filter (fun p => p.1 % 2 = 1)).map cval).sum = 413 / 20 ∧
    (binding.filter (fun p => p.2 % 2 = 0)).length = 18 ∧
    ((binding.filter (fun p => p.2 % 2 = 0)).filter (fun p => 0 < Cval p)).length = 10 ∧
    ((binding.filter (fun p => p.2 % 2 = 0)).map cval).sum = 1947 / 100 ∧
    (binding.filter (fun p => p.2 % 2 = 1)).length = 20 ∧
    ((binding.filter (fun p => p.2 % 2 = 1)).filter (fun p => 0 < Cval p)).length = 10 ∧
    ((binding.filter (fun p => p.2 % 2 = 1)).map cval).sum = 531 / 25 := by
  norm_num [binding, cval, Cval]

theorem quarter_bins :
    (binding.filter (fun p => -R ≤ cval p ∧ cval p < -3 * R / 4)).length = 4 ∧
    (binding.filter (fun p => -3 * R / 4 ≤ cval p ∧ cval p < -R / 2)).length = 4 ∧
    (binding.filter (fun p => -R / 2 ≤ cval p ∧ cval p < -R / 4)).length = 6 ∧
    (binding.filter (fun p => -R / 4 ≤ cval p ∧ cval p < 0)).length = 4 ∧
    (binding.filter (fun p => 0 ≤ cval p ∧ cval p < R / 4)).length = 5 ∧
    (binding.filter (fun p => R / 4 ≤ cval p ∧ cval p < R / 2)).length = 5 ∧
    (binding.filter (fun p => R / 2 ≤ cval p ∧ cval p < 3 * R / 4)).length = 4 ∧
    (binding.filter (fun p => 3 * R / 4 ≤ cval p ∧ cval p ≤ R)).length = 6 := by
  norm_num [binding, cval, R]

theorem chebyshev_sums :
    (binding.map (fun p => R ^ 2 - cval p ^ 2)).sum = 552797 / 32 ∧
    (binding.map (fun p => 2 * (cval p / R) ^ 2 - 1)).sum = -13464462 / 1100401 ∧
    (binding.map (fun p => 4 * (cval p / R) ^ 3 - 3 * (cval p / R))).sum
      = 210834618726 / 144290081125 := by
  norm_num [binding, cval, R]

end CollatzConjecture.BindingCovSpacings
