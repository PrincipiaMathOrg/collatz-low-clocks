import Mathlib
import Collatz.Community.Ledger.StripPackingCycle

/-!
# Gap-free positive-entropy Collatz cycle exclusion and arbitrary-span multi-shell defect bounds

This module builds directly on `Collatz.Community.Ledger.StripPackingCycle` to establish two
flagship results for `noNontrivialCycle`:

1. **Complete Gap-Free Positive-Entropy Cycle Exclusion (`no_nontrivial_cycle_ratio_206`)**:
   Under ONLY `PeriodicRank.RhinTwoLogBound` — with **no** `lo` threshold, **no** `k` threshold,
   **no** Barina computational hypothesis, **no** primitivity assumption, **no** coprimality,
   and **no** long-repetition assumption — every positive integral Collatz cycle word `w` with
   odd height ratio `100 * hi ≤ 206 * lo` is trivial (`cycleRoot w = 1`).
   By `StripPackingCycle.exists_exponential_strip_words_21_20`, the excluded strip `W = 21 / 20`
   has strictly positive topological entropy (`≥ 2^(1/41) > 1.017` per step).

   The gap `1 ≤ k < 10^20` left by `StripPackingCycle.no_cycle_ratio_206_of_rhin` is closed
   completely inside Lean via:
   * an elementary `artanh` calculus bracket certifying `log₂ 3` to 145 bits (`44` digits),
   * a 43-step unimodular continued-fraction lower bound `|S log 2 - k log 3| > 2 / (171 * k)`
     for all `1 ≤ k < 10^20`, collapsing `Cert A` to `r ≤ 11` and `k ≤ 45`,
   * a 45-element pure-`ℕ` Eliahou check excluding `1 ≤ k ≤ 45` for `lo ≥ 1193`,
   * a pure-`ℕ` Collatz drop check excluding all odd cycle minima `3 ≤ lo ≤ 1192`,
   * a primitive-period reduction eliminating any primitivity assumption on `w`.

2. **Unconditional Arbitrary-Span Multi-Shell Defect Theorem (`cycle_log_gap_le_of_dyadic_shells`)**:
   With **zero** upper bound on `xMax` and **zero** external hypotheses, partitioning `[lo, ∞)`
   into dyadic shells `[2^j * lo, 2^(j+1) * lo)` and summing `StripPackingCycle.cycle_band_occupation_le`
   bounds the exact Eliahou defect `S log 2 - k log 3` purely in terms of the shell entrance counts
   and a convergent geometric tail `2 * (r₀ + 2) / lo^(17/18)`, independent of `w.length` and `xMax`.
-/

namespace CollatzConjecture.StripPackingGapFree

open Finset StripPackingCycle

/-! ### Section 1: Elementary 145-bit `artanh` rational bracket for `log₂ 3` -/

noncomputable def artanhSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, 2 * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)

lemma geom_sum_even_pow (N : ℕ) (t : ℝ) :
    (1 - t ^ 2) * (∑ j ∈ Finset.range N, 2 * t ^ (2 * j)) = 2 * (1 - t ^ (2 * N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp : t ^ (2 * (N + 1)) = t ^ (2 * N) * t ^ 2 := by
      rw [show 2 * (N + 1) = 2 * N + 2 by omega, pow_add]
    rw [hp]; ring

lemma hasDerivAt_artanhSum (N : ℕ) (t : ℝ) :
    HasDerivAt (artanhSum N) (∑ j ∈ Finset.range N, 2 * t ^ (2 * j)) t := by
  unfold artanhSum
  have hterm : ∀ j ∈ Finset.range N,
      HasDerivAt (fun u : ℝ => 2 * u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
        (2 * t ^ (2 * j)) t := by
    intro j _
    have h1 := ((hasDerivAt_pow (2 * j + 1) t).const_mul 2).div_const ((2 * j + 1 : ℕ) : ℝ)
    have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    convert h1 using 1
    simp only [Nat.add_sub_cancel]
    field_simp [hne]
  simpa using HasDerivAt.fun_sum hterm

/-- Elementary calculus bracket for `log ((1 + x) / (1 - x)) = 2 * artanh(x)` on `[0, 1)`. -/
theorem artanh_bounds (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    artanhSum N x ≤ Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤
        artanhSum N x + 2 * x ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2)) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - artanhSum N t
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
    have h1p : (1 + t : ℝ) ≠ 0 := by linarith
    have h1m : (1 - t : ℝ) ≠ 0 := by linarith
    have h1sq : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
    have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1p
      simpa using this
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((-1) / (1 - t)) t := by
      have := ((hasDerivAt_id t).const_sub 1).log h1m
      simpa using this
    have hd3 := hasDerivAt_artanhSum N t
    have hsub := (hd1.sub hd2).sub hd3
    convert hsub using 1
    have hg := geom_sum_even_pow N t
    have hsum_eq : ∑ j ∈ Finset.range N, 2 * t ^ (2 * j) = 2 * (1 - t ^ (2 * N)) / (1 - t ^ 2) := by
      rw [eq_div_iff h1sq]; linarith
    rw [hsum_eq]
    have hfac : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
    field_simp [h1p, h1m, h1sq]
    linarith [hfac]
  have hlog_eq : Real.log (1 + x) - Real.log (1 - x) = Real.log ((1 + x) / (1 - x)) :=
    (Real.log_div (by linarith) (by linarith)).symm
  have hf0 : f 0 = 0 := by
    simp [f, artanhSum]
  have hf_mono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc (0 : ℝ) x := interior_subset ht
      rw [(hf_deriv t hmem).deriv]
      have ht1 : t < 1 := lt_of_le_of_lt hmem.2 hx1
      have hden : 0 < 1 - t ^ 2 := by nlinarith [hmem.1]
      exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hmem.1 (2 * N))) hden.le
  have hlo : 0 ≤ f x := by
    have := hf_mono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    rwa [hf0] at this
  let g : ℝ → ℝ := fun t =>
    2 * t ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2)) - f t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt g (2 * t ^ (2 * N) / (1 - x ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => 2 * u ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2)))
        (2 * t ^ (2 * N) / (1 - x ^ 2)) t := by
      have hd := ((hasDerivAt_pow (2 * N + 1) t).const_mul 2).div_const
        (((2 * N + 1 : ℕ) : ℝ) * (1 - x ^ 2))
      have hNne : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hxsq : (1 - x ^ 2 : ℝ) ≠ 0 := by nlinarith
      convert hd using 1
      simp only [Nat.add_sub_cancel]
      field_simp [hNne, hxsq]
    exact h1.sub (hf_deriv t ht)
  have hg0 : g 0 = 0 := by
    simp [g, hf0]
  have hg_mono : MonotoneOn g (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc (0 : ℝ) x := interior_subset ht
      rw [(hg_deriv t hmem).deriv]
      have hden_x : 0 < 1 - x ^ 2 := by nlinarith
      have hden_t : 1 - x ^ 2 ≤ 1 - t ^ 2 := by nlinarith [hmem.1, hmem.2]
      have hdiv : 2 * t ^ (2 * N) / (1 - t ^ 2) ≤ 2 * t ^ (2 * N) / (1 - x ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg hmem.1 (2 * N))) hden_x hden_t
      linarith
  have hhi : 0 ≤ g x := by
    have := hg_mono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    rwa [hg0] at this
  constructor
  · dsimp only [f] at hlo; linarith [hlog_eq]
  · dsimp only [g, f] at hhi; linarith [hlog_eq]

/-- Pure-`ℕ` numerator of `artanhSum k (1 / b)` over the common denominator `L * b ^ topExp`. -/
def artanhNatSum (b L topExp : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => artanhNatSum b L topExp j + 2 * (L / (2 * j + 1)) * b ^ (topExp - (2 * j + 1))

lemma artanhNatSum_eq (b L topExp : ℕ) (hb : 0 < b) (hL : 0 < L) :
    ∀ k, (∀ j < k, 2 * j + 1 ≤ topExp ∧ L % (2 * j + 1) = 0) →
      ((artanhNatSum b L topExp k : ℕ) : ℝ) / ((L * b ^ topExp : ℕ) : ℝ) =
        artanhSum k (1 / (b : ℝ))
  | 0, _ => by simp [artanhNatSum, artanhSum]
  | k + 1, hk => by
    have ih := artanhNatSum_eq b L topExp hb hL k (fun j hj => hk j (by omega))
    obtain ⟨hexp, hmod⟩ := hk k (by omega)
    have hdvd : (2 * k + 1) ∣ L := Nat.dvd_of_mod_eq_zero hmod
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    have hLR : (0 : ℝ) < L := by exact_mod_cast hL
    have hkR : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    have hdiv_cast : ((L / (2 * k + 1) : ℕ) : ℝ) = (L : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hkR.ne']
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hpow_split : (b : ℝ) ^ topExp = (b : ℝ) ^ (topExp - (2 * k + 1)) * (b : ℝ) ^ (2 * k + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hexp]
    simp only [artanhNatSum, artanhSum, Finset.sum_range_succ, Nat.cast_add, add_div, ih]
    congr 1
    push_cast
    rw [hdiv_cast, hpow_split, one_div_pow]
    have h2k : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; rfl
    have h2k_ne : (2 * (k : ℝ) + 1) ≠ 0 := by rw [← h2k]; exact hkR.ne'
    have hbp : (b : ℝ) ^ (topExp - (2 * k + 1)) ≠ 0 := by positivity
    have hbk : (b : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
    rw [h2k]
    field_simp [hLR.ne', h2k_ne, hbp, hbk]

lemma artanhNatSum_val_eq (b L topExp k s D : ℕ) (bR : ℝ)
    (hb : 0 < b) (hL : 0 < L) (hbR : ((b : ℕ) : ℝ) = bR)
    (hs : artanhNatSum b L topExp k = s) (hD : D = L * b ^ topExp)
    (hk : ∀ j < k, 2 * j + 1 ≤ topExp ∧ L % (2 * j + 1) = 0) :
    ((s : ℕ) : ℝ) / ((D : ℕ) : ℝ) = artanhSum k (1 / bR) := by
  subst hbR; subst hs; subst hD
  exact artanhNatSum_eq b L topExp hb hL k hk

lemma cast_mul_pow_eq (D L b e : ℕ) (bR : ℝ)
    (hD : D = L * b ^ e) (hbR : ((b : ℕ) : ℝ) = bR) :
    (D : ℝ) = (L : ℝ) * bR ^ e := by
  subst hD; subst hbR
  rw [Nat.cast_mul, Nat.cast_pow]

def L5 : ℕ := 302834755149288490653525
def L7 : ℕ := 96845140757687397075
def sum5Val : ℕ := 21300483379809537924326170173581658671324858351601304848288456200
def sum7Val : ℕ := 7158047798672224522516023613662658551978442896560722253298566
def D5 : ℕ := L5 * 5 ^ 59
def D7 : ℕ := L7 * 7 ^ 49

lemma L5_pos : 0 < L5 := by decide
lemma L7_pos : 0 < L7 := by decide
lemma D5_eq : D5 = L5 * 5 ^ 59 := rfl
lemma D7_eq : D7 = L7 * 7 ^ 49 := rfl

lemma L5_dvd_ok : allBelow 30 (fun j => decide (L5 % (2 * j + 1) = 0)) 5 0 = true := by decide
lemma L7_dvd_ok : allBelow 25 (fun j => decide (L7 % (2 * j + 1) = 0)) 5 0 = true := by decide
lemma sum5_eq : artanhNatSum 5 L5 59 30 = sum5Val := by decide
lemma sum7_eq : artanhNatSum 7 L7 49 25 = sum7Val := by decide

lemma log_three_halves_bounds :
    (sum5Val : ℝ) / (D5 : ℝ) ≤ Real.log (3 / 2 : ℝ) ∧
      Real.log (3 / 2 : ℝ) ≤ ((732 * sum5Val + L5 : ℕ) : ℝ) / ((732 * D5 : ℕ) : ℝ) := by
  have h15 : ((1 + (1 / 5 : ℝ)) / (1 - 1 / 5)) = 3 / 2 := by norm_num
  have hbd := artanh_bounds 30 (x := 1 / 5) (by norm_num) (by norm_num)
  rw [h15] at hbd
  have hsum : ((sum5Val : ℕ) : ℝ) / ((D5 : ℕ) : ℝ) = artanhSum 30 (1 / (5 : ℝ)) :=
    artanhNatSum_val_eq 5 L5 59 30 sum5Val D5 (5 : ℝ) (by norm_num) L5_pos (by norm_num)
      sum5_eq D5_eq (fun j hj => ⟨by omega,
        decide_eq_true_eq.mp (allBelow_sound 30 (fun j => decide (L5 % (2 * j + 1) = 0))
          5 0 L5_dvd_ok j (Nat.zero_le _) (by omega) hj)⟩)
  have htail :
      artanhSum 30 (1 / (5 : ℝ)) + 2 * (1 / 5 : ℝ) ^ (2 * 30 + 1) / (((2 * 30 + 1 : ℕ) : ℝ) * (1 - (1 / 5 : ℝ) ^ 2)) =
        ((732 * sum5Val + L5 : ℕ) : ℝ) / ((732 * D5 : ℕ) : ℝ) := by
    rw [← hsum]
    have hD5 : (D5 : ℝ) = (L5 : ℝ) * (5 : ℝ) ^ 59 :=
      cast_mul_pow_eq D5 L5 5 59 (5 : ℝ) D5_eq (by norm_num)
    have hL5ne : (L5 : ℝ) ≠ 0 := by unfold L5; norm_num
    have h5ne : (5 : ℝ) ^ 59 ≠ 0 := by positivity
    have h61 : (1 / 5 : ℝ) ^ (2 * 30 + 1) = 1 / ((5 : ℝ) ^ 59 * 25) := by
      rw [one_div_pow, show (5 : ℝ) ^ (2 * 30 + 1) = (5 : ℝ) ^ 59 * 25 by
        rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num, ← pow_add]]
    rw [h61]
    push_cast
    rw [hD5]
    field_simp [hL5ne, h5ne]
    ring
  exact ⟨by linarith [hbd.1, hsum], by linarith [hbd.2, htail]⟩

lemma log_four_thirds_bounds :
    (sum7Val : ℝ) / (D7 : ℝ) ≤ Real.log (4 / 3 : ℝ) ∧
      Real.log (4 / 3 : ℝ) ≤ ((1224 * sum7Val + L7 : ℕ) : ℝ) / ((1224 * D7 : ℕ) : ℝ) := by
  have h17 : ((1 + (1 / 7 : ℝ)) / (1 - 1 / 7)) = 4 / 3 := by norm_num
  have hbd := artanh_bounds 25 (x := 1 / 7) (by norm_num) (by norm_num)
  rw [h17] at hbd
  have hsum : ((sum7Val : ℕ) : ℝ) / ((D7 : ℕ) : ℝ) = artanhSum 25 (1 / (7 : ℝ)) :=
    artanhNatSum_val_eq 7 L7 49 25 sum7Val D7 (7 : ℝ) (by norm_num) L7_pos (by norm_num)
      sum7_eq D7_eq (fun j hj => ⟨by omega,
        decide_eq_true_eq.mp (allBelow_sound 25 (fun j => decide (L7 % (2 * j + 1) = 0))
          5 0 L7_dvd_ok j (Nat.zero_le _) (by omega) hj)⟩)
  have htail :
      artanhSum 25 (1 / (7 : ℝ)) + 2 * (1 / 7 : ℝ) ^ (2 * 25 + 1) / (((2 * 25 + 1 : ℕ) : ℝ) * (1 - (1 / 7 : ℝ) ^ 2)) =
        ((1224 * sum7Val + L7 : ℕ) : ℝ) / ((1224 * D7 : ℕ) : ℝ) := by
    rw [← hsum]
    have hD7 : (D7 : ℝ) = (L7 : ℝ) * (7 : ℝ) ^ 49 :=
      cast_mul_pow_eq D7 L7 7 49 (7 : ℝ) D7_eq (by norm_num)
    have hL7ne : (L7 : ℝ) ≠ 0 := by unfold L7; norm_num
    have h7ne : (7 : ℝ) ^ 49 ≠ 0 := by positivity
    have h51 : (1 / 7 : ℝ) ^ (2 * 25 + 1) = 1 / ((7 : ℝ) ^ 49 * 49) := by
      rw [one_div_pow, show (7 : ℝ) ^ (2 * 25 + 1) = (7 : ℝ) ^ 49 * 49 by
        rw [show (49 : ℝ) = (7 : ℝ) ^ 2 by norm_num, ← pow_add]]
    rw [h51]
    push_cast
    rw [hD7]
    field_simp [hL7ne, h7ne]
    ring
  exact ⟨by linarith [hbd.1, hsum], by linarith [hbd.2, htail]⟩

lemma log_two_eq_add : Real.log 2 = Real.log (3 / 2 : ℝ) + Real.log (4 / 3 : ℝ) := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

lemma log_three_eq_add : Real.log 3 = 2 * Real.log (3 / 2 : ℝ) + Real.log (4 / 3 : ℝ) := by
  have h : (2 : ℝ) * Real.log (3 / 2 : ℝ) = Real.log ((3 / 2 : ℝ) ^ 2) := by
    rw [Real.log_pow]; norm_num
  rw [h, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

def p42Val : ℕ := 202780263237295321099
def q42Val : ℕ := 127940101513462006853
def p43Val : ℕ := 325919355854421968365
def q43Val : ℕ := 205632218873398596256

lemma cf_bracket_lo_nat :
    p42Val * ((732 * sum5Val + L5) * (1224 * D7) + (1224 * sum7Val + L7) * (732 * D5)) <
      q42Val * (2 * (732 * sum5Val) * (1224 * D7) + (1224 * sum7Val) * (732 * D5)) := by
  decide

lemma cf_bracket_hi_nat :
    q43Val * (2 * (732 * sum5Val + L5) * (1224 * D7) + (1224 * sum7Val + L7) * (732 * D5)) <
      p43Val * ((732 * sum5Val) * (1224 * D7) + (1224 * sum7Val) * (732 * D5)) := by
  decide

/-- Certified 145-bit lower convergent bound `p₄₂ / q₄₂ < log₂ 3`. -/
theorem log2_3_gt_p42_div_q42 : (p42Val : ℝ) / (q42Val : ℝ) < log2_3 := by
  unfold log2_3
  have hq42 : (0 : ℝ) < q42Val := by unfold q42Val; norm_num
  rw [div_lt_div_iff₀ hq42 log2_pos, log_two_eq_add, log_three_eq_add]
  obtain ⟨ha_lo, ha_hi⟩ := log_three_halves_bounds
  obtain ⟨hb_lo, hb_hi⟩ := log_four_thirds_bounds
  have hA : (0 : ℝ) < ((732 * D5 : ℕ) : ℝ) := by
    have : 0 < 732 * D5 := by decide
    exact_mod_cast this
  have hB : (0 : ℝ) < ((1224 * D7 : ℕ) : ℝ) := by
    have : 0 < 1224 * D7 := by decide
    exact_mod_cast this
  have ha_lo' : ((732 * sum5Val : ℕ) : ℝ) / ((732 * D5 : ℕ) : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have : ((732 * sum5Val : ℕ) : ℝ) / ((732 * D5 : ℕ) : ℝ) = (sum5Val : ℝ) / (D5 : ℝ) := by
      push_cast; field_simp
    linarith
  have hb_lo' : ((1224 * sum7Val : ℕ) : ℝ) / ((1224 * D7 : ℕ) : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
    have : ((1224 * sum7Val : ℕ) : ℝ) / ((1224 * D7 : ℕ) : ℝ) = (sum7Val : ℝ) / (D7 : ℝ) := by
      push_cast; field_simp
    linarith
  have hnatR :
      (p42Val : ℝ) * (((732 * sum5Val + L5 : ℕ) : ℝ) * ((1224 * D7 : ℕ) : ℝ) +
          ((1224 * sum7Val + L7 : ℕ) : ℝ) * ((732 * D5 : ℕ) : ℝ)) <
        (q42Val : ℝ) * (2 * ((732 * sum5Val : ℕ) : ℝ) * ((1224 * D7 : ℕ) : ℝ) +
          ((1224 * sum7Val : ℕ) : ℝ) * ((732 * D5 : ℕ) : ℝ)) := by
    exact_mod_cast cf_bracket_lo_nat
  have hdiv := div_lt_div_of_pos_right hnatR (mul_pos hA hB)
  have hL :
      (p42Val : ℝ) * (((732 * sum5Val + L5 : ℕ) : ℝ) * ((1224 * D7 : ℕ) : ℝ) +
          ((1224 * sum7Val + L7 : ℕ) : ℝ) * ((732 * D5 : ℕ) : ℝ)) /
        (((732 * D5 : ℕ) : ℝ) * ((1224 * D7 : ℕ) : ℝ)) =
      (p42Val : ℝ) * (((732 * sum5Val + L5 : ℕ) : ℝ) / ((732 * D5 : ℕ) : ℝ) +
          ((1224 * sum7Val + L7 : ℕ) : ℝ) / ((1224 * D7 : ℕ) : ℝ)) := by
    field_simp [hA.ne', hB.ne']
  have hR :
      (q42Val : ℝ) * (2 * ((732 * sum5Val : ℕ) : ℝ) * ((1224 * D7 : ℕ) : ℝ) +
          ((1224 * sum7Val : ℕ) : ℝ) * ((732 * D5 : ℕ) : ℝ)) /
        (((732 * D5 : ℕ) : ℝ) * ((1224 * D7 : ℕ) : ℝ)) =
      (q42Val : ℝ) * (2 * (((732 * sum5Val : ℕ) : ℝ) / ((732 * D5 : ℕ) : ℝ)) +
          ((1224 * sum7Val : ℕ) : ℝ) / ((1224 * D7 : ℕ) : ℝ)) := by
    field_simp [hA.ne', hB.ne']
  rw [hL, hR] at hdiv
  have hp42 : (0 : ℝ) ≤ p42Val := by positivity
  nlinarith

/-- Certified 145-bit upper convergent bound `log₂ 3 < p₄₃ / q₄₃`. -/
theorem log2_3_lt_p43_div_q43 : log2_3 < (p43Val : ℝ) / (q43Val : ℝ) := by
  unfold log2_3
  have hq43 : (0 : ℝ) < q43Val := by unfold q43Val; norm_num
  rw [div_lt_div_iff₀ log2_pos hq43, log_two_eq_add, log_three_eq_add]
  obtain ⟨ha_lo, ha_hi⟩ := log_three_halves_bounds
  obtain ⟨hb_lo, hb_hi⟩ := log_four_thirds_bounds
  have hA : (0 : ℝ) < ((732 * D5 : ℕ) : ℝ) := by
    have : 0 < 732 * D5 := by decide
    exact_mod_cast this
  have hB : (0 : ℝ) < ((1224 * D7 : ℕ) : ℝ) := by
    have : 0 < 1224 * D7 := by decide
    exact_mod_cast this
  have ha_lo' : ((732 * sum5Val : ℕ) : ℝ) / ((732 * D5 : ℕ) : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have : ((732 * sum5Val : ℕ) : ℝ) / ((732 * D5 : ℕ) : ℝ) = (sum5Val : ℝ) / (D5 : ℝ) := by
      push_cast; field_simp
    linarith
  have hb_lo' : ((1224 * sum7Val : ℕ) : ℝ) / ((1224 * D7 : ℕ) : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
    have : ((1224 * sum7Val : ℕ) : ℝ) / ((1224 * D7 : ℕ) : ℝ) = (sum7Val : ℝ) / (D7 : ℝ) := by
      push_cast; field_simp
    linarith
  have hnatR :
      (q43Val : ℝ) * (2 * ((732 * sum5Val + L5 : ℕ) : ℝ) * ((1224 * D7 : ℕ) : ℝ) +
          ((1224 * sum7Val + L7 : ℕ) : ℝ) * ((732 * D5 : ℕ) : ℝ)) <
        (p43Val : ℝ) * (((732 * sum5Val : ℕ) : ℝ) * ((1224 * D7 : ℕ) : ℝ) +
          ((1224 * sum7Val : ℕ) : ℝ) * ((732 * D5 : ℕ) : ℝ)) := by
    exact_mod_cast cf_bracket_hi_nat
  have hdiv := div_lt_div_of_pos_right hnatR (mul_pos hA hB)
  have hL :
      (q43Val : ℝ) * (2 * ((732 * sum5Val + L5 : ℕ) : ℝ) * ((1224 * D7 : ℕ) : ℝ) +
          ((1224 * sum7Val + L7 : ℕ) : ℝ) * ((732 * D5 : ℕ) : ℝ)) /
        (((732 * D5 : ℕ) : ℝ) * ((1224 * D7 : ℕ) : ℝ)) =
      (q43Val : ℝ) * (2 * (((732 * sum5Val + L5 : ℕ) : ℝ) / ((732 * D5 : ℕ) : ℝ)) +
          ((1224 * sum7Val + L7 : ℕ) : ℝ) / ((1224 * D7 : ℕ) : ℝ)) := by
    field_simp [hA.ne', hB.ne']
  have hR :
      (p43Val : ℝ) * (((732 * sum5Val : ℕ) : ℝ) * ((1224 * D7 : ℕ) : ℝ) +
          ((1224 * sum7Val : ℕ) : ℝ) * ((732 * D5 : ℕ) : ℝ)) /
        (((732 * D5 : ℕ) : ℝ) * ((1224 * D7 : ℕ) : ℝ)) =
      (p43Val : ℝ) * (((732 * sum5Val : ℕ) : ℝ) / ((732 * D5 : ℕ) : ℝ) +
          ((1224 * sum7Val : ℕ) : ℝ) / ((1224 * D7 : ℕ) : ℝ)) := by
    field_simp [hA.ne', hB.ne']
  rw [hL, hR] at hdiv
  have hp43 : (0 : ℝ) ≤ p43Val := by positivity
  nlinarith

/-! ### Section 2: 43-step unimodular continued-fraction lower bound for `1 ≤ k < 10^20` -/

def cfList : List ℕ :=
  [1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, 1, 4, 3, 1, 1, 15, 1,
   9, 2, 5, 7, 1, 1, 4, 8, 1, 11, 1, 20, 2, 1, 10, 1, 4, 1, 1, 1, 1, 1]

def cfA (n : ℕ) : ℕ := cfList.getD n 1

/-- Linear-time pair state `(p_n, p_{n+1}, q_n, q_{n+1})`. -/
def cfState : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 2, 1, 1)
  | n + 1 =>
    let s := cfState n
    let a := cfA (n + 2)
    (s.2.1, a * s.2.1 + s.1, s.2.2.2, a * s.2.2.2 + s.2.2.1)

def cfP (n : ℕ) : ℕ := (cfState n).1
def cfQ (n : ℕ) : ℕ := (cfState n).2.2.1

lemma cfP_succ (n : ℕ) : (cfState n).2.1 = cfP (n + 1) := rfl
lemma cfQ_succ (n : ℕ) : (cfState n).2.2.2 = cfQ (n + 1) := rfl

lemma cfP_add_two (n : ℕ) : cfP (n + 2) = cfA (n + 2) * cfP (n + 1) + cfP n := rfl
lemma cfQ_add_two (n : ℕ) : cfQ (n + 2) = cfA (n + 2) * cfQ (n + 1) + cfQ n := rfl

lemma cfA_pos_all : allBelow 44 (fun n => decide (1 ≤ cfA n)) 6 0 = true := by decide

lemma cfA_pos (n : ℕ) : 1 ≤ cfA n := by
  by_cases h : n < 44
  · exact decide_eq_true_eq.mp (allBelow_sound 44 (fun n => decide (1 ≤ cfA n)) 6 0 cfA_pos_all
      n (Nat.zero_le _) (by omega) h)
  · unfold cfA
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [cfList]; omega)]
    decide

lemma cfA_le_55_all : allBelow 42 (fun n => decide (cfA (n + 1) ≤ 55)) 6 0 = true := by decide

lemma cfA_le_55 {n : ℕ} (hn : n < 42) : cfA (n + 1) ≤ 55 :=
  decide_eq_true_eq.mp (allBelow_sound 42 (fun n => decide (cfA (n + 1) ≤ 55)) 6 0 cfA_le_55_all
    n (Nat.zero_le _) (by omega) hn)

lemma cfP_42 : cfP 42 = p42Val := by decide
lemma cfQ_42 : cfQ 42 = q42Val := by decide
lemma cfP_43 : cfP 43 = p43Val := by decide
lemma cfQ_43 : cfQ 43 = q43Val := by decide
lemma cfQ_42_gt : 10 ^ 20 < cfQ 42 := by decide

lemma cf_unimodular (n : ℕ) :
    (cfP (n + 1) : ℤ) * (cfQ n : ℤ) - (cfP n : ℤ) * (cfQ (n + 1) : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [cfP_add_two, cfQ_add_two]
    push_cast
    rw [pow_succ]
    linear_combination -ih

lemma cfQ_pos (n : ℕ) : 0 < cfQ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      rw [cfQ_add_two]
      have h1 := ih (m + 1) (by omega)
      have ha := cfA_pos (m + 2)
      nlinarith

lemma cfQ_mono : ∀ n, cfQ n ≤ cfQ (n + 1)
  | 0 => by decide
  | n + 1 => by
    rw [cfQ_add_two]
    have ha := cfA_pos (n + 2)
    have hq := cfQ_pos (n + 1)
    nlinarith

lemma cfQ_le_mul (n : ℕ) (hn : 1 ≤ n) : cfQ (n + 1) ≤ (cfA (n + 1) + 1) * cfQ n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [cfQ_add_two]
    have hle := cfQ_mono m
    nlinarith

lemma cf_step_two_diff (n : ℕ) :
    (cfP (n + 2) : ℤ) * (cfQ n : ℤ) - (cfP n : ℤ) * (cfQ (n + 2) : ℤ) =
      (cfA (n + 2) : ℤ) * (-1 : ℤ) ^ n := by
  rw [cfP_add_two, cfQ_add_two]
  push_cast
  have hu := cf_unimodular n
  linear_combination (cfA (n + 2) : ℤ) * hu

lemma cf_even_strictMono (m : ℕ) :
    (cfP (2 * m) : ℝ) / (cfQ (2 * m) : ℝ) < (cfP (2 * m + 2) : ℝ) / (cfQ (2 * m + 2) : ℝ) := by
  have h1 : (0 : ℝ) < cfQ (2 * m) := by exact_mod_cast cfQ_pos (2 * m)
  have h2 : (0 : ℝ) < cfQ (2 * m + 2) := by exact_mod_cast cfQ_pos (2 * m + 2)
  rw [div_lt_div_iff₀ h1 h2]
  have hd := cf_step_two_diff (2 * m)
  have hev : (-1 : ℤ) ^ (2 * m) = 1 := by simp [pow_mul]
  rw [hev, mul_one] at hd
  have ha : (1 : ℤ) ≤ cfA (2 * m + 2) := by exact_mod_cast cfA_pos (2 * m + 2)
  have hlt : (cfP (2 * m) : ℤ) * cfQ (2 * m + 2) < (cfP (2 * m + 2) : ℤ) * cfQ (2 * m) := by omega
  exact_mod_cast hlt

lemma cf_odd_strictAnti (m : ℕ) :
    (cfP (2 * m + 3) : ℝ) / (cfQ (2 * m + 3) : ℝ) < (cfP (2 * m + 1) : ℝ) / (cfQ (2 * m + 1) : ℝ) := by
  have h1 : (0 : ℝ) < cfQ (2 * m + 3) := by exact_mod_cast cfQ_pos (2 * m + 3)
  have h2 : (0 : ℝ) < cfQ (2 * m + 1) := by exact_mod_cast cfQ_pos (2 * m + 1)
  rw [div_lt_div_iff₀ h1 h2]
  have hd := cf_step_two_diff (2 * m + 1)
  have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
  rw [hodd, show 2 * m + 1 + 2 = 2 * m + 3 by omega] at hd
  have ha : (1 : ℤ) ≤ cfA (2 * m + 3) := by exact_mod_cast cfA_pos (2 * m + 3)
  have hlt : (cfP (2 * m + 3) : ℤ) * cfQ (2 * m + 1) < (cfP (2 * m + 1) : ℤ) * cfQ (2 * m + 3) := by omega
  exact_mod_cast hlt

lemma cf_even_le (m₁ m₂ : ℕ) (h : m₁ ≤ m₂) :
    (cfP (2 * m₁) : ℝ) / (cfQ (2 * m₁) : ℝ) ≤ (cfP (2 * m₂) : ℝ) / (cfQ (2 * m₂) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [show 2 * (m₁ + (d + 1)) = 2 * (m₁ + d) + 2 by omega]
    exact le_trans ih (le_of_lt (cf_even_strictMono (m₁ + d)))

lemma cf_odd_ge (m₁ m₂ : ℕ) (h : m₁ ≤ m₂) :
    (cfP (2 * m₂ + 1) : ℝ) / (cfQ (2 * m₂ + 1) : ℝ) ≤ (cfP (2 * m₁ + 1) : ℝ) / (cfQ (2 * m₁ + 1) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [show 2 * (m₁ + (d + 1)) + 1 = 2 * (m₁ + d) + 3 by omega]
    exact le_trans (le_of_lt (cf_odd_strictAnti (m₁ + d))) ih

lemma cf_even_lt_log2_3 {m : ℕ} (hm : m ≤ 21) :
    (cfP (2 * m) : ℝ) / (cfQ (2 * m) : ℝ) < log2_3 := by
  have hle := cf_even_le m 21 hm
  have h42 : (cfP 42 : ℝ) / (cfQ 42 : ℝ) < log2_3 := by
    rw [cfP_42, cfQ_42]; exact log2_3_gt_p42_div_q42
  exact lt_of_le_of_lt hle h42

lemma cf_odd_gt_log2_3 {m : ℕ} (hm : m ≤ 21) :
    log2_3 < (cfP (2 * m + 1) : ℝ) / (cfQ (2 * m + 1) : ℝ) := by
  have hge := cf_odd_ge m 21 hm
  have h43 : log2_3 < (cfP 43 : ℝ) / (cfQ 43 : ℝ) := by
    rw [cfP_43, cfQ_43]; exact log2_3_lt_p43_div_q43
  exact lt_of_lt_of_le h43 hge

/-- Key convergent gap: for every `1 ≤ n ≤ 41`, `|cfP n / cfQ n - log₂ 3| > 1 / (57 * (cfQ n)^2)`. -/
lemma cf_conv_gap {n : ℕ} (hn1 : 1 ≤ n) (hn41 : n ≤ 41) :
    1 / (57 * (cfQ n : ℝ) ^ 2) < |(cfP n : ℝ) / (cfQ n : ℝ) - log2_3| := by
  have hqn : (0 : ℝ) < cfQ n := by exact_mod_cast cfQ_pos n
  have hqn2 : (0 : ℝ) < cfQ (n + 2) := by exact_mod_cast cfQ_pos (n + 2)
  have hqn1 : (0 : ℝ) < cfQ (n + 1) := by exact_mod_cast cfQ_pos (n + 1)
  have ha2_pos : 1 ≤ cfA (n + 2) := cfA_pos (n + 2)
  have ha1_le : cfA (n + 1) ≤ 55 := cfA_le_55 (by omega)
  have hq_mul : cfQ (n + 1) ≤ (cfA (n + 1) + 1) * cfQ n := cfQ_le_mul n hn1
  have hq2_bound : cfQ (n + 2) ≤ cfA (n + 2) * (57 * cfQ n) := by
    rw [cfQ_add_two]
    have hq1_56 : cfQ (n + 1) ≤ 56 * cfQ n := by nlinarith
    have h1 : cfA (n + 2) * cfQ (n + 1) ≤ cfA (n + 2) * (56 * cfQ n) :=
      Nat.mul_le_mul_left _ hq1_56
    have h2 : cfQ n ≤ cfA (n + 2) * cfQ n := Nat.le_mul_of_pos_left _ ha2_pos
    linarith
  have hstep_gap :
      1 / (57 * (cfQ n : ℝ) ^ 2) ≤
        ((cfA (n + 2) : ℝ) / ((cfQ n : ℝ) * (cfQ (n + 2) : ℝ))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hR : (cfQ (n + 2) : ℝ) ≤ (cfA (n + 2) : ℝ) * (57 * (cfQ n : ℝ)) := by exact_mod_cast hq2_bound
    nlinarith
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- n = 2*m (even, m ≤ 20)
    have hm1 : m + 1 ≤ 21 := by omega
    have hlt := cf_even_lt_log2_3 hm1
    have hlt0 := cf_even_lt_log2_3 (show m ≤ 21 by omega)
    have hdiff_eq :
        (cfP (m + m + 2) : ℝ) / (cfQ (m + m + 2) : ℝ) - (cfP (m + m) : ℝ) / (cfQ (m + m) : ℝ) =
          (cfA (m + m + 2) : ℝ) / ((cfQ (m + m) : ℝ) * (cfQ (m + m + 2) : ℝ)) := by
      have hd := cf_step_two_diff (m + m)
      have hev : (-1 : ℤ) ^ (m + m) = 1 := by rw [← two_mul]; simp [pow_mul]
      rw [hev, mul_one] at hd
      have hdR : (cfP (m + m + 2) : ℝ) * (cfQ (m + m) : ℝ) -
          (cfP (m + m) : ℝ) * (cfQ (m + m + 2) : ℝ) = (cfA (m + m + 2) : ℝ) := by exact_mod_cast hd
      field_simp [hqn.ne', hqn2.ne']
      linarith
    have habs : |(cfP (m + m) : ℝ) / (cfQ (m + m) : ℝ) - log2_3| =
        log2_3 - (cfP (m + m) : ℝ) / (cfQ (m + m) : ℝ) := by
      rw [abs_of_neg (by rw [← two_mul]; linarith)]; ring
    rw [habs]
    have hlt' : (cfP (m + m + 2) : ℝ) / (cfQ (m + m + 2) : ℝ) < log2_3 := by
      simpa [show 2 * (m + 1) = m + m + 2 by omega] using hlt
    linarith
  · -- n = 2*m + 1 (odd, m ≤ 20)
    have hm1 : m + 1 ≤ 21 := by omega
    have hgt := cf_odd_gt_log2_3 hm1
    have hgt0 := cf_odd_gt_log2_3 (show m ≤ 21 by omega)
    have hdiff_eq :
        (cfP (2 * m + 1) : ℝ) / (cfQ (2 * m + 1) : ℝ) -
          (cfP (2 * m + 1 + 2) : ℝ) / (cfQ (2 * m + 1 + 2) : ℝ) =
          (cfA (2 * m + 1 + 2) : ℝ) / ((cfQ (2 * m + 1) : ℝ) * (cfQ (2 * m + 1 + 2) : ℝ)) := by
      have hd := cf_step_two_diff (2 * m + 1)
      have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [hodd] at hd
      have hdR : (cfP (2 * m + 1) : ℝ) * (cfQ (2 * m + 1 + 2) : ℝ) -
          (cfP (2 * m + 1 + 2) : ℝ) * (cfQ (2 * m + 1) : ℝ) = (cfA (2 * m + 1 + 2) : ℝ) := by
        have : (cfP (2 * m + 1) : ℤ) * cfQ (2 * m + 1 + 2) -
            (cfP (2 * m + 1 + 2) : ℤ) * cfQ (2 * m + 1) = cfA (2 * m + 1 + 2) := by omega
        exact_mod_cast this
      field_simp [hqn.ne', hqn2.ne']
      linarith
    have habs : |(cfP (2 * m + 1) : ℝ) / (cfQ (2 * m + 1) : ℝ) - log2_3| =
        (cfP (2 * m + 1) : ℝ) / (cfQ (2 * m + 1) : ℝ) - log2_3 :=
      abs_of_pos (by linarith)
    rw [habs]
    have hgt' : log2_3 < (cfP (2 * m + 1 + 2) : ℝ) / (cfQ (2 * m + 1 + 2) : ℝ) := by
      simpa [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] using hgt
    linarith

/-- Unimodular Farey exclusion: no rational `S / k` with `1 ≤ k < cfQ (n + 1)` can lie in the
open interval between `cfP n / cfQ n` and `cfP (n + 1) / cfQ (n + 1)`, nor equal `cfP (n+1)/cfQ (n+1)`. -/
lemma farey_no_between {n k : ℕ} (hk1 : 1 ≤ k) (hkl : k < cfQ (n + 1)) (S : ℤ) :
    ((S : ℝ) / (k : ℝ) ≤ min ((cfP n : ℝ) / (cfQ n : ℝ)) ((cfP (n + 1) : ℝ) / (cfQ (n + 1) : ℝ)) ∨
      max ((cfP n : ℝ) / (cfQ n : ℝ)) ((cfP (n + 1) : ℝ) / (cfQ (n + 1) : ℝ)) ≤ (S : ℝ) / (k : ℝ)) ∧
      S * (cfQ (n + 1) : ℤ) ≠ (cfP (n + 1) : ℤ) * (k : ℤ) := by
  have hu := cf_unimodular n
  have hqn : (0 : ℝ) < cfQ n := by exact_mod_cast cfQ_pos n
  have hqn1 : (0 : ℝ) < cfQ (n + 1) := by exact_mod_cast cfQ_pos (n + 1)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have hneq : S * (cfQ (n + 1) : ℤ) ≠ (cfP (n + 1) : ℤ) * (k : ℤ) := by
    intro heq
    have hdvd : (cfQ (n + 1) : ℤ) ∣ (cfP (n + 1) : ℤ) * (k : ℤ) := ⟨S, by linarith⟩
    have hcop : IsCoprime (cfQ (n + 1) : ℤ) (cfP (n + 1) : ℤ) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hev : (-1 : ℤ) ^ (m + m) = 1 := by rw [← two_mul]; simp [pow_mul]
        rw [hev] at hu
        exact ⟨-(cfP (m + m) : ℤ), (cfQ (m + m) : ℤ), by linarith⟩
      · have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
        rw [hodd] at hu
        exact ⟨(cfP (2 * m + 1) : ℤ), -(cfQ (2 * m + 1) : ℤ), by linarith⟩
    have hdvd_k : (cfQ (n + 1) : ℤ) ∣ (k : ℤ) := hcop.dvd_of_dvd_mul_left hdvd
    have hle : (cfQ (n + 1) : ℤ) ≤ (k : ℤ) := Int.le_of_dvd (by omega) hdvd_k
    omega
  refine ⟨?_, hneq⟩
  by_contra hmid
  push Not at hmid
  obtain ⟨hgt, hlt⟩ := hmid
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- even n: cfP n / cfQ n < cfP (n+1) / cfQ (n+1)
    have hev : (-1 : ℤ) ^ (m + m) = 1 := by rw [← two_mul]; simp [pow_mul]
    rw [hev] at hu
    have hord : (cfP (m + m) : ℝ) / (cfQ (m + m) : ℝ) ≤ (cfP (m + m + 1) : ℝ) / (cfQ (m + m + 1) : ℝ) := by
      rw [div_le_div_iff₀ hqn hqn1]
      have : (cfP (m + m) : ℤ) * cfQ (m + m + 1) ≤ (cfP (m + m + 1) : ℤ) * cfQ (m + m) := by omega
      exact_mod_cast this
    rw [min_eq_left hord] at hgt
    rw [max_eq_right hord] at hlt
    rw [div_lt_div_iff₀ hqn hkR] at hgt
    rw [div_lt_div_iff₀ hkR hqn1] at hlt
    have h1 : (cfP (m + m) : ℤ) * (k : ℤ) < S * (cfQ (m + m) : ℤ) := by exact_mod_cast hgt
    have h2 : S * (cfQ (m + m + 1) : ℤ) < (cfP (m + m + 1) : ℤ) * (k : ℤ) := by exact_mod_cast hlt
    have hcomb : (cfQ (m + m + 1) : ℤ) * (S * cfQ (m + m) - cfP (m + m) * k) +
        (cfQ (m + m) : ℤ) * (cfP (m + m + 1) * k - S * cfQ (m + m + 1)) = (k : ℤ) := by
      linear_combination (k : ℤ) * hu
    have hq_pos1 : (1 : ℤ) ≤ cfQ (m + m) := by exact_mod_cast cfQ_pos (m + m)
    nlinarith
  · -- odd n: cfP (n+1) / cfQ (n+1) < cfP n / cfQ n
    have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
    rw [hodd] at hu
    have hord : (cfP (2 * m + 1 + 1) : ℝ) / (cfQ (2 * m + 1 + 1) : ℝ) ≤
        (cfP (2 * m + 1) : ℝ) / (cfQ (2 * m + 1) : ℝ) := by
      rw [div_le_div_iff₀ hqn1 hqn]
      have : (cfP (2 * m + 1 + 1) : ℤ) * cfQ (2 * m + 1) ≤
          (cfP (2 * m + 1) : ℤ) * cfQ (2 * m + 1 + 1) := by omega
      exact_mod_cast this
    rw [min_eq_right hord] at hgt
    rw [max_eq_left hord] at hlt
    rw [div_lt_div_iff₀ hqn1 hkR] at hgt
    rw [div_lt_div_iff₀ hkR hqn] at hlt
    have h1 : (cfP (2 * m + 1 + 1) : ℤ) * (k : ℤ) < S * (cfQ (2 * m + 1 + 1) : ℤ) := by exact_mod_cast hgt
    have h2 : S * (cfQ (2 * m + 1) : ℤ) < (cfP (2 * m + 1) : ℤ) * (k : ℤ) := by exact_mod_cast hlt
    have hcomb : (cfQ (2 * m + 1) : ℤ) * (S * cfQ (2 * m + 1 + 1) - cfP (2 * m + 1 + 1) * k) +
        (cfQ (2 * m + 1 + 1) : ℤ) * (cfP (2 * m + 1) * k - S * cfQ (2 * m + 1)) = (k : ℤ) := by
      linear_combination -(k : ℤ) * hu
    have hq_pos1 : (1 : ℤ) ≤ cfQ (2 * m + 1) := by exact_mod_cast cfQ_pos (2 * m + 1)
    nlinarith

/-- **43-step Continued-Fraction Rational Approximation Bound:**
For every `1 ≤ k < 10^20` and `S : ℤ`, `1 / (57 * k^2) < |S / k - log₂ 3|`. -/
theorem log2_3_cf_lower {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 10 ^ 20) (S : ℤ) :
    1 / (57 * (k : ℝ) ^ 2) < |(S : ℝ) / (k : ℝ) - log2_3| := by
  have hlt42 : k < cfQ 42 := lt_trans hk2 cfQ_42_gt
  let idxSet := (Finset.Icc 1 41).filter (fun n => cfQ n ≤ k)
  have hne : idxSet.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨by decide, by simpa [cfQ, cfState] using hk1⟩⟩
  let n := idxSet.max' hne
  have hn_mem : n ∈ idxSet := Finset.max'_mem idxSet hne
  have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn_mem).1
  have hn_le : cfQ n ≤ k := (Finset.mem_filter.mp hn_mem).2
  have hn_lt : k < cfQ (n + 1) := by
    by_cases h41 : n = 41
    · rw [h41]; exact hlt42
    · by_contra hge
      push Not at hge
      have hmem : n + 1 ∈ idxSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩
      have := Finset.le_max' idxSet (n + 1) hmem
      omega
  obtain ⟨hout, hneq⟩ := farey_no_between hk1 hn_lt S
  have hgap_n := cf_conv_gap hn_icc.1 hn_icc.2
  have hqn : (0 : ℝ) < cfQ n := by exact_mod_cast cfQ_pos n
  have hqn1 : (0 : ℝ) < cfQ (n + 1) := by exact_mod_cast cfQ_pos (n + 1)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have hqle_k : (cfQ n : ℝ) ≤ k := by exact_mod_cast hn_le
  have h57_le : 1 / (57 * (k : ℝ) ^ 2) ≤ 1 / (57 * (cfQ n : ℝ) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hq1_bound : (cfQ (n + 1) : ℝ) ≤ 56 * (k : ℝ) := by
    have h1 := cfQ_le_mul n hn_icc.1
    have h2 := cfA_le_55 (show n < 42 by omega)
    have h3 : cfQ (n + 1) ≤ 56 * k := by nlinarith
    exact_mod_cast h3
  -- Bound distance from S/k to cfP(n+1)/cfQ(n+1)
  have hdist_n1 : 1 / (56 * (k : ℝ) ^ 2) ≤ |(S : ℝ) / (k : ℝ) - (cfP (n + 1) : ℝ) / (cfQ (n + 1) : ℝ)| := by
    have hnum_ge : (1 : ℝ) ≤ |(S : ℝ) * (cfQ (n + 1) : ℝ) - (cfP (n + 1) : ℝ) * (k : ℝ)| := by
      have : (1 : ℤ) ≤ |S * (cfQ (n + 1) : ℤ) - (cfP (n + 1) : ℤ) * (k : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr hneq)
      exact_mod_cast this
    have heq : |(S : ℝ) / (k : ℝ) - (cfP (n + 1) : ℝ) / (cfQ (n + 1) : ℝ)| =
        |(S : ℝ) * (cfQ (n + 1) : ℝ) - (cfP (n + 1) : ℝ) * (k : ℝ)| / ((k : ℝ) * (cfQ (n + 1) : ℝ)) := by
      rw [div_sub_div _ _ hkR.ne' hqn1.ne', abs_div, abs_of_pos (mul_pos hkR hqn1)]
      congr 2; ring
    rw [heq]
    calc 1 / (56 * (k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) * (cfQ (n + 1) : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ ≤ |(S : ℝ) * (cfQ (n + 1) : ℝ) - (cfP (n + 1) : ℝ) * (k : ℝ)| / ((k : ℝ) * (cfQ (n + 1) : ℝ)) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
  have h57_lt_56 : 1 / (57 * (k : ℝ) ^ 2) < 1 / (56 * (k : ℝ) ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  -- Split by parity of n: log2_3 lies strictly between cfP n/cfQ n and cfP(n+1)/cfQ(n+1)
  rcases Nat.even_or_odd n with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
  · have hlt_n : (cfP n : ℝ) / (cfQ n : ℝ) < log2_3 := by
      rw [hm_eq, ← two_mul]; exact cf_even_lt_log2_3 (by omega)
    have hgt_n1 : log2_3 < (cfP (n + 1) : ℝ) / (cfQ (n + 1) : ℝ) := by
      rw [hm_eq, show m + m + 1 = 2 * m + 1 by omega]; exact cf_odd_gt_log2_3 (by omega)
    have hord : (cfP n : ℝ) / (cfQ n : ℝ) ≤ (cfP (n + 1) : ℝ) / (cfQ (n + 1) : ℝ) := le_of_lt (lt_trans hlt_n hgt_n1)
    rw [min_eq_left hord, max_eq_right hord] at hout
    rcases hout with hleft | hright
    · have habs1 : |(S : ℝ) / (k : ℝ) - log2_3| = log2_3 - (S : ℝ) / (k : ℝ) := by
        rw [abs_of_neg (by linarith)]; ring
      have habs2 : |(cfP n : ℝ) / (cfQ n : ℝ) - log2_3| = log2_3 - (cfP n : ℝ) / (cfQ n : ℝ) := by
        rw [abs_of_neg (by linarith)]; ring
      rw [habs1]; rw [habs2] at hgap_n; linarith
    · have habs1 : |(S : ℝ) / (k : ℝ) - log2_3| = (S : ℝ) / (k : ℝ) - log2_3 :=
        abs_of_pos (by linarith)
      have habs2 : |(S : ℝ) / (k : ℝ) - (cfP (n + 1) : ℝ) / (cfQ (n + 1) : ℝ)| =
          (S : ℝ) / (k : ℝ) - (cfP (n + 1) : ℝ) / (cfQ (n + 1) : ℝ) :=
        abs_of_nonneg (by linarith)
      rw [habs1]; rw [habs2] at hdist_n1; linarith
  · have hgt_n : log2_3 < (cfP n : ℝ) / (cfQ n : ℝ) := by
      rw [hm_eq]; exact cf_odd_gt_log2_3 (by omega)
    have hlt_n1 : (cfP (n + 1) : ℝ) / (cfQ (n + 1) : ℝ) < log2_3 := by
      rw [hm_eq, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]; exact cf_even_lt_log2_3 (by omega)
    have hord : (cfP (n + 1) : ℝ) / (cfQ (n + 1) : ℝ) ≤ (cfP n : ℝ) / (cfQ n : ℝ) := le_of_lt (lt_trans hlt_n1 hgt_n)
    rw [min_eq_right hord, max_eq_left hord] at hout
    rcases hout with hleft | hright
    · have habs1 : |(S : ℝ) / (k : ℝ) - log2_3| = log2_3 - (S : ℝ) / (k : ℝ) := by
        rw [abs_of_neg (by linarith)]; ring
      have habs2 : |(S : ℝ) / (k : ℝ) - (cfP (n + 1) : ℝ) / (cfQ (n + 1) : ℝ)| =
          (cfP (n + 1) : ℝ) / (cfQ (n + 1) : ℝ) - (S : ℝ) / (k : ℝ) := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [habs1]; rw [habs2] at hdist_n1; linarith
    · have habs1 : |(S : ℝ) / (k : ℝ) - log2_3| = (S : ℝ) / (k : ℝ) - log2_3 :=
        abs_of_pos (by linarith)
      have habs2 : |(cfP n : ℝ) / (cfQ n : ℝ) - log2_3| = (cfP n : ℝ) / (cfQ n : ℝ) - log2_3 :=
        abs_of_pos (by linarith)
      rw [habs1]; rw [habs2] at hgap_n; linarith

/-- **Certified Linear-Form Lower Bound for all `1 ≤ k < 10^20`:**
`2 / (171 * k) < |S * log 2 - k * log 3|`. -/
theorem log_form_cf_lower {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 10 ^ 20) (S : ℤ) :
    2 / (171 * (k : ℝ)) < |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
  have hcf := log2_3_cf_lower hk1 hk2 S
  have heq : |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| =
      |(S : ℝ) / (k : ℝ) - log2_3| * ((k : ℝ) * Real.log 2) := by
    rw [← abs_of_pos (mul_pos hkR log2_pos), ← abs_mul]
    congr 1
    unfold log2_3
    field_simp [hkR.ne', log2_pos.ne']
  rw [heq]
  have h1 : 1 / (57 * (k : ℝ) ^ 2) * ((k : ℝ) * Real.log 2) <
      |(S : ℝ) / (k : ℝ) - log2_3| * ((k : ℝ) * Real.log 2) :=
    mul_lt_mul_of_pos_right hcf (mul_pos hkR log2_pos)
  have h2 : 2 / (171 * (k : ℝ)) < 1 / (57 * (k : ℝ) ^ 2) * ((k : ℝ) * Real.log 2) := by
    have hsim : 1 / (57 * (k : ℝ) ^ 2) * ((k : ℝ) * Real.log 2) = Real.log 2 / (57 * (k : ℝ)) := by
      field_simp [hkR.ne']
    rw [hsim, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [three_mul_log2_gt_two, hkR]
  exact lt_trans h2 h1

/-! ### Section 3: Small-`lo` drop check (`≤ 1192`), small-`k` check (`≤ 45`), primitive reduction -/

def collatzNext (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

lemma collatzNext_eq_collatzStep (n : ℕ) : collatzNext n = collatzStep n := by
  simp [collatzNext, collatzStep, Nat.even_iff]

def checkDrop (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, cur =>
    let nxt := collatzNext cur
    if nxt < x then true else checkDrop x fuel nxt

lemma checkDrop_sound (x : ℕ) :
    ∀ fuel cur, checkDrop x fuel cur = true → ∃ t, collatzStep^[t] cur < x
  | 0, _, h => by simp [checkDrop] at h
  | fuel + 1, cur, h => by
    simp only [checkDrop] at h
    split_ifs at h with hlt
    · refine ⟨1, ?_⟩
      simpa [collatzNext_eq_collatzStep] using hlt
    · obtain ⟨t, ht⟩ := checkDrop_sound x fuel (collatzNext cur) h
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← collatzNext_eq_collatzStep]
      exact ht

lemma drop_3mod4_ok :
    allBelow 300 (fun m => checkDrop (4 * m + 3) 140 (4 * m + 3)) 9 0 = true := by
  decide

lemma odd_drops_below_of_le_1192 {x : ℕ} (hx3 : 3 ≤ x) (hxodd : ¬Even x) (hxle : x ≤ 1192) :
    ∃ t, collatzStep^[t] x < x := by
  have hmod2 : x % 2 = 1 := by
    rw [Nat.even_iff] at hxodd; omega
  by_cases hmod4 : x % 4 = 1
  · refine ⟨3, ?_⟩
    have h1 : collatzStep x = 3 * x + 1 := by simp [collatzStep, hxodd]
    have hev1 : Even (3 * x + 1) := by rw [Nat.even_iff]; omega
    have h2 : collatzStep (3 * x + 1) = (3 * x + 1) / 2 := by simp [collatzStep, hev1]
    have hev2 : Even ((3 * x + 1) / 2) := by rw [Nat.even_iff]; omega
    have h3 : collatzStep ((3 * x + 1) / 2) = ((3 * x + 1) / 2) / 2 := by simp [collatzStep, hev2]
    change collatzStep (collatzStep (collatzStep x)) < x
    rw [h1, h2, h3]; omega
  · have hmod4' : x % 4 = 3 := by omega
    let m := x / 4
    have hm_lt : m < 300 := by omega
    have hx_eq : x = 4 * m + 3 := by omega
    have hchk : checkDrop (4 * m + 3) 140 (4 * m + 3) = true :=
      allBelow_sound 300 (fun m => checkDrop (4 * m + 3) 140 (4 * m + 3))
        9 0 drop_3mod4_ok m (Nat.zero_le _) (by omega) hm_lt
    rw [hx_eq]
    exact checkDrop_sound (4 * m + 3) 140 (4 * m + 3) hchk

lemma collatzStep_pow_two_mul (y : ℕ) :
    ∀ d m, d ≤ m → collatzStep^[d] (2 ^ m * y) = 2 ^ (m - d) * y
  | 0, m, _ => by simp
  | d + 1, m, hdm => by
    rw [Function.iterate_succ_apply']
    have ih := collatzStep_pow_two_mul y d m (by omega)
    rw [ih]
    have hpos : 1 ≤ m - d := by omega
    have hpow : 2 ^ (m - d) * y = 2 * (2 ^ (m - d - 1) * y) := by
      have : m - d = (m - d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hev : Even (2 ^ (m - d) * y) := ⟨2 ^ (m - d - 1) * y, by omega⟩
    simp only [collatzStep, hev, ↓reduceIte]
    rw [hpow, Nat.mul_div_cancel_left _ (by norm_num), show m - (d + 1) = m - d - 1 by omega]

/-- Every `collatzStep` iterate starting at a cycle state stays `≥ lo`. -/
lemma cycle_collatzStep_ge_min {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {lo : ℕ} (hmin : ∀ i, lo ≤ rotVal w i) :
    ∀ t i, lo ≤ collatzStep^[t] (rotVal w i) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i
    cases t with
    | zero => simpa using hmin i
    | succ t' =>
      let a := w.getD (i % w.length) 0
      have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
      have ha_pos : 0 < a := by
        have hmod : i % w.length < w.length := Nat.mod_lt i hkpos
        dsimp only [a]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod]
        exact ha _ (List.getElem_mem hmod)
      have hstep := rotVal_step hw hd hden i
      have hodd := rotVal_not_even ha hd hden i
      have h1 : collatzStep (rotVal w i) = 2 ^ a * rotVal w (i + 1) := by
        simp only [collatzStep, hodd, ↓reduceIte]
        exact hstep.symm
      by_cases hle : t' ≤ a
      · rw [Function.iterate_succ_apply, h1, collatzStep_pow_two_mul _ t' a hle]
        have h2p : 1 ≤ 2 ^ (a - t') := Nat.one_le_pow _ _ (by norm_num)
        have hge := hmin (i + 1)
        nlinarith
      · have hsplit : t' + 1 = (t' - a) + (a + 1) := by omega
        rw [hsplit, Function.iterate_add_apply]
        have ha1 : collatzStep^[a + 1] (rotVal w i) = rotVal w (i + 1) := by
          rw [Function.iterate_succ_apply, h1, collatzStep_pow_two_mul _ a a le_rfl]
          simp
        rw [ha1]
        exact ih (t' - a) (by omega) (i + 1)

lemma affine_step_unique {a₁ a₂ x y₁ y₂ : ℕ} (hy₁ : ¬Even y₁) (hy₂ : ¬Even y₂)
    (h₁ : 2 ^ a₁ * y₁ = 3 * x + 1) (h₂ : 2 ^ a₂ * y₂ = 3 * x + 1) :
    a₁ = a₂ ∧ y₁ = y₂ := by
  have heq : 2 ^ a₁ * y₁ = 2 ^ a₂ * y₂ := h₁.trans h₂.symm
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ a₂ = 2 ^ a₁ * (2 * 2 ^ (a₂ - a₁ - 1)) := by
        have : a₂ = a₁ + (a₂ - a₁ - 1 + 1) := by omega
        conv_lhs => rw [this, pow_add, pow_succ]
        ring
      have heq' : 2 ^ a₁ * y₁ = 2 ^ a₁ * (2 * (2 ^ (a₂ - a₁ - 1) * y₂)) := by
        rw [heq, hpow]; ring
      have hy : y₁ = 2 * (2 ^ (a₂ - a₁ - 1) * y₂) :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by norm_num : 0 < 2)) heq'
      exact hy₁ ⟨2 ^ (a₂ - a₁ - 1) * y₂, by omega⟩
    · have hpow : 2 ^ a₁ = 2 ^ a₂ * (2 * 2 ^ (a₁ - a₂ - 1)) := by
        have : a₁ = a₂ + (a₁ - a₂ - 1 + 1) := by omega
        conv_lhs => rw [this, pow_add, pow_succ]
        ring
      have heq' : 2 ^ a₂ * y₂ = 2 ^ a₂ * (2 * (2 ^ (a₁ - a₂ - 1) * y₁)) := by
        rw [← heq, hpow]; ring
      have hy : y₂ = 2 * (2 ^ (a₁ - a₂ - 1) * y₁) :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by norm_num : 0 < 2)) heq'
      exact hy₂ ⟨2 ^ (a₁ - a₂ - 1) * y₁, by omega⟩
  subst ha
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) heq⟩

lemma rotVal_eq_one_all {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {i₀ : ℕ} (h1 : rotVal w i₀ = 1) : ∀ d, rotVal w (i₀ + d) = 1 := by
  intro d
  induction d with
  | zero => simpa using h1
  | succ d ih =>
    have hst := rotVal_step hw hd hden (i₀ + d)
    rw [ih] at hst
    have hodd := rotVal_not_even ha hd hden (i₀ + d + 1)
    have huniq := affine_step_unique hodd (by decide : ¬Even 1) hst (by norm_num : 2 ^ 2 * 1 = 3 * 1 + 1)
    simpa [Nat.add_assoc] using huniq.2

/-- No nontrivial positive integral cycle can achieve a minimum odd state `≤ 1192`. -/
theorem no_nontrivial_cycle_min_le_1192 {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {xMin : ℕ} (hmin : ∀ i, xMin ≤ rotVal w i) (hach : ∃ i, rotVal w i = xMin)
    (hle : xMin ≤ 1192) : cycleRoot w = 1 := by
  obtain ⟨i₀, hi₀⟩ := hach
  have hpos : 0 < xMin := by rw [← hi₀]; exact rotVal_pos hd hden i₀
  have hodd : ¬Even xMin := by rw [← hi₀]; exact rotVal_not_even ha hd hden i₀
  by_cases h1 : xMin = 1
  · have hrot1 : rotVal w i₀ = 1 := by omega
    have hall := rotVal_eq_one_all hw ha hd hden hrot1
    have h0 : rotVal w 0 = 1 := by
      have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
      let d := w.length - i₀ % w.length
      have hmod : (i₀ + d) % w.length = 0 := by
        have hlt : i₀ % w.length < w.length := Nat.mod_lt i₀ hkpos
        rw [← Nat.mod_add_mod, show i₀ % w.length + (w.length - i₀ % w.length) = w.length by omega,
          Nat.mod_self]
      have halld := hall d
      rw [← rotVal_mod w (i₀ + d), hmod] at halld
      exact halld
    have hval : cycleValue w = 1 := by simpa [rotVal] using h0
    rw [cycleRoot_eq_cycleValue hd hden, hval]; norm_num
  · have hx3 : 3 ≤ xMin := by
      rw [Nat.even_iff] at hodd; omega
    obtain ⟨t, ht⟩ := odd_drops_below_of_le_1192 hx3 hodd hle
    have hge := cycle_collatzStep_ge_min hw ha hd hden hmin t i₀
    rw [hi₀] at hge
    omega

/-- Small-`k` Eliahou table (`1 ≤ k ≤ 45`): `sMinList[k-1]` is the smallest `S` with `3^k < 2^S`. -/
def sMinList : List ℕ :=
  [2, 4, 5, 7, 8, 10, 12, 13, 15, 16, 18, 20, 21, 23, 24, 26, 27, 29, 31, 32, 34, 35, 37,
   39, 40, 42, 43, 45, 46, 48, 50, 51, 53, 54, 56, 58, 59, 61, 62, 64, 65, 67, 69, 70, 72]

lemma small_k_eliahou_ok :
    allBelow 45 (fun j =>
      let k := j + 1
      let s := sMinList.getD j 0
      decide (2 ^ (s - 1) ≤ 3 ^ k ∧ 3 ^ k * (3 * 1193 + 1) ^ k < 2 ^ s * (3 * 1193) ^ k)) 6 0 = true := by
  decide

/-- No positive integral cycle with `1 ≤ k ≤ 45` can have all odd states `≥ 1193`. -/
theorem no_cycle_small_k_of_min_ge_1193 {w : List ℕ} (hw : w ≠ [])
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hk45 : w.length ≤ 45) (hmin : ∀ i, 1193 ≤ rotVal w i) : False := by
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  let j := w.length - 1
  have hj : j < 45 := by omega
  have hchk := decide_eq_true_eq.mp (allBelow_sound 45 (fun j =>
      let k := j + 1
      let s := sMinList.getD j 0
      decide (2 ^ (s - 1) ≤ 3 ^ k ∧ 3 ^ k * (3 * 1193 + 1) ^ k < 2 ^ s * (3 * 1193) ^ k))
    6 0 small_k_eliahou_ok j (Nat.zero_le _) (by omega) hj)
  have hkeq : j + 1 = w.length := by omega
  rw [hkeq] at hchk
  set s := sMinList.getD j 0
  have h3lt2 : 3 ^ w.length < 2 ^ w.sum := by
    have : (3 : ℤ) ^ w.length < (2 : ℤ) ^ w.sum := sub_pos.mp hd
    exact_mod_cast this
  have hs_le : s ≤ w.sum := by
    by_contra hgt
    push Not at hgt
    have h1 : w.sum ≤ s - 1 := by omega
    have h2 : 2 ^ w.sum ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) h1
    omega
  have hpow_le : 2 ^ s ≤ 2 ^ w.sum := Nat.pow_le_pow_right (by norm_num) hs_le
  -- Pure-ℕ Eliahou product inequality at lo = 1193
  have hprod := cycle_word_product hw hd hden
  have hPpos : 0 < ∏ i ∈ Finset.range w.length, rotVal w i :=
    Finset.prod_pos (fun i _ => rotVal_pos hd hden i)
  have hfac : ∀ i ∈ Finset.range w.length,
      (3 * 1193) * (3 * rotVal w i + 1) ≤ ((3 * 1193 + 1) * 3) * rotVal w i := by
    intro i _
    have := hmin i
    nlinarith
  have hpr := Finset.prod_le_prod hfac
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hpr
  rw [← hprod] at hpr
  have hineq : 2 ^ w.sum * (3 * 1193) ^ w.length ≤ 3 ^ w.length * (3 * 1193 + 1) ^ w.length := by
    have h1 : (2 ^ w.sum * (3 * 1193) ^ w.length) * ∏ i ∈ Finset.range w.length, rotVal w i ≤
        (3 ^ w.length * (3 * 1193 + 1) ^ w.length) * ∏ i ∈ Finset.range w.length, rotVal w i := by
      calc (2 ^ w.sum * (3 * 1193) ^ w.length) * ∏ i ∈ Finset.range w.length, rotVal w i
          = 3 ^ w.length * 1193 ^ w.length * (2 ^ w.sum * ∏ i ∈ Finset.range w.length, rotVal w i) := by
              rw [mul_pow]; ring
        _ ≤ (3 * 1193 + 1) ^ w.length * 3 ^ w.length * ∏ i ∈ Finset.range w.length, rotVal w i := hpr
        _ = (3 ^ w.length * (3 * 1193 + 1) ^ w.length) * ∏ i ∈ Finset.range w.length, rotVal w i := by ring
    exact Nat.le_of_mul_le_mul_right h1 hPpos
  have h2s : 2 ^ s * (3 * 1193) ^ w.length ≤ 2 ^ w.sum * (3 * 1193) ^ w.length :=
    Nat.mul_le_mul_right _ hpow_le
  omega

/-- **Primitive-period reduction:** every positive integral cycle word `w` reduces to a
primitive positive integral cycle word `u` with the same `cycleRoot` and same odd orbit states. -/
theorem exists_primitive_cycle_word {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1) :
    ∃ u : List ℕ, u ≠ [] ∧ (∀ a ∈ u, 0 < a) ∧
      0 < cycleDenominator u ∧ (cycleRoot u).den = 1 ∧
      cycleRoot u = cycleRoot w ∧
      (∀ i < u.length, ∀ j < u.length, rotVal u i = rotVal u j → i = j) ∧
      (∀ i, ∃ j, rotVal u i = rotVal w j) := by
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hex : ∃ p, 0 < p ∧ rotVal w p = rotVal w 0 :=
    ⟨w.length, hkpos, by simpa using rotVal_periodic w 0⟩
  classical
  let p := Nat.find hex
  have hp_spec : 0 < p ∧ rotVal w p = rotVal w 0 := Nat.find_spec hex
  have hp_min : ∀ q, 0 < q → q < p → rotVal w q ≠ rotVal w 0 := fun q hq1 hq2 h =>
    Nat.find_min hex hq2 ⟨hq1, h⟩
  let u := segWord w 0 p
  have hu_len : u.length = p := segWord_length w 0 p
  have hu_ne : u ≠ [] := List.length_pos_iff.mp (by omega)
  have hu_pos : ∀ a ∈ u, 0 < a := by
    intro a hmem
    unfold u segWord at hmem
    rw [List.mem_map] at hmem
    obtain ⟨t, _, rfl⟩ := hmem
    have hmod : (0 + t) % w.length < w.length := Nat.mod_lt _ hkpos
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod]
    exact ha _ (List.getElem_mem hmod)
  have haff : AffineWord u (rotVal w 0) (rotVal w 0) := by
    have h := affineWord_segWord hw hd hden 0 p
    simpa only [Nat.zero_add, hp_spec.2] using h
  have hu_hd : 0 < cycleDenominator u := cycleDenominator_pos_of_affineWord hu_ne haff
  have hu_root : cycleRoot u = (rotVal w 0 : ℚ) := cycleRoot_of_affineWord hu_ne haff
  have hu_den : (cycleRoot u).den = 1 := by rw [hu_root]; exact Rat.den_natCast _
  have hroot_eq : cycleRoot u = cycleRoot w := by
    rw [hu_root, cycleRoot_eq_cycleValue hd hden]
    simp [rotVal]
  -- Orbit shift determinism for w: equal values at i, j imply equal values at i+d, j+d
  have hdet_w : ∀ i j d, rotVal w i = rotVal w j → rotVal w (i + d) = rotVal w (j + d) := by
    intro i j d hij
    induction d with
    | zero => simpa using hij
    | succ d ih =>
      have h1 := rotVal_step hw hd hden (i + d)
      have h2 := rotVal_step hw hd hden (j + d)
      rw [ih] at h1
      have ho1 := rotVal_not_even ha hd hden (i + d + 1)
      have ho2 := rotVal_not_even ha hd hden (j + d + 1)
      exact (affine_step_unique ho1 ho2 h1 h2).2
  -- rotVal u i = rotVal w i for all i
  have hrot_eq : ∀ i, rotVal u i = rotVal w i := by
    intro i
    induction i with
    | zero =>
      have h1 : cycleRoot u = (cycleValue u : ℚ) := cycleRoot_eq_cycleValue hu_hd hu_den
      rw [hu_root] at h1
      have h2 : rotVal w 0 = cycleValue u := by exact_mod_cast h1
      simpa [rotVal] using h2.symm
    | succ i ih =>
      have h1 := rotVal_step hu_ne hu_hd hu_den i
      have h2 := rotVal_step hw hd hden i
      rw [ih] at h1
      have ho1 := rotVal_not_even hu_pos hu_hd hu_den (i + 1)
      have ho2 := rotVal_not_even ha hd hden (i + 1)
      exact (affine_step_unique ho1 ho2 h1 h2).2
  refine ⟨u, hu_ne, hu_pos, hu_hd, hu_den, hroot_eq, ?_, fun i => ⟨i, hrot_eq i⟩⟩
  -- Primitivity of u from minimality of p
  intro i hi j hj hij
  rw [hrot_eq i, hrot_eq j] at hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hshift := hdet_w i j (p - j) hij
    rw [show j + (p - j) = p by omega, hp_spec.2] at hshift
    exact hp_min (i + (p - j)) (by omega) (by omega) hshift
  · have hshift := hdet_w j i (p - i) hij.symm
    rw [show i + (p - i) = p by omega, hp_spec.2] at hshift
    exact hp_min (j + (p - i)) (by omega) (by omega) hshift

/-! ### Section 4: Flagship Theorem — Gap-Free Positive-Entropy Cycle Exclusion (`all k ≥ 1`) -/

lemma exp_beats_poly18_cf : ∀ r : ℕ, 12 ≤ r → 57 ^ 9 * (2 * (r + 1)) ^ 18 < 256 * 3 ^ (8 * (r - 1)) := by
  intro r hr
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hstep : (12 + d + 1 + 1) ^ 18 ≤ 3 ^ 8 * (12 + d + 1) ^ 18 := by
      have h1 : (12 + d + 2) * 13 ≤ (12 + d + 1) * 14 := by omega
      have hp := Nat.pow_le_pow_left h1 18
      rw [mul_pow, mul_pow] at hp
      have hrat : 14 ^ 18 ≤ 3 ^ 8 * 13 ^ 18 := by norm_num
      have h2 : (12 + d + 2) ^ 18 * 13 ^ 18 ≤ 3 ^ 8 * (12 + d + 1) ^ 18 * 13 ^ 18 := by
        calc (12 + d + 2) ^ 18 * 13 ^ 18 ≤ (12 + d + 1) ^ 18 * 14 ^ 18 := hp
          _ ≤ (12 + d + 1) ^ 18 * (3 ^ 8 * 13 ^ 18) := Nat.mul_le_mul_left _ hrat
          _ = 3 ^ 8 * (12 + d + 1) ^ 18 * 13 ^ 18 := by ring
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    calc 57 ^ 9 * (2 * (12 + (d + 1) + 1)) ^ 18
        = 57 ^ 9 * 2 ^ 18 * (12 + d + 1 + 1) ^ 18 := by ring
      _ ≤ 57 ^ 9 * 2 ^ 18 * (3 ^ 8 * (12 + d + 1) ^ 18) := Nat.mul_le_mul_left _ hstep
      _ = 3 ^ 8 * (57 ^ 9 * (2 * (12 + d + 1)) ^ 18) := by ring
      _ < 3 ^ 8 * (256 * 3 ^ (8 * (12 + d - 1))) := Nat.mul_lt_mul_of_pos_left ih (by positivity)
      _ = 256 * 3 ^ (8 * (12 + (d + 1) - 1)) := by
          rw [show 8 * (12 + (d + 1) - 1) = 8 + 8 * (12 + d - 1) by omega, pow_add]; ring

/-- **Flagship Theorem (Complete Gap-Free Positive-Entropy Cycle Exclusion):**
Under ONLY `PeriodicRank.RhinTwoLogBound` — with NO `lo` cutoff, NO `k` cutoff, NO Barina
hypothesis, NO primitivity hypothesis, NO coprimality, and NO repetition hypothesis — every
positive integral Collatz cycle word `w` whose odd orbit states satisfy `100 * hi ≤ 206 * lo`
has `cycleRoot w = 1`. -/
theorem no_nontrivial_cycle_ratio_206 (hrhin : PeriodicRank.RhinTwoLogBound)
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    {lo hi : ℕ} (hband : ∀ i, lo ≤ rotVal w i ∧ rotVal w i ≤ hi)
    (hratio : 100 * hi ≤ 206 * lo) :
    cycleRoot w = 1 := by
  obtain ⟨u, hu, hua, hud, huden, hroot_eq, hprim, horb⟩ :=
    exists_primitive_cycle_word hw ha hd hden
  rw [← hroot_eq]
  have hu_band : ∀ i, lo ≤ rotVal u i ∧ rotVal u i ≤ hi := by
    intro i
    obtain ⟨j, hj⟩ := horb i
    rw [hj]; exact hband j
  -- Replace (lo, hi) by the exact achieved minimum and maximum on u
  have hkpos : 0 < u.length := List.length_pos_iff.mpr hu
  let vals := (Finset.range u.length).image (rotVal u)
  have hvals_ne : vals.Nonempty := ⟨rotVal u 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hkpos, rfl⟩⟩
  let xMin := vals.min' hvals_ne
  let xMax := vals.max' hvals_ne
  have hxMin_mem : xMin ∈ vals := Finset.min'_mem vals hvals_ne
  have hxMax_mem : xMax ∈ vals := Finset.max'_mem vals hvals_ne
  obtain ⟨iMin, _, hiMin⟩ := Finset.mem_image.mp hxMin_mem
  obtain ⟨iMax, _, hiMax⟩ := Finset.mem_image.mp hxMax_mem
  have hxBand : ∀ i, xMin ≤ rotVal u i ∧ rotVal u i ≤ xMax := by
    intro i
    have hmem : rotVal u i ∈ vals := by
      rw [← rotVal_mod u i]
      exact Finset.mem_image.mpr ⟨i % u.length, Finset.mem_range.mpr (Nat.mod_lt i hkpos), rfl⟩
    exact ⟨Finset.min'_le vals _ hmem, Finset.le_max' vals _ hmem⟩
  have hlo_le : lo ≤ xMin := by rw [← hiMin]; exact (hu_band iMin).1
  have hhi_ge : xMax ≤ hi := by rw [← hiMax]; exact (hu_band iMax).2
  have hxRatio : 100 * xMax ≤ 206 * xMin := by omega
  by_cases hsmall : xMin ≤ 1192
  · exact no_nontrivial_cycle_min_le_1192 hu hua hud huden (fun i => (hxBand i).1) ⟨iMin, hiMin⟩ hsmall
  · -- xMin ≥ 1193: combine Rhin cutoff (< 10^20) with 43-step CF + Cert A + small-k check!
    exfalso
    have hxMin_ge : 1193 ≤ xMin := by omega
    have hxMin_700 : 700 ≤ xMin := by omega
    have hxMin_pos : 0 < xMin := by omega
    have hxMax_pos : 0 < xMax := by have := (hxBand 0).1; have := (hxBand 0).2; omega
    -- Step A: Rhin gives u.length < 10^20
    have hk_lt : u.length < 10 ^ 20 :=
      no_cycle_ratio_206_of_rhin hrhin hu hua hud huden hprim hxMin_700 hxBand hxRatio
    -- Step B: 43-step CF + Eliahou gives 2 * xMin < 57 * u.length^2
    have hgap := cycle_log_gap_le hu hud huden hxMin_pos (fun i => (hxBand i).1)
    have h3lt2 : (3 : ℝ) ^ u.length < (2 : ℝ) ^ u.sum := by
      have : (3 : ℤ) ^ u.length < (2 : ℤ) ^ u.sum := sub_pos.mp hud
      exact_mod_cast this
    have hΛpos : 0 < (u.sum : ℝ) * Real.log 2 - (u.length : ℝ) * Real.log 3 := by
      have := Real.log_lt_log (by positivity) h3lt2
      rw [Real.log_pow, Real.log_pow] at this
      linarith
    have hcf := log_form_cf_lower hkpos hk_lt (u.sum : ℤ)
    simp only [Int.cast_natCast, abs_of_pos hΛpos] at hcf
    have hxMin_cf : 2 * xMin < 57 * u.length ^ 2 := by
      have h1 : 2 / (171 * (u.length : ℝ)) < (u.length : ℝ) / (3 * (xMin : ℝ)) := lt_of_lt_of_le hcf hgap
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
      have h2 : (2 : ℝ) * (xMin : ℝ) < 57 * (u.length : ℝ) ^ 2 := by linarith
      exact_mod_cast h2
    -- Step C: Cert A packing bound gives u.length^18 ≤ (2*(r+1))^18 * 3^r
    obtain ⟨r, hr_gt, hr_min⟩ := exists_min_three_pow (xMax - xMin)
    have h3_le : 3 ^ (r - 1) ≤ xMin := by
      by_cases hr0 : r = 0
      · subst hr0; omega
      · have := hr_min (by omega); omega
    have h3r_le : 3 ^ r ≤ 2 * xMin := by
      cases r with
      | zero => omega
      | succ m =>
        have h1 := hr_min (Nat.succ_pos m)
        have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ, mul_comm]
        simp only [Nat.add_sub_cancel] at h1
        omega
    have hcarry_nat : 100 * r ≤ xMin := carry_bound_of_three_pow hxMin_700 h3_le
    have hW : Real.log ((xMax : ℝ) / xMin) / Real.log 2 + (r : ℝ) / (3 * Real.log 2 * xMin) ≤
        (21 : ℝ) / 20 := by
      have hlog_ratio : Real.log ((xMax : ℝ) / xMin) / Real.log 2 ≤ (209 : ℝ) / 200 :=
        log_div_le_of_pow_lt (p := 103) (q := 50) (a := 209) (b := 200)
          hxMin_pos hxMax_pos (by norm_num) (by norm_num) (by norm_num)
          (by omega) (by norm_num)
      have hloR : (0 : ℝ) < xMin := by exact_mod_cast hxMin_pos
      have hcarry_R : (r : ℝ) / (3 * Real.log 2 * xMin) ≤ 1 / 200 := by
        have hnum : (r : ℝ) * 200 ≤ 2 * (xMin : ℝ) := by
          have : (100 : ℝ) * r ≤ xMin := by exact_mod_cast hcarry_nat
          linarith
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hloR, three_mul_log2_gt_two]
      linarith
    have hvmin := allBelow_le_get (by norm_num) certA_min
    have hpack := cycle_length_le_of_strip hu hua hud huden hprim certA_ok hvmin hxMin_pos hxBand hr_gt hW
    have hpack' : 50 ^ r * u.length ≤ 2 * (r + 1) * 53 ^ r :=
      pack_simplify (by norm_num) hpack certA_ends
    have h18 : u.length ^ 18 ≤ (2 * (r + 1)) ^ 18 * 3 ^ r := by
      simpa using strip_power_elim (t := 1) (by norm_num) hpack' (by norm_num)
    -- Step D: Cancel u.length^2 => u.length^16 ≤ 57 * (2*(r+1))^18, hence r ≤ 11 and u.length ≤ 45
    have hk16 : u.length ^ 16 ≤ 57 * (2 * (r + 1)) ^ 18 := by
      have h3k : 3 ^ r ≤ 57 * u.length ^ 2 := by omega
      have h1 : u.length ^ 2 * u.length ^ 16 ≤ u.length ^ 2 * (57 * (2 * (r + 1)) ^ 18) := by
        calc u.length ^ 2 * u.length ^ 16 = u.length ^ 18 := by ring
          _ ≤ (2 * (r + 1)) ^ 18 * 3 ^ r := h18
          _ ≤ (2 * (r + 1)) ^ 18 * (57 * u.length ^ 2) := Nat.mul_le_mul_left _ h3k
          _ = u.length ^ 2 * (57 * (2 * (r + 1)) ^ 18) := by ring
      exact Nat.le_of_mul_le_mul_left h1 (by positivity)
    have hr11 : r ≤ 11 := by
      by_contra hgt
      have h12 : 12 ≤ r := by omega
      have h2lo : 2 * 3 ^ (r - 1) ≤ 57 * u.length ^ 2 := by omega
      have hpow8 := Nat.pow_le_pow_left h2lo 8
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hpow8
      have hupper : 256 * 3 ^ (8 * (r - 1)) ≤ 57 ^ 9 * (2 * (r + 1)) ^ 18 := by
        calc 256 * 3 ^ (8 * (r - 1)) = 2 ^ 8 * 3 ^ ((r - 1) * 8) := by rw [mul_comm 8 (r - 1)]; norm_num
          _ ≤ 57 ^ 8 * u.length ^ (2 * 8) := hpow8
          _ = 57 ^ 8 * u.length ^ 16 := by norm_num
          _ ≤ 57 ^ 8 * (57 * (2 * (r + 1)) ^ 18) := Nat.mul_le_mul_left _ hk16
          _ = 57 ^ 9 * (2 * (r + 1)) ^ 18 := by ring
      have hstrict := exp_beats_poly18_cf r h12
      omega
    have hk45 : u.length ≤ 45 := by
      by_contra hgt
      have h46 : 46 ≤ u.length := by omega
      have h1 : 46 ^ 16 ≤ u.length ^ 16 := Nat.pow_le_pow_left h46 16
      have h2 : u.length ^ 16 ≤ 57 * (2 * (11 + 1)) ^ 18 := by
        calc u.length ^ 16 ≤ 57 * (2 * (r + 1)) ^ 18 := hk16
          _ ≤ 57 * (2 * (11 + 1)) ^ 18 := by gcongr
      have h3 : 57 * (2 * (11 + 1)) ^ 18 < 46 ^ 16 := by norm_num
      omega
    -- Step E: 1 ≤ u.length ≤ 45 and xMin ≥ 1193 is impossible!
    exact no_cycle_small_k_of_min_ge_1193 hu hud huden hk45 (fun i => le_trans hxMin_ge (hxBand i).1)

/-! ### Section 5: Unconditional Arbitrary-Span Multi-Shell Excursion-Defect Theorem -/

/-- Dyadic shell membership: `rotVal w i ∈ [2^j * lo, 2^(j+1) * lo)`. -/
abbrev shellBand (w : List ℕ) (lo j i : ℕ) : Prop :=
  2 ^ j * lo ≤ rotVal w i ∧ rotVal w i < 2 ^ (j + 1) * lo

/-- Number of cycle entrances into dyadic shell `[2^j * lo, 2^(j+1) * lo)`. -/
def shellEntrances (w : List ℕ) (lo j : ℕ) : ℕ :=
  ((Finset.range w.length).filter (fun i => ¬shellBand w lo j i ∧ shellBand w lo j (i + 1))).card

lemma geom_sum_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, q ^ j ≤ 1 / (1 - q) := by
  have hid : (1 - q) * (∑ j ∈ Finset.range J, q ^ j) + q ^ J = 1 := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      linarith
  have h1q : 0 < 1 - q := by linarith
  have hqJ : 0 ≤ q ^ J := pow_nonneg hq0 J
  rw [le_div_iff₀ h1q]
  linarith

lemma geom_lin_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (J : ℕ) :
    ∑ j ∈ Finset.range J, (j : ℝ) * q ^ j ≤ q / (1 - q) ^ 2 := by
  have hid : (1 - q) ^ 2 * (∑ j ∈ Finset.range J, (j : ℝ) * q ^ j) +
      ((J : ℝ) * (1 - q) + q) * q ^ J = q := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ q J]
      push_cast
      linear_combination ih
  have h1q : 0 < (1 - q) ^ 2 := by nlinarith
  have hrem : 0 ≤ ((J : ℝ) * (1 - q) + q) * q ^ J := by
    have h1 : 0 ≤ (J : ℝ) * (1 - q) + q := by nlinarith [Nat.cast_nonneg (α := ℝ) J]
    exact mul_nonneg h1 (pow_nonneg hq0 J)
  rw [le_div_iff₀ h1q]
  linarith

lemma cycle_log_gap_exact_sum {w : List ℕ} (hw : w ≠ [])
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1) :
    (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 ≤
      ∑ i ∈ Finset.range w.length, 1 / (3 * (rotVal w i : ℝ)) := by
  have hprod := cycle_word_product hw hd hden
  have hprodR : (2 : ℝ) ^ w.sum * ∏ i ∈ Finset.range w.length, (rotVal w i : ℝ) =
      ∏ i ∈ Finset.range w.length, (3 * (rotVal w i : ℝ) + 1) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hprod
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using h
  have hPpos : 0 < ∏ i ∈ Finset.range w.length, (rotVal w i : ℝ) :=
    Finset.prod_pos (fun i _ => by exact_mod_cast rotVal_pos hd hden i)
  have hP3pos : 0 < ∏ i ∈ Finset.range w.length, (3 * (rotVal w i : ℝ) + 1) :=
    Finset.prod_pos (fun i _ => by
      have : (0 : ℝ) < rotVal w i := by exact_mod_cast rotVal_pos hd hden i
      positivity)
  have hlog := congrArg Real.log hprodR
  rw [Real.log_mul (by positivity) hPpos.ne', Real.log_pow,
    Real.log_prod (fun i _ => (by exact_mod_cast (rotVal_pos hd hden i).ne' : (rotVal w i : ℝ) ≠ 0)),
    Real.log_prod (fun i _ => by
      have : (0 : ℝ) < rotVal w i := by exact_mod_cast rotVal_pos hd hden i
      positivity)] at hlog
  have hdiff : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 =
      ∑ i ∈ Finset.range w.length, Real.log (1 + 1 / (3 * (rotVal w i : ℝ))) := by
    have hsum_step :
        ∑ i ∈ Finset.range w.length, Real.log (3 * (rotVal w i : ℝ) + 1) -
          ∑ i ∈ Finset.range w.length, Real.log (rotVal w i : ℝ) =
          (w.length : ℝ) * Real.log 3 +
            ∑ i ∈ Finset.range w.length, Real.log (1 + 1 / (3 * (rotVal w i : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i ∈ Finset.range w.length,
          Real.log (3 * (rotVal w i : ℝ) + 1) - Real.log (rotVal w i : ℝ) =
            Real.log 3 + Real.log (1 + 1 / (3 * (rotVal w i : ℝ))) := by
        intro i _
        have hy : (0 : ℝ) < rotVal w i := by exact_mod_cast rotVal_pos hd hden i
        rw [← Real.log_div (by positivity) hy.ne']
        have h1 : (3 * (rotVal w i : ℝ) + 1) / (rotVal w i : ℝ) =
            3 * (1 + 1 / (3 * (rotVal w i : ℝ))) := by field_simp [hy.ne']
        rw [h1, Real.log_mul (by norm_num) (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    linarith
  rw [hdiff]
  apply Finset.sum_le_sum
  intro i _
  have hy : (0 : ℝ) < rotVal w i := by exact_mod_cast rotVal_pos hd hden i
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (rotVal w i : ℝ)) by positivity)
  linarith

/-- **Unconditional Arbitrary-Span Multi-Shell Excursion-Defect Theorem:**
With ZERO upper bound on `xMax` and ZERO external hypotheses, for any primitive positive
integral cycle word `w` with `700 ≤ lo ≤ rotVal w i`, the exact Eliahou defect `S log 2 - k log 3`
is bounded purely by the dyadic-shell entrance counts plus `2 * (r₀ + 2) / lo^(17/18)`,
completely independent of `w.length` and `xMax`. -/
theorem cycle_log_gap_le_of_dyadic_shells
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    {lo : ℕ} (hlo : 700 ≤ lo) (hmin : ∀ i, lo ≤ rotVal w i) :
    ∃ r₀ J : ℕ, 3 ^ r₀ ≤ 2 * lo ∧
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 ≤
        (1 / (3 * (lo : ℝ))) *
          (∑ j ∈ Finset.range J, ((r₀ + j : ℕ) : ℝ) * (shellEntrances w lo j : ℝ) / (2 : ℝ) ^ j) +
        (2 * ((r₀ + 2 : ℕ) : ℝ)) / (lo : ℝ) ^ ((17 : ℝ) / 18) := by
  classical
  have hkpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hlo_pos : 0 < lo := by omega
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo_pos
  -- Pick minimal r₀ with lo < 2 * 3^r₀, so 3^r₀ ≤ 2 * lo
  obtain ⟨r₀, hr0_gt, hr0_min⟩ := exists_min_three_pow lo
  have h3r0 : 3 ^ r₀ ≤ 2 * lo := by
    cases r₀ with
    | zero => omega
    | succ m =>
      have h1 := hr0_min (Nat.succ_pos m)
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel] at h1
      omega
  -- Pick J large enough that every cycle state < 2^J * lo
  let vals := (Finset.range w.length).image (rotVal w)
  have hvals_ne : vals.Nonempty := ⟨rotVal w 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hkpos, rfl⟩⟩
  let hi := vals.max' hvals_ne
  let J := hi + 1
  have hlt_top : ∀ i ∈ Finset.range w.length, rotVal w i < 2 ^ J * lo := by
    intro i hi_mem
    have hle : rotVal w i ≤ hi := Finset.le_max' vals _ (Finset.mem_image_of_mem _ hi_mem)
    have hpow : hi < 2 ^ J := lt_trans (Nat.lt_succ_self hi) (Nat.lt_pow_self (by norm_num))
    nlinarith
  refine ⟨r₀, J, h3r0, ?_⟩
  -- Partition Finset.range w.length into disjoint dyadic shells B_j (j < J)
  let inShell (j : ℕ) : Finset ℕ := (Finset.range w.length).filter (shellBand w lo j)
  have hcov : Finset.range w.length = (Finset.range J).biUnion inShell := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, inShell, shellBand]
    constructor
    · intro hi_lt
      have hexj : ∃ j, rotVal w i < 2 ^ (j + 1) * lo := ⟨hi, hlt_top i (Finset.mem_range.mpr hi_lt)⟩
      let j := Nat.find hexj
      have hj_lt : rotVal w i < 2 ^ (j + 1) * lo := Nat.find_spec hexj
      have hj_J : j < J := by
        have hle : j ≤ hi := Nat.find_min' hexj (hlt_top i (Finset.mem_range.mpr hi_lt))
        omega
      have hj_ge : 2 ^ j * lo ≤ rotVal w i := by
        rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · rw [hj0]; simpa using hmin i
        · have hnot := Nat.find_min hexj (Nat.sub_lt hjpos Nat.one_pos)
          have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hjpos
          rw [hsub] at hnot
          omega
      exact ⟨j, hj_J, hi_lt, hj_ge, hj_lt⟩
    · rintro ⟨_, _, hi_lt, _, _⟩; exact hi_lt
  have hdisj : Set.PairwiseDisjoint (Finset.range J : Set ℕ) inShell := by
    intro j₁ _ j₂ _ hne
    change Disjoint (inShell j₁) (inShell j₂)
    rw [Finset.disjoint_left]
    intro i h1 h2
    have hb1 := (Finset.mem_filter.mp h1).2
    have hb2 := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (j₁ + 1) * lo ≤ 2 ^ j₂ * lo :=
        Nat.mul_le_mul_right lo (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    · have : 2 ^ (j₂ + 1) * lo ≤ 2 ^ j₁ * lo :=
        Nat.mul_le_mul_right lo (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
  -- Bound the exact Eliahou sum shell-by-shell
  have hsum_shells :
      ∑ i ∈ Finset.range w.length, 1 / (3 * (rotVal w i : ℝ)) ≤
        ∑ j ∈ Finset.range J, ((inShell j).card : ℝ) / (3 * ((2 ^ j * lo : ℕ) : ℝ)) := by
    conv_lhs => rw [hcov]
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_le_sum
    intro j _
    calc ∑ i ∈ inShell j, 1 / (3 * (rotVal w i : ℝ))
        ≤ ∑ _i ∈ inShell j, 1 / (3 * ((2 ^ j * lo : ℕ) : ℝ)) := by
            apply Finset.sum_le_sum
            intro i hi_mem
            have hge : ((2 ^ j * lo : ℕ) : ℝ) ≤ rotVal w i := by
              exact_mod_cast (Finset.mem_filter.mp hi_mem).2.1
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = ((inShell j).card : ℝ) / (3 * ((2 ^ j * lo : ℕ) : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  -- Bound each shell's cardinality via StripPackingCycle.cycle_band_occupation_le + Cert A
  have hshell_bd : ∀ j ∈ Finset.range J,
      ((inShell j).card : ℝ) / (3 * ((2 ^ j * lo : ℕ) : ℝ)) ≤
        (1 / (3 * (lo : ℝ))) * (((r₀ + j : ℕ) : ℝ) * (shellEntrances w lo j : ℝ) / (2 : ℝ) ^ j) +
        (2 / 3 : ℝ) * (26 / 25 : ℝ) * ((r₀ + j + 1 : ℕ) : ℝ) * (13 / 25 : ℝ) ^ j / (lo : ℝ) ^ ((17 : ℝ) / 18) := by
    intro j _
    let Lj := 2 ^ j * lo
    let Uj := 2 ^ (j + 1) * lo - 1
    have hLj_ge : 700 ≤ Lj := by
      dsimp only [Lj]
      have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    have hLj_pos : 0 < Lj := by omega
    have hUj_pos : 0 < Uj := by
      have : 2 ^ (j + 1) * lo = 2 * Lj := by dsimp only [Lj]; rw [pow_succ]; ring
      omega
    have hdiff_lt : Uj - Lj < Lj := by
      have : 2 ^ (j + 1) * lo = 2 * Lj := by dsimp only [Lj]; rw [pow_succ]; ring
      omega
    obtain ⟨rj, hrj_gt, hrj_min⟩ := exists_min_three_pow (Uj - Lj)
    have hrj_le : rj ≤ r₀ + j := by
      by_contra hgt
      have hlt_r : r₀ + j < rj := by omega
      have h1 := hrj_min (by omega)
      have h2 : 3 ^ (r₀ + j) ≤ 3 ^ (rj - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
      have h4 : Lj < 2 * 3 ^ (r₀ + j) := by
        dsimp only [Lj]
        rw [pow_add]
        calc 2 ^ j * lo < 2 ^ j * (2 * 3 ^ r₀) := Nat.mul_lt_mul_of_pos_left hr0_gt (by positivity)
          _ ≤ 3 ^ j * (2 * 3 ^ r₀) := Nat.mul_le_mul_right _ h3
          _ = 2 * (3 ^ r₀ * 3 ^ j) := by ring
      omega
    have h3rj_prev : 3 ^ (rj - 1) ≤ Lj := by
      by_cases h0 : rj = 0
      · subst h0; omega
      · have := hrj_min (by omega); omega
    have h3rj_le : 3 ^ rj ≤ 2 * Lj := by
      cases rj with
      | zero => omega
      | succ m =>
        have h1 := hrj_min (Nat.succ_pos m)
        have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ, mul_comm]
        simp only [Nat.add_sub_cancel] at h1
        omega
    have hcarry : 100 * rj ≤ Lj := carry_bound_of_three_pow hLj_ge h3rj_prev
    have hW : Real.log ((Uj : ℝ) / Lj) / Real.log 2 + (rj : ℝ) / (3 * Real.log 2 * Lj) ≤ (21 : ℝ) / 20 := by
      have hratio : 100 * Uj ≤ 206 * Lj := by
        have : 2 ^ (j + 1) * lo = 2 * Lj := by dsimp only [Lj]; rw [pow_succ]; ring
        omega
      have hlog_ratio : Real.log ((Uj : ℝ) / Lj) / Real.log 2 ≤ (209 : ℝ) / 200 :=
        log_div_le_of_pow_lt (p := 103) (q := 50) (a := 209) (b := 200)
          hLj_pos hUj_pos (by norm_num) (by norm_num) (by norm_num)
          (by omega) (by norm_num)
      have hLjR : (0 : ℝ) < Lj := by exact_mod_cast hLj_pos
      have hcarry_R : (rj : ℝ) / (3 * Real.log 2 * Lj) ≤ 1 / 200 := by
        have hnum : (rj : ℝ) * 200 ≤ 2 * (Lj : ℝ) := by
          have : (100 : ℝ) * rj ≤ Lj := by exact_mod_cast hcarry
          linarith
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hLjR, three_mul_log2_gt_two]
      linarith
    have hvmin := allBelow_le_get (by norm_num) certA_min
    have hocc := cycle_band_occupation_le hw ha hd hden hprim certA_ok hvmin hLj_pos hrj_gt hW
    -- Identify shellBand w lo j i ↔ Lj ≤ rotVal w i ∧ rotVal w i ≤ Uj
    have hband_iff : ∀ i, (Lj ≤ rotVal w i ∧ rotVal w i ≤ Uj) ↔ shellBand w lo j i := by
      intro i
      unfold shellBand
      dsimp only [Lj, Uj]
      have : 0 < 2 ^ (j + 1) * lo := by positivity
      omega
    have hin_eq : ((Finset.range w.length).filter (fun i => Lj ≤ rotVal w i ∧ rotVal w i ≤ Uj)).card =
        (inShell j).card := by
      congr 1; ext i; simp only [Finset.mem_filter, inShell, hband_iff]
    have hent_eq : ((Finset.range w.length).filter (fun i =>
        ¬(Lj ≤ rotVal w i ∧ rotVal w i ≤ Uj) ∧ (Lj ≤ rotVal w (i + 1) ∧ rotVal w (i + 1) ≤ Uj))).card =
        shellEntrances w lo j := by
      unfold shellEntrances; congr 1; ext i; simp only [Finset.mem_filter, hband_iff]
    change 2042 ^ 2 * 50 ^ rj *
        ((Finset.range w.length).filter (fun i => Lj ≤ rotVal w i ∧ rotVal w i ≤ Uj)).card ≤
      2042 ^ 2 * 50 ^ rj *
        (((Finset.range w.length).filter (fun i =>
          ¬(Lj ≤ rotVal w i ∧ rotVal w i ≤ Uj) ∧ (Lj ≤ rotVal w (i + 1) ∧ rotVal w (i + 1) ≤ Uj))).card * rj) +
      (rj + 1) * certA_v.get 0 * certA_v.get (220 - 1) * 53 ^ rj at hocc
    rw [hin_eq, hent_eq] at hocc
    -- Simplify hocc to pure ℝ: inShell.card ≤ rj * E_j + 2 * (rj + 1) * (53/50)^rj
    have hpack_nat : 50 ^ rj * (inShell j).card ≤
        50 ^ rj * (shellEntrances w lo j * rj) + 2 * (rj + 1) * 53 ^ rj := by
      have h1 : 2042 ^ 2 * (50 ^ rj * (inShell j).card) ≤
          2042 ^ 2 * (50 ^ rj * (shellEntrances w lo j * rj) + 2 * (rj + 1) * 53 ^ rj) := by
        calc 2042 ^ 2 * (50 ^ rj * (inShell j).card)
            = 2042 ^ 2 * 50 ^ rj * (inShell j).card := by ring
          _ ≤ 2042 ^ 2 * 50 ^ rj * (shellEntrances w lo j * rj) +
                (rj + 1) * certA_v.get 0 * certA_v.get 219 * 53 ^ rj := hocc
          _ = 2042 ^ 2 * 50 ^ rj * (shellEntrances w lo j * rj) +
                (rj + 1) * (certA_v.get 0 * certA_v.get 219) * 53 ^ rj := by ring
          _ ≤ 2042 ^ 2 * 50 ^ rj * (shellEntrances w lo j * rj) +
                (rj + 1) * (2 * 2042 ^ 2) * 53 ^ rj :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ certA_ends)) _
          _ = 2042 ^ 2 * (50 ^ rj * (shellEntrances w lo j * rj) + 2 * (rj + 1) * 53 ^ rj) := by ring
      exact Nat.le_of_mul_le_mul_left h1 (by norm_num)
    -- Bound (53/50)^rj ≤ (2 * Lj)^(1/18) ≤ (26/25)^(j+1) * lo^(1/18)
    have hratio_le : ((53 : ℝ) / 50) ^ rj ≤ (26 / 25 : ℝ) ^ (j + 1) * (lo : ℝ) ^ ((1 : ℝ) / 18) := by
      have h53_18 : (53 : ℕ) ^ 18 ≤ 3 * 50 ^ 18 := by norm_num
      have hpow18 : (((53 : ℝ) / 50) ^ rj) ^ 18 ≤ ((2 * Lj : ℕ) : ℝ) := by
        have hN : (53 ^ rj) ^ 18 ≤ 3 ^ rj * (50 ^ rj) ^ 18 := by
          calc (53 ^ rj) ^ 18 = (53 ^ 18) ^ rj := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ (3 * 50 ^ 18) ^ rj := Nat.pow_le_pow_left h53_18 rj
            _ = 3 ^ rj * (50 ^ 18) ^ rj := mul_pow _ _ _
            _ = 3 ^ rj * (50 ^ rj) ^ 18 := by rw [← pow_mul, ← pow_mul, mul_comm 18 rj]
        have hN2 : (53 ^ rj) ^ 18 ≤ (2 * Lj) * (50 ^ rj) ^ 18 :=
          le_trans hN (Nat.mul_le_mul_right _ h3rj_le)
        have hR : ((53 : ℝ) ^ rj) ^ 18 ≤ ((2 * Lj : ℕ) : ℝ) * ((50 : ℝ) ^ rj) ^ 18 := by exact_mod_cast hN2
        rw [div_pow, div_pow, div_le_iff₀ (by positivity)]
        exact hR
      have h2Lj : ((2 * Lj : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) * (lo : ℝ) := by
        dsimp only [Lj]; push_cast; rw [pow_succ]; ring
      have h18_rhs : ((2 * Lj : ℕ) : ℝ) ≤ ((26 / 25 : ℝ) ^ (j + 1) * (lo : ℝ) ^ ((1 : ℝ) / 18)) ^ 18 := by
        rw [h2Lj, mul_pow, ← pow_mul, ← Real.rpow_natCast ((lo : ℝ) ^ ((1 : ℝ) / 18)) 18,
          ← Real.rpow_mul hloR.le]
        norm_num
        have h2_le : (2 : ℝ) ≤ (26 / 25 : ℝ) ^ 18 := by norm_num
        have h2j : (2 : ℝ) ^ (j + 1) ≤ ((26 / 25 : ℝ) ^ 18) ^ (j + 1) :=
          pow_le_pow_left₀ (by norm_num) h2_le (j + 1)
        rw [← pow_mul, mul_comm 18 (j + 1)] at h2j
        exact mul_le_mul_of_nonneg_right h2j hloR.le
      have h18_tot := le_trans hpow18 h18_rhs
      by_contra hgt
      push Not at hgt
      have hlt := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 18 ≠ 0)
      linarith
    -- Assemble real inequality for shell j
    have hpack_R : ((inShell j).card : ℝ) ≤
        ((r₀ + j : ℕ) : ℝ) * (shellEntrances w lo j : ℝ) +
          2 * ((r₀ + j + 1 : ℕ) : ℝ) * ((26 / 25 : ℝ) ^ (j + 1) * (lo : ℝ) ^ ((1 : ℝ) / 18)) := by
      have h1 : (50 : ℝ) ^ rj * ((inShell j).card : ℝ) ≤
          (50 : ℝ) ^ rj * ((shellEntrances w lo j : ℝ) * (rj : ℝ)) +
            2 * ((rj + 1 : ℕ) : ℝ) * (53 : ℝ) ^ rj := by exact_mod_cast hpack_nat
      have h50p : (0 : ℝ) < (50 : ℝ) ^ rj := by positivity
      have h2 := div_le_div_of_nonneg_right h1 h50p.le
      have hL : (50 : ℝ) ^ rj * ((inShell j).card : ℝ) / (50 : ℝ) ^ rj = ((inShell j).card : ℝ) :=
        mul_div_cancel_left₀ _ h50p.ne'
      have hR : ((50 : ℝ) ^ rj * ((shellEntrances w lo j : ℝ) * (rj : ℝ)) +
          2 * ((rj + 1 : ℕ) : ℝ) * (53 : ℝ) ^ rj) / (50 : ℝ) ^ rj =
          (rj : ℝ) * (shellEntrances w lo j : ℝ) + 2 * ((rj + 1 : ℕ) : ℝ) * ((53 : ℝ) / 50) ^ rj := by
        rw [div_pow]; field_simp [h50p.ne']
      rw [hL, hR] at h2
      have hrj_R : (rj : ℝ) ≤ ((r₀ + j : ℕ) : ℝ) := by exact_mod_cast hrj_le
      have hrj1_R : ((rj + 1 : ℕ) : ℝ) ≤ ((r₀ + j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show rj + 1 ≤ r₀ + j + 1 by omega)
      have hterm1 : (rj : ℝ) * (shellEntrances w lo j : ℝ) ≤
          ((r₀ + j : ℕ) : ℝ) * (shellEntrances w lo j : ℝ) :=
        mul_le_mul_of_nonneg_right hrj_R (Nat.cast_nonneg _)
      have hterm2 : 2 * ((rj + 1 : ℕ) : ℝ) * ((53 : ℝ) / 50) ^ rj ≤
          2 * ((r₀ + j + 1 : ℕ) : ℝ) * ((26 / 25 : ℝ) ^ (j + 1) * (lo : ℝ) ^ ((1 : ℝ) / 18)) := by
        gcongr
      linarith
    have hdiv_shell := div_le_div_of_nonneg_right hpack_R
      (show (0 : ℝ) ≤ 3 * ((2 ^ j * lo : ℕ) : ℝ) by positivity)
    -- Simplify RHS terms
    have hlo_pow : (lo : ℝ) ^ ((1 : ℝ) / 18) / (lo : ℝ) = 1 / (lo : ℝ) ^ ((17 : ℝ) / 18) := by
      have h1 : (lo : ℝ) ^ ((1 : ℝ) / 18) * (lo : ℝ) ^ ((17 : ℝ) / 18) = (lo : ℝ) := by
        rw [← Real.rpow_add hloR]; norm_num
      have hp17 : (0 : ℝ) < (lo : ℝ) ^ ((17 : ℝ) / 18) := Real.rpow_pos_of_pos hloR _
      rw [div_eq_div_iff hloR.ne' hp17.ne']; linarith
    have hsimp_rhs :
        (((r₀ + j : ℕ) : ℝ) * (shellEntrances w lo j : ℝ) +
          2 * ((r₀ + j + 1 : ℕ) : ℝ) * ((26 / 25 : ℝ) ^ (j + 1) * (lo : ℝ) ^ ((1 : ℝ) / 18))) /
          (3 * ((2 ^ j * lo : ℕ) : ℝ)) =
        (1 / (3 * (lo : ℝ))) * (((r₀ + j : ℕ) : ℝ) * (shellEntrances w lo j : ℝ) / (2 : ℝ) ^ j) +
        (2 / 3 : ℝ) * (26 / 25 : ℝ) * ((r₀ + j + 1 : ℕ) : ℝ) * (13 / 25 : ℝ) ^ j / (lo : ℝ) ^ ((17 : ℝ) / 18) := by
      rw [add_div]
      congr 1
      · push_cast; field_simp [hloR.ne']
      · rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h26 : (26 / 25 : ℝ) ^ (j + 1) / (2 : ℝ) ^ j = (26 / 25 : ℝ) * (13 / 25 : ℝ) ^ j := by
          rw [pow_succ', mul_div_assoc, ← div_pow]
          congr 2; norm_num
        have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
        have hp17 : (lo : ℝ) ^ ((17 : ℝ) / 18) ≠ 0 := (Real.rpow_pos_of_pos hloR _).ne'
        calc 2 * ((r₀ + j + 1 : ℕ) : ℝ) * ((26 / 25 : ℝ) ^ (j + 1) * (lo : ℝ) ^ ((1 : ℝ) / 18)) /
              (3 * ((2 : ℝ) ^ j * (lo : ℝ)))
            = (2 / 3 : ℝ) * ((r₀ + j + 1 : ℕ) : ℝ) * ((26 / 25 : ℝ) ^ (j + 1) / (2 : ℝ) ^ j) *
                ((lo : ℝ) ^ ((1 : ℝ) / 18) / (lo : ℝ)) := by field_simp [h2j, hloR.ne']
          _ = (2 / 3 : ℝ) * ((r₀ + j + 1 : ℕ) : ℝ) * ((26 / 25 : ℝ) * (13 / 25 : ℝ) ^ j) *
                (1 / (lo : ℝ) ^ ((17 : ℝ) / 18)) := by rw [h26, hlo_pow]
          _ = (2 / 3 : ℝ) * (26 / 25 : ℝ) * ((r₀ + j + 1 : ℕ) : ℝ) * (13 / 25 : ℝ) ^ j /
                (lo : ℝ) ^ ((17 : ℝ) / 18) := by ring
    linarith [hdiv_shell, hsimp_rhs]
  -- Sum hshell_bd over j ∈ Finset.range J and evaluate the convergent geometric tail
  have htot := le_trans (cycle_log_gap_exact_sum hw hd hden)
    (le_trans hsum_shells (Finset.sum_le_sum hshell_bd))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
  -- Bound the tail sum by 2 * (r₀ + 2) / lo^(17/18)
  have htail_le :
      ∑ j ∈ Finset.range J,
          (2 / 3 : ℝ) * (26 / 25 : ℝ) * ((r₀ + j + 1 : ℕ) : ℝ) * (13 / 25 : ℝ) ^ j /
            (lo : ℝ) ^ ((17 : ℝ) / 18) ≤
        (2 * ((r₀ + 2 : ℕ) : ℝ)) / (lo : ℝ) ^ ((17 : ℝ) / 18) := by
    have hsplit :
        ∑ j ∈ Finset.range J,
            (2 / 3 : ℝ) * (26 / 25 : ℝ) * ((r₀ + j + 1 : ℕ) : ℝ) * (13 / 25 : ℝ) ^ j /
              (lo : ℝ) ^ ((17 : ℝ) / 18) =
          ((2 / 3 : ℝ) * (26 / 25 : ℝ) *
            (((r₀ + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range J, (13 / 25 : ℝ) ^ j) +
              ∑ j ∈ Finset.range J, (j : ℝ) * (13 / 25 : ℝ) ^ j)) /
            (lo : ℝ) ^ ((17 : ℝ) / 18) := by
      rw [← Finset.sum_div]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      push_cast; ring
    rw [hsplit]
    apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos hloR _).le
    have hg0 : ∑ j ∈ Finset.range J, (13 / 25 : ℝ) ^ j ≤ 25 / 12 := by
      have := geom_sum_le_inv (q := 13 / 25) (by norm_num) (by norm_num) J
      linarith
    have hg1 : ∑ j ∈ Finset.range J, (j : ℝ) * (13 / 25 : ℝ) ^ j ≤ 325 / 144 := by
      have := geom_lin_sum_le (q := 13 / 25) (by norm_num) (by norm_num) J
      linarith
    have hr0_nn : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg r₀
    push_cast
    nlinarith
  linarith

/-- **Unconditional Arbitrary-Span Uniform-Entrance Corollary:**
If a primitive positive integral cycle word `w` (of arbitrary unbounded span `xMax` and
arbitrary length `k`) makes at most `E` entrances into each dyadic shell `[2^j * lo, 2^(j+1) * lo)`,
then `S log 2 - k log 3 ≤ (r₀ + 1) * E / lo + 2 * (r₀ + 2) / lo^(17/18)`, completely independent
of `w.length` and `xMax`. -/
theorem cycle_log_gap_le_of_max_shell_entrances
    {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hden : (cycleRoot w).den = 1)
    (hprim : ∀ i < w.length, ∀ j < w.length, rotVal w i = rotVal w j → i = j)
    {lo E : ℕ} (hlo : 700 ≤ lo) (hmin : ∀ i, lo ≤ rotVal w i)
    (hent : ∀ j, shellEntrances w lo j ≤ E) :
    ∃ r₀ : ℕ, 3 ^ r₀ ≤ 2 * lo ∧
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 ≤
        ((r₀ + 1 : ℕ) : ℝ) * (E : ℝ) / (lo : ℝ) +
        (2 * ((r₀ + 2 : ℕ) : ℝ)) / (lo : ℝ) ^ ((17 : ℝ) / 18) := by
  obtain ⟨r₀, J, h3r0, hbd⟩ := cycle_log_gap_le_of_dyadic_shells hw ha hd hden hprim hlo hmin
  refine ⟨r₀, h3r0, ?_⟩
  have hloR : (0 : ℝ) < lo := by exact_mod_cast (show 0 < lo by omega)
  have hsum_le :
      ∑ j ∈ Finset.range J, ((r₀ + j : ℕ) : ℝ) * (shellEntrances w lo j : ℝ) / (2 : ℝ) ^ j ≤
        (E : ℝ) * (2 * (r₀ : ℝ) + 2) := by
    calc ∑ j ∈ Finset.range J, ((r₀ + j : ℕ) : ℝ) * (shellEntrances w lo j : ℝ) / (2 : ℝ) ^ j
        ≤ ∑ j ∈ Finset.range J, ((r₀ + j : ℕ) : ℝ) * (E : ℝ) / (2 : ℝ) ^ j := by
            apply Finset.sum_le_sum
            intro j _
            have hE : (shellEntrances w lo j : ℝ) ≤ E := by exact_mod_cast hent j
            gcongr
      _ = (E : ℝ) * ((r₀ : ℝ) * (∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j) +
            ∑ j ∈ Finset.range J, (j : ℝ) * (1 / 2 : ℝ) ^ j) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            rw [one_div_pow]; push_cast; ring
      _ ≤ (E : ℝ) * (2 * (r₀ : ℝ) + 2) := by
            have hg0 : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 := by
              have := geom_sum_le_inv (q := 1 / 2) (by norm_num) (by norm_num) J
              linarith
            have hg1 : ∑ j ∈ Finset.range J, (j : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 := by
              have := geom_lin_sum_le (q := 1 / 2) (by norm_num) (by norm_num) J
              linarith
            have hr0_nn : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg r₀
            have hE_nn : (0 : ℝ) ≤ E := Nat.cast_nonneg E
            have hinner : (r₀ : ℝ) * (∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j) +
                ∑ j ∈ Finset.range J, (j : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 * (r₀ : ℝ) + 2 := by
              nlinarith
            exact mul_le_mul_of_nonneg_left hinner hE_nn
  have hfirst :
      (1 / (3 * (lo : ℝ))) *
          (∑ j ∈ Finset.range J, ((r₀ + j : ℕ) : ℝ) * (shellEntrances w lo j : ℝ) / (2 : ℝ) ^ j) ≤
        ((r₀ + 1 : ℕ) : ℝ) * (E : ℝ) / (lo : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (3 * (lo : ℝ)) by positivity)
    have h2 : (1 / (3 * (lo : ℝ))) * ((E : ℝ) * (2 * (r₀ : ℝ) + 2)) ≤
        ((r₀ + 1 : ℕ) : ℝ) * (E : ℝ) / (lo : ℝ) := by
      have h3 : (1 / (3 * (lo : ℝ))) * ((E : ℝ) * (2 * (r₀ : ℝ) + 2)) =
          (2 * ((r₀ + 1 : ℕ) : ℝ) * (E : ℝ)) / (3 * (lo : ℝ)) := by push_cast; ring
      rw [h3, div_le_div_iff₀ (by positivity) hloR]
      have hprod_nn : (0 : ℝ) ≤ ((r₀ : ℝ) + 1) * (E : ℝ) * (lo : ℝ) := by positivity
      have hL : 2 * ((r₀ + 1 : ℕ) : ℝ) * (E : ℝ) * (lo : ℝ) =
          2 * (((r₀ : ℝ) + 1) * (E : ℝ) * (lo : ℝ)) := by push_cast; ring
      have hR : ((r₀ + 1 : ℕ) : ℝ) * (E : ℝ) * (3 * (lo : ℝ)) =
          3 * (((r₀ : ℝ) + 1) * (E : ℝ) * (lo : ℝ)) := by push_cast; ring
      rw [hL, hR]; linarith
    exact le_trans h1 h2
  linarith

#print axioms log2_3_gt_p42_div_q42
#print axioms log2_3_lt_p43_div_q43
#print axioms log2_3_cf_lower
#print axioms log_form_cf_lower
#print axioms no_nontrivial_cycle_min_le_1192
#print axioms no_cycle_small_k_of_min_ge_1193
#print axioms exists_primitive_cycle_word
#print axioms no_nontrivial_cycle_ratio_206
#print axioms cycle_log_gap_le_of_dyadic_shells
#print axioms cycle_log_gap_le_of_max_shell_entrances

end CollatzConjecture.StripPackingGapFree
