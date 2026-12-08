import Mathlib
import Collatz.Community.Ledger.HV06GoodSourceCuts

/-!
# HV06: explicit parameters for every sufficiently large population

Supporting continuation of the existing HV06/Last Exit good-cut lane.
The accepted finite good-cut theorem exposes numerical budgets. This file
selects all those budgets from the actual population N, proves their
eventual validity, derives the uniform original-label exceptional-mass
cutoff as N tends to infinity, and constructs actual sourcewise prefixes.
No desired eventual feasibility, typicality or capacity bound is assumed.

This discharges the parameter-selection caveat in the finite handoff. It
does not synchronize the two cuts in a paired script, sum the full witness
union or prove the all-C HV06 capacity theorem. No route or task is created.
-/

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

/-! Component: NumericBudgets -/

/-! # A derived asymptotic numerical regime for the existing good-cut budget

All parameters are explicit natural numbers. The final theorem derives the
complete numerical budget uniformly for `L,N` in the stated dyadic range;
no eventually-valid budget is assumed.
-/

namespace CollatzConjecture.HV06GoodCut

open Filter
open scoped Topology

def numericB (ell : ℕ) : ℕ := 50000 * ell
def numericT (ell L : ℕ) : ℕ := 10 * (L + numericB ell + 1)
def numericH (ell : ℕ) : ℕ := (ell + 1) ^ 3
def numericKappa (ell : ℕ) : ℕ := 2 ^ (2 * ell)
def numericS (ell : ℕ) : ℕ := 2 ^ (numericH ell + 2)

def NumericBudget (ell L N : ℕ) : Prop :=
  L ≤ 2 ^ ell ∧ numericT ell L ≤ 2 ^ ell ∧
    2 * numericB ell + 2 ≤ numericH ell ∧
    1 ≤ numericS ell ∧ numericS ell ≤ N ∧
    2 ^ numericH ell + numericT ell L + 1 ≤ numericS ell ∧
    53 * numericKappa ell < numericS ell

/-- Every fixed natural polynomial coefficient is eventually dominated by
the binary exponential. This uses Mathlib's actual geometric limit. -/
theorem eventually_mul_pow_le_two_pow (C k : ℕ) :
    ∀ᶠ ell : ℕ in atTop, C * ell ^ k ≤ 2 ^ ell := by
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt k
    (by norm_num : (1 : ℝ) < 2)).const_mul (C : ℝ)
  have hev : ∀ᶠ ell : ℕ in atTop,
      (C : ℝ) * ((ell : ℝ) ^ k / (2 : ℝ) ^ ell) < 1 := by
    exact hlim.eventually (Iio_mem_nhds (by norm_num : (C : ℝ) * 0 < 1))
  filter_upwards [hev] with ell hell
  have hdiv : ((C : ℝ) * (ell : ℝ) ^ k) / (2 : ℝ) ^ ell < 1 := by
    simpa only [mul_div_assoc] using hell
  have hreal : (C : ℝ) * (ell : ℝ) ^ k < (2 : ℝ) ^ ell :=
    (div_lt_one (by positivity : (0 : ℝ) < 2 ^ ell)).mp hdiv
  have hnat : C * ell ^ k < 2 ^ ell := by exact_mod_cast hreal
  exact hnat.le

theorem cubic_ge_twice_numericB {ell : ℕ} (hell : 1000 ≤ ell) :
    2 * numericB ell + 2 ≤ numericH ell := by
  have hsquare : 100000 ≤ ell ^ 2 := by
    exact (by norm_num : (100000 : ℕ) ≤ 1000 ^ 2).trans
      (Nat.pow_le_pow_left hell 2)
  have hproduct : 100000 * ell ≤ ell ^ 3 := by
    have hh := Nat.mul_le_mul_right ell hsquare
    simpa only [pow_succ, pow_one] using hh
  unfold numericB numericH
  nlinarith only [hproduct, hell, Nat.zero_le (ell ^ 2)]

theorem shifted_cubic_le_eleven_cube {ell : ℕ} (hell : 1 ≤ ell) :
    (ell + 1) ^ 3 + 3 ≤ 11 * ell ^ 3 := by
  have hsum : ell + 1 ≤ 2 * ell := by omega
  have hpower := Nat.pow_le_pow_left hsum 3
  have hpos : 1 ≤ ell ^ 3 := Nat.one_le_pow _ _ hell
  calc
    (ell + 1) ^ 3 + 3 ≤ (2 * ell) ^ 3 + 3 := Nat.add_le_add_right hpower 3
    _ = 8 * ell ^ 3 + 3 := by ring
    _ ≤ 11 * ell ^ 3 := by omega

/-- Elementary finite arithmetic once the two growth estimates are known.
Both growth estimates are discharged in `eventually_numeric_budgets`. -/
theorem numeric_budgets_of_growth_bounds {ell L N : ℕ}
    (hell : 7 ≤ ell)
    (hLlo : 2 ^ (ell - 7) ≤ L) (hLhi : L ≤ 2 ^ (ell - 5))
    (hN : 2 ^ (L - 1) ≤ N)
    (hH : 2 * numericB ell + 2 ≤ numericH ell)
    (hsmall : numericH ell + 3 ≤ 2 ^ (ell - 7)) :
    NumericBudget ell L N := by
  let P : ℕ := 2 ^ (ell - 7)
  have hpow : 2 ^ ell = 128 * P := by
    calc
      2 ^ ell = 2 ^ ((ell - 7) + 7) := congrArg (fun e : ℕ => 2 ^ e) (by omega)
      _ = 128 * P := by simp only [pow_add]; dsimp [P]; ring
  have hpow5 : 2 ^ (ell - 5) = 4 * P := by
    calc
      2 ^ (ell - 5) = 2 ^ ((ell - 7) + 2) :=
        congrArg (fun e : ℕ => 2 ^ e) (by omega)
      _ = 4 * P := by simp only [pow_add]; dsimp [P]; ring
  have hLP : L ≤ 4 * P := by simpa only [hpow5] using hLhi
  have hBP : numericB ell + 1 ≤ P := by change numericH ell + 3 ≤ P at hsmall; omega
  have hE : L ≤ 2 ^ ell := by rw [hpow]; omega
  have hT : numericT ell L ≤ 2 ^ ell := by
    unfold numericT
    rw [hpow]
    omega
  have hHL : numericH ell + 2 ≤ L - 1 := by omega
  have hS : numericS ell ≤ N :=
    (Nat.pow_le_pow_right (by decide) hHL).trans hN
  have h1 : 1 ≤ numericS ell := Nat.one_le_pow _ _ (by decide)
  have hellH : ell ≤ numericH ell := by unfold numericB at hH; omega
  have hTH : numericT ell L ≤ 2 ^ numericH ell :=
    hT.trans (Nat.pow_le_pow_right (by decide) hellH)
  have hSfour : numericS ell = 4 * 2 ^ numericH ell := by
    unfold numericS
    rw [pow_add]
    norm_num
    ring
  have hresolve : 2 ^ numericH ell + numericT ell L + 1 ≤ numericS ell := by
    have hp : 1 ≤ 2 ^ numericH ell := Nat.one_le_pow _ _ (by decide)
    rw [hSfour]
    omega
  have h6 : 2 * ell + 6 ≤ numericH ell + 2 := by unfold numericB at hH; omega
  have hstrict : 53 * numericKappa ell < numericS ell := by
    calc
      53 * numericKappa ell < 64 * numericKappa ell :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by unfold numericKappa; positivity)
      _ = 2 ^ (2 * ell + 6) := by unfold numericKappa; rw [pow_add]; norm_num; ring
      _ ≤ numericS ell := Nat.pow_le_pow_right (by decide) h6
  exact ⟨hE, hT, hH, h1, hS, hresolve, hstrict⟩

/-- The complete explicit budget is eventually valid, uniformly over all
`L,N` satisfying the stated dyadic range. -/
theorem eventually_numeric_budgets :
    ∀ᶠ ell : ℕ in atTop, ∀ L N : ℕ,
      7 ≤ ell → 2 ^ (ell - 7) ≤ L → L ≤ 2 ^ (ell - 5) →
      2 ^ (L - 1) ≤ N → NumericBudget ell L N := by
  filter_upwards [eventually_ge_atTop 1000, eventually_mul_pow_le_two_pow 1408 3]
    with ell hell hdom
  have hH := cubic_ge_twice_numericB hell
  have hpoly := shifted_cubic_le_eleven_cube (by omega : 1 ≤ ell)
  have hprod : 128 * (numericH ell + 3) ≤ 2 ^ ell := by
    have hh := Nat.mul_le_mul_left 128 hpoly
    unfold numericH
    nlinarith only [hh, hdom]
  have hpow : 2 ^ ell = 128 * 2 ^ (ell - 7) := by
    calc
      2 ^ ell = 2 ^ ((ell - 7) + 7) := congrArg (fun e : ℕ => 2 ^ e) (by omega)
      _ = 128 * 2 ^ (ell - 7) := by rw [pow_add]; norm_num; ring
  have hsmall : numericH ell + 3 ≤ 2 ^ (ell - 7) := by rw [hpow] at hprod; omega
  intro L N h7 hLlo hLhi hN
  exact numeric_budgets_of_growth_bounds h7 hLlo hLhi hN hH hsmall

end CollatzConjecture.HV06GoodCut

/-! Component: LogParameters -/

namespace CollatzConjecture.HV06GoodCut

def populationLog (N : ℕ) : ℕ := Nat.log2 N + 1
def errorIndex (N : ℕ) : ℕ := Nat.log2 (32 * (populationLog N + 1)) + 1

theorem log_parameter_window (N : ℕ) :
    7 ≤ errorIndex N ∧
      2 ^ (errorIndex N - 7) ≤ populationLog N ∧
      populationLog N ≤ 2 ^ (errorIndex N - 5) := by
  let L := populationLog N
  let m := 32 * (L + 1)
  let l := Nat.log2 m + 1
  have hL : 1 ≤ L := by dsimp [L, populationLog]; omega
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hseven : 7 ≤ l := by
    have hh : 6 ≤ Nat.log2 m := (Nat.le_log2 hm).mpr (by dsimp [m]; omega)
    dsimp [l]
    omega
  have hlo : 2 ^ (l - 1) ≤ m := by
    have hh := (Nat.le_log2 hm).mp (le_rfl : Nat.log2 m ≤ Nat.log2 m)
    simpa only [l, Nat.add_sub_cancel] using hh
  have hhi : m < 2 ^ l := (Nat.log2_lt hm).mp (by dsimp [l]; omega)
  have hp6 : (2 : ℕ) ^ (l - 1) = 64 * 2 ^ (l - 7) := by
    rw [show l - 1 = 6 + (l - 7) by omega, pow_add]
    norm_num
  have hp5 : (2 : ℕ) ^ l = 32 * 2 ^ (l - 5) := by
    rw [show l = 5 + (l - 5) by omega, pow_add]
    norm_num
  rw [hp6] at hlo
  rw [hp5] at hhi
  change 7 ≤ l ∧ 2 ^ (l - 7) ≤ L ∧ L ≤ 2 ^ (l - 5)
  dsimp [m] at hlo hhi
  exact ⟨hseven, by omega, by omega⟩

theorem populationLog_bracket {N : ℕ} (hN : 0 < N) :
    2 ^ (populationLog N - 1) ≤ N ∧ N ≤ 2 ^ populationLog N := by
  constructor
  · have hh := (Nat.le_log2 hN.ne').mp (le_rfl : Nat.log2 N ≤ Nat.log2 N)
    simpa only [populationLog, Nat.add_sub_cancel] using hh
  · exact ((Nat.log2_lt hN.ne').mp (by dsimp [populationLog]; omega)).le

theorem errorIndex_tendsto : Filter.Tendsto errorIndex Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro b
  refine ⟨2 ^ (2 ^ b), ?_⟩
  intro N hN
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hinner : 2 ^ b ≤ Nat.log2 N := (Nat.le_log2 hNpos.ne').mpr hN
  have hm : 32 * (populationLog N + 1) ≠ 0 := by dsimp [populationLog]; omega
  have houter : b ≤ Nat.log2 (32 * (populationLog N + 1)) :=
    (Nat.le_log2 hm).mpr (by dsimp [populationLog]; omega)
  dsimp [errorIndex]
  omega

end CollatzConjecture.HV06GoodCut

/-! Component: SelectedParameters -/

namespace CollatzConjecture.HV06GoodCut

open Filter Finset
open scoped Topology

/-- Every sufficiently large actual population has the explicit numeric
budgets; no numerical feasibility premise is left to a caller. -/
theorem eventually_selected_numeric_budgets :
    ∀ᶠ N : ℕ in atTop, NumericBudget (errorIndex N) (populationLog N) N := by
  filter_upwards [errorIndex_tendsto.eventually eventually_numeric_budgets,
    eventually_ge_atTop 1] with N hprofile hN
  obtain ⟨h7, hlo, hhi⟩ := log_parameter_window N
  exact hprofile (populationLog N) N h7 hlo hhi (populationLog_bracket hN).1

noncomputable def selectedBadSources (N : ℕ) : Finset ℕ :=
  badPhysical N (Nat.log2 N)
    (numericT (errorIndex N) (populationLog N)) (numericH (errorIndex N))
    (numericB (errorIndex N)) (numericKappa (errorIndex N))

noncomputable def selectedBadMass (N : ℕ) (ρ : ℕ → ℕ → ℝ) : ℝ :=
  badPhysicalPairingMass N (Nat.log2 N)
    (numericT (errorIndex N) (populationLog N)) (numericH (errorIndex N))
    (numericB (errorIndex N)) (numericKappa (errorIndex N)) ρ

theorem selected_error_tendsto_zero :
    Tendsto (fun N : ℕ => badPhysicalEnvelope (errorIndex N)) atTop (𝓝 0) :=
  badPhysicalEnvelope_tendsto_zero.comp errorIndex_tendsto

theorem eventually_selected_bad_mass_bound :
    ∀ᶠ N : ℕ in atTop, ∀ ρ : ℕ → ℕ → ℝ,
      (∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 ≤ ρ n m) →
      (∀ n ∈ Icc 1 N, (∑ m ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ)) →
      (∀ m ∈ Icc 1 N, (∑ n ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ)) →
      selectedBadMass N ρ ≤ badPhysicalEnvelope (errorIndex N) := by
  filter_upwards [eventually_selected_numeric_budgets, eventually_ge_atTop 1]
    with N hbudget hN
  intro ρ hρ hrow hcol
  have hE : Nat.log2 N ≤ 2 ^ errorIndex N :=
    (show Nat.log2 N ≤ populationLog N by unfold populationLog; omega).trans hbudget.1
  exact badPhysicalPairingMass_le_profile hN hE hbudget.2.1 le_rfl ρ hρ hrow hcol

/-- A single population cutoff works for every original-label pairing.
The profile index and every numerical budget are selected internally. -/
theorem selected_bad_mass_uniform_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ∀ ρ : ℕ → ℕ → ℝ,
      (∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 ≤ ρ n m) →
      (∀ n ∈ Icc 1 N, (∑ m ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ)) →
      (∀ m ∈ Icc 1 N, (∑ n ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ)) →
      selectedBadMass N ρ < ε := by
  obtain ⟨l0, hcutoff⟩ := badPhysicalPairingMass_uniform_eventually_lt hε
  have hlarge : ∀ᶠ N : ℕ in atTop, l0 ≤ errorIndex N :=
    errorIndex_tendsto.eventually (eventually_ge_atTop l0)
  have hevent : ∀ᶠ N : ℕ in atTop, ∀ ρ : ℕ → ℕ → ℝ,
      (∀ n ∈ Icc 1 N, ∀ m ∈ Icc 1 N, 0 ≤ ρ n m) →
      (∀ n ∈ Icc 1 N, (∑ m ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ)) →
      (∀ m ∈ Icc 1 N, (∑ n ∈ Icc 1 N, ρ n m) ≤ 1 / (N : ℝ)) →
      selectedBadMass N ρ < ε := by
    filter_upwards [eventually_selected_numeric_budgets, hlarge, eventually_ge_atTop 1]
      with N hbudget hl hN
    intro ρ hρ hrow hcol
    have hE : Nat.log2 N ≤ 2 ^ errorIndex N :=
      (show Nat.log2 N ≤ populationLog N by unfold populationLog; omega).trans hbudget.1
    exact hcutoff (errorIndex N) hl N (Nat.log2 N)
      (numericT (errorIndex N) (populationLog N)) (numericH (errorIndex N))
      hN hE hbudget.2.1 le_rfl ρ hρ hrow hcol
  exact eventually_atTop.mp hevent

/-- The actual pre-cut complete-gap prefix furnished at the internally
selected numeric parameters. It is sourcewise, not a paired script cut. -/
def SelectedWordPrefix (N u : ℕ) (w : List ℕ) : Prop :=
  let l := errorIndex N
  let B := numericB l
  let H := numericH l
  let T := numericT l (populationLog N)
  let S := numericS l
  ∃ K : ℕ, ∃ p : List ℕ, ∃ a : ℕ, ∃ q : List ℕ, ∃ y : ℕ,
    0 < K ∧ K ≤ T ∧
    GlobalBand u (K + (H - B - 1)) ((B : ℝ) / 200) ∧
    w = p ++ a :: q ∧ AffineWord p u y ∧
    K - B ≤ p.sum ∧ p.sum < K ∧ a ≤ B ∧ 53 < y ∧
    (S : ℝ) ≤ (rawSlope u p.sum : ℝ) * N ∧
    (rawSlope u p.sum : ℝ) * N < (2 : ℝ) ^ B * S ∧
    (y : ℝ) ≤ (rawSlope u p.sum : ℝ) * N +
      (2 : ℝ) ^ B * ((T + (H - B - 1) : ℕ) + 1)

/-- For every sufficiently large actual population, all good original
labels and all their positive initial dyadic cores have genuine prefixes
of their complete words to 13 or 53, with no caller-supplied budget. -/
theorem eventually_selected_word_prefixes :
    ∀ᶠ N : ℕ in atTop, ∀ x u e z : ℕ, ∀ w : List ℕ,
      x ∈ Icc 1 N → x ∉ selectedBadSources N →
      x = 2 ^ e * u → 0 < u →
      AffineWord w u z → (∀ a ∈ w, 0 < a) → z ≤ 53 → SelectedWordPrefix N u w := by
  filter_upwards [eventually_selected_numeric_budgets, eventually_ge_atTop 1]
    with N hbudget hN
  intro x u e z w hx hgood hrep hu hw hpos hz
  obtain ⟨hE, hT, hH, hS1, hSN, hres, hroot⟩ := hbudget
  have hB : 3 ≤ numericB (errorIndex N) := by
    have h7 := (log_parameter_window N).1
    unfold numericB
    omega
  apply physical_word_good_prefix_all_lifts hx hgood hrep hu
    (by unfold numericKappa; positivity) hw hpos hz (populationLog_bracket hN).2
    le_rfl hB hH
  · exact_mod_cast hS1
  · exact_mod_cast hSN
  · exact_mod_cast hres
  · exact_mod_cast hroot

end CollatzConjecture.HV06GoodCut
