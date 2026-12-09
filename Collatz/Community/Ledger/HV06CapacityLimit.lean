import Mathlib
import Collatz.Community.Ledger.HV06WitnessDecay
import Collatz.Community.Ledger.HV06PairedCuts
import Collatz.Community.Ledger.HV06SparseBandLocalization

/-!
# HV06: the full physical capacity limit for every real C

`HV06PhysicalCapacity.fullWordCapacity K N` is the supremum of the total
mass of nonnegative pairings on ORIGINAL source labels in [1,N], with
BOTH marginal caps 1/N. Its edges use complete first-hit odd-core words
to 13 and 53 and ordinary insertion/deletion/substitution distance <= K.

Main endpoint: `HV06CapacityLimit.capacity_loglog_tendsto_zero` proves
E_N(ceil(C log log N)) -> 0 for every real C, assuming only the explicitly
stated `HV06Subspace.RationalSubspaceInput`. That outside theorem has not
been formalized here. There are no supplied eventual-feasibility, local
witness, marginal-restoration, or desired-limit hypotheses.

The following internal sections consolidate the already coordinated,
locally checked ladder, selected-profile and physical-restoration code.
They are inline in this single final module, not separate publications.
Credit: accepted paired-cut, full-prefix localization, frame and global
witness modules and the paired-ladder author's frozen inline proof.

Connection to Collatz: no known chain from this fixed-13/53 limit alone
to a central obligation. MovingRootLift, PhysicalNewMass and
UniformGainAssembly toward LastExit.exists_smallExitWeight, and hence
noDivergentOrbit, remain unproved. Neither central obligation is closed.
-/


/-!
# HV06: actual geometric crossing ladders of the paired cut

Supporting continuation of the existing HV06/Last Exit investigation.
The accepted common-cut theorem supplies a literal stopped script. This
module derives its actual residual identities, all-column slack, global
count band, gap caps and a geometric ladder with genuine first crossings.
The bottom scale is selected from the actual population and proved to
dominate every fixed polynomial. No supplied ladder or eventual numeric
feasibility is assumed by the final constructor.

This does not prove the full fixed-root capacity limit or either central
Collatz obligation. The other authors retain sparse-band localization,
Subspace exclusion, error-budget feasibility and final capacity assembly.
No new route or native task is created; the existing parent is unchanged.
-/

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

/-! Component: GeometricLevels -/

/-! # A geometric ladder through a superpolynomial bottom scale

The lower endpoint is derived from the accepted logarithmic parameter window.
Polynomial domination uses the proved exponential-versus-polynomial limit at
the actual half-index; no eventual numerical feasibility is an input.
-/

namespace CollatzConjecture.HV06PairedLadder

open Filter HV06GoodCut
open scoped Topology

def selectedBands (ell : ℕ) : ℕ := ell / 2

noncomputable def levels (L i : ℕ) : ℝ := (L : ℝ) / (2 : ℝ) ^ i

@[simp] theorem levels_zero (L : ℕ) : levels L 0 = L := by simp [levels]

theorem levels_half (L i : ℕ) : levels L (i + 1) = levels L i / 2 := by
  unfold levels
  rw [pow_succ, div_mul_eq_div_div]

theorem levels_pos {L : ℕ} (hL : 0 < L) (i : ℕ) : 0 < levels L i := by
  unfold levels
  positivity

theorem levels_antitone (L : ℕ) : Antitone (levels L) := by
  intro i j hij
  exact div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ L)
    (by positivity : (0 : ℝ) < 2 ^ i)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij)

theorem levels_le_initial (L i : ℕ) : levels L i ≤ L := by
  simpa only [levels_zero] using levels_antitone L (Nat.zero_le i)

theorem levels_ge_bottom {ell L i : ℕ} (hi : i ≤ selectedBands ell) :
    levels L (selectedBands ell) ≤ levels L i := levels_antitone L hi

/-- The explicit power lower bound needs the large-index gate: truncated
natural subtraction would otherwise make it false at small indices. -/
theorem levels_lower_of_log_window {ell L i : ℕ}
    (hell : 16 ≤ ell) (hL : 2 ^ (ell - 7) ≤ L) (hi : i ≤ selectedBands ell) :
    (2 : ℝ) ^ (selectedBands ell - 8) ≤ levels L i := by
  have hexp : selectedBands ell - 8 + i ≤ ell - 7 := by
    unfold selectedBands at *
    omega
  have hprod : (2 : ℕ) ^ (selectedBands ell - 8) * 2 ^ i ≤ L := by
    calc
      _ = 2 ^ (selectedBands ell - 8 + i) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (ell - 7) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ L := hL
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ i)).mpr
  exact_mod_cast hprod

theorem bottom_lower_of_log_window {ell L : ℕ}
    (hell : 16 ≤ ell) (hL : 2 ^ (ell - 7) ≤ L) :
    (2 : ℝ) ^ (selectedBands ell - 8) ≤ levels L (selectedBands ell) :=
  levels_lower_of_log_window hell hL le_rfl

theorem selectedBands_edit_budget (ell c : ℕ) (hell : 2 ≤ ell) :
    c * ell ≤ 4 * c * selectedBands ell := by
  have hfour : ell ≤ 4 * selectedBands ell := by
    unfold selectedBands
    omega
  calc
    _ ≤ c * (4 * selectedBands ell) := Nat.mul_le_mul_left c hfour
    _ = _ := by ring

theorem selectedBands_tendsto_atTop : Tendsto selectedBands atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨2 * b, ?_⟩
  intro ell hell
  unfold selectedBands
  exact (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mpr (by omega)

/-- A finite natural-arithmetic kernel for the half-index domination. -/
theorem polynomial_le_bottom_of_dominance {ell L C k : ℕ}
    (hell : 14 ≤ ell) (hL : 2 ^ (ell - 7) ≤ L)
    (hdom : 128 * C * 3 ^ k * selectedBands ell ^ k ≤ 2 ^ selectedBands ell) :
    (C : ℝ) * (ell : ℝ) ^ k ≤ levels L (selectedBands ell) := by
  let q := selectedBands ell
  have hq : ell ≤ 3 * q := by dsimp [q, selectedBands]; omega
  have htwoq : 2 * q ≤ ell := by dsimp [q, selectedBands]; omega
  have hpoly : 128 * (C * ell ^ k) ≤ 2 ^ q := by
    calc
      _ ≤ 128 * (C * (3 * q) ^ k) :=
        Nat.mul_le_mul_left 128 (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hq k))
      _ = 128 * C * 3 ^ k * q ^ k := by rw [mul_pow]; ring
      _ ≤ _ := hdom
  have hwindow : (2 : ℕ) ^ ell ≤ 128 * L := by
    have hpow : (2 : ℕ) ^ ell = 128 * 2 ^ (ell - 7) := by
      rw [show ell = (ell - 7) + 7 by omega, pow_add]
      norm_num
      ring
    rw [hpow]
    exact Nat.mul_le_mul_left 128 hL
  have hbig : 128 * ((C * ell ^ k) * 2 ^ q) ≤ 128 * L := by
    calc
      _ = (128 * (C * ell ^ k)) * 2 ^ q := by ring
      _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ hpoly
      _ = 2 ^ (2 * q) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by decide) htwoq
      _ ≤ _ := hwindow
  have hprod : (C * ell ^ k) * 2 ^ q ≤ L := by omega
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ selectedBands ell)).mpr
  exact_mod_cast hprod

/-- Uniformly over every `L` in the accepted lower parameter window, the
bottom level eventually dominates any fixed natural polynomial. -/
theorem eventually_bottom_ge_nat_polynomial (C k : ℕ) :
    ∀ᶠ ell : ℕ in atTop, ∀ L : ℕ, 2 ^ (ell - 7) ≤ L →
      (C : ℝ) * (ell : ℝ) ^ k ≤ levels L (selectedBands ell) := by
  have hdom := selectedBands_tendsto_atTop.eventually
    (eventually_mul_pow_le_two_pow (128 * C * 3 ^ k) k)
  filter_upwards [eventually_ge_atTop 14, hdom] with ell hell hdom
  intro L hL
  exact polynomial_le_bottom_of_dominance hell hL hdom

/-- Real coefficients, including negative ones, are covered without an
additional sign hypothesis by increasing the coefficient to its natural ceil. -/
theorem eventually_bottom_ge_polynomial (C : ℝ) (k : ℕ) :
    ∀ᶠ ell : ℕ in atTop, ∀ L : ℕ, 2 ^ (ell - 7) ≤ L →
      C * (ell : ℝ) ^ k ≤ levels L (selectedBands ell) := by
  filter_upwards [eventually_bottom_ge_nat_polynomial (Nat.ceil C) k] with ell hdom
  intro L hL
  exact (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)).trans (hdom L hL)

theorem eventually_bottom_ge_quartic :
    ∀ᶠ ell : ℕ in atTop, ∀ L : ℕ, 2 ^ (ell - 7) ≤ L →
      2 * (ell : ℝ) ^ 4 ≤ levels L (selectedBands ell) :=
  eventually_bottom_ge_polynomial 2 4

theorem minimal_bottom_tendsto_atTop :
    Tendsto (fun ell : ℕ => levels (2 ^ (ell - 7)) (selectedBands ell)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_bottom_ge_polynomial b 0] with ell h
  simpa only [pow_zero, mul_one] using h (2 ^ (ell - 7)) le_rfl

/-- The actual population-dependent half-index ladder inherits every
polynomial lower bound from the proved logarithmic parameter window. -/
theorem eventually_selected_bottom_ge_polynomial (C : ℝ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * (errorIndex N : ℝ) ^ k ≤
      levels (populationLog N) (selectedBands (errorIndex N)) := by
  have hdom := errorIndex_tendsto.eventually (eventually_bottom_ge_polynomial C k)
  filter_upwards [hdom] with N h
  exact h (populationLog N) (log_parameter_window N).2.1

theorem selected_bottom_tendsto_atTop :
    Tendsto (fun N : ℕ => levels (populationLog N) (selectedBands (errorIndex N)))
      atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_selected_bottom_ge_polynomial b 0] with N h
  simpa only [pow_zero, mul_one] using h

/-- A fixed explicit lower scale shared by every level of the retained
ladder. Its growth is proved independently of the chosen population `L`. -/
noncomputable def bandFloor (ell : ℕ) : ℝ :=
  (2 : ℝ) ^ (selectedBands ell - 8)

theorem bandFloor_le_levels_of_log_window {ell L i : ℕ}
    (hell : 16 ≤ ell) (hL : 2 ^ (ell - 7) ≤ L) (hi : i ≤ selectedBands ell) :
    bandFloor ell ≤ levels L i := levels_lower_of_log_window hell hL hi

theorem polynomial_le_bandFloor_of_dominance {ell C k : ℕ}
    (hell : 16 ≤ ell)
    (hdom : 256 * C * 3 ^ k * selectedBands ell ^ k ≤ 2 ^ selectedBands ell) :
    (C : ℝ) * (ell : ℝ) ^ k ≤ bandFloor ell := by
  let q := selectedBands ell
  have hq : ell ≤ 3 * q := by dsimp [q, selectedBands]; omega
  have hq8 : 8 ≤ q := by dsimp [q, selectedBands]; omega
  have hpoly : 256 * (C * ell ^ k) ≤ 2 ^ q := by
    calc
      _ ≤ 256 * (C * (3 * q) ^ k) :=
        Nat.mul_le_mul_left 256 (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hq k))
      _ = 256 * C * 3 ^ k * q ^ k := by rw [mul_pow]; ring
      _ ≤ _ := hdom
  have hpower : (2 : ℕ) ^ q = 256 * 2 ^ (q - 8) := by
    rw [show q = (q - 8) + 8 by omega, pow_add]
    norm_num
    ring
  rw [hpower] at hpoly
  have hnat : C * ell ^ k ≤ 2 ^ (q - 8) := by omega
  change (C : ℝ) * (ell : ℝ) ^ k ≤ (2 : ℝ) ^ (q - 8)
  exact_mod_cast hnat

theorem eventually_bandFloor_ge_nat_polynomial (C k : ℕ) :
    ∀ᶠ ell : ℕ in atTop, (C : ℝ) * (ell : ℝ) ^ k ≤ bandFloor ell := by
  have hdom := selectedBands_tendsto_atTop.eventually
    (eventually_mul_pow_le_two_pow (256 * C * 3 ^ k) k)
  filter_upwards [eventually_ge_atTop 16, hdom] with ell hell hdom
  exact polynomial_le_bandFloor_of_dominance hell hdom

theorem eventually_bandFloor_ge_polynomial (C : ℝ) (k : ℕ) :
    ∀ᶠ ell : ℕ in atTop, C * (ell : ℝ) ^ k ≤ bandFloor ell := by
  filter_upwards [eventually_bandFloor_ge_nat_polynomial (Nat.ceil C) k] with ell hdom
  exact (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)).trans hdom

theorem bandFloor_tendsto_atTop : Tendsto bandFloor atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_bandFloor_ge_polynomial b 0] with ell h
  simpa only [pow_zero, mul_one] using h

theorem eventually_selected_bandFloor_ge_polynomial (C : ℝ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * (errorIndex N : ℝ) ^ k ≤ bandFloor (errorIndex N) :=
  errorIndex_tendsto.eventually (eventually_bandFloor_ge_polynomial C k)

theorem selected_bandFloor_tendsto_atTop :
    Tendsto (fun N : ℕ => bandFloor (errorIndex N)) atTop atTop :=
  bandFloor_tendsto_atTop.comp errorIndex_tendsto

end CollatzConjecture.HV06PairedLadder

/-! Component: ResidualSlopes -/

/-! # Actual residual heights and the slack of the synchronized paired cut

The residual is the binary logarithm of the actual coefficient population,
up to the chosen logarithmic population scale. This yields terminal residual
control directly from the accepted population upper bound, without an
additive physical-height error.
-/

namespace CollatzConjecture.HV06PairedLadder

open HV06GoodCut HV06PairedCut HV06ScriptColumns ForwardWordScripts

def rightResidual (cols : List Column) (L α : ℝ) (i : ℕ) : ℝ :=
  L - (rightClock cols i : ℝ) + α * (rightOdds cols i : ℝ)

/-- The binary logarithm of the actual shortcut coefficient has its exact
clock/odd-input expression. -/
theorem logb_two_rawSlope (u t : ℕ) :
    Real.logb 2 (rawSlope u t : ℝ) =
      Real.logb 2 3 * (shortcutOddCount t u : ℝ) - (t : ℝ) := by
  rw [rawSlope_eq]
  push_cast
  rw [Real.logb_div (by positivity : (3 : ℝ) ^ shortcutOddCount t u ≠ 0)
      (by positivity : (2 : ℝ) ^ t ≠ 0),
    Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

theorem left_residual_eq_logb {w v : List ℕ} {u z : ℕ}
    (s : EditScript w v) (hw : AffineWord w u z)
    (hpositive : ∀ a ∈ w, 0 < a) (L : ℝ) (i : ℕ) :
    residual (columns s) L (Real.logb 2 3) i =
      L + Real.logb 2 (rawSlope u (leftClock (columns s) i) : ℝ) := by
  rw [logb_two_rawSlope, actual_left_odd_count s hw hpositive i]
  unfold HV06ScriptColumns.residual
  ring

theorem right_residual_eq_logb {w v : List ℕ} {u z : ℕ}
    (s : EditScript w v) (hv : AffineWord v u z)
    (hpositive : ∀ a ∈ v, 0 < a) (L : ℝ) (i : ℕ) :
    rightResidual (columns s) L (Real.logb 2 3) i =
      L + Real.logb 2 (rawSlope u (rightClock (columns s) i) : ℝ) := by
  rw [logb_two_rawSlope, actual_right_odd_count s hv hpositive i]
  unfold rightResidual
  ring

/-- The `+3` includes the one unit of slack in the lower population
bracket `2^(L-1) ≤ N`, in addition to the threshold exponent `H+2`. -/
theorem log_population_residual_lt {u t N L H E : ℕ}
    (hL : 1 ≤ L) (hN : (2 : ℕ) ^ (L - 1) ≤ N)
    (hpopulation : (rawSlope u t : ℝ) * (N : ℝ) < (2 : ℝ) ^ (H + 2) * 2 ^ E) :
    (L : ℝ) + Real.logb 2 (rawSlope u t : ℝ) < ((H + 3 + E : ℕ) : ℝ) := by
  have hbase : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hNpos : 0 < N := (Nat.pow_pos (by decide : 0 < 2)).trans_le hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hscale : (0 : ℝ) < (rawSlope u t : ℝ) := by exact_mod_cast rawSlope_pos u t
  have hNreal : (2 : ℝ) ^ (L - 1) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 2 ^ (L - 1)) hNreal
  simp only [Real.logb_pow, hbase, mul_one] at hlogN
  rw [Nat.cast_sub hL, Nat.cast_one] at hlogN
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (mul_pos hscale hNR) hpopulation
  rw [Real.logb_mul hscale.ne' hNR.ne',
    Real.logb_mul (by positivity : (2 : ℝ) ^ (H + 2) ≠ 0)
      (by positivity : (2 : ℝ) ^ E ≠ 0)] at hlog
  simp only [Real.logb_pow, hbase, mul_one, Nat.cast_add, Nat.cast_ofNat] at hlog ⊢
  linarith only [hlog, hlogN]

variable {w v : List ℕ} {s : EditScript w v}
  {N u u' B J T Q : ℕ} {S : ℝ}

/-- The terminal residuals of the literal common-column prefix are small
on both rails. The original full positive words identify the actual counts. -/
theorem terminal_residuals_lt
    (cp : SynchronizedPrefix s N u u' B J T Q S)
    (hw : AffineWord w u 13) (hv : AffineWord v u' 53)
    (hwp : ∀ a ∈ w, 0 < a) (hvp : ∀ a ∈ v, 0 < a)
    {L H : ℕ} (hL : 1 ≤ L) (hN : (2 : ℕ) ^ (L - 1) ≤ N)
    (hS : S = (2 : ℝ) ^ (H + 2)) :
    residual (columns s) (L : ℝ) (Real.logb 2 3) cp.column <
        ((H + 3 + B + J * (B + 2) : ℕ) : ℝ) ∧
      rightResidual (columns s) (L : ℝ) (Real.logb 2 3) cp.column <
        ((H + 3 + B + J * (B + 2) : ℕ) : ℝ) := by
  have heq : S * 2 ^ (B + J * (B + 2)) =
      (2 : ℝ) ^ (H + 2) * 2 ^ (B + J * (B + 2)) :=
    congrArg (fun x : ℝ => x * 2 ^ (B + J * (B + 2))) hS
  have hleft := cp.left_population.2.trans_eq heq
  have hright := cp.right_population.2.trans_eq heq
  have hleftLog := log_population_residual_lt hL hN hleft
  have hrightLog := log_population_residual_lt hL hN hright
  rw [← left_residual_eq_logb s hw hwp (L : ℝ) cp.column] at hleftLog
  rw [← right_residual_eq_logb s hv hvp (L : ℝ) cp.column] at hrightLog
  exact ⟨by simpa only [Nat.add_assoc] using hleftLog,
    by simpa only [Nat.add_assoc] using hrightLog⟩

/-- At every retained alignment prefix, the actual bilateral coefficient
ratio gives additive residual slack `J*(B+2)` on both rails. -/
theorem all_prefix_residual_slack
    (cp : SynchronizedPrefix s N u u' B J T Q S)
    (hw : AffineWord w u 13) (hv : AffineWord v u' 53)
    (hwp : ∀ a ∈ w, 0 < a) (hvp : ∀ a ∈ v, 0 < a)
    (L : ℝ) {i : ℕ} (hi : i ≤ cp.column) :
    residual (columns s) L (Real.logb 2 3) i ≤
        rightResidual (columns s) L (Real.logb 2 3) i + ((J * (B + 2) : ℕ) : ℝ) ∧
      rightResidual (columns s) L (Real.logb 2 3) i ≤
        residual (columns s) L (Real.logb 2 3) i + ((J * (B + 2) : ℕ) : ℝ) := by
  obtain ⟨hleft, hright⟩ := cp.all_prefix_actual_slope_ratios hw hv hwp hvp hi
  have hposL : (0 : ℝ) < (rawSlope u (leftClock (columns s) i) : ℝ) := by
    exact_mod_cast rawSlope_pos u (leftClock (columns s) i)
  have hposR : (0 : ℝ) < (rawSlope u' (rightClock (columns s) i) : ℝ) := by
    exact_mod_cast rawSlope_pos u' (rightClock (columns s) i)
  have hlogL := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hposL hleft
  have hlogR := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hposR hright
  rw [Real.logb_mul (by positivity : (2 : ℝ) ^ (J * (B + 2)) ≠ 0) hposR.ne'] at hlogL
  rw [Real.logb_mul (by positivity : (2 : ℝ) ^ (J * (B + 2)) ≠ 0) hposL.ne'] at hlogR
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one] at hlogL hlogR
  rw [left_residual_eq_logb s hw hwp L i, right_residual_eq_logb s hv hvp L i]
  constructor <;> linarith only [hlogL, hlogR]

theorem all_prefix_residual_abs_slack
    (cp : SynchronizedPrefix s N u u' B J T Q S)
    (hw : AffineWord w u 13) (hv : AffineWord v u' 53)
    (hwp : ∀ a ∈ w, 0 < a) (hvp : ∀ a ∈ v, 0 < a)
    (L : ℝ) {i : ℕ} (hi : i ≤ cp.column) :
    |residual (columns s) L (Real.logb 2 3) i -
        rightResidual (columns s) L (Real.logb 2 3) i| ≤ ((J * (B + 2) : ℕ) : ℝ) := by
  obtain ⟨hleft, hright⟩ := all_prefix_residual_slack cp hw hv hwp hvp L hi
  exact abs_le.mpr ⟨by linarith only [hright], by linarith only [hleft]⟩

end CollatzConjecture.HV06PairedLadder

/-! Component: StoppedColumns -/

namespace CollatzConjecture.HV06PairedLadder

open HV06GoodCut HV06ScriptColumns HV06PairedCut ForwardWordScripts

variable {w v : List ℕ} {s : EditScript w v}
  {N u u' B J T P : ℕ} {S : ℝ}

/-- Every profile of the literal stopped script is the original profile
at the same column, clamped only after the retained end. -/
theorem cut_prefixes
    (c : SynchronizedPrefix s N u u' B J T P S) (i : ℕ) :
    leftPrefix (columns c.cutScript) i = leftPrefix (columns s) (min i c.column) ∧
      rightPrefix (columns c.cutScript) i = rightPrefix (columns s) (min i c.column) := by
  rw [c.prefix_columns]
  simp [leftPrefix, rightPrefix, List.take_take]

theorem cut_profiles
    (c : SynchronizedPrefix s N u u' B J T P S) (i : ℕ) :
    leftClock (columns c.cutScript) i = leftClock (columns s) (min i c.column) ∧
      rightClock (columns c.cutScript) i = rightClock (columns s) (min i c.column) ∧
      leftOdds (columns c.cutScript) i = leftOdds (columns s) (min i c.column) ∧
      rightOdds (columns c.cutScript) i = rightOdds (columns s) (min i c.column) := by
  obtain ⟨hl, hr⟩ := cut_prefixes c i
  exact ⟨congrArg List.sum hl, congrArg List.sum hr,
    congrArg List.length hl, congrArg List.length hr⟩

theorem cut_length
    (c : SynchronizedPrefix s N u u' B J T P S) :
    (columns c.cutScript).length = c.column := by
  rw [c.prefix_columns, List.length_take, Nat.min_eq_left c.column_lt.le]

/-- The old sourcewise trajectory band supplies the global column band
of the same stopped script used by the sparse-band consumer. -/
theorem cut_global_band
    (c : SynchronizedPrefix s N u u' B J T P S) :
    GlobalColumnBand (columns c.cutScript) ((B : ℝ) / 200) := by
  apply globalBand_of_trajectory c.cutScript c.left_affine c.left_positive
  exact c.cut_bands.1

/-- Both clocks of every literal stopped column, including the empty
columns after its end, have the derived original cap. -/
theorem cut_column_caps
    (c : SynchronizedPrefix s N u u' B J T P S) (i : ℕ) :
    ((columnAt (columns c.cutScript) i).leftClock : ℝ) ≤ B ∧
      ((columnAt (columns c.cutScript) i).rightClock : ℝ) ≤ B := by
  apply columnAt_gap_cap c.cutScript (by positivity)
  · intro a ha
    exact_mod_cast c.retained_gap_caps.1 a ha
  · intro a ha
    exact_mod_cast c.retained_gap_caps.2 a ha

theorem cut_residual_eq
    (c : SynchronizedPrefix s N u u' B J T P S) (L α : ℝ) (i : ℕ) :
    residual (columns c.cutScript) L α i =
      residual (columns s) L α (min i c.column) := by
  obtain ⟨hl, _, ho, _⟩ := cut_profiles c i
  simp only [HV06ScriptColumns.residual, hl, ho]

end CollatzConjecture.HV06PairedLadder

/-! Component: SelectedLadders -/

namespace CollatzConjecture.HV06PairedLadder

open Filter HV06GoodCut HV06ScriptColumns HV06PairedCut ForwardWordScripts

/-- All first-crossing and literal-script inputs to the existing finite
sparse-band theorem, with no supplied crossing schedule. -/
structure LadderInputs {w v : List ℕ} (s : EditScript w v)
    (L α G D bmin Λ : ℝ) (q Q : ℕ) (b : ℕ → ℝ) : Prop where
  bands_positive : 0 < q
  cost : s.cost ≤ q * Q
  half : ∀ i < q, b (i + 1) = b i / 2
  initial : ∀ i ≤ q, b i ≤ L
  floor : ∀ i ≤ q, bmin ≤ b i
  global_band : GlobalColumnBand (columns s) D
  gaps : ∀ n, ((columnAt (columns s) n).leftClock : ℝ) ≤ G ∧
    ((columnAt (columns s) n).rightClock : ℝ) ≤ G
  terminal : ∀ i ≤ q, residual (columns s) L α (columns s).length ≤ b i
  crossings : ∀ i ≤ q, ∃ n ≤ (columns s).length,
    (∀ j < n, b i < residual (columns s) L α j) ∧
      residual (columns s) L α n ≤ b i
  residual_slack : ∀ n,
    residual (columns s) L α n ≤ rightResidual (columns s) L α n + Λ ∧
      rightResidual (columns s) L α n ≤ residual (columns s) L α n + Λ

/-- A terminal crossing produces the actual first crossing inside the
finite script, even when the residual increases at some columns. -/
theorem first_crossing_before_end (r : ℕ → ℝ) {a : ℝ} {m : ℕ}
    (hend : r m ≤ a) :
    ∃ n ≤ m, (∀ j < n, a < r j) ∧ r n ≤ a := by
  classical
  have hex : ∃ n, r n ≤ a := ⟨m, hend⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hend, ?_, Nat.find_spec hex⟩
  intro j hj
  exact lt_of_not_ge (Nat.find_min hex hj)

theorem terminal_polynomial_bound {ell J c : ℕ} (hell : 1 ≤ ell) (hJ : J ≤ c * ell) :
    numericH ell + 3 + numericB ell + J * (numericB ell + 2) ≤
      (50011 + 50002 * c) * ell ^ 3 := by
  have h12 : ell ≤ ell ^ 2 := by nlinarith
  have h23 : ell ^ 2 ≤ ell ^ 3 := by
    have hh := Nat.mul_le_mul_right ell h12
    nlinarith only [hh]
  have h13 : ell ≤ ell ^ 3 := h12.trans h23
  have h1 : 1 ≤ ell ^ 3 := Nat.one_le_pow _ _ hell
  have hc13 := Nat.mul_le_mul_left c h13
  have hc23 := Nat.mul_le_mul_left c h23
  have hcost := Nat.mul_le_mul_right (numericB ell + 2) hJ
  unfold numericH numericB at *
  nlinarith only [h1, h13, h23, hc13, hc23, hcost]

variable {w v : List ℕ} {s : EditScript w v}
  {N u u' B J T P : ℕ} {S : ℝ}

theorem cut_right_residual_eq
    (cp : SynchronizedPrefix s N u u' B J T P S) (L α : ℝ) (i : ℕ) :
    rightResidual (columns cp.cutScript) L α i =
      rightResidual (columns s) L α (min i cp.column) := by
  obtain ⟨_, hr, _, ho⟩ := cut_profiles cp i
  simp only [rightResidual, hr, ho]

/-- The common stopped script inherits the bilateral residual slack at
every column, including constant profiles beyond its actual end. -/
theorem cut_all_residual_slack
    (cp : SynchronizedPrefix s N u u' B J T P S)
    (hw : AffineWord w u 13) (hv : AffineWord v u' 53)
    (hwp : ∀ a ∈ w, 0 < a) (hvp : ∀ a ∈ v, 0 < a) (L : ℝ) :
    ∀ i, residual (columns cp.cutScript) L (Real.logb 2 3) i ≤
        rightResidual (columns cp.cutScript) L (Real.logb 2 3) i + (J * (B + 2) : ℕ) ∧
      rightResidual (columns cp.cutScript) L (Real.logb 2 3) i ≤
        residual (columns cp.cutScript) L (Real.logb 2 3) i + (J * (B + 2) : ℕ) := by
  intro i
  rw [cut_residual_eq cp, cut_right_residual_eq cp]
  exact all_prefix_residual_slack cp hw hv hwp hvp L (Nat.min_le_right _ _)

/-- All sufficiently large actual populations supply the complete
selected geometric ladder on each actual paired cut. No ladder, terminal
crossing or eventual numerical feasibility is a premise. -/
theorem eventually_selected_ladder_inputs (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ w v : List ℕ, ∀ (s : EditScript w v), ∀ u u' J : ℕ,
      J ≤ c * errorIndex N →
      ∀ cp : SynchronizedPrefix s N u u' (numericB (errorIndex N)) J
        (numericT (errorIndex N) (populationLog N))
        (numericH (errorIndex N) - numericB (errorIndex N) - 1)
        (numericS (errorIndex N) : ℝ),
      AffineWord w u 13 → AffineWord v u' 53 →
      (∀ a ∈ w, 0 < a) → (∀ a ∈ v, 0 < a) →
      LadderInputs cp.cutScript (populationLog N : ℝ) (Real.logb 2 3)
        (numericB (errorIndex N) : ℝ) ((numericB (errorIndex N) : ℝ) / 200)
        (bandFloor (errorIndex N)) (J * (numericB (errorIndex N) + 2) : ℕ)
        (selectedBands (errorIndex N)) (4 * c) (levels (populationLog N)) := by
  have hdom := eventually_selected_bandFloor_ge_polynomial (50011 + 50002 * c : ℕ) 3
  have hlarge := errorIndex_tendsto.eventually (eventually_ge_atTop 16)
  filter_upwards [hdom, hlarge, eventually_ge_atTop 1] with N hdom hell hN
  intro w v s u u' J hJ cp hw hv hwp hvp
  have hL : 1 ≤ populationLog N := by unfold populationLog; omega
  have hterm := terminal_residuals_lt cp hw hv hwp hvp hL
    (populationLog_bracket hN).1
    (show (numericS (errorIndex N) : ℝ) = (2 : ℝ) ^ (numericH (errorIndex N) + 2) by
      unfold numericS
      push_cast
      rfl)
  have hpoly : ((numericH (errorIndex N) + 3 + numericB (errorIndex N) +
      J * (numericB (errorIndex N) + 2) : ℕ) : ℝ) ≤ bandFloor (errorIndex N) := by
    have hp := terminal_polynomial_bound (by omega : 1 ≤ errorIndex N) hJ
    have hpR : ((numericH (errorIndex N) + 3 + numericB (errorIndex N) +
        J * (numericB (errorIndex N) + 2) : ℕ) : ℝ) ≤
        ((50011 + 50002 * c : ℕ) : ℝ) * (errorIndex N : ℝ) ^ 3 := by
      exact_mod_cast hp
    exact hpR.trans hdom
  have hfloor : ∀ i ≤ selectedBands (errorIndex N),
      bandFloor (errorIndex N) ≤ levels (populationLog N) i := by
    intro i hi
    exact levels_lower_of_log_window hell (log_parameter_window N).2.1 hi
  refine {
    bands_positive := by unfold selectedBands; omega
    cost := ?_
    half := fun i _ => levels_half _ i
    initial := fun i _ => levels_le_initial _ i
    floor := hfloor
    global_band := cut_global_band cp
    gaps := cut_column_caps cp
    terminal := ?_
    crossings := ?_
    residual_slack := cut_all_residual_slack cp hw hv hwp hvp _
  }
  · have hb := selectedBands_edit_budget (errorIndex N) c (by omega)
    have hc : c * errorIndex N ≤ selectedBands (errorIndex N) * (4 * c) := by
      nlinarith only [hb]
    exact cp.prefix_cost.trans (hJ.trans hc)
  · intro i hi
    rw [cut_length cp, cut_residual_eq cp, Nat.min_self]
    exact (hterm.1.trans_le hpoly).le.trans (hfloor i hi)
  · intro i hi
    apply first_crossing_before_end
    rw [cut_length cp, cut_residual_eq cp, Nat.min_self]
    exact (hterm.1.trans_le hpoly).le.trans (hfloor i hi)

end CollatzConjecture.HV06PairedLadder


/-!
# Actual-population profiles for the full HV06 witness-union estimate

Every scalar budget is derived from the accepted selected sourcewise-cut
parameters. The cutoff itself and the sparse-band adapter remain separate.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace CollatzConjecture.HV06WitnessProfiles

open HV06WitnessDecay HV06GoodCut Filter Finset
open scoped Topology

def exponentBudget : ℕ := 100004
def terminalSlack (c : ℕ) : ℕ := 100004*(c+1)
def heightBudget (n : ℕ) : ℕ := numericH n+2
def radiusBudget (n L : ℕ) : ℕ :=
  2^(numericB n)*(numericT n L+(numericH n-numericB n-1)+1)
def terminalBudget (c n : ℕ) : ℕ := 2^(heightBudget n+terminalSlack c*n^2)

theorem numericB_bound (n : ℕ) : numericB n ≤ 2^(n+16) := by
  calc
    _ ≤ 2^16*2^n := Nat.mul_le_mul (by norm_num : 50000≤2^16) n.lt_two_pow_self.le
    _ = _ := by rw [pow_add]; ring

theorem numericT_bound (n L : ℕ) (hn : 7≤n) (hL : L≤2^n) :
    numericT n L ≤ 2^(5*n) := by
  have hB := numericB_bound n
  have hL' : L≤2^(n+16) := hL.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hp : 1≤2^(n+16) := Nat.one_le_two_pow
  calc
    _ ≤ 30*2^(n+16) := by dsimp [numericT]; omega
    _ ≤ 64*2^(n+16) := by omega
    _ = 2^(n+22) := by rw [show n+22=(n+16)+6 by omega,pow_add]; norm_num; ring
    _ ≤ 2^(5*n) := Nat.pow_le_pow_right (by decide) (by omega)

theorem numericH_bound (n : ℕ) : numericH n ≤ 2^(3*n) := by
  calc
    _ ≤ (2^n)^3 := Nat.pow_le_pow_left n.lt_two_pow_self.succ_le 3
    _ = _ := by rw [← pow_mul]; congr 1; ring

theorem radiusBudget_bound (n L : ℕ) (hn : 7≤n) (hL : L≤2^n) :
    radiusBudget n L ≤ 2^(50007*n) := by
  have hT := numericT_bound n L hn hL
  have hH : numericH n≤2^(5*n) := (numericH_bound n).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hQ : numericH n-numericB n-1≤numericH n := by omega
  have hp : 1≤2^(5*n) := Nat.one_le_two_pow
  have hsum : numericT n L+(numericH n-numericB n-1)+1≤2^(7*n) := by
    calc
      _ ≤ 4*2^(5*n) := by omega
      _ = 2^(5*n+2) := by rw [pow_add]; norm_num; ring
      _ ≤ 2^(7*n) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2^(numericB n)*2^(7*n) := Nat.mul_le_mul_left _ hsum
    _ = _ := by rw [← pow_add]; dsimp [numericB]; congr 1; ring

theorem radiusBudget_pos (n L : ℕ) : 0<radiusBudget n L := by
  unfold radiusBudget
  positivity

/-- The actual paired-cut terminal power fits the common quadratic slack
used by the physical witness-union profile. -/
theorem terminal_exponent_bound (c n : ℕ) (hn : 1≤n) :
    1+numericB n+c*n*(numericB n+2)≤terminalSlack c*n^2 := by
  have hn2 : n≤n^2 := by nlinarith
  have h1 : 1≤n^2 := hn.trans hn2
  have hlin := Nat.mul_le_mul_left (50000+2*c) hn2
  have hc : 50002*c+50001≤terminalSlack c := by dsimp [terminalSlack]; omega
  calc
    _ = 50000*c*n^2+(50000+2*c)*n+1 := by dsimp [numericB]; ring
    _ ≤ (50002*c+50001)*n^2 := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_right (n^2) hc

theorem selected_population_log_bound (N : ℕ) : populationLog N≤2^(errorIndex N) :=
  (log_parameter_window N).2.2.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

/-- No eventual feasibility premise is supplied: this record exists for
EVERY original population. Actual cut existence is used later, separately. -/
noncomputable def selectedProfile (c N : ℕ) : Profile c exponentBudget (terminalSlack c) (errorIndex N) := by
  let n := errorIndex N
  let L := populationLog N
  have hn : 7≤n := (log_parameter_window N).1
  have hL : L≤2^n := selected_population_log_bound N
  have hT := numericT_bound n L hn hL
  have hB := numericB_bound n
  have hR := radiusBudget_bound n L hn hL
  refine {
    height := heightBudget n
    edits := c*n
    horizon := numericT n L
    gaps := numericB n
    lifts := Nat.log2 N
    terminal := terminalBudget c n
    radius := (radiusBudget n L:ℝ)
    scaleFloor := (numericS n:ℝ)
    bandError := (numericB n:ℝ)/200
    height_lower := ?_
    edits_le := le_rfl
    horizon_le := ?_
    gaps_le := ?_
    lifts_le := ?_
    radius_one := ?_
    radius_le := ?_
    error_nonneg := by positivity
    error_le := ?_
    terminal_le := le_rfl
    scale_floor := ?_
  }
  · calc
      n^3 ≤ (n+1)^3 := Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ heightBudget n := by dsimp [heightBudget,numericH]; omega
  · exact hT.trans (Nat.pow_le_pow_right (by decide) (by dsimp [exponentBudget]; omega))
  · exact hB.trans (Nat.pow_le_pow_right (by decide) (by dsimp [exponentBudget]; omega))
  · have hE : Nat.log2 N≤L := by dsimp [L,populationLog]; omega
    exact (hE.trans hL).trans (Nat.pow_le_pow_right (by decide) (by dsimp [exponentBudget]; omega))
  · exact_mod_cast (radiusBudget_pos n L).succ_le
  · exact_mod_cast hR.trans (Nat.pow_le_pow_right (by decide) (by dsimp [exponentBudget]; omega))
  · dsimp [numericB,exponentBudget]
    push_cast
    calc
      (50000:ℝ)*(n:ℝ)/200 = 250*(n:ℝ) := by ring
      _ ≤ 100004*(n:ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
  · simp only [numericS,heightBudget,Nat.cast_pow,Nat.cast_ofNat]
    rfl

theorem selected_radius_bound (c N : ℕ) :
    (2:ℝ)^(numericB (errorIndex N))*
      ((numericT (errorIndex N) (populationLog N)+(numericH (errorIndex N)-numericB (errorIndex N)-1)+1:ℕ):ℝ)=
      (selectedProfile c N).radius := by
  simp only [selectedProfile,radiusBudget,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem selected_terminal_bound (c N : ℕ) :
    2^(numericH (errorIndex N)+3+numericB (errorIndex N)+c*errorIndex N*(numericB (errorIndex N)+2))≤
      (selectedProfile c N).terminal := by
  change 2^_≤terminalBudget c (errorIndex N)
  apply Nat.pow_le_pow_right (by decide)
  have h := terminal_exponent_bound c (errorIndex N) (by have hh := (log_parameter_window N).1; omega)
  dsimp [terminalBudget,heightBudget]
  omega

/-- The original-population witness capacity tends to zero with all scalar
budgets selected here; the caller supplies no asymptotic profile premise. -/
theorem selected_witness_capacity_tendsto_zero (c : ℕ) :
    Tendsto (fun N=>witnessCapacity (selectedProfile c N) N) atTop (𝓝 0) :=
  capacity_tendsto_zero c exponentBudget (terminalSlack c) errorIndex
    (selectedProfile c) errorIndex_tendsto

theorem selected_pairing_uniform_cutoff (c : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ N0 : ℕ, ∀ N≥N0, ∀ ρ : Coupling N,
      WitnessSupported (selectedProfile c N) ρ → ρ.mass<ε := by
  have hn := errorIndex_tendsto.eventually_ge_atTop (profileThreshold c exponentBudget (terminalSlack c))
  have hN : ∀ᶠ N : ℕ in atTop,0<N := eventually_gt_atTop 0
  have hsmall : ∀ᶠ N : ℕ in atTop,(1/2:ℝ)^(errorIndex N)<ε :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)).comp errorIndex_tendsto).eventually (gt_mem_nhds hε))
  obtain ⟨N0,h0⟩ := Filter.eventually_atTop.mp (hn.and (hN.and hsmall))
  refine ⟨N0,?_⟩
  intro N hN0 ρ hρ
  obtain ⟨hindex,hpos,hsmall⟩ := h0 N hN0
  exact ((selectedProfile c N).coupling_mass_le hindex hpos ρ hρ).trans_lt hsmall

/-- The selected integer index dominates the literal natural double log;
this keeps the final HV06 edit scale exactly the roadmap's scale. -/
theorem loglog_le_errorIndex {N : ℕ} (hN : 2≤N) :
    Real.log (Real.log (N:ℝ))≤(errorIndex N:ℝ) := by
  let L := populationLog N
  let n := errorIndex N
  have hNpos : 0<N := by omega
  have hN1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hNpow : (N:ℝ)≤(2:ℝ)^L := by exact_mod_cast (populationLog_bracket hNpos).2
  have hLpow : (L:ℝ)≤(2:ℝ)^n := by exact_mod_cast selected_population_log_bound N
  have hLpos : (0:ℝ)<L := by
    exact_mod_cast (show 0<L by dsimp [L,populationLog]; omega)
  have hlog2 : Real.log 2≤1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hlogN : Real.log (N:ℝ)≤L := by
    calc
      _ ≤ Real.log ((2:ℝ)^L) := Real.log_le_log (by exact_mod_cast hNpos) hNpow
      _ = (L:ℝ)*Real.log 2 := by rw [Real.log_pow]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg L : (0:ℝ)≤L)]
  calc
    _ ≤ Real.log (L:ℝ) := Real.log_le_log (Real.log_pos hN1) hlogN
    _ ≤ Real.log ((2:ℝ)^n) := Real.log_le_log hLpos hLpow
    _ = (n:ℝ)*Real.log 2 := by rw [Real.log_pow]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg n : (0:ℝ)≤n)]

theorem loglog_edit_budget_le (C : ℝ) (hC : 0≤C) {N : ℕ} (hN : 2≤N) :
    ⌈C*Real.log (Real.log (N:ℝ))⌉₊≤(⌈C⌉₊+1)*errorIndex N := by
  apply Nat.ceil_le.mpr
  push_cast
  calc
    _ ≤ C*(errorIndex N:ℝ) := mul_le_mul_of_nonneg_left (loglog_le_errorIndex hN) hC
    _ ≤ (⌈C⌉₊:ℝ)*(errorIndex N:ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _)
    _ ≤ ((⌈C⌉₊:ℝ)+1)*(errorIndex N:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end CollatzConjecture.HV06WitnessProfiles


/-!
# The original physical full-word capacity in HV06

Both roots and the ordinary full first-hit edit distance are kept literal.
The mass decomposition preserves original labels and BOTH marginal caps.
This file supplies finite bookkeeping for the actual all-N assembly.
-/

set_option maxHeartbeats 2000000

namespace CollatzConjecture.HV06PhysicalCapacity

open HV06WitnessDecay HV06GlobalWitness HV06PhysicalWitness FirstHitOddWords Finset

/-- Removing an initial dyadic factor leaves an odd core because each
FirstHitWord has an odd source. Words are complete and stop at13/53. -/
def FullWordEdge (K x y : ℕ) : Prop :=
  ∃ e f u v : ℕ, ∃ w w' : List ℕ,
    x=2^e*u ∧ y=2^f*v ∧ FirstHitWord 13 u w ∧ FirstHitWord 53 v w' ∧
      ZeroCreditCounterexample.editDistance w w'≤K

def FullSupported {N : ℕ} (K : ℕ) (ρ : Coupling N) : Prop :=
  ∀ x∈Icc 1 N, ∀ y∈Icc 1 N, 0<ρ.weight x y → FullWordEdge K x y

noncomputable def fullWordCapacity (K N : ℕ) : ℝ :=
  sSup {m : ℝ | ∃ ρ : Coupling N, FullSupported K ρ ∧ m=ρ.mass}

theorem coupling_mass_le_one {N : ℕ} (ρ : Coupling N) : ρ.mass≤1 := by
  classical
  by_cases hN : N=0
  · subst N
    simp [Coupling.mass]
  · have hn : (N:ℝ)≠0 := by exact_mod_cast hN
    calc
      _ ≤ ∑ _x∈Icc 1 N,1/(N:ℝ) := Finset.sum_le_sum (fun x hx=>ρ.row x hx)
      _ = (N:ℝ)*(1/(N:ℝ)) := by simp [Nat.card_Icc,nsmul_eq_mul]
      _ = 1 := by field_simp

theorem zero_full_mass_mem (K N : ℕ) :
    (0:ℝ)∈{m : ℝ | ∃ ρ : Coupling N, FullSupported K ρ ∧ m=ρ.mass} := by
  refine ⟨Coupling.zero N,?_,?_⟩
  · intro x hx y hy hpos
    change (0:ℝ)<0 at hpos
    linarith
  · simp [Coupling.mass,Coupling.zero]

theorem full_mass_bdd (K N : ℕ) :
    BddAbove {m : ℝ | ∃ ρ : Coupling N, FullSupported K ρ ∧ m=ρ.mass} := by
  refine ⟨1,?_⟩
  rintro m ⟨ρ,_,rfl⟩
  exact coupling_mass_le_one ρ

theorem fullWordCapacity_bounds (K N : ℕ) :
    0≤fullWordCapacity K N ∧ fullWordCapacity K N≤1 := by
  refine ⟨le_csSup (full_mass_bdd K N) (zero_full_mass_mem K N),?_⟩
  apply csSup_le ⟨0,zero_full_mass_mem K N⟩
  rintro m ⟨ρ,_,rfl⟩
  exact coupling_mass_le_one ρ

theorem full_mass_le_capacity {K N : ℕ} (ρ : Coupling N) (hρ : FullSupported K ρ) :
    ρ.mass≤fullWordCapacity K N :=
  le_csSup (full_mass_bdd K N) ⟨ρ,hρ,rfl⟩

theorem FullWordEdge.mono {K K' x y : ℕ} (h : FullWordEdge K x y) (hK : K≤K') :
    FullWordEdge K' x y := by
  obtain ⟨e,f,u,v,w,w',hx,hy,hl,hr,hd⟩ := h
  exact ⟨e,f,u,v,w,w',hx,hy,hl,hr,hd.trans hK⟩

theorem fullWordCapacity_mono {K K' N : ℕ} (hK : K≤K') :
    fullWordCapacity K N≤fullWordCapacity K' N := by
  apply csSup_le ⟨0,zero_full_mass_mem K N⟩
  rintro m ⟨ρ,hρ,rfl⟩
  apply full_mass_le_capacity ρ
  intro x hx y hy hpos
  exact (hρ x hx y hy hpos).mono hK

noncomputable def restrictCoupling {N : ℕ} (ρ : Coupling N)
    (keep : ℕ→ℕ→Prop) : Coupling N := by
  classical
  exact {
    weight := fun x y=>if keep x y then ρ.weight x y else 0
    nonneg := by
      intro x hx y hy
      split_ifs
      · exact ρ.nonneg x hx y hy
      · norm_num
    row := by
      intro x hx
      apply le_trans _ (ρ.row x hx)
      apply Finset.sum_le_sum
      intro y hy
      split_ifs
      · exact le_rfl
      · exact ρ.nonneg x hx y hy
    column := by
      intro y hy
      apply le_trans _ (ρ.column y hy)
      apply Finset.sum_le_sum
      intro x hx
      split_ifs
      · exact le_rfl
      · exact ρ.nonneg x hx y hy
  }

theorem mass_partition {N : ℕ} (ρ : Coupling N) (keep : ℕ→ℕ→Prop) :
    ρ.mass=(restrictCoupling ρ keep).mass+(restrictCoupling ρ (fun x y=>¬keep x y)).mass := by
  classical
  dsimp only [Coupling.mass]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h : keep x y <;> simp [restrictCoupling,h]

noncomputable def badSourceMass {N : ℕ} (B : Finset ℕ) (ρ : Coupling N) : ℝ :=
  (restrictCoupling ρ (fun x y=>x∈B ∨ y∈B)).mass

def WitnessEdge {c d q n : ℕ} (p : Profile c d q n) (N x y : ℕ) : Prop :=
  ∃ core o : ℕ×ℕ, o.1≤p.terminal ∧ o.2≤p.terminal ∧
    (CountingStep.dyadic p.lifts).accepts (x,y) core ∧
    Nonempty (BandWitness p.edits p.horizon p.gaps p.radius N p.scaleFloor
      p.height p.bandError core o)

theorem witness_mass_le_capacity {c d q n N : ℕ} (p : Profile c d q n)
    (ρ : Coupling N) (hρ : WitnessSupported p ρ) : ρ.mass≤witnessCapacity p N := by
  have hb : BddAbove {m : ℝ | ∃ ρ : Coupling N, WitnessSupported p ρ ∧ m=ρ.mass} := by
    refine ⟨1,?_⟩
    rintro m ⟨ρ,_,rfl⟩
    exact coupling_mass_le_one ρ
  exact le_csSup hb ⟨ρ,hρ,rfl⟩

/-- Finite restoration on the original physical labels. Its inputs are
the concrete bad-label set and a good-edge witness construction. -/
theorem coupling_mass_restoration {c d q n K N : ℕ} (p : Profile c d q n)
    (B : Finset ℕ) (ρ : Coupling N) (hρ : FullSupported K ρ)
    (hgood : ∀ x∈Icc 1 N, ∀ y∈Icc 1 N, x∉B → y∉B →
      FullWordEdge K x y → WitnessEdge p N x y) :
    ρ.mass≤badSourceMass B ρ+witnessCapacity p N := by
  classical
  let good := restrictCoupling ρ (fun x y=>¬(x∈B ∨ y∈B))
  have hg : WitnessSupported p good := by
    intro x hx y hy hpos
    by_cases hb : ¬(x∈B ∨ y∈B)
    · have hw : 0<ρ.weight x y := by simpa only [good,restrictCoupling,ite_eq_left hb] using hpos
      exact hgood x hx y hy (not_or.mp hb).1 (not_or.mp hb).2 (hρ x hx y hy hw)
    · simp only [good,restrictCoupling,ite_eq_right hb,lt_self_iff_false] at hpos
  have he : ρ.mass=badSourceMass B ρ+good.mass := by
    exact mass_partition ρ (fun x y=>x∈B ∨ y∈B)
  rw [he]
  exact add_le_add le_rfl (witness_mass_le_capacity p good hg)

theorem capacity_restoration {c d q n K N : ℕ} (p : Profile c d q n)
    (B : Finset ℕ) (error : ℝ) (hbad : ∀ ρ : Coupling N,badSourceMass B ρ≤error)
    (hgood : ∀ x∈Icc 1 N, ∀ y∈Icc 1 N, x∉B → y∉B →
      FullWordEdge K x y → WitnessEdge p N x y) :
    fullWordCapacity K N≤error+witnessCapacity p N := by
  apply csSup_le ⟨0,zero_full_mass_mem K N⟩
  rintro m ⟨ρ,hρ,rfl⟩
  exact (coupling_mass_restoration p B ρ hρ hgood).trans
    (add_le_add (hbad ρ) le_rfl)

end CollatzConjecture.HV06PhysicalCapacity

namespace CollatzConjecture.HV06CapacityLimit

open Filter Finset Function ForwardWordScripts FirstHitOddWords
open HV06GoodCut HV06PairedCut HV06ScriptColumns HV06WitnessFrames
open HV06PhysicalWitness HV06GlobalWitness HV06WitnessDecay HV06WitnessProfiles
open HV06PhysicalCapacity HV06PairedLadder
open scoped Topology

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private theorem subword_count_band {full p m q : List ℕ} {u z : ℕ} {D : ℝ}
    (hw : AffineWord full u z) (hpos : ∀ a ∈ full, 0 < a)
    (hband : GlobalBand u full.sum D) (hd : full = p ++ m ++ q) :
    (49/100:ℝ)*m.sum-D ≤ m.length ∧
      (m.length:ℝ) ≤ (51/100:ℝ)*m.sum+D := by
  have hp : ∀ a ∈ p, 0 < a := by
    intro a ha
    exact hpos a (by rw [hd]; simp only [List.mem_append]; exact Or.inl (Or.inl ha))
  have hm : ∀ a ∈ m, 0 < a := by
    intro a ha
    exact hpos a (by rw [hd]; simp only [List.mem_append]; exact Or.inl (Or.inr ha))
  have hpm : ∀ a ∈ p++m, 0 < a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hp a ha
    · exact hm a ha
  have hw' : AffineWord (p++(m++q)) u z := by simpa only [hd,List.append_assoc] using hw
  obtain ⟨x,hpword,htail⟩ := affineWord_split hw'
  obtain ⟨y,hmword,_⟩ := affineWord_split htail
  have hpc := affineWord_oddCount_exact hpword hp
  have hpmc := affineWord_oddCount_exact (ForwardWordPhases.affineWord_append hpword hmword) hpm
  simp only [List.sum_append,List.length_append] at hpmc
  have hb := hband p.sum (p.sum+m.sum) (by omega) (by rw [hd,List.sum_append,List.sum_append]; omega)
  rw [hpc,hpmc] at hb
  simp only [Nat.cast_add] at hb
  constructor <;> linarith [hb.1,hb.2]

private theorem left_run_budgets {w v : List ℕ} {s : EditScript w v}
    {N u u' B J T Q : ℕ} {S : ℝ}
    (cp : SynchronizedPrefix s N u u' B J T Q S) :
    RunBudgets ((2:ℝ)^B*(((T+Q:ℕ):ℝ)+1)) (leftPrefix (columns s) cp.column) := by
  intro p m q hd
  obtain ⟨_,hs,_,ho⟩ := cp.left_contiguous_word_budget hd
  constructor
  · unfold wordOffset
    have hh := (Rat.cast_le (K:=ℝ)).2 ho
    push_cast at hh
    simpa only [Nat.cast_add] using hh
  · unfold AdaptiveRestart.scale
    have hh := (Rat.cast_le (K:=ℝ)).2 hs
    push_cast at hh
    simpa only [Nat.cast_add] using hh

private theorem right_run_budgets {w v : List ℕ} {s : EditScript w v}
    {N u u' B J T Q : ℕ} {S : ℝ}
    (cp : SynchronizedPrefix s N u u' B J T Q S) :
    RunBudgets ((2:ℝ)^B*(((T+Q:ℕ):ℝ)+1)) (rightPrefix (columns s) cp.column) := by
  intro p m q hd
  obtain ⟨_,hs,_,ho⟩ := cp.right_contiguous_word_budget hd
  constructor
  · unfold wordOffset
    have hh := (Rat.cast_le (K:=ℝ)).2 ho
    push_cast at hh
    simpa only [Nat.cast_add] using hh
  · unfold AdaptiveRestart.scale
    have hh := (Rat.cast_le (K:=ℝ)).2 hs
    push_cast at hh
    simpa only [Nat.cast_add] using hh

private theorem witnessEdge_of_ordinary_witness {c N x y u u' e f : ℕ}
    {w v : List ℕ} {s : EditScript w v}
    (cp : SynchronizedPrefix s N u u' (numericB (errorIndex N)) (c*errorIndex N)
      (numericT (errorIndex N) (populationLog N))
      (numericH (errorIndex N)-numericB (errorIndex N)-1) (numericS (errorIndex N):ℝ))
    (he : e ≤ Nat.log2 N) (hf : f ≤ Nat.log2 N)
    (hx : x=2^e*u) (hy : y=2^f*u')
    (hb : NumericBudget (errorIndex N) (populationLog N) N)
    (hw : AffineWord w u 13) (hv : AffineWord v u' 53)
    (hwp : ∀ a ∈ w,0<a) (hvp : ∀ a ∈ v,0<a)
    (hno : ¬HV06GenealogyScripts.OrdinaryNoShortWitness cp.cutScript.cost
      ((selectedProfile c N).height:ℝ)
      (leftPrefix (columns s) cp.column) (rightPrefix (columns s) cp.column)) :
    WitnessEdge (selectedProfile c N) N x y := by
  obtain ⟨p,p',A,U,V,B,t,t',sp,sm,st,hcost,hl,hr,hA,hB,hshort,hneq⟩ :=
    HV06SparseBandLocalization.affordable_witness_of_not_noWitness hno
  have hRl : RunBudgets (selectedProfile c N).radius (leftPrefix (columns s) cp.column) := by
    rw [←selected_radius_bound c N]
    simpa only [Nat.cast_add,Nat.cast_one] using left_run_budgets cp
  have hcL : (leftPrefix (columns s) cp.column).sum ≤ (selectedProfile c N).horizon := cp.clock_caps.1
  have hcR : (rightPrefix (columns s) cp.column).sum ≤ (selectedProfile c N).horizon := cp.clock_caps.2
  have hband : GlobalBand u (leftPrefix (columns s) cp.column).sum
      (selectedProfile c N).bandError := cp.cut_bands.1
  have hAband := (subword_count_band cp.left_affine cp.left_positive hband
    (p:=p) (m:=A) (q:=U++B++t) (by simpa only [List.append_assoc] using hl)).1
  have hBband := (subword_count_band cp.left_affine cp.left_positive hband
    (p:=p++A++U) (m:=B) (q:=t) hl).2
  have hfloor := cp.left_population.1
  change (numericS (errorIndex N):ℝ) ≤
    (rawSlope u (leftPrefix (columns s) cp.column).sum:ℝ)*(N:ℝ) at hfloor
  rw [rawSlope_cast,affineWord_oddCount_exact cp.left_affine cp.left_positive] at hfloor
  let bw : BandWitness (selectedProfile c N).edits (selectedProfile c N).horizon
      (selectedProfile c N).gaps (selectedProfile c N).radius N (selectedProfile c N).scaleFloor
      ((selectedProfile c N).height:ℝ) (selectedProfile c N).bandError (u,u')
      (shortcutStep^[leftClock (columns s) cp.column] u,
        shortcutStep^[rightClock (columns s) cp.column] u') := {
    p:=p,p':=p',A:=A,U:=U,V:=V,B:=B,q:=t,q':=t'
    prefix_script:=sp,bridge_script:=sm,suffix_script:=st
    edit_budget:=hcost.trans cp.prefix_cost
    left_clock:=by simpa only [hl] using hcL
    right_clock:=by simpa only [hr] using hcR
    gaps:=by
      intro a ha
      have ha' : a∈leftPrefix (columns s) cp.column++rightPrefix (columns s) cp.column := by
        simpa only [hl,hr] using ha
      refine ⟨?_,cp.concatenated_gap_cap a ha'⟩
      rcases List.mem_append.mp ha' with ha' | ha'
      · exact cp.left_positive a ha'
      · exact cp.right_positive a ha'
    run_budgets:=by simpa only [hl] using hRl
    left_path:=by simpa only [hl] using cp.left_affine
    right_path:=by simpa only [hr] using cp.right_affine
    terminal_odd:=(cp.terminal_odd hw hv hwp hvp).1
    unequal:=hneq
    slope_floor:=by
      change (numericS (errorIndex N):ℝ) ≤ (N:ℝ)*_
      simpa only [hl,mul_comm] using hfloor
    A_long:=hA,B_long:=hB,A_band:=hAband,B_band:=hBband,bridge_short:=hshort
  }
  refine ⟨(u,u'),_,(cp.numeric_terminal_bounds hb).1.le.trans (selected_terminal_bound c N),
    (cp.numeric_terminal_bounds hb).2.le.trans (selected_terminal_bound c N),?_,⟨bw⟩⟩
  exact ⟨e,he,f,hf,hx,hy⟩

private def errorCoefficient (c : ℕ) : ℕ := terminalSlack c+50000

private def entrySlack (c n : ℕ) : ℝ := (c*n*(numericB n+2):ℕ)

private theorem error_polynomial (c n : ℕ) (hn : 1 ≤ n) :
    2*(numericB n:ℝ)+entrySlack c n+1 ≤ (errorCoefficient c:ℝ)*(n:ℝ)^2 := by
  have hsmall := terminal_exponent_bound c n hn
  have hn2 : n ≤ n^2 := by nlinarith
  have hB : numericB n ≤ 50000*n^2 := Nat.mul_le_mul_left 50000 hn2
  have hsum : 2*numericB n+c*n*(numericB n+2)+1 ≤ errorCoefficient c*n^2 := by
    unfold errorCoefficient
    nlinarith only [hsmall,hB]
  unfold entrySlack
  exact_mod_cast hsum

private structure Feasible (c N : ℕ) (B₀ η : ℝ) : Prop where
  base : B₀ ≤ bandFloor (errorIndex N)
  small : 2*(numericB (errorIndex N):ℝ)+entrySlack c (errorIndex N)+1 ≤
    bandFloor (errorIndex N)/1000
  radius : (selectedProfile c N).radius ≤
    Real.exp ((bandFloor (errorIndex N)+entrySlack c (errorIndex N))*Real.log 2)
  entry : (entrySlack c (errorIndex N)+1)*Real.log 2 ≤ η*bandFloor (errorIndex N)
  height : ((selectedProfile c N).height:ℝ) ≤ η*bandFloor (errorIndex N)
  paid : 2*(4*c:ℕ)*(numericB (errorIndex N):ℝ) ≤ η*bandFloor (errorIndex N)

private theorem eventually_feasible (c : ℕ) (B₀ η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Feasible c N B₀ η := by
  have hbase := eventually_selected_bandFloor_ge_polynomial B₀ 0
  have hsmall := eventually_selected_bandFloor_ge_polynomial (1000*(errorCoefficient c:ℝ)) 2
  have hentry := eventually_selected_bandFloor_ge_polynomial ((errorCoefficient c:ℝ)/η) 2
  have hheight := eventually_selected_bandFloor_ge_polynomial (11/η) 3
  have hpaid := eventually_selected_bandFloor_ge_polynomial ((400000*(c:ℝ))/η) 1
  have hrad := eventually_selected_bandFloor_ge_polynomial (exponentBudget:ℝ) 1
  filter_upwards [hbase,hsmall,hentry,hheight,hpaid,hrad] with N hb hs he hh hp hr
  let n := errorIndex N
  have hn : 1 ≤ n := by have hg := (log_parameter_window N).1; dsimp [n]; omega
  have hpoly := error_polynomial c n hn
  have hΛ : 0 ≤ entrySlack c n := by unfold entrySlack; positivity
  have he' : (errorCoefficient c:ℝ)*(n:ℝ)^2 ≤ η*bandFloor n := by
    have hd : ((errorCoefficient c:ℝ)*(n:ℝ)^2)/η ≤ bandFloor n := by
      simpa only [div_mul_eq_mul_div] using he
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hd
  refine {
    base:=by simpa only [pow_zero,mul_one] using hb
    small:=by dsimp [n] at hpoly; nlinarith only [hpoly,hs]
    radius:=?_
    entry:=?_
    height:=?_
    paid:=?_
  }
  · apply (selectedProfile c N).radius_le.trans
    have hpow := HV06Subspace.pow_eq_exp 2 (exponentBudget*n) (by decide)
    norm_num only [Nat.cast_ofNat] at hpow
    change (2:ℝ)^(exponentBudget*n) ≤ _
    rw [hpow]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.log_pos (by norm_num)))
    have hr' : ((exponentBudget*n:ℕ):ℝ) ≤ bandFloor n := by
      simpa only [Nat.cast_mul,pow_one] using hr
    linarith only [hr',hΛ]
  · have hlog : Real.log 2 ≤ 1 := by
      have hx := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith
    have hentry' : (entrySlack c n+1)*Real.log 2 ≤ entrySlack c n+1 := by
      nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ entrySlack c n+1)]
    have hepoly : entrySlack c n+1 ≤ (errorCoefficient c:ℝ)*(n:ℝ)^2 := by
      linarith only [hpoly,Nat.cast_nonneg (α:=ℝ) (numericB n)]
    exact hentry'.trans (hepoly.trans he')
  · have hHnat : (selectedProfile c N).height ≤ 11*n^3 := by
      change numericH n+2 ≤ 11*n^3
      have hx := shifted_cubic_le_eleven_cube hn
      unfold numericH
      omega
    have hH : ((selectedProfile c N).height:ℝ) ≤ 11*(n:ℝ)^3 := by exact_mod_cast hHnat
    have hd : (11*(n:ℝ)^3)/η ≤ bandFloor n := by simpa only [div_mul_eq_mul_div] using hh
    have ht : 11*(n:ℝ)^3 ≤ η*bandFloor n := by
      simpa only [mul_comm] using (div_le_iff₀ hη).mp hd
    exact hH.trans ht
  · have hd : (400000*(c:ℝ)*(n:ℝ))/η ≤ bandFloor n := by
      simpa only [div_mul_eq_mul_div,pow_one] using hp
    have ht : 400000*(c:ℝ)*(n:ℝ) ≤ η*bandFloor n := by
      simpa only [mul_comm] using (div_le_iff₀ hη).mp hd
    convert ht using 1; simp only [numericB,Nat.cast_mul,Nat.cast_ofNat]; ring

private theorem core_exp_bound {N x e u : ℕ} (hN : 0 < N)
    (hx : x ∈ Icc 1 N) (hrep : x=2^e*u) :
    (u:ℝ) ≤ Real.exp ((populationLog N:ℝ)*Real.log 2) := by
  have hu : u ≤ x := by
    rw [hrep]
    simpa only [one_mul] using Nat.mul_le_mul_right u (show 1 ≤ 2^e from Nat.one_le_pow e 2 (by decide))
  have hb : (u:ℝ) ≤ (2:ℝ)^populationLog N := by
    exact_mod_cast (hu.trans (mem_Icc.mp hx).2).trans (populationLog_bracket hN).2
  have hp := HV06Subspace.pow_eq_exp 2 (populationLog N) (by decide)
  norm_num only [Nat.cast_ofNat] at hp
  rwa [hp] at hb

private theorem eventually_good_edge (hST : HV06Subspace.RationalSubspaceInput) (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ x∈Icc 1 N, ∀ y∈Icc 1 N,
      x∉selectedBadSources N → y∉selectedBadSources N →
      FullWordEdge (c*errorIndex N) x y → WitnessEdge (selectedProfile c N) N x y := by
  obtain ⟨B₀,η,_,hη,hex⟩ := HV06SparseBandLocalization.uniform_full_prefix_exclusion hST (4*c)
  filter_upwards [eventually_selected_physical_paired_cuts,eventually_selected_numeric_budgets,
    eventually_selected_ladder_inputs c,eventually_feasible c B₀ η hη,eventually_gt_atTop 0]
    with N hcuts hbudget hladder hfeas hN
  intro x hx y hy hxgood hygood hedge
  obtain ⟨e,f,u,u',w,v,hrep,hrep',hwl,hvr,hd⟩ := hedge
  have hw := hwl.2.2.2.1
  have hv := hvr.2.2.2.1
  have hwp := hwl.2.2.1
  have hvp := hvr.2.2.1
  obtain ⟨he,hf,s,_,_,⟨cp⟩⟩ := hcuts x y u u' e f (c*errorIndex N) w v hx hy hxgood hygood
    hrep hrep' hwl.1.pos hvr.1.pos hw hv hwp hvp hd
  apply witnessEdge_of_ordinary_witness cp he hf hrep hrep' hbudget hw hv hwp hvp
  intro hno
  have li := hladder w v s u u' (c*errorIndex N) le_rfl cp hw hv hwp hvp
  have hRl : RunBudgets (selectedProfile c N).radius (leftPrefix (columns s) cp.column) := by
    rw [←selected_radius_bound c N]
    simpa only [Nat.cast_add,Nat.cast_one] using left_run_budgets cp
  have hRr : RunBudgets (selectedProfile c N).radius (rightPrefix (columns s) cp.column) := by
    rw [←selected_radius_bound c N]
    simpa only [Nat.cast_add,Nat.cast_one] using right_run_budgets cp
  have hlHit : FirstHitWord 13 u (leftPrefix (columns s) cp.column++
      w.drop (leftOdds (columns s) cp.column)) := by
    simpa only [(prefix_is_word_take s cp.column).1,List.take_append_drop] using hwl
  have hrHit : FirstHitWord 53 u' (rightPrefix (columns s) cp.column++
      v.drop (rightOdds (columns s) cp.column)) := by
    simpa only [(prefix_is_word_take s cp.column).2,List.take_append_drop] using hvr
  let E := 2*(numericB (errorIndex N):ℝ)+entrySlack c (errorIndex N)+1
  have hΛ : 0 ≤ entrySlack c (errorIndex N) := by unfold entrySlack; positivity
  have hG : (0:ℝ) ≤ numericB (errorIndex N) := Nat.cast_nonneg _
  exact hex cp.cutScript u u' (numericB (errorIndex N))
    (w.drop (leftOdds (columns s) cp.column)) (v.drop (rightOdds (columns s) cp.column))
    (selectedBands (errorIndex N)) (levels (populationLog N)) (populationLog N:ℝ)
    ((numericB (errorIndex N):ℝ)/200) E (bandFloor (errorIndex N)) (entrySlack c (errorIndex N))
    (selectedProfile c N).radius ((selectedProfile c N).height:ℝ)
    li.bands_positive li.cost hlHit hrHit (core_exp_bound hN hx hrep) (core_exp_bound hN hy hrep')
    hRl hRr cp.concatenated_gap_cap
    (by dsimp [E]; linarith only [hG,hΛ])
    (by dsimp [E]; linarith only [hG,hΛ])
    (by positivity) (by dsimp [E]; nlinarith only [hG,hΛ]) li.global_band
    li.half li.initial (fun i hi=>li.floor i hi.le) hfeas.base hfeas.small li.terminal hΛ
    (fun j=>(li.residual_slack j).2) hfeas.radius hfeas.entry (by positivity) hfeas.height
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hfeas.paid) hno

private theorem selected_badSourceMass {N : ℕ} (ρ : Coupling N) :
    badSourceMass (selectedBadSources N) ρ = selectedBadMass N ρ.weight := by
  classical
  unfold badSourceMass Coupling.mass selectedBadMass badPhysicalPairingMass
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h : x∈selectedBadSources N ∨ y∈selectedBadSources N
  · simp only [restrictCoupling,ite_eq_left h]
    simp only [selectedBadSources] at h
    simp [h]
  · simp only [restrictCoupling,ite_eq_right h]
    simp only [selectedBadSources] at h
    simp [h]

private theorem natural_capacity_tendsto_zero (hST : HV06Subspace.RationalSubspaceInput) (c : ℕ) :
    Tendsto (fun N=>fullWordCapacity (c*errorIndex N) N) atTop (𝓝 0) := by
  have hup : ∀ᶠ N : ℕ in atTop, fullWordCapacity (c*errorIndex N) N ≤
      badPhysicalEnvelope (errorIndex N)+witnessCapacity (selectedProfile c N) N := by
    filter_upwards [eventually_good_edge hST c,eventually_selected_bad_mass_bound]
      with N hgood hbad
    apply capacity_restoration (selectedProfile c N) (selectedBadSources N)
      (badPhysicalEnvelope (errorIndex N)) _ hgood
    intro ρ
    rw [selected_badSourceMass]
    exact hbad ρ.weight ρ.nonneg ρ.row ρ.column
  have hlo : ∀ᶠ N : ℕ in atTop, 0 ≤ fullWordCapacity (c*errorIndex N) N :=
    Eventually.of_forall (fun N=>(fullWordCapacity_bounds _ _).1)
  have hsum : Tendsto (fun N=>badPhysicalEnvelope (errorIndex N)+
      witnessCapacity (selectedProfile c N) N) atTop (𝓝 0) := by
    simpa only [zero_add] using selected_error_tendsto_zero.add (selected_witness_capacity_tendsto_zero c)
  exact squeeze_zero' hlo hup hsum

/-- The original HV06 physical full-word capacity tends to zero at every
fixed real multiple of log log N. The rational Subspace Theorem is the
only unproved mathematical input and is an explicit hypothesis.
Both original source marginals are bounded by 1/N. -/
theorem capacity_loglog_tendsto_zero (hST : HV06Subspace.RationalSubspaceInput) :
    ∀ C : ℝ, Tendsto (fun N : ℕ =>
      fullWordCapacity ⌈C*Real.log (Real.log (N:ℝ))⌉₊ N) atTop (𝓝 0) := by
  intro C
  have hloglog : Tendsto (fun N : ℕ=>Real.log (Real.log (N:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hbud : ∀ᶠ N : ℕ in atTop, ⌈C*Real.log (Real.log (N:ℝ))⌉₊ ≤
      (⌈|C|⌉₊+1)*errorIndex N := by
    filter_upwards [hloglog.eventually (eventually_ge_atTop 0),eventually_ge_atTop 2]
      with N hlog hN
    exact (Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self C) hlog)).trans
      (loglog_edit_budget_le |C| (abs_nonneg C) hN)
  have hlo : ∀ᶠ N : ℕ in atTop, 0 ≤
      fullWordCapacity ⌈C*Real.log (Real.log (N:ℝ))⌉₊ N :=
    Eventually.of_forall (fun N=>(fullWordCapacity_bounds _ _).1)
  have hup : ∀ᶠ N : ℕ in atTop,
      fullWordCapacity ⌈C*Real.log (Real.log (N:ℝ))⌉₊ N ≤
        fullWordCapacity ((⌈|C|⌉₊+1)*errorIndex N) N := by
    filter_upwards [hbud] with N hN
    exact fullWordCapacity_mono hN
  exact squeeze_zero' hlo hup (natural_capacity_tendsto_zero hST (⌈|C|⌉₊+1))

end CollatzConjecture.HV06CapacityLimit
