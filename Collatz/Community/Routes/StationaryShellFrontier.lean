import Collatz.Community.Ledger.StationaryShellConcentration
import Collatz.Ledger.ShortcutStationarySurvival
import Collatz.Ledger.ShortcutRepresentatives
import Collatz.Ledger.ShortcutStationaryDirichlet

/-! One exact major target: automatic quadratic shell and cutoff restrictions
for each actual hypothetical escaping component. -/

namespace CollatzConjecture.StationaryShell

open Finset Function

def InComponent (root n : ℕ) : Prop :=
  ∃ i j : ℕ, shortcutStep^[i] n = shortcutStep^[j] root

noncomputable def componentProfile (root n : ℕ) : ℝ := by
  classical
  exact if InComponent root n then shortcutStationarySurvival n else 0

noncomputable def componentShell (root U : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (U / 4) U).filter (InComponent root)

/-- Both quantitative restrictions use actual members of one component.
The profile, minimum, and absolute constants are conclusions, not supplied data. -/
def ComponentForcing : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ root : ℕ, 0 < root → HasUnboundedOrbit root →
      ∃ a : ℕ, 16 ≤ a ∧ InComponent root a ∧
        (∀ m : ℕ, 0 < m → InComponent root m → a ≤ m) ∧
        (∀ U : ℕ, a ≤ U →
          (∀ X : ℕ, X ≤ U → harmonicResidueContrast (componentProfile root) X ≤ 0) →
          c * (U : ℝ) ^ 2 ≤ 48 * (a : ℝ) ^ 2 * (componentShell root U).card) ∧
        ∃ X : ℕ, (X : ℝ) ≤ C * (a : ℝ) ^ 2 ∧
          0 < harmonicResidueContrast (componentProfile root) X

end CollatzConjecture.StationaryShell

namespace CollatzConjecture.StationaryShell

open Finset Function

private theorem inComponent_self (root : ℕ) : InComponent root root := ⟨0, 0, rfl⟩

private theorem inComponent_step_iff (root n : ℕ) :
    InComponent root n ↔ InComponent root (shortcutStep n) := by
  constructor
  · rintro ⟨i, j, h⟩
    cases i with
    | zero =>
      refine ⟨0, j + 1, ?_⟩
      simpa only [iterate_zero_apply, iterate_succ_apply'] using congrArg shortcutStep h
    | succ i =>
      exact ⟨i, j, by simpa only [iterate_succ_apply] using h⟩
  · rintro ⟨i, j, h⟩
    exact ⟨i + 1, j, by simpa only [iterate_succ_apply] using h⟩

private theorem inComponent_unbounded {root n : ℕ}
    (hu : HasUnboundedOrbit root) (hn : InComponent root n) : HasUnboundedOrbit n := by
  obtain ⟨i, j, heq⟩ := hn
  apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2
  intro hb
  exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit root).1 hu)
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint heq).1 hb)

private theorem componentProfile_bounds (root n : ℕ) :
    0 ≤ componentProfile root n ∧ componentProfile root n ≤ 1 := by
  classical
  change (0 ≤ (if InComponent root n then shortcutStationarySurvival n else 0)) ∧
    (if InComponent root n then shortcutStationarySurvival n else 0) ≤ 1
  by_cases hn : InComponent root n
  · simpa only [ite_eq_left hn] using shortcutStationarySurvival_bounds n
  · simp only [ite_eq_right hn]
    norm_num

private theorem componentProfile_step (root n : ℕ) :
    componentProfile root n = shortcutSurvival 1 n * componentProfile root (shortcutStep n) := by
  classical
  change (if InComponent root n then shortcutStationarySurvival n else 0) =
    shortcutSurvival 1 n *
      (if InComponent root (shortcutStep n) then shortcutStationarySurvival (shortcutStep n) else 0)
  by_cases hn : InComponent root n
  · have ht := (inComponent_step_iff root n).1 hn
    simpa only [ite_eq_left hn, ite_eq_left ht] using
      shortcutStationarySurvival_step n
  · have ht : ¬InComponent root (shortcutStep n) :=
      fun h => hn ((inComponent_step_iff root n).2 h)
    simp only [ite_eq_right hn, ite_eq_right ht, mul_zero]

/-- The intrinsic harmonic laws follow from actual stationary survival. -/
private theorem harmonicStationary_of_survival {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) :
    HarmonicStationary p := by
  constructor
  · intro n
    have he : Even (2 * n) := Nat.even_iff.mpr (by omega)
    have hT : shortcutStep (2 * n) = n := by
      rw [shortcutStep, ite_eq_left he]
      omega
    have hgamma : shortcutSurvival 1 (2 * n) = 1 := by
      simp [shortcutSurvival, shortcutPrefixCorrection, shortcutLogCorrection, he]
    simpa only [hT, hgamma, one_mul] using hp (2 * n)
  · intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn.pos
    have hT : 2 * shortcutStep n = 3 * n + 1 := by
      rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]
      have hmod := Nat.odd_iff.mp hn
      omega
    have hTR : (2 : ℝ) * shortcutStep n = 3 * n + 1 := by exact_mod_cast hT
    have hy : (0 : ℝ) < shortcutStep n := by
      exact_mod_cast (show 0 < shortcutStep n by omega)
    have hgamma : shortcutSurvival 1 n = 3 * (n : ℝ) / (2 * shortcutStep n) := by
      rw [shortcutSurvival_one_eq_odd_image_factor hn]
      field_simp [hy.ne']
      linarith
    rw [hp n, hgamma]
    field_simp [hnR.ne', hy.ne']

private theorem profile_small_zero {p : ℕ → ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    {n : ℕ} (hn : 0 < n) (hsmall : n < 16) : p n = 0 := by
  obtain ⟨i, hi⟩ := reachesOne_of_pos_le_one_hundred hn (by omega)
  apply shortcutStationaryProfile_eq_zero_of_bounded hbound hp hn
  by_contra hbad
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hbad
  have hOne : HasUnboundedOrbit 1 := hi ▸ hasUnboundedOrbit_iterate hu i
  exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit 1).1 hOne)
    ⟨4, fun j => by rcases iterate_one_mem j with h | h | h <;> omega⟩

private theorem componentProfile_floor {c : ℝ}
    (hfloor : ∀ m, 0 < m → HasUnboundedOrbit m → c ≤ shortcutStationarySurvival m)
    {root m : ℕ} (hu : HasUnboundedOrbit root) (hm : 0 < m) (hc : InComponent root m) :
    c ≤ componentProfile root m := by
  classical
  change c ≤ (if InComponent root m then shortcutStationarySurvival m else 0)
  simpa only [ite_eq_left hc] using
    hfloor m hm (inComponent_unbounded hu hc)

/-- A fully automatic actual-component quadratic population and cutoff frontier. -/
private theorem component_forcing_proof : ComponentForcing := by
  classical
  obtain ⟨c, hc, hfloor⟩ := shortcutStationarySurvival_uniform_floor_of_unbounded
  refine ⟨c, 100 / c, hc, by positivity, ?_⟩
  intro root hroot hu
  let p := componentProfile root
  have hbound : ∀ m, 0 ≤ p m ∧ p m ≤ 1 := componentProfile_bounds root
  have hstep : ∀ m, p m = shortcutSurvival 1 m * p (shortcutStep m) :=
    componentProfile_step root
  have hp : HarmonicStationary p := harmonicStationary_of_survival hstep
  have hrootfloor : c ≤ p root := componentProfile_floor hfloor hu hroot (inComponent_self root)
  have hex : ∃ m : ℕ, 0 < m ∧ 0 < p m := ⟨root, hroot, hc.trans_le hrootfloor⟩
  let a := Nat.find hex
  have ha0 : 0 < a := (Nat.find_spec hex).1
  have hpa : 0 < p a := (Nat.find_spec hex).2
  have hmin (m : ℕ) (hm : 0 < m) (hma : m < a) : p m = 0 := by
    have hnot : ¬0 < p m := fun h => (not_le_of_gt hma) (Nat.find_min' hex ⟨hm, h⟩)
    exact le_antisymm (le_of_not_gt hnot) (hbound m).1
  have ha : 16 ≤ a := by
    by_contra h
    exact hpa.ne' (profile_small_zero hbound hstep ha0 (by omega))
  have hcomp : InComponent root a := by
    by_contra h
    have hz : p a = 0 := by
      change (if InComponent root a then shortcutStationarySurvival a else 0) = 0
      rw [ite_eq_right h]
    exact hpa.ne' hz
  have hafloor : c ≤ p a := componentProfile_floor hfloor hu ha0 hcomp
  have hleast (m : ℕ) (hm : 0 < m) (hmc : InComponent root m) : a ≤ m :=
    Nat.find_min' hex ⟨hm, hc.trans_le (componentProfile_floor hfloor hu hm hmc)⟩
  refine ⟨a, ha, hcomp, hleast, ?_, ?_⟩
  · intro U hU hC
    have hcount := quadratic_shell_count hbound hp ha hpa hmin hU hC
    have hsub : supportedShell p U ⊆ componentShell root U := by
      intro m hm
      obtain ⟨hmI, hpm⟩ := mem_filter.mp hm
      have hmc : InComponent root m := by
        by_contra h
        have hz : p m = 0 := by
          change (if InComponent root m then shortcutStationarySurvival m else 0) = 0
          rw [ite_eq_right h]
        exact hpm.ne' hz
      exact mem_filter.mpr ⟨hmI, hmc⟩
    have hcard : ((supportedShell p U).card : ℝ) ≤ (componentShell root U).card := by
      exact_mod_cast card_le_card hsub
    calc
      c * (U : ℝ) ^ 2 ≤ p a * (U : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hafloor (sq_nonneg _)
      _ ≤ 48 * (a : ℝ) ^ 2 * (supportedShell p U).card := hcount
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)
  · obtain ⟨X, hX, hpositive⟩ := exists_positive_cutoff hbound hp ha hpa hmin
    refine ⟨X, ?_, hpositive⟩
    have hXR : (X : ℝ) ≤ ⌈96 * (a : ℝ) ^ 2 / p a⌉₊ := by exact_mod_cast hX
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ 96 * (a : ℝ) ^ 2 / p a by positivity)
    have hratio : 96 * (a : ℝ) ^ 2 / p a ≤ 96 * (a : ℝ) ^ 2 / c :=
      div_le_div_of_nonneg_left (by positivity) hc hafloor
    have hc1 : c ≤ 1 := hafloor.trans (hbound a).2
    have haR : (16 : ℝ) ≤ a := by exact_mod_cast ha
    have hroom : 96 * (a : ℝ) ^ 2 + c ≤ 100 * (a : ℝ) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hroom hc.le
    have hlast : 96 * (a : ℝ) ^ 2 / c + 1 ≤ (100 / c) * (a : ℝ) ^ 2 := by
      simpa only [add_div, div_self hc.ne', div_mul_eq_mul_div] using hdiv
    have hmid : 96 * (a : ℝ) ^ 2 / p a + 1 ≤ 96 * (a : ℝ) ^ 2 / c + 1 := by
      linarith
    exact hXR.trans (hceil.le.trans (hmid.trans hlast))

end CollatzConjecture.StationaryShell

namespace CollatzConjecture.Routes.StationaryShellFrontier

/-- Complete: all data and quantitative bounds are constructed for each escaping component. -/
theorem escaping_component_quadratic_forcing :
    StationaryShell.ComponentForcing :=
  StationaryShell.component_forcing_proof

end CollatzConjecture.Routes.StationaryShellFrontier
