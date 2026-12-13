import Collatz.Community.Ledger.DivergenceTailFiltration
import Collatz.Community.Ledger.TriplingReceiverUnionGraph

/-!
# Off-basin rank rigidity for universal `P` vs. divergence escape and the `3x + 1091` separation

This module formalizes two complementary big-picture results showing why decoupling
`NoDivergentOrbit` from `NoNontrivialCycle` breaks out of universal `P`-constancy:

## Part A: General Off-Basin Rigidity (for *any* rank `V` and helper set `A`)
Generalizes the off-basin component obstruction (`n-fa21929d0b`, Lemma 0 & Theorem 2) to every
rank `V : ℕ → ℕ` and admissible helper set `A : ℕ → Prop` on `TriplingReceiverUnionGraph`:
* `Connected V B A x y := EqvGen (Edge V B A) x y`.
* `BasinCovered V B A N`: both `B` and `9*B - 1` connect in the `V`-budget graph to `[1, N]`.
* `off_basin_component_of_uniform`: if `B` is **uncovered** (`¬ BasinCovered V B A N`) yet
  paid uniformly (`Uniform V B A`, i.e., `∀ P inv, BelowOn V P B A → (P B ↔ P (9*B - 1))`),
  then **no** vertex in the connected component of `B` (including `B`, `9*B - 1`, and every
  helper arm used) connects to any `a ∈ [1, N]`.
* `uniform_uncovered_avoids_one`: whenever `1 ≤ N`, any uniformly paid uncovered buyer has
  **neither** arm reaching `1` (`¬ ReachesOne B ∧ ¬ ReachesOne (9*B - 1)`), proving that
  universal-`P` payment on uncovered buyers is vacuous under Collatz.
* `bounded_comparison_without_connected`: for `P = HasBoundedOrbit`, the comparison
  `HasBoundedOrbit B ↔ HasBoundedOrbit (9*B - 1)` holds whenever the two arms satisfy
  independent tail-minimum bounds `LimInfLe M₁ B` and `LimInfLe M₂ (9*B - 1)`—requiring
  **no** graph connectivity `Connected V B A B (9*B - 1)` and **no** shared cycle.

## Part B: Exact `3x + 1091` Second-Cycle Separation (closes Gap G2 of `n-b0fc1b0af0`)
For the transported shortcut map `T_{1091}(n) = n/2` (`n` even) or `(3n + 1091)/2` (`n` odd)
at `B* = 2138510`, `U* = 9*B* - 1091 = 19245499`:
* `B*` and `1` enter the 290-cycle through `11`; `U*` enters the disjoint 130-cycle through `77213`.
* `not_meet_1091`: the forward orbits of `B*` and `U*` never meet.
* `exists_invariant_separating_1091`: there is a `T_{1091}`-invariant predicate `P` with
  `P 1`, `P B*`, and `¬ P U*` (refuting universal `P`-constancy at `B*`).
* `bounded_gate_holds_1091`: both `B*` and `U*` have bounded `T_{1091}`-orbits, so the
  divergence gate `OrbitBoundedD 1091 B* ↔ OrbitBoundedD 1091 U*` **holds** at `B*`.
-/

namespace CollatzConjecture.RankRigidityAndModelSeparation

open Function Relation
open DivergenceTailFiltration
open TriplingReceiverUnionGraph (Edge BelowOn Uniform uniform_iff_connected eqvGen_iterate)

/-! ## Part A: General Off-Basin Rigidity vs. Divergence Escape -/

/-- Connectivity in the `V`-budget graph with admissible helper set `A`. -/
def Connected (V : ℕ → ℕ) (B : ℕ) (A : ℕ → Prop) (x y : ℕ) : Prop :=
  EqvGen (Edge V B A) x y

/-- Both arms of `B` connect in the `V`-budget graph to the interval `[1, N]`. -/
def BasinCovered (V : ℕ → ℕ) (B : ℕ) (A : ℕ → Prop) (N : ℕ) : Prop :=
  (∃ a, 0 < a ∧ a ≤ N ∧ Connected V B A B a) ∧
    (∃ b, 0 < b ∧ b ≤ N ∧ Connected V B A (9 * B - 1) b)

/-- Ordinary forward shortcut reachability implies connectivity in every `V`-budget graph. -/
theorem connected_of_shortcut_iterate (V : ℕ → ℕ) (B : ℕ) (A : ℕ → Prop) (k x : ℕ) :
    Connected V B A x (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => exact EqvGen.refl x
  | succ k ih =>
    rw [iterate_succ_apply]
    exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inl rfl)) (ih (shortcutStep x))

/-- **Off-Basin Component Theorem (generalization of `n-fa21929d0b` Lemma 0 & Theorem 2):**
If `B` is uncovered for `[1, N]` yet uniformly paid (`Uniform V B A`), then *no* vertex
in the connected component of `B` connects to any `a ∈ [1, N]`. -/
theorem off_basin_component_of_uniform {V : ℕ → ℕ} {B N : ℕ} {A : ℕ → Prop}
    (huncov : ¬ BasinCovered V B A N) (hunif : Uniform V B A) :
    ∀ y a : ℕ, Connected V B A B y → 0 < a → a ≤ N → ¬ Connected V B A y a := by
  have hjoin : Connected V B A B (9 * B - 1) := (uniform_iff_connected V B A).mp hunif
  intro y a hBy hap haN hya
  have hBa : Connected V B A B a := EqvGen.trans _ _ _ hBy hya
  have hUa : Connected V B A (9 * B - 1) a :=
    EqvGen.trans _ _ _ (EqvGen.symm _ _ hjoin) hBa
  exact huncov ⟨⟨a, hap, haN, hBa⟩, ⟨a, hap, haN, hUa⟩⟩

/-- **Vacuity of universal-`P` payments on uncovered buyers:** whenever `1 ≤ N`, any
uncovered buyer paid uniformly (`Uniform V B A`) has *neither* arm reaching `1`
(nor any vertex in its component reaching `1`). -/
theorem uniform_uncovered_avoids_one {V : ℕ → ℕ} {B N : ℕ} {A : ℕ → Prop}
    (hN : 1 ≤ N) (huncov : ¬ BasinCovered V B A N) (hunif : Uniform V B A) :
    (∀ y, Connected V B A B y → ¬ ReachesOne y) ∧
      ¬ ReachesOne B ∧ ¬ ReachesOne (9 * B - 1) := by
  have hcomp : ∀ y, Connected V B A B y → ¬ ReachesOne y := by
    intro y hBy hr
    obtain ⟨k, hk⟩ := (reachesOne_iff_shortcut y).mp hr
    have hy1 : Connected V B A y 1 := by
      rw [← hk]
      exact connected_of_shortcut_iterate V B A k y
    exact off_basin_component_of_uniform huncov hunif y 1 hBy Nat.one_pos hN hy1
  have hjoin : Connected V B A B (9 * B - 1) := (uniform_iff_connected V B A).mp hunif
  exact ⟨hcomp, hcomp B (EqvGen.refl B), hcomp (9 * B - 1) hjoin⟩

/-- **Divergence escape from connectivity rigidity:** for `P = HasBoundedOrbit`, independent
tail-minimum bounds `LimInfLe M₁ B` and `LimInfLe M₂ (9*B - 1)` discharge the comparison
at `B` directly, with no `Connected V B A B (9*B - 1)` and no shared cycle. -/
theorem bounded_comparison_of_independent_limInf {B M₁ M₂ : ℕ} (hB : 0 < B)
    (h1 : LimInfLe M₁ B) (h2 : LimInfLe M₂ (9 * B - 1)) :
    HasBoundedOrbit B ↔ HasBoundedOrbit (9 * B - 1) :=
  ⟨fun _ => hasBoundedOrbit_of_limInfLe (by omega) h2,
   fun _ => hasBoundedOrbit_of_limInfLe hB h1⟩

/-- Same escape using purely finite-time multi-visit counts with independent thresholds. -/
theorem bounded_comparison_of_independent_visitsLeCount {B M₁ M₂ : ℕ} (hB : 0 < B)
    (h1 : VisitsLeCount M₁ (M₁ + 1) B) (h2 : VisitsLeCount M₂ (M₂ + 1) (9 * B - 1)) :
    HasBoundedOrbit B ↔ HasBoundedOrbit (9 * B - 1) :=
  ⟨fun _ => hasBoundedOrbit_of_visitsLeCount (by omega) h2,
   fun _ => hasBoundedOrbit_of_visitsLeCount hB h1⟩

/-! ## Part B: Exact `3x + 1091` Second-Cycle Control (Gap G2 of `n-b0fc1b0af0`) -/

/-- The transported shortcut map `T_d(n) = n/2` (`n` even) or `(3n + d)/2` (`n` odd). -/
def shortcutStepD (d n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + d) / 2

/-- Boundedness of a `T_d`-orbit. -/
def OrbitBoundedD (d n : ℕ) : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, (shortcutStepD d)^[m] n ≤ M

/-- Meeting of two forward `T_d`-orbits. -/
def MeetD (d x y : ℕ) : Prop :=
  ∃ i j : ℕ, (shortcutStepD d)^[i] x = (shortcutStepD d)^[j] y

/-- Fast computable iteration for kernel evaluation. -/
def iterD (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => iterD d k (shortcutStepD d x)

theorem iterD_eq (d k x : ℕ) : iterD d k x = (shortcutStepD d)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [iterD, iterate_succ_apply]
    exact ih (shortcutStepD d x)

/-- `T_{1091}` hits `11` from `1`, from `B* = 2138510`, and loops back in `290` steps. -/
theorem hit_11_from_1 : (shortcutStepD 1091)^[222] 1 = 11 := by
  rw [← iterD_eq]; decide +kernel

theorem hit_11_from_B : (shortcutStepD 1091)^[243] 2138510 = 11 := by
  rw [← iterD_eq]; decide +kernel

theorem cycle_11_period : (shortcutStepD 1091)^[290] 11 = 11 := by
  rw [← iterD_eq]; decide +kernel

/-- `T_{1091}` hits `77213` from `U* = 9 * 2138510 - 1091 = 19245499`, and loops in `130` steps. -/
theorem hit_77213_from_U : (shortcutStepD 1091)^[195] 19245499 = 77213 := by
  rw [← iterD_eq]; decide +kernel

theorem cycle_77213_period : (shortcutStepD 1091)^[130] 77213 = 77213 := by
  rw [← iterD_eq]; decide +kernel

/-- `11` never occurs on the 130-cycle through `77213`. -/
private def avoids11 (k : ℕ) (x : ℕ) : Bool :=
  match k with
  | 0 => true
  | k + 1 => decide (x ≠ 11) && avoids11 k (shortcutStepD 1091 x)

private theorem avoids11_sound : ∀ k x, avoids11 k x = true →
    ∀ j < k, (shortcutStepD 1091)^[j] x ≠ 11
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, x, h, 0, _ => by
      simp only [avoids11, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
  | k + 1, x, h, j + 1, hj => by
      simp only [avoids11, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [iterate_succ_apply]
      exact avoids11_sound k (shortcutStepD 1091 x) h.2 j (Nat.lt_of_succ_lt_succ hj)

theorem cycle_77213_avoids_11 : ∀ j < 130, (shortcutStepD 1091)^[j] 77213 ≠ 11 :=
  avoids11_sound 130 77213 (by decide +kernel)

/-- Predicate: the `T_{1091}`-orbit of `x` reaches the cycle through `11`. -/
def Reaches11 (x : ℕ) : Prop :=
  ∃ m : ℕ, (shortcutStepD 1091)^[m] x = 11

theorem reaches11_invariant (x : ℕ) :
    Reaches11 x ↔ Reaches11 (shortcutStepD 1091 x) := by
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero =>
      have hx : x = 11 := hm
      refine ⟨289, ?_⟩
      rw [← iterate_succ_apply, hx]
      exact cycle_11_period
    | succ m =>
      exact ⟨m, by rwa [← iterate_succ_apply]⟩
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by rwa [iterate_succ_apply]⟩

theorem reaches11_iterate (k x : ℕ) :
    Reaches11 x ↔ Reaches11 ((shortcutStepD 1091)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    exact ih.trans (reaches11_invariant _)

theorem not_reaches11_77213 : ¬ Reaches11 77213 := by
  rintro ⟨m, hm⟩
  have hpt : IsPeriodicPt (shortcutStepD 1091) 130 77213 := cycle_77213_period
  have hmod : (shortcutStepD 1091)^[m % 130] 77213 = 11 := by
    rw [hpt.iterate_mod_apply, hm]
  exact cycle_77213_avoids_11 (m % 130) (Nat.mod_lt m (by decide)) hmod

theorem not_reaches11_U : ¬ Reaches11 19245499 := by
  intro h
  have h77 := (reaches11_iterate 195 19245499).mp h
  rw [hit_77213_from_U] at h77
  exact not_reaches11_77213 h77

/-- **Gap G2 (meeting failure in `3x + 1091`):** the orbits of `B* = 2138510` and
`9*B* - 1091 = 19245499` enter disjoint cycles and never meet. -/
theorem not_meet_1091 : ¬ MeetD 1091 2138510 (9 * 2138510 - 1091) := by
  rintro ⟨i, j, hij⟩
  have hB : Reaches11 2138510 := ⟨243, hit_11_from_B⟩
  have hBi : Reaches11 ((shortcutStepD 1091)^[i] 2138510) := (reaches11_iterate i _).mp hB
  rw [hij] at hBi
  have hU : Reaches11 (9 * 2138510 - 1091) := (reaches11_iterate j _).mpr hBi
  exact not_reaches11_U (by simpa only [show 9 * 2138510 - 1091 = 19245499 by decide] using hU)

/-- **Gap G2 (separating invariant in `3x + 1091`):** there is a `T_{1091}`-invariant
predicate true at `1` and `B* = 2138510`, and false at `9*B* - 1091`. -/
theorem exists_invariant_separating_1091 :
    ∃ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStepD 1091 n)) ∧
      P 1 ∧ P 2138510 ∧ ¬ P (9 * 2138510 - 1091) :=
  ⟨Reaches11, reaches11_invariant, ⟨222, hit_11_from_1⟩, ⟨243, hit_11_from_B⟩, by
    simpa only [show 9 * 2138510 - 1091 = 19245499 by decide] using not_reaches11_U⟩

private theorem orbitBoundedD_of_eventually_periodic {d x i p : ℕ} (hp : 0 < p)
    (hper : (shortcutStepD d)^[p] ((shortcutStepD d)^[i] x) = (shortcutStepD d)^[i] x) :
    OrbitBoundedD d x := by
  have hpt : IsPeriodicPt (shortcutStepD d) p ((shortcutStepD d)^[i] x) := hper
  refine ⟨∑ k ∈ Finset.range (i + p), (shortcutStepD d)^[k] x, fun m => ?_⟩
  by_cases hm : m < i
  · exact Finset.single_le_sum (f := fun k => (shortcutStepD d)^[k] x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  · have hsub : (shortcutStepD d)^[m] x =
        (shortcutStepD d)^[(m - i) % p + i] x := by
      rw [iterate_add_apply, hpt.iterate_mod_apply, ← iterate_add_apply,
        Nat.sub_add_cancel (Nat.le_of_not_lt hm)]
    rw [hsub]
    have hlt : (m - i) % p + i < i + p := by
      have := Nat.mod_lt (m - i) hp
      omega
    exact Finset.single_le_sum (f := fun k => (shortcutStepD d)^[k] x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hlt)

/-- **Exact separation theorem (`3x + 1091`):** at `B* = 2138510`, universal `P`-constancy
and `MeetD` both fail, while the divergence gate `OrbitBoundedD 1091 B* ↔ OrbitBoundedD 1091 (9*B* - 1091)`
**holds** (both arms are bounded, in disjoint cycles). -/
theorem bounded_gate_holds_1091 :
    OrbitBoundedD 1091 2138510 ∧ OrbitBoundedD 1091 (9 * 2138510 - 1091) ∧
      (OrbitBoundedD 1091 2138510 ↔ OrbitBoundedD 1091 (9 * 2138510 - 1091)) := by
  have hB : OrbitBoundedD 1091 2138510 := by
    apply orbitBoundedD_of_eventually_periodic (i := 243) (p := 290) (by decide)
    rw [hit_11_from_B, cycle_11_period]
  have hU : OrbitBoundedD 1091 (9 * 2138510 - 1091) := by
    rw [show 9 * 2138510 - 1091 = 19245499 by decide]
    apply orbitBoundedD_of_eventually_periodic (i := 195) (p := 130) (by decide)
    rw [hit_77213_from_U, cycle_77213_period]
  exact ⟨hB, hU, ⟨fun _ => hU, fun _ => hB⟩⟩

#print axioms off_basin_component_of_uniform
#print axioms uniform_uncovered_avoids_one
#print axioms bounded_comparison_of_independent_limInf
#print axioms bounded_comparison_of_independent_visitsLeCount
#print axioms not_meet_1091
#print axioms exists_invariant_separating_1091
#print axioms bounded_gate_holds_1091

end CollatzConjecture.RankRigidityAndModelSeparation
