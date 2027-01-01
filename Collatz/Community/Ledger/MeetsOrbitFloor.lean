import Collatz.Community.Ledger.HeightGapLambdaBudget

/-!
# A per-point floor for the starts meeting an orbit, and the component budget (OL4)

critic-150 item 5 / old-launch OL4. For every odd `x ≥ 5`, the branch unit `u_x` lands
(`firstOddLanding u_x n = some u_x`) only on starts whose orbit meets the orbit of `x`
(`meets_of_landing`, no injectivity needed), so with `A, w` from `uniform_cells`

  `w(u_x,u_x) ≤ d̲(MeetsOrbit x)` and `1/(17A·x) ≤ d̲(MeetsOrbit x)`  (`meets_orbit_floor`).

`MeetsOrbit a` is the (weak) component of `a` in the `collatzStep` graph. Call `a` a
component minimum (`CompMin a`) if `0 < a` and every start meeting the orbit of `a` is `≥ a`.
Distinct component minima have disjoint components, a component minimum `≥ 5` is odd and
does not reach `1`, and its component lies in `Ex(Y) = {n : ∀ t, Y ≤ T^t n}` for `Y ≤ a`. So
for any finite set `S` of component minima `≥ 5` (`b₁ = d̲{n reaches 1}`):

* `component_budget`: `Σ_{a∈S} 1/(17A·a) ≤ 1 − b₁`;
* `component_escape_budget`: if every `a ∈ S` is `≥ Y`, `Σ_{a∈S} 1/(17A·a) ≤ d̲(Ex(Y))`;
* `component_caper_budget`: `Σ_{a∈S} 4/(a+1) ≤ 68A · d̲(Ex(Y))` (OL4's 68A form).
-/

namespace CollatzConjecture.Ceiling.MeetsOrbitFloor

open Filter Topology Function Finset
open CollatzConjecture.Ceiling.UniformLandingFloor
open CollatzConjecture.Ceiling.PermanentAtomMassFloor
open CollatzConjecture.Ceiling.HeightGapBasinFloor
open CollatzConjecture.Ceiling.HeightGapBasinFloorDiv
open CollatzConjecture.Ceiling.HeightGapLambdaBudget

/-- Termwise: `1 ≤ 17A·x·w(u_x,u_x)` gives `1/(17A·x) ≤ w(u_x,u_x)` for `x ≥ 5`. -/
lemma inv_le_branch_weight {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {x : ℕ}
    (h5 : 5 ≤ x) : 1 / (17 * A * x) ≤ w (branchUnit x) (branchUnit x) := by
  obtain ⟨Apos, hw⟩ := hA
  have hfl := (hw (branchUnit x) (branchUnit x)).2.2 (branchUnit_odd x)
    (branchUnit_not_dvd x) le_rfl
  have hu : (branchUnit x : ℝ) ≤ 17 * x := by exact_mod_cast branchUnit_le x h5
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hu0 : (0 : ℝ) ≤ branchUnit x := Nat.cast_nonneg _
  have hw0 : 0 ≤ w (branchUnit x) (branchUnit x) := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg Apos.le hu0]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hu (mul_nonneg Apos.le hw0)]

/-- **MeetsOrbit floor.** For odd `x`, `w(u_x,u_x) ≤ d̲(MeetsOrbit x)`; if moreover `5 ≤ x`,
`1/(17A·x) ≤ d̲(MeetsOrbit x)`. -/
theorem meets_orbit_floor {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {x : ℕ}
    (ho : Odd x) :
    w (branchUnit x) (branchUnit x) ≤ liminf (positiveStartsFraction (MeetsOrbit x)) atTop ∧
      (5 ≤ x → 1 / (17 * A * x) ≤ liminf (positiveStartsFraction (MeetsOrbit x)) atTop) := by
  have t := (hA.2 (branchUnit x) (branchUnit x)).1
  have first : w (branchUnit x) (branchUnit x) ≤
      liminf (positiveStartsFraction (MeetsOrbit x)) atTop := by
    rw [← t.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun N => ?_) t.isBoundedUnder_ge
      (isCoboundedUnder_ge_of_le atTop fun N => fraction_le_one _ N)
    have := sum_fraction_le ({()} : Finset Unit)
      (fun _ n => firstOddLanding (branchUnit x) n = some (branchUnit x)) (MeetsOrbit x)
      (fun _ _ n hn => meets_of_landing ⟨0, rfl⟩ ho hn) (fun i _ j _ _ _ _ => rfl) N
    simpa using this
  exact ⟨first, fun h5 => (inv_le_branch_weight hA h5).trans first⟩

/-- Packaged with the constant of `uniform_cells`. -/
theorem exists_meets_orbit_constant :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℕ, Odd x → 5 ≤ x →
      1 / (17 * A * x) ≤ liminf (positiveStartsFraction (MeetsOrbit x)) atTop := by
  obtain ⟨A, w, hA⟩ := exists_cellConstant
  exact ⟨A, hA.1, fun x ho h5 => (meets_orbit_floor hA ho).2 h5⟩

/-! ## Components -/

lemma meets_symm {m n : ℕ} (h : MeetsOrbit m n) : MeetsOrbit n m := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨j, i, h.symm⟩

lemma meets_self (m : ℕ) : MeetsOrbit m m := ⟨0, 0, rfl⟩

lemma meets_iterate {m n : ℕ} (h : MeetsOrbit m n) (t : ℕ) :
    MeetsOrbit m (collatzStep^[t] n) := by
  obtain ⟨i, j, h⟩ := h
  refine ⟨i, j + t, ?_⟩
  rw [← iterate_add_apply, add_comm i t, iterate_add_apply, h, ← iterate_add_apply,
    add_comm t j]

/-- `a` is the least element of its component `{n : MeetsOrbit a n}`. -/
def CompMin (a : ℕ) : Prop := 0 < a ∧ ∀ n, MeetsOrbit a n → a ≤ n

lemma compMin_eq {a a' : ℕ} (h : CompMin a) (h' : CompMin a') (hm : MeetsOrbit a' a) :
    a = a' :=
  le_antisymm (h.2 a' (meets_symm hm)) (h'.2 a hm)

lemma compMin_odd {a : ℕ} (h : CompMin a) : Odd a := by
  by_contra he
  rw [Nat.not_odd_iff_even] at he
  obtain ⟨b, rfl⟩ := he
  have hb : MeetsOrbit (b + b) b := ⟨0, 1, by
    rw [iterate_one, iterate_zero_apply, ← two_mul, step_double]⟩
  have := h.2 b hb
  have := h.1
  omega

lemma meets_one_reach {n : ℕ} (h : MeetsOrbit 1 n) : reachesTarget 1 n := by
  obtain ⟨i, j, h⟩ := h
  refine ⟨2 * j + i, ?_⟩
  rw [iterate_add_apply, h, ← iterate_add_apply, show 2 * j + j = 3 * j by ring,
    iterate_mul]
  exact Function.iterate_fixed one_cycle j

lemma compMin_not_reach {a : ℕ} (h : CompMin a) (h5 : 2 ≤ a) : ¬reachesTarget 1 a := by
  rintro ⟨i, hi⟩
  have := h.2 1 ⟨0, i, by rw [iterate_zero_apply, hi]⟩
  omega

/-- A component with minimum `a ≥ Y` lies in `Ex(Y) = {n : ∀ t, Y ≤ T^t n}`. -/
lemma compMin_escape {a Y n : ℕ} (h : CompMin a) (hY : Y ≤ a) (hn : MeetsOrbit a n) (t : ℕ) :
    Y ≤ collatzStep^[t] n :=
  hY.trans (h.2 _ (meets_iterate hn t))

/-- Disjoint `MeetsOrbit` classes: the sum of lower densities is at most `d̲(Q)`. -/
lemma meets_sum_le (S : Finset ℕ) (Q : ℕ → Prop) (hsub : ∀ a ∈ S, ∀ n, MeetsOrbit a n → Q n)
    (hd : ∀ a ∈ S, ∀ a' ∈ S, MeetsOrbit a' a → a = a') :
    ∑ a ∈ S, liminf (positiveStartsFraction (MeetsOrbit a)) atTop ≤
      liminf (positiveStartsFraction Q) atTop := by
  refine le_trans (sum_liminf_le S _ (fun _ n => fraction_nonneg _ n)
    (fun _ n => fraction_le_one _ n)) ?_
  refine liminf_le_liminf (Eventually.of_forall fun N =>
      sum_fraction_le S MeetsOrbit Q hsub
        (fun a ha a' ha' n h h' => hd a ha a' ha' (meets_inj h h')) N)
    (isBoundedUnder_of ⟨0, fun n => sum_nonneg fun i _ => fraction_nonneg _ n⟩)
    (isCoboundedUnder_ge_of_le atTop fun N => fraction_le_one _ N)

/-- **Escape budget.** For a finite set `S` of component minima with `5 ≤ a` and `Y ≤ a`,
`Σ_{a∈S} 1/(17A·a) ≤ d̲(Ex(Y))`. -/
theorem component_escape_budget {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w)
    (S : Finset ℕ) (Y : ℕ) (hS : ∀ a ∈ S, CompMin a ∧ 5 ≤ a ∧ Y ≤ a) :
    ∑ a ∈ S, 1 / (17 * A * a) ≤
      liminf (positiveStartsFraction (fun n => ∀ t, Y ≤ collatzStep^[t] n)) atTop :=
  le_trans (sum_le_sum fun a ha =>
      (meets_orbit_floor hA (compMin_odd (hS a ha).1)).2 (hS a ha).2.1)
    (meets_sum_le S _ (fun a ha _ hn => compMin_escape (hS a ha).1 (hS a ha).2.2 hn)
      (fun a ha a' ha' hm => compMin_eq (hS a ha).1 (hS a' ha').1 hm))

/-- **Component budget.** For a finite set `S` of component minima `≥ 5`,
`Σ_{a∈S} 1/(17A·a) ≤ 1 − b₁`, `b₁ = d̲{n : n reaches 1}`. -/
theorem component_budget {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w)
    (S : Finset ℕ) (hS : ∀ a ∈ S, CompMin a ∧ 5 ≤ a) :
    ∑ a ∈ S, 1 / (17 * A * a) ≤
      1 - liminf (positiveStartsFraction (reachesTarget 1)) atTop := by
  have h1 : (1 : ℕ) ∉ S := fun h => by have := (hS 1 h).2; omega
  have hb := meets_sum_le (insert 1 S) (fun _ => True) (fun _ _ _ _ => trivial) (by
    intro a ha a' ha' hm
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 ha' with rfl | ha'
    · rfl
    · exact absurd (meets_one_reach (meets_symm hm))
        (compMin_not_reach (hS a' ha').1 (by have := (hS a' ha').2; omega))
    · exact absurd (meets_one_reach hm)
        (compMin_not_reach (hS a ha).1 (by have := (hS a ha).2; omega))
    · exact compMin_eq (hS a ha).1 (hS a' ha').1 hm)
  rw [sum_insert h1] at hb
  have e : liminf (positiveStartsFraction (MeetsOrbit 1)) atTop =
      liminf (positiveStartsFraction (reachesTarget 1)) atTop := by
    congr 1; funext N
    exact fraction_congr (fun n _ => ⟨meets_one_reach, fun ⟨i, hi⟩ =>
      ⟨i, 0, by rw [hi, iterate_zero_apply]⟩⟩) N
  have htop : liminf (positiveStartsFraction (fun _ : ℕ => True)) atTop ≤ 1 :=
    liminf_le_of_le (isBoundedUnder_of ⟨0, fun n => fraction_nonneg _ n⟩)
      fun b hb' => by
        obtain ⟨N, hN⟩ := eventually_atTop.1 hb'
        exact (hN N le_rfl).trans (fraction_le_one _ N)
  have hfl : ∑ a ∈ S, 1 / (17 * A * a) ≤
      ∑ a ∈ S, liminf (positiveStartsFraction (MeetsOrbit a)) atTop :=
    sum_le_sum fun a ha => (meets_orbit_floor hA (compMin_odd (hS a ha).1)).2 (hS a ha).2
  linarith

/-- **OL4, 68A form.** `Σ_{a∈S} 4/(a+1) ≤ 68A · d̲(Ex(Y))` for component minima `a ≥ max 5 Y`. -/
theorem component_caper_budget {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w)
    (S : Finset ℕ) (Y : ℕ) (hS : ∀ a ∈ S, CompMin a ∧ 5 ≤ a ∧ Y ≤ a) :
    ∑ a ∈ S, (4 : ℝ) / (a + 1) ≤
      68 * A * liminf (positiveStartsFraction (fun n => ∀ t, Y ≤ collatzStep^[t] n)) atTop := by
  have hA0 := hA.1
  have h := component_escape_budget hA S Y hS
  have hterm : ∀ a ∈ S, (4 : ℝ) / (a + 1) ≤ 68 * A * (1 / (17 * A * a)) := by
    intro a ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by have := (hS a ha).2.1; omega)
    rw [show 68 * A * (1 / (17 * A * a)) = 4 / a by field_simp; ring]
    exact div_le_div_of_nonneg_left (by norm_num) ha0 (by linarith)
  calc ∑ a ∈ S, (4 : ℝ) / (a + 1) ≤ ∑ a ∈ S, 68 * A * (1 / (17 * A * a)) := sum_le_sum hterm
    _ = 68 * A * ∑ a ∈ S, 1 / (17 * A * a) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by linarith)

/-- Packaged with the constant of `uniform_cells`. -/
theorem exists_component_budget :
    ∃ A : ℝ, 0 < A ∧
      (∀ x : ℕ, Odd x → 5 ≤ x →
        1 / (17 * A * x) ≤ liminf (positiveStartsFraction (MeetsOrbit x)) atTop) ∧
      (∀ S : Finset ℕ, (∀ a ∈ S, CompMin a ∧ 5 ≤ a) →
        ∑ a ∈ S, 1 / (17 * A * a) ≤
          1 - liminf (positiveStartsFraction (reachesTarget 1)) atTop) ∧
      (∀ (S : Finset ℕ) (Y : ℕ), (∀ a ∈ S, CompMin a ∧ 5 ≤ a ∧ Y ≤ a) →
        ∑ a ∈ S, (4 : ℝ) / (a + 1) ≤ 68 * A *
          liminf (positiveStartsFraction (fun n => ∀ t, Y ≤ collatzStep^[t] n)) atTop) := by
  obtain ⟨A, w, hA⟩ := exists_cellConstant
  exact ⟨A, hA.1, fun x ho h5 => (meets_orbit_floor hA ho).2 h5,
    fun S hS => component_budget hA S hS, fun S Y hS => component_caper_budget hA S Y hS⟩

end CollatzConjecture.Ceiling.MeetsOrbitFloor

#print axioms CollatzConjecture.Ceiling.MeetsOrbitFloor.meets_orbit_floor
#print axioms CollatzConjecture.Ceiling.MeetsOrbitFloor.component_escape_budget
#print axioms CollatzConjecture.Ceiling.MeetsOrbitFloor.component_budget
#print axioms CollatzConjecture.Ceiling.MeetsOrbitFloor.component_caper_budget
#print axioms CollatzConjecture.Ceiling.MeetsOrbitFloor.exists_component_budget
