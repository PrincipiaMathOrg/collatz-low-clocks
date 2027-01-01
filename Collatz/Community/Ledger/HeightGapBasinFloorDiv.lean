import Collatz.Community.Ledger.HeightGapBasinFloor
import Collatz.Community.Ledger.DivergentLadder

/-!
# The height-gap basin floor for a divergent orbit

div-lane Theorem D1: the argument of `HeightGapBasinFloor.height_basin_floor` for an
unbounded `collatzStep` orbit `O` of `m`. Injectivity of the step on the cycle is replaced
by `DivergentLadder.orbit_injective_of_unbounded`. For every `L`, with the odd values `x`
among the first `L` orbit points and `A, w` as in the landed `uniform_cells`,

  `Σ_x w(u_x,u_x) ≤ d̲(MeetsOrbit m)` and `(Σ_x 1/x)/(17A) ≤ d̲(MeetsOrbit m)`.

No `5 ≤ x` hypothesis: odd values `1, 3` would repeat the orbit (`1 → 4 → 2 → 1`), so every odd
value of an unbounded orbit is `≥ 5`, and `16x+5 ≤ 17x`.

* `step_inj_of_unbounded`: the step is injective on the orbit.
* `branch_cells_disjoint_of_inj`: disjointness of the branch cells for any orbit on which
  the step is injective.
* `divergent_basin_floor`, `exists_divergent_basin_constant`.
-/

namespace CollatzConjecture.Ceiling.HeightGapBasinFloorDiv

open Filter Topology Function
open CollatzConjecture.Ceiling.UniformLandingFloor
open CollatzConjecture.Ceiling.PermanentAtomMassFloor
open CollatzConjecture.Ceiling.HeightGapBasinFloor

/-- The orbit of `n` meets the orbit of `m`. -/
def MeetsOrbit (m n : ℕ) : Prop := ∃ i j, collatzStep^[i] n = collatzStep^[j] m

/-- The step is injective on the orbit of `m` (holds on cycles and on unbounded orbits). -/
def StepInjOn (m : ℕ) : Prop :=
  ∀ p q, OnCyc m p → OnCyc m q → collatzStep p = collatzStep q → p = q

section Inj

variable {m : ℕ}

lemma not_onCyc_six_of_inj (hinj : StepInjOn m) {x : ℕ} (hx : OnCyc m x) (ho : Odd x) :
    ¬OnCyc m (6 * x + 2) := by
  intro h
  have := hinj _ _ h hx (step_six ho)
  omega

lemma not_onCyc_branch_of_inj (hinj : StepInjOn m) {x : ℕ} (hx : OnCyc m x) (ho : Odd x) :
    ¬OnCyc m (branchUnit x) := by
  intro h
  obtain ⟨k, -, hk, -⟩ := branch_path x
  exact not_onCyc_six_of_inj hinj hx ho (hk ▸ onCyc_iterate h k)

private lemma unit_eq_of_le (hinj : StepInjOn m) {x x' n : ℕ}
    (hx : OnCyc m x) (ho : Odd x) (hx' : OnCyc m x') (ho' : Odd x')
    (hle : branchUnit x ≤ branchUnit x')
    (h : firstOddLanding (branchUnit x) n = some (branchUnit x))
    (h' : firstOddLanding (branchUnit x') n = some (branchUnit x')) :
    branchUnit x = branchUnit x' := by
  obtain ⟨i, hi⟩ := (firstOddLanding_some_spec h).2.2
  obtain ⟨k, hk, hmin⟩ := landing_first h'
  have hki := hmin i (hi ▸ hle) (hi ▸ branchUnit_odd x)
  have e : branchUnit x = collatzStep^[i - k] (branchUnit x') := by
    rw [← hi, ← hk, ← iterate_add_apply, Nat.sub_add_cancel hki]
  rcases Nat.eq_zero_or_pos (i - k) with h0 | h0
  · rw [e, h0, iterate_zero_apply]
  · exfalso
    apply not_onCyc_branch_of_inj hinj hx ho
    rw [e]
    exact branch_orbit_onCyc hx' ho' _ h0 (e ▸ branchUnit_odd x)

private lemma eq_of_unit_eq_le (hinj : StepInjOn m) {x x' : ℕ}
    (hx : OnCyc m x) (ho : Odd x) (hx' : OnCyc m x') (ho' : Odd x')
    (hu : branchUnit x = branchUnit x') {k k' : ℕ}
    (hk : collatzStep^[k] (branchUnit x) = 6 * x + 2)
    (hk' : collatzStep^[k'] (branchUnit x') = 6 * x' + 2) (hkk : k ≤ k') : x = x' := by
  rcases Nat.eq_or_lt_of_le hkk with h | h
  · subst h; rw [hu, hk'] at hk; omega
  · exfalso
    obtain ⟨d, rfl⟩ : ∃ d, k' = d + 1 + k := ⟨k' - k - 1, by omega⟩
    rw [← hu, iterate_add_apply, iterate_add_apply, hk, iterate_one, step_six ho] at hk'
    apply not_onCyc_six_of_inj hinj hx' ho'
    rw [← hk']
    have := onCyc_iterate hx (d + 1)
    rwa [iterate_succ_apply] at this

/-- **Disjointness** of the branch cells on any orbit where the step is injective. -/
theorem branch_cells_disjoint_of_inj (hinj : StepInjOn m) {x x' n : ℕ}
    (hx : OnCyc m x) (ho : Odd x) (hx' : OnCyc m x') (ho' : Odd x')
    (h : firstOddLanding (branchUnit x) n = some (branchUnit x))
    (h' : firstOddLanding (branchUnit x') n = some (branchUnit x')) : x = x' := by
  have hu : branchUnit x = branchUnit x' := by
    rcases le_total (branchUnit x) (branchUnit x') with hle | hle
    · exact unit_eq_of_le hinj hx ho hx' ho' hle h h'
    · exact (unit_eq_of_le hinj hx' ho' hx ho hle h' h).symm
  obtain ⟨k, -, hk, -⟩ := branch_path x
  obtain ⟨k', -, hk', -⟩ := branch_path x'
  rcases le_total k k' with hkk | hkk
  · exact eq_of_unit_eq_le hinj hx ho hx' ho' hu hk hk' hkk
  · exact (eq_of_unit_eq_le hinj hx' ho' hx ho hu.symm hk' hk hkk).symm

/-- A branch cell lies in the set of starts meeting the orbit. -/
lemma meets_of_landing {x n : ℕ} (hx : OnCyc m x) (ho : Odd x)
    (h : firstOddLanding (branchUnit x) n = some (branchUnit x)) : MeetsOrbit m n := by
  obtain ⟨i, hi⟩ := (firstOddLanding_some_spec h).2.2
  obtain ⟨k, -, hk, -⟩ := branch_path x
  obtain ⟨j, rfl⟩ := hx
  refine ⟨(1 + k) + i, j + 1, ?_⟩
  rw [iterate_add_apply, hi, iterate_add_apply, hk, iterate_one, step_six ho,
    iterate_succ_apply']

end Inj

/-- On an unbounded orbit the step is injective. -/
lemma step_inj_of_unbounded {m : ℕ} (hu : ∀ B, ∃ j, B < collatzStep^[j] m) : StepInjOn m := by
  have inj := DivergentLadder.orbit_injective_of_unbounded collatzStep hu
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ h
  have : i + 1 = j + 1 := inj (show collatzStep^[i + 1] m = collatzStep^[j + 1] m by
    rw [iterate_succ_apply', iterate_succ_apply', h])
  rw [show i = j by omega]

/-- Every odd value of an unbounded orbit is at least `5`. -/
lemma five_le_of_unbounded {m x : ℕ} (hu : ∀ B, ∃ j, B < collatzStep^[j] m)
    (hx : OnCyc m x) (ho : Odd x) : 5 ≤ x := by
  have inj := DivergentLadder.orbit_injective_of_unbounded collatzStep hu
  obtain ⟨i, rfl⟩ := hx
  have h1 : collatzStep^[3] 1 = 1 := by decide
  have h3 : collatzStep^[7] 3 = 1 := by decide
  by_contra hlt
  have hcases : collatzStep^[i] m = 1 ∨ collatzStep^[i] m = 3 := by
    obtain ⟨r, hr⟩ := ho; omega
  rcases hcases with e | e
  · have : i + 3 = i := inj (show collatzStep^[i + 3] m = collatzStep^[i] m by
      rw [add_comm, iterate_add_apply, e, h1])
    omega
  · have : 3 + (7 + i) = 7 + i := inj
      (show collatzStep^[3 + (7 + i)] m = collatzStep^[7 + i] m by
        rw [iterate_add_apply, iterate_add_apply, e, h3, h1])
    omega

/-- **Theorem D1 (div-lane).** For an unbounded orbit of `m` and every `L`, the starts meeting
the orbit have lower density at least `Σ w(u_x,u_x)` and at least `(Σ 1/x)/(17A)`, sums over the
odd values among the first `L` orbit points. -/
theorem divergent_basin_floor {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {m : ℕ}
    (hu : ∀ B, ∃ j, B < collatzStep^[j] m) (L : ℕ) :
    ∑ x ∈ oddCycle m L, w (branchUnit x) (branchUnit x) ≤
        liminf (positiveStartsFraction (MeetsOrbit m)) atTop ∧
      (∑ x ∈ oddCycle m L, (1 : ℝ) / x) / (17 * A) ≤
        liminf (positiveStartsFraction (MeetsOrbit m)) atTop := by
  obtain ⟨Apos, hw⟩ := hA
  have hinj := step_inj_of_unbounded hu
  have t : Tendsto (fun N => ∑ x ∈ oddCycle m L, positiveStartsFraction
      (fun n => firstOddLanding (branchUnit x) n = some (branchUnit x)) N) atTop
      (𝓝 (∑ x ∈ oddCycle m L, w (branchUnit x) (branchUnit x))) :=
    tendsto_finsetSum _ fun x _ => (hw _ _).1
  have first : ∑ x ∈ oddCycle m L, w (branchUnit x) (branchUnit x) ≤
      liminf (positiveStartsFraction (MeetsOrbit m)) atTop := by
    rw [← t.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun N => sum_fraction_le _ _ _ ?_ ?_ N)
      t.isBoundedUnder_ge (isCoboundedUnder_ge_of_le atTop fun N => fraction_le_one _ N)
    · intro x hx n hn
      obtain ⟨hxc, ho⟩ := mem_oddCycle hx
      exact meets_of_landing hxc ho hn
    · intro x hx x' hx' n h h'
      obtain ⟨hxc, ho⟩ := mem_oddCycle hx
      obtain ⟨hxc', ho'⟩ := mem_oddCycle hx'
      exact branch_cells_disjoint_of_inj hinj hxc ho hxc' ho' h h'
  refine ⟨first, le_trans ?_ first⟩
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨hxc, ho⟩ := mem_oddCycle hx
  have h5 := five_le_of_unbounded hu hxc ho
  have hfl := (hw (branchUnit x) (branchUnit x)).2.2 (branchUnit_odd x)
    (branchUnit_not_dvd x) le_rfl
  have hu' : (branchUnit x : ℝ) ≤ 17 * x := by exact_mod_cast branchUnit_le x h5
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hu0 : (0 : ℝ) ≤ branchUnit x := Nat.cast_nonneg _
  have hw0 : 0 ≤ w (branchUnit x) (branchUnit x) := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg Apos.le hu0]
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hu' (mul_nonneg Apos.le hw0)]

/-- Theorem D1 with the constant of the landed `uniform_cells`, packaged. -/
theorem exists_divergent_basin_constant :
    ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, (∀ B, ∃ j, B < collatzStep^[j] m) → ∀ L : ℕ,
      (∑ x ∈ oddCycle m L, (1 : ℝ) / x) / (17 * A) ≤
        liminf (positiveStartsFraction (MeetsOrbit m)) atTop := by
  obtain ⟨A, w, hA⟩ := exists_cellConstant
  exact ⟨A, hA.1, fun m hu L => (divergent_basin_floor hA hu L).2⟩

end CollatzConjecture.Ceiling.HeightGapBasinFloorDiv

#print axioms CollatzConjecture.Ceiling.HeightGapBasinFloorDiv.divergent_basin_floor
#print axioms CollatzConjecture.Ceiling.HeightGapBasinFloorDiv.exists_divergent_basin_constant
