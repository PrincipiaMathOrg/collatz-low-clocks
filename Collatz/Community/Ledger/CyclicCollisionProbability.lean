import Mathlib
open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval
namespace CollatzConjecture.CyclicCollisionProbability

theorem pair_equality_mass (ν : Measure Bool) [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun _ : Bool => ν)) {f : Bool → Bool | f false = f true} =
      (ν {false}) ^ 2 + (ν {true}) ^ 2 := by
  have he : {f : Bool → Bool | f false = f true} =
      ({fun _ : Bool => false} : Set (Bool → Bool)) ∪ {fun _ : Bool => true} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro h
      cases hff : f false with
      | false =>
        left
        ext b
        cases b <;> simp_all
      | true =>
        right
        ext b
        cases b <;> simp_all
    · rintro (rfl | rfl) <;> rfl
  rw [he, measure_union]
  · simp [pow_two]
  · simp [funext_iff]
  · measurability

theorem selected_coordinates_injective {α : Type*} [DecidableEq α]
    (τ : Equiv.Perm α) (T : Finset α)
    (hne : ∀ i ∈ T, τ i ≠ i)
    (hdis : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      Disjoint ({i, τ i} : Finset α) {j, τ j}) :
    Function.Injective (fun z : T × Bool => if z.2 then τ z.1.val else z.1.val) := by
  rintro ⟨i, bi⟩ ⟨j, bj⟩ hij
  change (if bi then τ i.val else i.val) = (if bj then τ j.val else j.val) at hij
  have hv : i.val = j.val := by
    by_contra hneij
    have hd := hdis i.val i.property j.val j.property hneij
    have hmemi : (if bi then τ i.val else i.val) ∈ ({i.val, τ i.val} : Finset α) := by
      cases bi <;> simp
    have hmemj : (if bj then τ j.val else j.val) ∈ ({j.val, τ j.val} : Finset α) := by
      cases bj <;> simp
    rw [← hij] at hmemj
    exact Finset.disjoint_left.mp hd hmemi hmemj
  have hs : i = j := Subtype.ext hv
  subst j
  have hb : bi = bj := by
    cases bi <;> cases bj
    · rfl
    · have h : i.val = τ i.val := by simpa using hij
      exact False.elim (hne i.val i.property h.symm)
    · have h : τ i.val = i.val := by simpa using hij
      exact False.elim (hne i.val i.property h)
    · rfl
  exact Prod.ext rfl hb

#print axioms pair_equality_mass
#print axioms selected_coordinates_injective

theorem disjoint_pair_equality_mass {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (T : Finset α)
    (hne : ∀ i ∈ T, τ i ≠ i)
    (hdis : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      Disjoint ({i, τ i} : Finset α) {j, τ j})
    (ν : Measure Bool) [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun _ : α => ν)) {ω | ∀ i ∈ T, ω i = ω (τ i)} =
      ((ν {false}) ^ 2 + (ν {true}) ^ 2) ^ T.card := by
  classical
  let γ : T × Bool → α := fun z => if z.2 then τ z.1.val else z.1.val
  let projectPairs : (α → Bool) → (T → Bool → Bool) :=
    fun ω i b => ω (γ (i, b))
  have hγ : Function.Injective γ := selected_coordinates_injective τ T hne hdis
  have hm : Measurable projectPairs := by fun_prop
  have hmap : (Measure.infinitePi (fun _ : α => ν)).map projectPairs =
      Measure.infinitePi (fun _ : T => Measure.infinitePi (fun _ : Bool => ν)) := by
    have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : α => ν) hγ
    calc
      _ = ((Measure.infinitePi (fun _ : α => ν)).map (fun ω z => ω (γ z))).map
          (MeasurableEquiv.curry T Bool Bool) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      _ = _ := by
        rw [h1]
        exact Measure.infinitePi_map_curry (fun _ : T => fun _ : Bool => ν)
  have he : projectPairs ⁻¹' (Set.univ.pi (fun _ : T =>
      {f : Bool → Bool | f false = f true})) =
      {ω : α → Bool | ∀ i ∈ T, ω i = ω (τ i)} := by
    ext ω
    simp [projectPairs, γ]
  rw [← he, ← Measure.map_apply hm (by measurability), hmap,
    Measure.infinitePi_eq_pi, Measure.pi_pi]
  simp [pair_equality_mass]

theorem bernoulli_pair_equality_real {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (T : Finset α)
    (hne : ∀ i ∈ T, τ i ≠ i)
    (hdis : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      Disjoint ({i, τ i} : Finset α) {j, τ j}) (p : I) :
    (Measure.infinitePi (fun _ : α =>
      ProbabilityTheory.bernoulliMeasure true false p)).real
      {ω | ∀ i ∈ T, ω i = ω (τ i)} =
      ((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2) ^ T.card := by
  let ν := ProbabilityTheory.bernoulliMeasure true false p
  have hf : (ν {false}).toReal = 1 - (p : ℝ) := by
    exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
      (by measurability) (by decide) (by simp)
  have ht : (ν {true}).toReal = (p : ℝ) := by
    exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
      (by measurability) (by simp) (by decide)
  change (Measure.infinitePi (fun _ : α => ν)).real _ = _
  rw [measureReal_def, disjoint_pair_equality_mass τ T hne hdis ν,
    ENNReal.toReal_pow, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_pow, ENNReal.toReal_pow, hf, ht, add_comm]

#print axioms disjoint_pair_equality_mass
#print axioms bernoulli_pair_equality_real



theorem boolean_subset_law {α : Type*} [Fintype α] (p : I) :
    (Measure.infinitePi (fun _ : α =>
      ProbabilityTheory.bernoulliMeasure true false p)).map
        (fun ω : α → Bool => {i | ω i = true}) =
      ProbabilityTheory.setBernoulli (Set.univ : Set α) p := by
  calc
    _ = ((Measure.infinitePi (fun _ : α =>
        ProbabilityTheory.bernoulliMeasure true false p)).map
        (fun ω : α → Bool => fun i => ω i = true)).map
        (fun r : α → Prop => {i | r i}) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [Measure.infinitePi_map_pi
        (μ := fun _ : α => ProbabilityTheory.bernoulliMeasure true false p)
        (f := fun _ : α => fun b : Bool => b = true)
        (by fun_prop)]
      simp only [ProbabilityTheory.map_bernoulliMeasure]
      simpa using
        (ProbabilityTheory.setBernoulli_eq_map (Set.univ : Set α) p).symm

theorem composition_mass {α : Type*} [Fintype α] (p : I) (m : ℕ) :
    (Measure.infinitePi (fun _ : α =>
      ProbabilityTheory.bernoulliMeasure true false p)).real
        {ω : α → Bool | Set.ncard {i | ω i = true} = m} =
      (Fintype.card α).choose m * (p : ℝ) ^ m *
        (1 - (p : ℝ)) ^ (Fintype.card α - m) := by
  have h := ProbabilityTheory.map_ncard_setBernoulli_real_singleton
    (u := (Set.univ : Set α)) Set.finite_univ p m
  rw [map_measureReal_apply (by fun_prop) (by measurability)] at h
  calc
    _ = ((Measure.infinitePi (fun _ : α =>
        ProbabilityTheory.bernoulliMeasure true false p)).map
        (fun ω : α → Bool => {i | ω i = true})).real
        {S : Set α | S.ncard = m} := by
      rw [map_measureReal_apply (by fun_prop) (by measurability)]
      rfl
    _ = _ := by
      rw [boolean_subset_law]
      simpa [Set.preimage] using h

#print axioms boolean_subset_law
#print axioms composition_mass


end CollatzConjecture.CyclicCollisionProbability
