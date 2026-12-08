import Mathlib

namespace CollatzConjecture.LabelledAvoidance

universe u v

/-- Every label class has a point missing from a forward-avoiding finite list.
No injectivity of the list and no permutation property of sigma are needed. -/
theorem missing_per_label {Ω : Type u} {C : Type v} {k : ℕ}
    (label : Ω → C) (hlabel : Function.Surjective label)
    (sigma : Ω → Ω)
    (hsigma_label : ∀ x, label (sigma x) = label x)
    (hsigma_ne : ∀ x, sigma x ≠ x)
    (f : Fin k → Ω)
    (havoid : ∀ i j : Fin k, i < j → f j ≠ sigma (f i))
    (c : C) :
    ∃ x : Ω, label x = c ∧ ∀ i : Fin k, f i ≠ x := by
  classical
  by_cases hex : ∃ i : Fin k, label (f i) = c
  · have hnat : ∃ n : ℕ, ∃ i : Fin k, i.val = n ∧ label (f i) = c := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i.val, i, rfl, hi⟩
    obtain ⟨i, hi, hic⟩ := Nat.find_spec hnat
    have hmin (j : Fin k) (hj : label (f j) = c) : i ≤ j := by
      change i.val ≤ j.val
      rw [hi]
      exact Nat.find_min' hnat ⟨j, rfl, hj⟩
    refine ⟨sigma (f i), (hsigma_label (f i)).trans hic, ?_⟩
    intro j he
    have hjc : label (f j) = c := by
      rw [he, hsigma_label, hic]
    rcases lt_or_eq_of_le (hmin j hjc) with hij | hij
    · exact havoid i j hij he
    · subst j
      exact hsigma_ne (f i) he.symm
  · obtain ⟨x, hx⟩ := hlabel c
    refine ⟨x, hx, ?_⟩
    intro i he
    apply hex
    exact ⟨i, by rw [he, hx]⟩

/-- An injective list avoiding every forward sigma-edge leaves at least one
missing point in each label class. Sigma need not be a permutation. -/
theorem card_add_labels_le {Ω : Type u} {C : Type v}
    [Fintype Ω] [Fintype C] {k : ℕ}
    (label : Ω → C) (hlabel : Function.Surjective label)
    (sigma : Ω → Ω)
    (hsigma_label : ∀ x, label (sigma x) = label x)
    (hsigma_ne : ∀ x, sigma x ≠ x)
    (f : Fin k → Ω) (hf : Function.Injective f)
    (havoid : ∀ i j : Fin k, i < j → f j ≠ sigma (f i)) :
    k + Fintype.card C ≤ Fintype.card Ω := by
  classical
  choose rep hrep using missing_per_label label hlabel sigma hsigma_label hsigma_ne f havoid
  have hrep_inj : Function.Injective rep := by
    intro c d he
    calc
      c = label (rep c) := (hrep c).1.symm
      _ = label (rep d) := congrArg label he
      _ = d := (hrep d).1
  have hinj : Function.Injective (Sum.elim f rep) := by
    intro x y he
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (hf he)
      | inr c => exact ((hrep c).2 i he).elim
    | inr c =>
      cases y with
      | inl i => exact ((hrep c).2 i he.symm).elim
      | inr d => exact congrArg Sum.inr (hrep_inj he)
  have hcard := Fintype.card_le_of_injective (Sum.elim f rep) hinj
  simpa using hcard

/-- Above the label-refined avoidance threshold, arbitrary sampled vertices
have a forward equality or a forward sigma-edge. No injectivity is assumed. -/
theorem exists_forward_collision_of_card_lt
    {Ω : Type u} {C : Type v} [Fintype Ω] [Fintype C] {k : ℕ}
    (label : Ω → C) (hlabel : Function.Surjective label)
    (sigma : Ω → Ω) (hsigma_label : ∀ x, label (sigma x) = label x)
    (hsigma_ne : ∀ x, sigma x ≠ x)
    (f : Fin k → Ω) (hlarge : Fintype.card Ω < k + Fintype.card C) :
    ∃ i j : Fin k, i < j ∧ (f j = f i ∨ f j = sigma (f i)) := by
  classical
  by_contra hnone
  have hneq : ∀ i j : Fin k, i < j → f j ≠ f i := by
    intro i j hij he
    exact hnone ⟨i, j, hij, Or.inl he⟩
  have hinj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hji
    · exact False.elim (hneq i j hij he.symm)
    · exact hij
    · exact False.elim (hneq j i hji he)
  have havoid : ∀ i j : Fin k, i < j → f j ≠ sigma (f i) := by
    intro i j hij he
    exact hnone ⟨i, j, hij, Or.inr he⟩
  have hc := card_add_labels_le label hlabel sigma hsigma_label hsigma_ne f hinj havoid
  exact (not_le_of_gt hlarge) hc

#print axioms missing_per_label
#print axioms card_add_labels_le
#print axioms exists_forward_collision_of_card_lt

end CollatzConjecture.LabelledAvoidance
