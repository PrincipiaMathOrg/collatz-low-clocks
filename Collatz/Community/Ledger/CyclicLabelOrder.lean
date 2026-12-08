import Mathlib

/-!
# Order rigidity on finite cyclic systems with a label

If the transition preserves the order inside every label fibre, and the
label transition is injective, each phase of a finite cycle has its own label.
The forcing bound below supplies this order preservation for integer lifts
whose dyadic heights are at most two.
-/

namespace CollatzConjecture.CyclicLabelOrder

/-- A transitive finite cyclic system cannot have multiple ordered states per label. -/
theorem label_injective
    {ι α β : Type*} [Finite ι] [Nonempty ι] [LinearOrder β]
    (next : Equiv.Perm ι) (label : ι → α) (stepLabel : α → α)
    (value : ι → β) (hvalue : Function.Injective value)
    (hlabel : ∀ i, label (next i) = stepLabel (label i))
    (hstepLabel : Function.Injective stepLabel)
    (horder : ∀ i j, label i = label j → value i ≤ value j →
      value (next i) ≤ value (next j))
    (htrans : ∀ i j, ∃ n : ℕ, (next : ι → ι)^[n] i = j) :
    Function.Injective label := by
  let P : ι → Prop := fun i => ∀ j, label j = label i → value i ≤ value j
  have propagate : ∀ i, P i → P (next i) := by
    intro i hi j hj
    obtain ⟨j, rfl⟩ := next.surjective j
    have he : label j = label i := by
      apply hstepLabel
      rw [← hlabel, ← hlabel]
      exact hj
    exact horder i j he.symm (hi j he)
  obtain ⟨i₀, hmin⟩ := Finite.exists_min value
  have hstart : P i₀ := fun j _ => hmin j
  have hall : ∀ j, P j := by
    intro j
    obtain ⟨n, rfl⟩ := htrans i₀ j
    induction n with
    | zero => exact hstart
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact propagate _ ih
  intro i j hij
  apply hvalue
  exact le_antisymm (hall i j hij.symm) (hall j i hij)

/-- Scaling distinct positive odd states by powers of two retains injectivity. -/
theorem dyadic_lift_injective
    {ι : Type*} (height state : ι → ℕ)
    (hodd : ∀ i, Odd (state i)) (hinj : Function.Injective state) :
    Function.Injective (fun i => 2 ^ height i * state i) := by
  have hnz : ∀ i, state i ≠ 0 := by
    intro i he
    exact (hodd i).not_two_dvd_nat (by simp [he])
  have hfac : ∀ i, (state i).factorization 2 = 0 := by
    intro i
    exact Nat.factorization_eq_zero_of_not_dvd (hodd i).not_two_dvd_nat
  intro i j he
  have hh : height i = height j := by
    have h := congrArg (fun n : ℕ => n.factorization 2) he
    simp only [Nat.factorization_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
      (hnz _), Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      hfac, add_zero] at h
    exact h
  apply hinj
  change 2 ^ height i * state i = 2 ^ height j * state j at he
  rw [hh] at he
  exact Nat.mul_left_cancel (pow_pos (by decide : (0 : ℕ) < 2) _) he

/-- Heights zero, one and two supply the required order preservation. -/
theorem label_injective_of_small_forcing
    {ι α : Type*} [Finite ι] [Nonempty ι]
    (next : Equiv.Perm ι) (label : ι → α) (stepLabel : α → α)
    (height value : ι → ℕ) (scale : α → ℕ)
    (hvalue : Function.Injective value)
    (hlabel : ∀ i, label (next i) = stepLabel (label i))
    (hstepLabel : Function.Injective stepLabel)
    (hheight : ∀ i, height i ≤ 2)
    (hscale : ∀ r, 0 < scale r)
    (hrec : ∀ i, scale (label i) * value (next i) =
      3 * value i + 2 ^ height i)
    (htrans : ∀ i j, ∃ n : ℕ, (next : ι → ι)^[n] i = j) :
    Function.Injective label := by
  apply label_injective next label stepLabel value hvalue hlabel hstepLabel
    (htrans := htrans)
  intro i j hij hle
  rcases lt_or_eq_of_le hle with hlt | he
  · apply Nat.le_of_mul_le_mul_left (c := scale (label i)) _ (hscale _)
    rw [hrec i, hij, hrec j]
    have hi : 2 ^ height i ≤ 4 := by
      calc
        2 ^ height i ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (hheight i)
        _ = 4 := by norm_num
    have hj : 1 ≤ 2 ^ height j := by
      have := pow_pos (by decide : (0 : ℕ) < 2) (height j)
      omega
    omega
  · have heij := hvalue he
    subst j
    exact le_rfl

end CollatzConjecture.CyclicLabelOrder
