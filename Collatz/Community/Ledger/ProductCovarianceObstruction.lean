import Mathlib.Tactic

/-!
# Product/covariance obstruction and residue-adversary collapse

Part `lean-4fc9e24db026`, from note `n-bd9971da59` sections 1–2.

(1) The product of the current abstract-MDP marginal bounds is
below the joint target, so a covariance term of at least the
displayed gap is necessary.  (2) In a DP whose only hit state has
residue `0`, if the adversary's next-residue options always contain
a non-hit option, the value is `0` at all non-hit states, by
induction on horizon.  No `rho_both` bound is claimed.
-/

namespace CollatzConjecture.ProductCovarianceObstruction

theorem product_lt_target :
    (51950 : ℚ) / 100000 * (45691 / 100000) < 29408 / 100000 := by
  norm_num

theorem product_eq :
    (51950 : ℚ) / 100000 * (45691 / 100000) =
      2373647450 / 10000000000 := by
  norm_num

theorem covariance_at_least {joint covariance : ℚ}
    (hjoint : 29408 / 100000 ≤ joint)
    (hdecomp : joint =
      (51950 : ℚ) / 100000 * (45691 / 100000) + covariance) :
    (29408 : ℚ) / 100000 -
        (51950 : ℚ) / 100000 * (45691 / 100000) ≤ covariance := by
  linarith

/-- Abstract residue-adversary DP.  States are pairs `(s, r)`; the
hit state is `(0, 0)`.  `nextOptions s r` is the adversary's set of
next states.  Value at horizon `0` is `1` at hit, `0` else; at
horizon `n+1` the adversary minimizes over options (value is the
minimum, here stated via: value `≤` value at any option, and value
is attained at some option — we use the recursive definition with
`Finset.min'`-free formulation below). -/
def value (nextOptions : ℕ → ℕ → Finset (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → ℚ
  | 0, s, r => if s = 0 ∧ r = 0 then 1 else 0
  | n + 1, s, r =>
      if s = 0 ∧ r = 0 then 1
      else if h : (nextOptions s r).Nonempty then
        (nextOptions s r).inf' h
          (fun q => value nextOptions n q.1 q.2)
      else 0
termination_by n _ _ => n

/-- If from every non-hit state the adversary has a non-hit next
option, value is `0` at all non-hit states at every horizon. -/
theorem value_eq_zero_of_adversary
    {nextOptions : ℕ → ℕ → Finset (ℕ × ℕ)}
    (hadv : ∀ s r, ¬ (s = 0 ∧ r = 0) →
      ∃ q ∈ nextOptions s r, ¬ (q.1 = 0 ∧ q.2 = 0)) :
    ∀ n s r, ¬ (s = 0 ∧ r = 0) → value nextOptions n s r = 0 := by
  intro n
  induction n with
  | zero =>
    intro s r hnonhit
    simp [value, hnonhit]
  | succ n ih =>
    intro s r hnonhit
    obtain ⟨q, hqmem, hqnonhit⟩ := hadv s r hnonhit
    have hqval : value nextOptions n q.1 q.2 = 0 := ih q.1 q.2 hqnonhit
    have hnonneg : ∀ x ∈ nextOptions s r,
        0 ≤ value nextOptions n x.1 x.2 := by
      intro x _
      by_cases hx : x.1 = 0 ∧ x.2 = 0
      · cases n with
        | zero => simp [value, hx]
        | succ n => simp [value, hx]
      · rw [ih x.1 x.2 hx]
    have hne : (nextOptions s r).Nonempty := ⟨q, hqmem⟩
    simp only [value, if_neg hnonhit, dif_pos hne]
    apply le_antisymm
    · calc (nextOptions s r).inf' _ (fun q => value nextOptions n q.1 q.2)
          ≤ value nextOptions n q.1 q.2 :=
            Finset.inf'_le _ hqmem
        _ = 0 := hqval
    · exact Finset.le_inf' _ _ (fun x hx => hnonneg x hx)

#print axioms product_lt_target
#print axioms covariance_at_least
#print axioms value_eq_zero_of_adversary

end CollatzConjecture.ProductCovarianceObstruction
