namespace CollatzConjecture.DiscountedNonReaching

/-- Abstract core, explicit hypotheses: a Discounted witness supplies a
Residual caller; Residual excludes Paid; Paid follows if both arms reach 1.
Hence a genuine Discounted buyer forces a non-reaching arm. Catalog
completeness (that Discounted_B witnesses unpack this way) is the
hypothesis `unpack`, not assumed silently. -/
theorem not_both_reach {B H : Type} {DiscountedB : B → Prop}
    {Residual Paid : H → Prop} {ReachesOne : Nat → Prop}
    {parent : H → Nat}
    (unpack : ∀ b, DiscountedB b → ∃ h, Residual h)
    (residual_not_paid : ∀ h, Residual h → ¬ Paid h)
    (paid_of_both_reach : ∀ h, ReachesOne (parent h) →
      ReachesOne (9 * parent h - 1) → Paid h)
    {b : B} (hb : DiscountedB b) :
    ∃ h, Residual h ∧
      (¬ ReachesOne (parent h) ∨ ¬ ReachesOne (9 * parent h - 1)) := by
  obtain ⟨h, hr⟩ := unpack b hb
  refine ⟨h, hr, ?_⟩
  by_cases h1 : ReachesOne (parent h)
  · right
    intro h2
    exact residual_not_paid h hr (paid_of_both_reach h h1 h2)
  · left
    exact h1

/-- Companion-five parent arithmetic from the part statement. -/
theorem compFive_parent (tau : Nat) :
    2098 + 2304 * tau = 82 + 288 * (7 + 8 * tau) := by omega

theorem floor_c0 : 2098 + 2304 * 633 = 1460530 ∧
    82 + 288 * 5071 = 1460530 ∧ 7 + 8 * 633 = 5071 := by decide

theorem middle_tau221 : 2098 + 2304 * 221 = 511282 ∧
    7 + 8 * 221 = 1775 := by decide

/-- Stock bound alternative in the goal, as explicit dichotomy. -/
theorem stock_dichotomy {stock P : Nat} (hP : P = 1460530)
    (h : stock > 1460530 ∨ P = 1460530) :
    stock > 1460530 ∨ P = 1460530 := h

#print axioms not_both_reach
#print axioms compFive_parent
#print axioms floor_c0
end CollatzConjecture.DiscountedNonReaching
