import Collatz.Community.Ledger.SuffixSafePricedCore

/-! Two finite layers suffice to rule out short walks in the strict-price
graph. The forward and reverse certificates may have different depths.
This implements @kelvinleung's bidirectional finite-core certificate idea. -/
namespace CollatzConjecture.SuffixSafeWallet.PricedCore

private theorem first_inside {C : Nat → Prop} (p : Walk x y) (h : FiniteCore.inside C p) : C x := by
  cases p with
  | nil => exact h
  | cons => exact h.1

/-- The two layer arrays only need to expand the cheap darts inside the given
filter up to their stated radii. Disjoint final layers certify the full strict
lower bound even for walks that go outside the true core. -/
theorem length_gt_of_separated_layers {C F : Nat → Prop} {limit x y a b : Nat}
    (closed : ∀ k, C k → C (shortcutStep k))
    (gates : ∀ n, 0 < n → TriplingMersenneSupport.S n → n < limit → C n ∧ C (9*n-1))
    (start : C x) (target : C y) (admits : ∀ k, C k → F k)
    (left right : Nat → Finset Nat)
    (monoL : Monotone left) (monoR : Monotone right)
    (seedL : x ∈ left 0) (seedR : y ∈ right 0)
    (growL : ∀ i < a, ∀ {u v}, u ∈ left i → F u → F v →
      (d : Dart u v) → d.col.price < limit → v ∈ left (i+1))
    (growR : ∀ i < b, ∀ {u v}, v ∈ right i → F u → F v →
      (d : Dart u v) → d.col.price < limit → u ∈ right (i+1))
    (separate : Disjoint (left a) (right b))
    (p : Walk x y) (cheap : p.allBelow limit) : a + b < p.length := by
  obtain ⟨q, inQ, cheapQ, lenQ⟩ := trim closed gates start target p cheap
  by_contra! h
  have revBall : ∀ {u v} (s : Walk u v), v ∈ right 0 → FiniteCore.inside C s →
      s.allBelow limit → s.length ≤ b → u ∈ right s.length := by
    intro u v s goal insideS cheapS bound
    induction s with
    | nil => exact goal
    | @cons u v w d tail ih =>
      change tail.length + 1 ≤ b at bound
      exact growR tail.length (by omega) (ih goal insideS.2 cheapS.2 (by omega))
        (admits _ insideS.1) (admits _ (first_inside tail insideS.2)) d cheapS.1
  have meet : ∀ {u v} (s : Walk u v) (i : Nat), i ≤ a → u ∈ left i → v ∈ right 0 →
      FiniteCore.inside C s → s.allBelow limit → i+s.length ≤ a+b →
      ∃ z, z ∈ left a ∧ z ∈ right b := by
    intro u v s
    induction s with
    | nil u =>
      intro i hi hu hv _ _ _
      exact ⟨u, monoL hi hu, monoR (Nat.zero_le _) hv⟩
    | @cons u v w d tail ih =>
      intro i hi hu hv insideS cheapS bound
      by_cases endL : i = a
      · subst i
        have hr := revBall (.cons d tail) hv insideS cheapS (by omega)
        exact ⟨u, hu, monoR (by omega : (Walk.cons d tail).length ≤ b) hr⟩
      · have step := growL i (by omega) hu (admits _ insideS.1)
            (admits _ (first_inside tail insideS.2)) d cheapS.1
        change i + (tail.length+1) ≤ a+b at bound
        exact ih (i+1) (by omega) step hv insideS.2 cheapS.2 (by omega)
  obtain ⟨z, hl, hr⟩ := meet q 0 (Nat.zero_le _) seedL seedR inQ cheapQ (by omega)
  exact Finset.disjoint_left.mp separate hl hr

#print axioms length_gt_of_separated_layers
end CollatzConjecture.SuffixSafeWallet.PricedCore
