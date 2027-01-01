import Collatz.Community.Ledger.Row314CoupledMinima

namespace CollatzConjecture.Row314CoupledMinimaClient
open Function
open Row314CoupledMinima (Minimum Pair)
open Row314CrossedFloorBatchCriterion (Remaining weight)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open TriplingFullHorizonResidual (Residual4)

noncomputable def mixed (A D c : ℕ) : ℕ := min (A * weight c) (D * V c)

theorem distinct {x s : ℕ} (p : Pair x s) : x ≠ s := by
  intro eqn
  subst s
  exact Nat.lt_irrefl _ p.strictThree

/-- The first Three buyer attains the combined minimum on its whole side of the price ratio. -/
theorem three_attains {x s A D : ℕ} (p : Pair x s) (wins : A*weight x ≤ D*s) :
    Minimum (mixed A D) x ∧ mixed A D x = A*weight x := by
  have val : mixed A D x = A*weight x :=
    min_eq_left (wins.trans (Nat.mul_le_mul_left D p.strictSparse.le))
  refine ⟨⟨p.three.fail, ?_⟩, val⟩
  intro c bad
  rw [val, ← min_eq_left wins]
  exact Row314CoupledMinima.all_weights p bad A D

/-- The first Sparse buyer attains the combined minimum on the other side. -/
theorem sparse_attains {x s A D : ℕ} (p : Pair x s) (wins : D*s ≤ A*weight x) :
    Minimum (mixed A D) s ∧ mixed A D s = D*s := by
  have val : mixed A D s = D*s := by
    unfold mixed
    rw [p.physical, min_eq_right (wins.trans (Nat.mul_le_mul_left A p.strictThree.le))]
  refine ⟨⟨p.sparse.fail, ?_⟩, val⟩
  intro c bad
  rw [val, ← min_eq_right wins]
  exact Row314CoupledMinima.all_weights p bad A D

/-- No third payer is needed to realize any nonnegative integral mixture. -/
theorem attained {x s : ℕ} (p : Pair x s) (A D : ℕ) :
    ∃ z, (z=x ∨ z=s) ∧ Minimum (mixed A D) z ∧
      mixed A D z = min (A*weight x) (D*s) := by
  rcases le_total (A*weight x) (D*s) with l|r
  · obtain ⟨m,v⟩ := three_attains p l
    exact ⟨x, Or.inl rfl, m, v.trans (min_eq_left l).symm⟩
  · obtain ⟨m,v⟩ := sparse_attains p r
    exact ⟨s, Or.inr rfl, m, v.trans (min_eq_right r).symm⟩

/-- With the two actual prices as opposite multipliers, both buyers attain the same minimum. -/
theorem exact_tie {x s : ℕ} (p : Pair x s) :
    Minimum (mixed s (weight x)) x ∧ Minimum (mixed s (weight x)) s ∧
      mixed s (weight x) x = s*weight x ∧ mixed s (weight x) s = s*weight x := by
  have eqn : s*weight x = weight x*s := Nat.mul_comm ..
  obtain ⟨mx,vx⟩ := three_attains p eqn.le
  obtain ⟨ms,vs⟩ := sparse_attains p eqn.ge
  exact ⟨mx,ms,vx,vs.trans eqn.symm⟩

/-- Paying either of the two tied rooted comparisons suffices at the original interfaces. -/
theorem either_tied_payer (pay : ∀ x s, Pair x s →
    Minimum (mixed s (weight x)) x → Minimum (mixed s (weight x)) s →
    Q ReachesOne x ∨ Q ReachesOne s) :
    Remaining ReachesOne ∧ OneFamilyResidual.StepOn Residual4 := by
  have all (n : ℕ) (pos : 0<n) : ReachesOne n := by
    by_contra missing
    obtain ⟨x,s,p⟩ := Row314CoupledMinima.witnesses pos missing
    obtain ⟨mx,ms,_,_⟩ := exact_tie p
    exact (pay x s p mx ms).elim p.three.fail.2.2 p.sparse.fail.2.2
  constructor
  · intro h _ _ _ _ _
    have pos : 0 < Row314CommonRank.parent h := by unfold Row314CommonRank.parent; omega
    exact ⟨fun _ => all _ (by omega), fun _ => all _ pos⟩
  · intro P inv B pos _ _ _
    have label (n : ℕ) (hn : 0<n) : P n ↔ P 1 := by
      obtain ⟨t,hit⟩ := (reachesOne_iff_shortcut n).mp (all n hn)
      have path (k : ℕ) : ∀ x, P x ↔ P (shortcutStep^[k] x) := by
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          simpa only [Function.iterate_succ_apply] using (inv x).trans (ih (shortcutStep x))
      simpa only [hit] using path t n
    exact (label B pos).trans (label (9*B-1) (by omega)).symm

#print axioms attained
#print axioms exact_tie
#print axioms either_tied_payer
end CollatzConjecture.Row314CoupledMinimaClient
