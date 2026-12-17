import Collatz.Community.Ledger.OneFamilySparseVariableClockBuyers

namespace CollatzConjecture.OneFamilySparseIssuedChartSelection
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilySparseVariableClockBuyers
open private replay result move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

private theorem label (b d a s : ℕ) (p : Arm) (ok : armOK b d a s p = true)
    (k m : ℕ) (cap : b + d*k < 196609*m) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (smaller : ∀ y, 0 < y → y < m → (P y ↔ P 1)) : P (a+s*k) ↔ P 1 := by
  obtain ⟨pos, fee, rate, left, right⟩ := of_decide_eq_true ok
  have budget : 196609*(p.sender+p.stride*k) ≤ b+d*k := by
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add fee (Nat.mul_le_mul_right k rate)
  have under : p.sender + p.stride*k < m := by omega
  have same := (result _ _ _ _ _ k left).trans (result _ _ _ _ _ k right).symm
  exact (move inv same).trans (smaller _ (Nat.add_pos_left pos _) under)

/-- A chart selected at the inner buyer is payable from the least opposing source,
even when the outside induction gives no Below at the inner buyer. -/
theorem issued (r : RequestRay) (mem : r ∈ paperRequests) (j : ℕ)
    (c : Chart) (ok : good c = true)
    (hit : HeightOneSparseJacobiOriginal.Accepts (parent r j) c.base (period c))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (smaller : ∀ y, 0 < y → y < source r j → (P y ↔ P 1)) : Q P (parent r j) := by
  have cap := ((OneFamilyPaperRequestBounds.paper_ray_bounds r mem).2 j).2.2
  obtain ⟨k, point⟩ := (HeightOneSparseJacobiOriginal.actual_membership
    (parent r j) c.base c.twos c.threes).mp hit
  change parent r j = c.base + period c*k at point
  rw [point] at cap ⊢
  obtain ⟨pos, lo, hi⟩ := of_decide_eq_true ok
  have front := label _ _ _ _ _ lo k _ cap inv smaller
  have back := label _ _ _ _ _ hi k _ cap inv smaller
  change P (c.base+period c*k) ↔ P (9*(c.base+period c*k)-1)
  rw [show 9*(c.base+period c*k)-1 = (9*c.base-1)+(9*period c)*k by
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega]
  exact front.trans back.symm

#print axioms issued
end CollatzConjecture.OneFamilySparseIssuedChartSelection
