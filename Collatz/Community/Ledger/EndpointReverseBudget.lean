import Collatz.Ledger.OddMergerObstruction

/-! A finite necessary condition on low endpoints for any shortcut prefix.
A table bounds the cost of going backwards through a odd predecessors to
a unit modulo three. Only local inequalities are needed. -/
namespace CollatzConjecture.EndpointReverseBudget
open Function
set_option autoImplicit false

def cost (L : ℕ → ℕ → ℕ) (a y : ℕ) : ℕ := L a (y % 3^(a+1))

/-- All inequalities are on finite residues. Entries outside the given
depth and their moduli are immaterial. -/
structure Valid (L : ℕ → ℕ → ℕ) (D : ℕ) : Prop where
  start : ∀ r < 3, r ≠ 0 → L 0 r = 0
  dbl : ∀ a ≤ D, ∀ r < 3^(a+1), L a r ≤ cost L a (2*r) + 1
  odd : ∀ a < D, ∀ r < 3^(a+2), r % 3 = 2 →
    L (a+1) r ≤ cost L a ((2*r-1)/3) + 1

theorem last_count (h n : ℕ) :
    shortcutOddCount (h+1) n = shortcutOddCount h n +
      if Even (shortcutStep^[h] n) then 0 else 1 := by
  induction h generalizing n with
  | zero => simp [shortcutOddCount]; rfl
  | succ h ih =>
    conv => rhs; lhs; rw [shortcutOddCount]
    rw [shortcutOddCount, ih, iterate_succ_apply]
    omega

theorem undo_odd {L : ℕ → ℕ → ℕ} {D a x y : ℕ}
    (ok : Valid L D) (ha : a < D) (he : 2*y = 3*x+1) :
    cost L (a+1) y ≤ cost L a x + 1 := by
  let m := 3^(a+1)
  let r := y % 3^(a+2)
  have hm : 3^(a+2) = 3*m := by dsimp [m]; ring
  have split : r + 3*(m*(y/3^(a+2))) = y := by
    rw [← mul_assoc, ← hm]
    exact Nat.mod_add_div _ _
  have hr : r % 3 = 2 := by omega
  have sub : (2*r-1)/3 + 2*(m*(y/3^(a+2))) = x := by omega
  have eq : cost L a ((2*r-1)/3) = cost L a x := by
    conv => rhs; rw [← sub, mul_left_comm 2 m]
    unfold cost
    dsimp [m]
    rw [Nat.add_mul_mod_self_left]
  exact (ok.odd a ha r (Nat.mod_lt _ (by positivity)) hr).trans_eq (congrArg (·+1) eq)

/-- A prefix of length h with k>a odds must fit the table budget
h-k+a, regardless of the size of the initial integer. -/
theorem necessary {L : ℕ → ℕ → ℕ} {D : ℕ} (ok : Valid L D) (h n a : ℕ)
    (da : a ≤ D) (hk : a < shortcutOddCount h n) :
    cost L a (shortcutStep^[h] n) + shortcutOddCount h n ≤ h+a := by
  induction h generalizing a with
  | zero => simp [shortcutOddCount] at hk
  | succ h ih =>
    rw [last_count] at hk ⊢
    rw [iterate_succ_apply']
    let x := shortcutStep^[h] n
    let y := shortcutStep x
    have le := shortcutOddCount_le h n
    by_cases e : Even (shortcutStep^[h] n)
    · rw [ite_eq_left e] at hk ⊢
      have hx : 2*y = x := by
        have ev : Even x := e
        simp only [y,shortcutStep,ite_eq_left ev]
        rw [Nat.even_iff] at ev
        omega
      have v := ok.dbl a da (y % 3^(a+1)) (Nat.mod_lt _ (by positivity))
      have eq : cost L a (2*(y % 3^(a+1))) = cost L a x := by
        rw [← hx]
        unfold cost
        rw [Nat.mul_mod_mod]
      rw [eq] at v
      have b : cost L a y ≤ cost L a x + 1 := v
      have t : cost L a x + shortcutOddCount h n ≤ h+a := ih a da (by omega)
      change cost L a y + _ ≤ _
      omega
    · rw [ite_eq_right e] at hk ⊢
      have hx : 2*y = 3*x+1 := by
        have ev : ¬ Even x := e
        simp only [y,shortcutStep,ite_eq_right ev]
        rw [Nat.even_iff] at ev
        omega
      change cost L a y + _ ≤ _
      cases a with
      | zero =>
        have zz : cost L 0 y = 0 := ok.start (y%3) (by omega) (by omega)
        omega
      | succ a =>
        have b := undo_odd ok (show a < D by omega) hx
        have t : cost L a x + shortcutOddCount h n ≤ h+a := ih a (by omega) (by omega)
        omega

#print axioms necessary
end CollatzConjecture.EndpointReverseBudget
