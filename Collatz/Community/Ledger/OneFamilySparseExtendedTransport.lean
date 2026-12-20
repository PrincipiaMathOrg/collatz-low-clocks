import Collatz.Community.Ledger.OneFamilySparseSourceTransport

namespace CollatzConjecture.OneFamilySparseExtendedTransport
open TriplingOneFamilySparseRequests OneFamilySparseSourceTransport
theorem walk_add (h j x : Nat) : walk (h + j) x = walk h (walk j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih (shortcutStep x)

theorem survival_iff (n h x : Nat) :
    drops n h x = false ↔ ∀ j ≤ h, walk j x = 0 ∨ n ≤ walk j x := by
  induction h generalizing x with
  | zero =>
    simp [drops, walk]
    omega
  | succ h ih =>
    constructor
    · intro good j bound
      have pair : (¬ (0 < x ∧ x < n)) ∧ drops n h (shortcutStep x) = false := by
        simpa [drops] using good
      cases j with
      | zero => change x = 0 ∨ n ≤ x; omega
      | succ j => exact (ih _).mp pair.2 j (by omega)
    · intro good
      have base := good 0 (by omega)
      change x = 0 ∨ n ≤ x at base
      have safe : ¬ (0 < x ∧ x < n) := by omega
      have tail := (ih (shortcutStep x)).mpr (fun j hj => good (j+1) (by omega))
      simp [drops, safe, tail]



private theorem step_bound (z : ℕ) : z ≤ 2*shortcutStep z := by
  unfold shortcutStep
  split
  · rename_i even
    obtain ⟨k,eqn⟩ := even
    omega
  · omega

private theorem walk_bound (k z : ℕ) : z ≤ 2^k * walk k z := by
  induction k generalizing z with
  | zero => simp [walk]
  | succ k ih =>
    calc z ≤ 2*shortcutStep z := step_bound z
         _ ≤ 2*(2^k*walk k (shortcutStep z)) := Nat.mul_le_mul_left 2 (ih _)
         _ = 2^(k+1)*walk (k+1) z := by simp [walk,pow_succ,Nat.mul_comm,Nat.mul_assoc]

private theorem walk_zero (k : ℕ) : walk k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [walk,shortcutStep] using ih

/-- A live source stays above the smaller donor threshold for an extra g clocks. -/
theorem extra_clocks {n y H g : ℕ} (margin : 2^g*y ≤ n) (live : drops n H n = false)
    {i : ℕ} (clock : i ≤ H+g) : walk i n = 0 ∨ y ≤ walk i n := by
  have cheap : y ≤ n := (Nat.le_mul_of_pos_left y (Nat.pow_pos (by decide) : 0 < 2^g)).trans margin
  have known := (survival_iff ..).mp live
  by_cases earlier : i ≤ H
  · exact (known i earlier).imp_right (Nat.le_trans cheap)
  · let k := i-H
    have eqn : i = k+H := by dsimp [k]; omega
    have len : k ≤ g := by dsimp [k]; omega
    rw [eqn,walk_add]
    rcases known H le_rfl with zero | high
    · exact Or.inl (by rw [zero,walk_zero])
    · right
      have power : 2^k ≤ 2^g := Nat.pow_le_pow_right (by decide) len
      have inequality := (Nat.mul_le_mul_right y power).trans
        (margin.trans (high.trans (walk_bound k (walk H n))))
      exact Nat.le_of_mul_le_mul_left inequality (Nat.pow_pos (by decide))

/-- The second source reaches the same state with a possible clock overrun paid by its size margin. -/
theorem retained {n y p q g : ℕ} (margin : 2^g*y ≤ n)
    (horizon : Nat.size y + q ≤ Nat.size n + p + g)
    (initial : ∀ j ≤ p, y ≤ walk j y) (contact : walk p y = walk q n)
    (live : drops n (Nat.size n) n = false) : drops y (Nat.size y) y = false := by
  apply (survival_iff ..).mpr
  intro j limit
  by_cases before : j ≤ p
  · exact Or.inr (initial j before)
  · have eqn : j = (j-p)+p := by omega
    have same : walk j y = walk ((j-p)+q) n := by
      calc walk j y = walk (j-p) (walk p y) := by conv_lhs => rw [eqn,walk_add]
           _ = walk ((j-p)+q) n := by rw [contact,walk_add]
    rw [same]
    exact extra_clocks margin live (by omega)

/-- The finite price census tests only the numerical source margin and the clock difference. -/
theorem retained_of_margin {n y p q g : ℕ} (positive : y ≠ 0) (margin : 2^g*y ≤ n)
    (clock : q ≤ p+2*g) (initial : ∀ j ≤ p, y ≤ walk j y)
    (contact : walk p y = walk q n) (live : drops n (Nat.size n) n = false) :
    drops y (Nat.size y) y = false := by
  have sizeBound := Nat.size_le_size margin
  have grow := Nat.size_shiftLeft positive g
  rw [Nat.shiftLeft_eq, Nat.mul_comm y] at grow
  exact retained margin (by omega) initial contact live

end CollatzConjecture.OneFamilySparseExtendedTransport
#print axioms CollatzConjecture.OneFamilySparseExtendedTransport.retained
#print axioms CollatzConjecture.OneFamilySparseExtendedTransport.retained_of_margin
