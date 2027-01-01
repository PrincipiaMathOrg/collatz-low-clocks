import Collatz.Community.Ledger.Row314SmallerTransfers

namespace CollatzConjecture.Row314BoardCrestTriple

private theorem stepEven (x : ℕ) : shortcutStep (2*x) = x := by
  have even : Even (2*x) := ⟨x, by omega⟩
  simp [shortcutStep, even]

private theorem stepOdd (x : ℕ) : shortcutStep (2*x+1) = 3*x+2 := by
  have odd : ¬ Even (2*x+1) := by rintro ⟨t, ht⟩; omega
  simp [shortcutStep, odd]
  omega

private theorem stepBefore (x : ℕ) (pos : 0 < x) :
    shortcutStep (2*x-1) = 3*x-1 := by
  have eq : 2*x-1 = 2*(x-1)+1 := by omega
  rw [eq, stepOdd]
  omega

private theorem endPair (r : ℕ) :
    shortcutStep r = shortcutStep (3*r+1) ∨
    shortcutStep (3*r+1) = shortcutStep (9*r+4) := by
  by_cases even : r%2=0
  · obtain ⟨t, rfl⟩ : ∃ t, r=2*t := ⟨r/2,by omega⟩
    right
    rw [show 3*(2*t)+1 = 2*(3*t)+1 by omega,stepOdd,
        show 9*(2*t)+4=2*(9*t+2) by omega,stepEven]
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, r=2*t+1 := ⟨r/2,by omega⟩
    left
    rw [stepOdd,show 3*(2*t+1)+1=2*(3*t+2) by omega,stepEven]

private def fork (x : ℕ) : Prop :=
  ∃ h : ℕ, shortcutStep^[h] (x-1) = shortcutStep^[h] (3*x-1) ∨
            shortcutStep^[h] (3*x-1) = shortcutStep^[h] (9*x-1)

private theorem fromDouble (x : ℕ) (pos : 0 < x) (later : fork (3*x)) : fork (2*x) := by
  obtain ⟨h,hit⟩ := later
  refine ⟨h+1, ?_⟩
  simp only [Function.iterate_succ_apply]
  rw [stepBefore x pos, show 3*(2*x)-1=2*(3*x)-1 by omega,stepBefore (3*x) (by omega),
      show 9*(2*x)-1=2*(9*x)-1 by omega,stepBefore (9*x) (by omega)]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hit

private theorem fromOdd (r : ℕ) : fork (2*r+1) := by
  refine ⟨2, ?_⟩
  simpa only [show 2*r+1-1=2*r by omega,show 3*(2*r+1)-1=2*(3*r+1) by omega,
    show 9*(2*r+1)-1=2*(9*r+4) by omega, Function.iterate_succ_apply,
    Function.iterate_zero_apply,stepEven] using endPair r

private theorem scaled (n : ℕ) : 0<n → ∀ b : ℕ, b%2=1 → fork (n*b) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn b hb
    by_cases e : n%2=0
    · have pos : 0<n/2 := by omega
      have mul : n=2*(n/2) := by omega
      have ob : (3*b)%2=1 := by omega
      have hit := ih (n/2) (by omega) pos (3*b) ob
      have eq : n*b = 2*((n/2)*b) := by rw [← Nat.mul_assoc, ← mul]
      rw [eq]
      apply fromDouble
      · exact Nat.mul_pos pos (by omega)
      · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hit
    · have no : n%2=1 := by omega
      have odd : (n*b)%2=1 := by rw [Nat.mul_mod,no,hb]
      obtain ⟨r,hr⟩ : ∃ r, n*b=2*r+1 := ⟨(n*b)/2,by omega⟩
      rw [hr]
      exact fromOdd r

/-- Two consecutive members of the three arms meet at the same actual shortcut clock. -/
theorem synchronous (y : ℕ) : ∃ h : ℕ,
    shortcutStep^[h] y = shortcutStep^[h] (3*y+2) ∨
    shortcutStep^[h] (3*y+2) = shortcutStep^[h] (9*y+8) := by
  have hit := scaled (y+1) (by omega) 1 (by decide)
  simpa only [Nat.mul_one, fork, show y+1-1=y by omega,
    show 3*(y+1)-1=3*y+2 by omega, show 9*(y+1)-1=9*y+8 by omega] using hit

theorem meets (y : ℕ) : Row314SmallerTransfers.Meets y (3*y+2) ∨
    Row314SmallerTransfers.Meets (3*y+2) (9*y+8) := by
  obtain ⟨h, left | right⟩ := synchronous y
  · exact Or.inl ⟨h,h,left⟩
  · exact Or.inr ⟨h,h,right⟩

#print axioms synchronous
#print axioms meets
end CollatzConjecture.Row314BoardCrestTriple
