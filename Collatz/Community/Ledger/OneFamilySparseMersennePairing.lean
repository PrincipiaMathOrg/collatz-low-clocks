import Collatz.Community.Ledger.OneFamilySparseDeadCylinder

namespace CollatzConjecture.OneFamilySparseMersennePairing

private theorem oddStep (a : ℕ) (h : 0 < a) :
    shortcutStep (2*a-1) = 3*a-1 := by
  unfold shortcutStep
  split <;> rename_i he <;> rw [Nat.even_iff] at he <;> omega

private theorem back {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (g a : ℕ) (ha : 0 < a) : P (2^g*a-1) ↔ P (3^g*a-1) := by
  induction g generalizing a with
  | zero => simp
  | succ g ih =>
    have hpos : 0 < 2^g*a := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) ha
    have eqn : shortcutStep (2^(g+1)*a-1)=2^g*(3*a)-1 := by
      rw [show 2^(g+1)*a=2*(2^g*a) by rw [pow_succ];ring,oddStep _ hpos]
      rw [show 3*(2^g*a)=2^g*(3*a) by ring]
    calc
      P _ ↔ P (shortcutStep (2^(g+1)*a-1)) := inv _
      _ ↔ P (2^g*(3*a)-1) := Iff.of_eq (congrArg P eqn)
      _ ↔ P (3^g*(3*a)-1) := ih _ (by omega)
      _ ↔ _ := by rw [pow_succ,show 3^g*(3*a)=(3^g*3)*a by ring]

private theorem two {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (v u : ℕ) (eqn : shortcutStep (shortcutStep v)=shortcutStep (shortcutStep u)) : P v ↔ P u :=
  (inv v).trans ((inv _).trans ((Iff.of_eq (congrArg P eqn)).trans ((inv _).symm.trans (inv u).symm)))



/-- Trading any power of two for the same power of three preserves the actual label. -/
theorem charge (g e a : ℕ) (ha : 0 < a) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    P (2^g*(3^e*a)-1) ↔ P (3^(g+e)*a-1) := by
  have pos : 0 < 3^e*a := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) ha
  rw [pow_add, Nat.mul_assoc]
  exact back inv g (3^e*a) pos

/-- The odd-part character selects an adjacent pair simultaneously on every compatible lift. -/
theorem selected (g a : ℕ) (ha : 0 < a) (phase : (3^g*a)%4=3)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    P (2^g*a-1) ↔ P (3*(2^g*a)-1) := by
  let z := 3^g*a
  have rz : z%4=3 := phase
  have same : P (z-1) ↔ P (3*z-1) := by
    apply two inv
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega
  have high := back inv g (3*a) (by omega)
  calc P (2^g*a-1) ↔ P (z-1) := back inv g a ha
       _ ↔ P (3*z-1) := same
       _ ↔ P (3*(2^g*a)-1) := by
         rw [show 3*(2^g*a)=2^g*(3*a) by ring,
             show 3*z=3^g*(3*a) by dsimp [z];ring]
         exact high.symm

#print axioms charge
#print axioms selected
end CollatzConjecture.OneFamilySparseMersennePairing
