import Collatz.Community.Ledger.OneFamilySparseDeadCylinder

namespace CollatzConjecture.OneFamilySparseMersenneMiddle
open Function
private theorem oddStep (a : ℕ) (h : 0 < a) :
    shortcutStep (2*a-1) = 3*a-1 := by
  unfold shortcutStep
  split <;> rename_i he <;> rw [Nat.even_iff] at he <;> omega

private theorem dcompose (v : ℕ) (hv : 0 < v) :
    ∃ g a : ℕ, v = 2^g*a ∧ a%2=1 := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases even : v%2=0
    · obtain ⟨g,a,eqn,odd⟩ := ih (v/2) (by omega) (by omega)
      refine ⟨g+1,a,?_,odd⟩
      calc v = 2*(v/2) := by omega
           _ = 2^(g+1)*a := by rw [eqn,pow_succ];ring
    · exact ⟨0,v,by simp,by omega⟩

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

private theorem odd_middle (a : ℕ) (odd : a%2=1) {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (P (3*a-1) ↔ P (a-1)) ∨ (P (3*a-1) ↔ P (9*a-1)) := by
  by_cases low : a%4=3
  · left; apply two inv
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega
  · right; apply two inv
    simp only [shortcutStep,Nat.even_iff]
    split_ifs <;> omega

private theorem odd_power (g : ℕ) : (3^g)%2=1 := by
  induction g with
  | zero => decide
  | succ g ih => rw [pow_succ,Nat.mul_mod,ih]

/-- One of the two outer original labels equals the middle for every positive multiplier. -/
theorem middle (v : ℕ) (hv : 0 < v) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (P (3*v-1) ↔ P (v-1)) ∨ (P (3*v-1) ↔ P (9*v-1)) := by
  obtain ⟨g,a,eqn,odd⟩ := dcompose v hv
  have ha : 0<a := by omega
  have r (c : ℕ) (hc : 0 < c) : P (c*v-1) ↔ P (c*(3^g*a)-1) := by
    calc P (c*v-1) ↔ P (2^g*(c*a)-1) := by rw [eqn,show c*(2^g*a)=2^g*(c*a) by ring]
         _ ↔ P (3^g*(c*a)-1) := back inv _ _ (Nat.mul_pos hc ha)
         _ ↔ _ := by rw [show 3^g*(c*a)=c*(3^g*a) by ring]
  have b1 : P (v-1) ↔ P (3^g*a-1) := by simpa using r 1 (by decide)
  have pp := odd_power g
  have par : (3^g*a)%2=1 := by rw [Nat.mul_mod,pp,odd]
  rcases odd_middle _ par inv with h | h
  · exact Or.inl ((r 3 (by decide)).trans (h.trans b1.symm))
  · exact Or.inr ((r 3 (by decide)).trans (h.trans (r 9 (by decide)).symm))

theorem upper_of_outer (s : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (earlier : P (8*s) ↔ P 1) (small : P (24*s+20) ↔ P 1) : P (24*s+16) ↔ P 1 := by
  have path (n : ℕ) : P n ↔ P (shortcutStep (shortcutStep (shortcutStep n))) :=
    (inv n).trans ((inv _).trans (inv _))
  have a : shortcutStep (shortcutStep (shortcutStep (8*s))) = (s+1)-1 := by
    simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
  have b : shortcutStep (shortcutStep (shortcutStep (24*s+16))) = 3*(s+1)-1 := by
    simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
  have c : shortcutStep (shortcutStep (shortcutStep (24*s+20))) = 9*(s+1)-1 := by
    simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega
  rw [path,a] at earlier
  rw [path,c] at small
  rw [path,b]
  rcases middle (s+1) (by omega) inv with h|h
  · exact h.trans earlier
  · exact h.trans small

#print axioms middle
#print axioms upper_of_outer
end CollatzConjecture.OneFamilySparseMersenneMiddle
