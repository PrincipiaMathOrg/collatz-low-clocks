import Collatz.Community.Ledger.CofactoredEvenHelpers
namespace CollatzConjecture.SignedSevenBlocks
open Function

private theorem first (z : ℕ) (pos : 0<z) :
    shortcutStep (8*z-7)=12*z-10 ∧ shortcutStep (12*z-10)=6*z-5 ∧ shortcutStep (6*z-5)=9*z-7 := by
  simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega

theorem blocks (m z : ℕ) (pos : 8≤z) :
    shortcutStep^[3*m] (8^m*z-7)=9^m*z-7 ∧
    ∀ i≤3*m, 3*(8^m*z)≤4*(shortcutStep^[i] (8^m*z-7)+7) := by
  induction m generalizing z with
  | zero =>
    simp only [Nat.mul_zero,pow_zero,one_mul,iterate_zero,id_eq,Nat.le_zero]
    exact ⟨True.intro,fun i h=>by subst i;simp;omega⟩
  | succ m ih=>
    let a:=8^m*z
    have p8 : 0<(8:ℕ)^m := pow_pos (by decide) _
    have pa : 0<a := Nat.mul_pos p8 (by omega)
    have L : 8^(m+1)*z=8*a := by unfold a;rw [pow_succ];ring
    have L' : 9*a=8^m*(9*z) := by unfold a;ring
    have E : 9^(m+1)*z=9^m*(9*z) := by rw [pow_succ];ring
    have step:=first a pa
    have three : shortcutStep^[3] (8*a-7)=9*a-7 := by
      change shortcutStep (shortcutStep (shortcutStep (8*a-7)))=9*a-7
      rw [step.1,step.2.1,step.2.2]
    obtain ⟨ex,floor⟩:=ih (9*z) (by omega)
    rw [L,E,show 3*(m+1)=3*m+3 by omega]
    constructor
    · rw [iterate_add_apply,three,L',ex]
    intro i li
    by_cases short : i<3
    · interval_cases i
      · simp;omega
      · change _≤4*(shortcutStep (8*a-7)+7);rw [step.1];omega
      · change _≤4*(shortcutStep (shortcutStep (8*a-7))+7);rw [step.1,step.2.1];omega
    let j:=i-3
    have eq : i=j+3 := by unfold j;omega
    have tail:=floor j (by unfold j;omega)
    rw [eq,iterate_add_apply,three,L']
    rw [←L'] at tail ⊢;omega

#print axioms blocks
end CollatzConjecture.SignedSevenBlocks
