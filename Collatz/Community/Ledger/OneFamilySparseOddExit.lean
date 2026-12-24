import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.OneFamilySparseOddExit

private def Flanks (P : ℕ → Prop) (n : ℕ) : Prop :=
  (P (2*n-1) ↔ P (n-1)) ∨ (P (2*n-1) ↔ P (4*n-1))

private theorem edge {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {a b : ℕ} (h : shortcutStep a = b) : P a ↔ P b := h ▸ inv a

private theorem odd_base {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (n : ℕ) (odd : n%2=1) : Flanks P n := by
  let k := n/4
  have spec : n=4*k+1 ∨ n=4*k+3 := by dsimp [k]; omega
  rcases spec with hi | hi
  · right
    have center : P (2*n-1) ↔ P (9*k+2) :=
      (edge inv (show shortcutStep (2*n-1)=12*k+2 by simp only [shortcutStep,Nat.even_iff]; split <;> omega)).trans
      ((edge inv (show shortcutStep (12*k+2)=6*k+1 by simp only [shortcutStep,Nat.even_iff]; split <;> omega)).trans
      (edge inv (show shortcutStep (6*k+1)=9*k+2 by simp only [shortcutStep,Nat.even_iff]; split <;> omega)))
    have upper : P (4*n-1) ↔ P (9*k+2) :=
      (edge inv (show shortcutStep (4*n-1)=24*k+5 by simp only [shortcutStep,Nat.even_iff]; split <;> omega)).trans
      ((edge inv (show shortcutStep (24*k+5)=36*k+8 by simp only [shortcutStep,Nat.even_iff]; split <;> omega)).trans
      ((edge inv (show shortcutStep (36*k+8)=18*k+4 by simp only [shortcutStep,Nat.even_iff]; split <;> omega)).trans
      (edge inv (show shortcutStep (18*k+4)=9*k+2 by simp only [shortcutStep,Nat.even_iff]; split <;> omega))))
    exact center.trans upper.symm
  · left
    have center : P (2*n-1) ↔ P (3*k+2) :=
      (edge inv (show shortcutStep (2*n-1)=12*k+8 by simp only [shortcutStep,Nat.even_iff]; split <;> omega)).trans
      ((edge inv (show shortcutStep (12*k+8)=6*k+4 by simp only [shortcutStep,Nat.even_iff]; split <;> omega)).trans
      (edge inv (show shortcutStep (6*k+4)=3*k+2 by simp only [shortcutStep,Nat.even_iff]; split <;> omega)))
    have lower : P (n-1) ↔ P (3*k+2) :=
      (edge inv (show shortcutStep (n-1)=2*k+1 by simp only [shortcutStep,Nat.even_iff]; split <;> omega)).trans
      (edge inv (show shortcutStep (2*k+1)=3*k+2 by simp only [shortcutStep,Nat.even_iff]; split <;> omega))
    exact center.trans lower.symm

private theorem double {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (n : ℕ) (pos : 0<n) (next : Flanks P (3*n)) : Flanks P (2*n) := by
  have mid : P (2*(2*n)-1) ↔ P (2*(3*n)-1) :=
    edge inv (show shortcutStep (2*(2*n)-1) = 2*(3*n)-1 by simp only [shortcutStep,Nat.even_iff]; split <;> omega)
  rcases next with lo | hi
  · left
    have e : P (2*n-1) ↔ P (3*n-1) :=
      edge inv (show shortcutStep (2*n-1)=3*n-1 by simp only [shortcutStep,Nat.even_iff]; split <;> omega)
    exact (mid.trans lo).trans e.symm
  · right
    have e : P (4*(2*n)-1) ↔ P (4*(3*n)-1) :=
      edge inv (show shortcutStep (4*(2*n)-1)=4*(3*n)-1 by simp only [shortcutStep,Nat.even_iff]; split <;> omega)
    exact (mid.trans hi).trans e.symm

/-- For an invariant predicate the middle positive translate has at least one of the two neighbouring labels. -/
theorem flanks (n : ℕ) (hn : 0<n) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (P (2*n-1) ↔ P (n-1)) ∨ (P (2*n-1) ↔ P (4*n-1)) := by
  have all (k : ℕ) : ∀ a : ℕ, 0<k → 0<a → a%2=1 → Flanks P (k*a) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a hk ha odd
      by_cases ev : k%2=0
      · have pos : 0<k/2 := by omega
        have next := ih (k/2) (by omega) (3*a) pos (by omega) (by omega)
        have eq : k*a=2*((k/2)*a) := by
          calc k*a = (2*(k/2))*a := congrArg (fun t : ℕ => t*a) (by omega)
               _ = _ := by ring
        rw [eq]
        apply double inv _ (Nat.mul_pos pos ha)
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using next
      · apply odd_base inv
        have oddk : k%2=1 := by omega
        rw [Nat.mul_mod,oddk,odd]
  simpa only [Nat.mul_one,Flanks] using all n 1 hn (by decide) (by decide)

/-- Pay F−1 from the positive half-sized exit when F is odd and the two neighbouring translates when F is even. -/
theorem label_of_flanks (F : ℕ) (hf : 2<F) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (odd : F%2=1 → (P ((F-1)/2) ↔ P 1))
    (lower : F%2=0 → (P (F/2-1) ↔ P 1))
    (upper : F%2=0 → (P (2*F-1) ↔ P 1)) : P (F-1) ↔ P 1 := by
  by_cases ev : F%2=0
  · have h := flanks (F/2) (by omega) inv
    rw [show 2*(F/2)-1=F-1 by omega, show 4*(F/2)-1=2*F-1 by omega] at h
    rcases h with lo | hi
    · exact lo.trans (lower ev)
    · exact hi.trans (upper ev)
  · have h : shortcutStep (F-1)=(F-1)/2 := by
      simp only [shortcutStep,Nat.even_iff]; split <;> omega
    exact (edge inv h).trans (odd (by omega))

#print axioms flanks
#print axioms label_of_flanks
end CollatzConjecture.OneFamilySparseOddExit
