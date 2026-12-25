import Collatz.Community.Ledger.HeightOneLiteralRefinements
import Collatz.Community.Ledger.MonksArithmetic

namespace CollatzConjecture.HeightOneAdjacentComponents
open Function

/-- Both adjacent endpoints enter any prescribed positive ordinary component
inside any prescribed mixed prefix. The selected parameter is arbitrarily large. -/
theorem representative (n t d z bound : ℕ) (pos : 0 < n) :
    ∃ k h p q : ℕ, let i := t+2^d*3^z*k
      bound < i ∧ shortcutStep^[h] (39+288*i)=shortcutStep^[h] (40+288*i) ∧
      collatzStep^[p] n=collatzStep^[q] (39+288*i) := by
  obtain ⟨r,e,h,cover⟩:=HeightOneRelativeWords.adjacent t d z
  let A := 39+288*(t+2^d*3^z*r)
  let B := 288*2^d*3^z*2^e
  obtain ⟨j,p,q,big,component⟩:=Monks.progression_merger_above A B n (39+288*bound) (by dsimp [B]; positivity) pos
  let k := r+2^e*j
  have id : A+B*j=39+288*(t+2^d*3^z*k) := by dsimp [A,B,k];ring
  rw [id] at big component
  exact ⟨k,h,p,q,by dsimp only; exact ⟨by omega,cover j,component⟩⟩

private theorem ordinary_inv (P : ℕ → Prop) (inv : ∀ x, P x ↔ P (shortcutStep x)) (x : ℕ) :
    P x ↔ P (collatzStep x) := by
  by_cases e : Even x
  · simpa [collatzStep,shortcutStep,e] using inv x
  · have odd : x%2≠0 := fun hit => e (Nat.even_iff.mpr hit)
    have evenNext : Even (3*x+1) := by rw [Nat.even_iff];omega
    have a:=inv x
    have b:=inv (3*x+1)
    simp only [shortcutStep,e,ite_false] at a
    simp only [shortcutStep,evenNext,ite_true] at b
    simpa [collatzStep,e] using a.trans b.symm

private theorem iter_labels (P : ℕ → Prop) (f : ℕ → ℕ) (inv : ∀ x, P x ↔ P (f x))
    (q n : ℕ) : P n ↔ P (f^[q] n) := by
  induction q generalizing n with
  | zero => exact Iff.rfl
  | succ q ih => rw [iterate_succ_apply]; exact (inv n).trans (ih _)

/-- Every realized positive label can occur simultaneously on both endpoints
arbitrarily far along every mixed cylinder. -/
theorem twin_labels (P : ℕ → Prop) (inv : ∀ x, P x ↔ P (shortcutStep x))
    (n t d z bound : ℕ) (pos : 0 < n) :
    ∃ k : ℕ, let i := t+2^d*3^z*k
      bound < i ∧ (P n ↔ P (39+288*i)) ∧ (P n ↔ P (40+288*i)) := by
  obtain ⟨k,h,p,q,hit⟩ := representative n t d z bound pos
  obtain ⟨big,split,meet⟩:=hit
  let i := t+2^d*3^z*k
  have left := iter_labels P _ (ordinary_inv P inv) p n
  have left' := iter_labels P _ (ordinary_inv P inv) q (39+288*i)
  have right := iter_labels P _ inv h (39+288*i)
  have right' := iter_labels P _ inv h (40+288*i)
  rw [meet] at left
  rw [split] at right
  have place : P n ↔ P (39+288*i) := left.trans left'.symm
  exact ⟨k,big,place,place.trans (right.trans right'.symm)⟩

/-- A positive invariant separation produces both equal colour patterns on the
actual adjacent comparison in every mixed prefix, regardless of its cutoff. -/
theorem oscillation {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {yes no : ℕ} (py : 0 < yes) (pn : 0 < no) (y : P yes) (n : ¬P no)
    (t d z bound : ℕ) :
    (∃ k : ℕ, let i:=t+2^d*3^z*k; bound < i ∧ P (39+288*i) ∧ P (40+288*i)) ∧
    (∃ k : ℕ, let i:=t+2^d*3^z*k; bound < i ∧ ¬P (39+288*i) ∧ ¬P (40+288*i)) := by
  obtain ⟨i,b1,l1,r1⟩:=twin_labels P inv yes t d z bound py
  obtain ⟨j,b2,l2,r2⟩:=twin_labels P inv no t d z bound pn
  exact ⟨⟨i,b1,l1.mp y,r1.mp y⟩,⟨j,b2,fun yes' => n (l2.mpr yes'),fun yes' => n (r2.mpr yes')⟩⟩

#print axioms representative
#print axioms twin_labels
#print axioms oscillation
end CollatzConjecture.HeightOneAdjacentComponents
