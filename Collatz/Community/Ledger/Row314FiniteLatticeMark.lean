import Collatz.Community.Ledger.Row314PeriodicInvariant
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace CollatzConjecture.Row314FiniteLatticeMark

/-- Integer-coordinate vectors of the ambient Euclidean space. An even coordinate sum
is exactly membership in the integral sublattice D8 of E8. -/
structure Vector where
  x : ℤ
  y : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

def normSq (v : Vector) := v.x^2 + v.y^2 + v.a^2 + v.b^2 + v.c^2 + v.d^2 + v.e^2 + v.f^2

def inD8 (v : Vector) := Even (v.x+v.y+v.a+v.b+v.c+v.d+v.e+v.f)

def translate (v : Vector) (M : ℕ) : Vector := {v with x := v.x+M, y := v.y-M}

/-- The single named root period required of a pointwise radial binary mark.
This uses only positive shells in D8. -/
def RootPeriod (P : ℕ → Prop) (M : ℕ) :=
  ∀ v : Vector, ∀ n n' : ℕ, inD8 v → 0<n → 0<n' →
    normSq v=2*(n:ℤ) → normSq (translate v M)=2*(n':ℤ) → (P n ↔ P n')

private theorem parity (v : Vector) {n : ℕ} (on : normSq v=2*(n:ℤ)) : inD8 v := by
  have sq (z : ℤ) : z^2%2=z%2 := by
    rw [pow_two,Int.mul_emod]
    rcases (show z%2=0 ∨ z%2=1 by omega) with h|h <;> rw [h] <;> decide
  apply Int.even_iff.mpr
  have hx := sq v.x
  have hy := sq v.y
  have ha := sq v.a
  have hb := sq v.b
  have hc := sq v.c
  have hd := sq v.d
  have he := sq v.e
  have hf := sq v.f
  unfold normSq at on
  omega

theorem tail {P : ℕ → Prop} {M : ℕ} (hM : 0<M) (rule : RootPeriod P M) {n : ℕ}
    (hn : 0<n) (large : (M-1)^2≤2*n) : P (n+M) ↔ P n := by
  obtain ⟨a,b,c,d,squares⟩ := Nat.sum_four_squares (2*n-(M-1)^2)
  have eqn : ((a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2) + ((M-1:ℕ):ℤ)^2=2*(n:ℤ) := by
    exact_mod_cast (show a^2+b^2+c^2+d^2+(M-1)^2=2*n by omega)
  rw [show ((M-1:ℕ):ℤ)=(M:ℤ)-1 by omega] at eqn
  let v : Vector := ⟨1-(M:ℤ),0,a,b,c,d,0,0⟩
  have first : normSq v=2*(n:ℤ) := by
    dsimp [normSq,v]
    linarith
  have next : normSq (translate v M)=2*((n+M:ℕ):ℤ) := by
    dsimp [normSq,translate,v]
    linarith
  exact (rule v n (n+M) (parity v first) hn (by omega) first next).symm

theorem constant {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {M : ℕ}
    (hM : 0<M) (rule : RootPeriod P M) (n : ℕ) (hn : 0<n) : P n ↔ P 1 :=
  Row314PeriodicInvariant.constant inv (H:=(M-1)^2+1) hM
    (fun _ hx => tail hM rule (by omega) (by omega)) n hn

/-- Extremal binary shell totals force pointwise equality of a positive mark.
Only the integral D8 vectors and one nonzero root period enter. -/
theorem constant_of_weights {α : Type*} {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) {M : ℕ} (hM : 0<M)
    (shells : ℕ → Finset α) (embed : Vector → α) (w : α → ℝ)
    (accept : ∀ v : Vector, ∀ n : ℕ, inD8 v → 0<n → normSq v=2*(n:ℤ) → embed v ∈ shells n)
    (period : ∀ v : Vector, inD8 v → w (embed (translate v M))=w (embed v))
    (bounds : ∀ a, 0≤w a ∧ w a≤1)
    (marked : ∀ n, 0<n → P n → ∑ a ∈ shells n, w a = ((shells n).card : ℝ))
    (other : ∀ n, 0<n → ¬P n → ∑ a ∈ shells n, w a = 0) (n : ℕ) (hn : 0<n) :
    P n ↔ P 1 := by
  classical
  have extract (j : ℕ) (hj : 0<j) (a : α) (member : a ∈ shells j) :
      w a=if P j then 1 else 0 := by
    by_cases p : P j
    · rw [ite_eq_left p]
      have zero : ∑ b ∈ shells j, (1-w b)=0 := by
        rw [Finset.sum_sub_distrib,marked j hj p]
        simp
      have single := Finset.single_le_sum (s:=shells j) (f:=fun b => 1-w b)
        (fun b _ => sub_nonneg.mpr (bounds b).2) member
      rw [zero] at single
      linarith [(bounds a).2]
    · rw [ite_eq_right p]
      have single := Finset.single_le_sum (s:=shells j) (f:=w) (fun b _ => (bounds b).1) member
      rw [other j hj p] at single
      linarith [(bounds a).1]
  apply constant inv hM _ n hn
  intro v s t valid hs ht left right
  have old := extract s hs (embed v) (accept v s valid hs left)
  have next := extract t ht (embed (translate v M)) (accept _ t (parity _ right) ht right)
  have eqn := old.symm.trans ((period v valid).symm.trans next)
  by_cases ps : P s <;> by_cases pt : P t <;> simp [ps,pt] at eqn ⊢

/-- A single nonzero root period exists exactly in the constant-label case. -/
theorem finite_period_iff {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∃ M, 0<M ∧ RootPeriod P M) ↔ (∀ n, 0<n → (P n ↔ P 1)) := by
  constructor
  · rintro ⟨M,pos,period⟩
    exact constant inv pos period
  · intro same
    refine ⟨1,by decide,?_⟩
    intro _ n n' _ hn hn' _ _
    exact (same n hn).trans (same n' hn').symm

#print axioms finite_period_iff
#print axioms constant_of_weights
#print axioms tail
#print axioms constant
end CollatzConjecture.Row314FiniteLatticeMark
