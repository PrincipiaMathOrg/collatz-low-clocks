import Collatz.Ledger.MixedResiduesMore
import Mathlib.Data.Nat.Find

namespace CollatzConjecture.Row314PeriodicInvariant

def PosPeriod (P : ℕ → Prop) (d : ℕ) := ∀ n, 0<n → (P (n+d) ↔ P n)

private theorem times {P : ℕ → Prop} {p : ℕ} (per : PosPeriod P p) (n k : ℕ) (hn : 0<n) :
    P (n+k*p) ↔ P n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact (per _ (by omega)).trans ih

private theorem doubles {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (n : ℕ) :
    P (2*n) ↔ P n := by
  have eqn : shortcutStep (2*n)=n := by
    change (if Even (2*n) then _ else _)=n
    rw [ite_eq_left (Nat.even_iff.mpr (by omega))]
    omega
  simpa only [eqn] using inv (2*n)

private theorem at_odd {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {n : ℕ}
    (odd : n%2=1) : P (3*n+1) ↔ P n := by
  have eqn : 2*shortcutStep n=3*n+1 := by
    change 2*(if Even n then _ else _)=3*n+1
    rw [ite_eq_right (fun h => by have := Nat.even_iff.mp h; omega)]
    omega
  rw [←eqn]
  exact (doubles inv _).trans (inv n).symm

/-- With an ordinary invariant, a period holding on a tail holds at every positive input. -/
theorem extend {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (p H : ℕ)
    (tail : ∀ n, H≤n → (P (n+p) ↔ P n)) : PosPeriod P p := by
  have all (d : ℕ) : ∀ n, H-n=d → 0<n → (P (n+p) ↔ P n) := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro n gap hn
      by_cases endpt : H≤n
      · exact tail n endpt
      · have mid := ih (H-(2*n+p)) (by omega) (2*n+p) rfl (by omega)
        have low := ih (H-2*n) (by omega) (2*n) rfl (by omega)
        rw [←doubles inv (n+p),←doubles inv n,show 2*(n+p)=2*n+p+p by omega]
        exact mid.trans low
  exact fun n hn => all _ n rfl hn

/-- Every eventually periodic ordinary-invariant predicate is constant on positive inputs. -/
theorem constant {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {M H : ℕ}
    (Mpos : 0<M) (tail : ∀ n, H≤n → (P (n+M) ↔ P n)) (n : ℕ) (hn : 0<n) :
    P n ↔ P 1 := by
  classical
  have has : ∃ p : ℕ, 0<p ∧ PosPeriod P p := ⟨M,Mpos,extend inv M H tail⟩
  let p := Nat.find has
  obtain ⟨pp,per⟩ : 0<p ∧ PosPeriod P p := Nat.find_spec has
  have minimal {d : ℕ} (dp : 0<d) (pd : PosPeriod P d) : p≤d := Nat.find_min' has ⟨dp,pd⟩
  have odd : p%2=1 := by
    by_contra other
    have small : PosPeriod P (p/2) := by
      intro k pos
      rw [←doubles inv (k+p/2),←doubles inv k,show 2*(k+p/2)=2*k+p by omega]
      exact per _ (by omega)
    have := minimal (by omega) small
    omega
  have shift (x : ℕ) (pos : 0<x) : P (3*x+1) ↔ P x := by
    by_cases hx : x%2=1
    · exact at_odd inv hx
    · have e := at_odd inv (show (x+p)%2=1 by omega)
      rw [show 3*(x+p)+1=(3*x+1)+3*p by omega] at e
      exact (times per _ 3 (by omega)).symm.trans (e.trans (per _ pos))
  have unit : p%3≠0 := by
    intro div
    have small : PosPeriod P (p/3) := by
      intro x pos
      rw [←shift (x+p/3) (by omega),←shift x pos,show 3*(x+p/3)+1=(3*x+1)+p by omega]
      exact per _ (by omega)
    have := minimal (by omega) small
    omega
  have adjacent (x : ℕ) : P (6*x+1) ↔ P (6*x+2) := by
    by_cases hx : x=0
    · subst x
      exact (doubles inv 1).symm
    · rw [show 6*x+1=3*(2*x)+1 by omega,show 6*x+2=2*(3*x+1) by omega]
      exact ((shift _ (by omega)).trans (doubles inv _)).trans
        ((shift _ (by omega)).symm.trans (doubles inv _).symm)
  obtain ⟨q,k,eqn⟩ : ∃ q k : ℕ, 6*q=k*p+1 := by
    rcases (show p%6=1 ∨ p%6=5 by omega) with left | right
    · exact ⟨5*(p/6)+1,5,by omega⟩
    · exact ⟨p/6+1,1,by omega⟩
  have succ (i : ℕ) : P (i+1) ↔ P (i+2) := by
    have e := adjacent (q*i)
    have mult : 6*(q*i)=(k*i)*p+i := by rw [←Nat.mul_assoc,eqn]; ring
    rw [mult,show k*i*p+i+1=(i+1)+(k*i)*p by omega,
      show k*i*p+i+2=(i+2)+(k*i)*p by omega] at e
    exact (times per _ (k*i) (by omega)).symm.trans (e.trans (times per _ (k*i) (by omega)))
  have all (i : ℕ) : P (i+1) ↔ P 1 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (succ i).symm.trans ih
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact all i

#print axioms extend
#print axioms constant
end CollatzConjecture.Row314PeriodicInvariant
