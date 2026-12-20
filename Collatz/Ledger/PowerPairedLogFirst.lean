import Collatz.Ledger.PowerPairedRestartExact

namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)

set_option maxHeartbeats 1700000
set_option maxRecDepth 11000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}



/-- Minimize the stripped cofactor and then the binary exponent.
Both choices are made inside the very same proof predicate. -/
structure FirstColumn (s : Data) (t k : ℕ) : Prop extends Lowest s t where
  scale : 4*t+1 = 3^k*toll t
  first : ∀ n h : ℕ, 0<n → ¬s.P n → n+1=2^h*toll t → k+1≤h

theorem first_column (d : U s) : ∃ t k, FirstColumn s t k := by
  classical
  obtain ⟨v,f⟩ := lowest d
  have e : ∃ h : ℕ, ∃ n : ℕ, 0<n ∧ ¬s.P n ∧ n+1=2^h*toll v := by
    obtain ⟨n,i,p,g,c⟩ := f.attained
    exact ⟨i,n,p,g,c⟩
  obtain ⟨h,n,p,g,c,first⟩ : ∃ h n : ℕ, 0<n ∧ ¬s.P n ∧ n+1=2^h*toll v ∧
      ∀ y j : ℕ, 0<y → ¬s.P y → y+1=2^j*toll v → h≤j := by
    obtain ⟨n,p,g,c⟩ := Nat.find_spec e
    exact ⟨_,_,p,g,c,fun y j a b i => Nat.find_min' e ⟨y,a,b,i⟩⟩
  have gn : s.m ≤ n := le_of_not_gt (fun h => g (d.frame.first.earlier _ p h))
  have big := d.hi
  cases h with
  | zero =>
    have small := f.start d
    rw [pow_zero,one_mul] at c
    omega
  | succ k =>
    rw [pow_succ', mul_assoc] at c
    let b := n/2
    have nb : n=2*b+1 := by unfold b;omega
    have cb : b+1=2^k*toll v := by omega
    have pb : s.P b := by
      by_contra no
      have hh := first b k (by omega) no cb
      omega
    have gb : ¬s.P (2*b+1) := by rwa [← nb]
    obtain ⟨t,j⟩ := turn_of_separation d.frame.inv (b:=b) (fun z => gb (z.mp pb))
    obtain ⟨l,r,a,w⟩ := j.data
    have r₀ : r%2=1 := by
      by_contra! wrong
      obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero (show r%2=0 by omega)
      rw [hq,mul_left_comm] at w
      omega
    obtain ⟨hl,hr⟩ := strip_two r₀ (toll_odd v) (a.symm.trans cb)
    subst l
    subst r
    have eq := toll_eq w.symm (toll_spec v).choose_spec.2
    obtain ⟨low,high⟩ := j.labels d.frame.inv
    have bad : ¬s.P (6*t+1) := fun p => gb (high.mpr p)
    have pt : 0<t := by
      by_contra! hn
      exact bad (d.frame.first.earlier _ (by omega) (by omega))
    refine ⟨t,k,⟨⟨⟨pt,low.mp pb,bad⟩,?_⟩,?_,?_⟩⟩
    · rw [eq]
      exact f.least
    · rw [eq]; exact w.symm
    · rw [eq]; exact first

theorem FirstColumn.positive (f : FirstColumn s t k) (d : U s) : 0 < k := by
  have a := f.toLowest.nonzero d
  have b := f.scale
  have c := (toll_spec t).choose_spec.2
  cases k with
  | zero => rw [pow_zero,one_mul] at b;omega
  | succ k => omega

theorem FirstColumn.physical (f : FirstColumn s t k) :
    s.P (2^k*toll t-1) ∧ ¬s.P (2^(k+1)*toll t-1) ∧
    ∀ n h : ℕ, 0<n → ¬s.P n → n+1=2^h*toll t → 2^(k+1)*toll t-1 ≤ n := by
  obtain ⟨a,b⟩ := f.toLoss.inverse f.scale
  refine ⟨a,b,?_⟩
  intro n h p g c
  have e := Nat.mul_le_mul_right (toll t)
    (Nat.pow_le_pow_right (by decide : 0<2) (f.first _ _ p g c))
  omega

#print axioms first_column
#print axioms FirstColumn.positive
#print axioms FirstColumn.physical
end CollatzConjecture.PowerPairedPropagation
