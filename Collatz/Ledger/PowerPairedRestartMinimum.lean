import Collatz.Ledger.PowerPairedRestartToll

/-!
# Simultaneous prices at the least loss

The minimum odd cofactor after stripping all twos and threes
of n+1 from a rejected positive n is attained by an actual loss.
All smaller cofactors are paid on every ray at once.
-/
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

set_option maxHeartbeats 5800000
set_option maxRecDepth 64000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}


variable {n : ℕ}

theorem Turn.cap (f : Turn b v) (e : b+1=2^k*y) : toll v≤y := by
  obtain ⟨h,z,p,c⟩:=f.data
  have z₀ : z%2=1:=by
    by_contra! g
    obtain ⟨d,w⟩:=Nat.dvd_of_mod_eq_zero (show z%2=0 by omega)
    rw [w,mul_left_comm] at c
    omega
  have y₀ : y≠0:=by
    intro g
    rw [g,mul_zero] at e
    omega
  obtain ⟨i,u,q,a⟩:=Nat.exists_eq_two_pow_mul_odd y₀
  rw [a,← mul_assoc,← pow_add] at e
  obtain ⟨_,rfl⟩:=strip_two z₀ (Nat.odd_iff.mp q) (p.symm.trans e)
  rw [a]
  exact (toll_le c.symm).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem split_loss (d : U s) (p : s.P b) (n₀ : ¬s.P (2*b+1))
    (e : b+1=2^k*y) : ∃ v, Loss s.P v ∧ toll v≤y := by
  obtain ⟨v,f⟩:=turn_of_separation d.frame.inv (b:=b) (fun q => n₀ (q.mp p))
  obtain ⟨h,j⟩:=f.labels d.frame.inv
  have n₁ : ¬s.P (6*v+1):=fun w => n₀ (j.mpr w)
  have u:=d.hi
  have z₀ : 0<v:=by
    by_contra! g
    exact n₁ (d.frame.first.earlier _ (by omega) (by omega))
  exact ⟨v,⟨z₀,h.mp p,n₁⟩,f.cap e⟩

theorem first_loss (d : U s) : ∃ v, Loss s.P v ∧ toll v≤ s.m/2+1 := by
  have g:=d.frame.first
  have w:=PowerSixShort.shape d.frame.inv g
  have e:=d.hi
  have p:=g.earlier (s.m/2) (by omega) (by omega)
  have n:=g.missing
  refine split_loss (b:=s.m/2) (k:=0) d p ?_ (by simp)
  rwa [show 2*(s.m/2)+1=s.m by omega]

structure Lowest (s : Data) (t : ℕ) : Prop extends Loss s.P t where
  least : ∀ v, Loss s.P v → toll t≤toll v

theorem lowest (d : U s) : ∃ t, Lowest s t := by
  classical
  obtain ⟨v,f,_⟩:=first_loss d
  have e : ∃ z, ∃ w, Loss s.P w ∧ toll w=z := ⟨_,v,f,rfl⟩
  obtain ⟨w,g,q⟩:=Nat.find_spec e
  exact ⟨w,g,fun r a => q.symm ▸ (Nat.find_min' e ⟨r,a,rfl⟩)⟩

theorem Lowest.start (f : Lowest s t) (d : U s) : toll t≤ s.m/2+1 := by
  obtain ⟨w,g,h⟩:=first_loss d
  exact (f.least w g).trans h

theorem Lowest.twos (f : Lowest s t) (d : U s) (p : 0<n)
    (b : ¬s.P n) (e : n+1=2^k*y) : toll t≤y := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero,one_mul] at e
    have h:=f.start d
    by_contra! g
    exact b (d.frame.first.earlier _ p (by omega))
  | succ k ih =>
    rw [pow_succ',mul_assoc] at e
    have u:=d.hi
    have n₀ : s.m≤n:=le_of_not_gt (fun z => b (d.frame.first.earlier _ p z))
    by_cases q : s.P (n/2)
    · obtain ⟨v,a,c⟩:=split_loss (k:=k) (y:=y) d q
        (by rwa [show 2*(n/2)+1=n by omega]) (by omega)
      exact (f.least v a).trans c
    exact ih (by omega) q (by omega)

theorem Lowest.price (f : Lowest s t) (d : U s) (p : 0<n) (b : ¬s.P n)
    (e : n+1=2^i*3^j*y) : toll t≤y := by
  have a₀ : 0<y:=by
    by_contra! g
    rw [show y=0 by omega,mul_zero] at e
    omega
  have c:=TriplingSparseWitness.tower i (3^j*y) (by positivity)
  have w:=TriplingSparseWitness.tower (i+j) y a₀
  rw [pow_add 3,mul_assoc  _ (3^j)] at w
  rw [mul_assoc] at e
  rw [← e,Nat.add_sub_cancel,← w] at c
  rw [iterate d.frame.inv i,c,← iterate d.frame.inv] at b
  have p₀ : 0<2^(i+j)*y:=by positivity
  have g : 1<2^(i+j)*y:=by
    by_contra! k₀
    have e₀ : i+j=0:=by
      by_contra! j₀
      obtain ⟨q,g⟩:=Nat.exists_eq_succ_of_ne_zero j₀
      rw [g,pow_succ',mul_assoc] at p₀ k₀
      omega
    rw [show j=0 by omega,show i=0 by omega] at e
    rw [e₀] at k₀
    norm_num at k₀ e
    omega
  exact f.twos d (k:=i+j) (by omega) b (by omega)

theorem Lowest.attained (f : Lowest s t) :
    ∃ n i, 0<n ∧ ¬s.P n ∧ n+1=2^i*toll t := by
  obtain ⟨h,u,_⟩:=toll_spec t
  have e:=(f.toLoss.inverse u).2
  have p:=toll_pos t
  have q : 0<2^h*toll t:=by positivity
  refine ⟨_,h+1,?_,e,?_⟩ <;> rw [pow_succ',mul_assoc] <;> omega

theorem Lowest.trit (f : Lowest s t) (d : U s) (z₀ : Break s r)
    (c : 3*r+1=2^k*y) : toll t≤y := by
  have o:=z₀.odd
  exact f.twos d (by omega) z₀.high c

theorem Lowest.upper (f : Lowest s t) (d : U s) (z₀ : Loss s.P v)
    (c : 3*v+1=2^k*y) : toll t≤y := by
  refine f.twos (k:=k+1) d (by omega) z₀.high ?_
  rw [pow_succ',mul_assoc,← c]
  omega

theorem Lowest.nonzero (f : Lowest s t) (d : U s) : t%3=2 := by
  obtain ⟨h,b,_⟩:=toll_spec t
  have p:=f.pos
  have g:=f.upper (k:=0) (y:=3*t+1) d f.toLoss (by simp)
  cases h with
  | zero => rw [pow_zero,one_mul] at b;omega
  | succ h => rw [pow_succ',mul_assoc] at b;omega

theorem Lowest.inverse_price (f : Lowest s t) (d : U s)
    (p : 0<n) (b : ¬s.P n) (e : 2^k*n+1=3^j*y) : toll t≤y := by
  have h : ¬s.P (2^k*n):=by rwa [zero_line d.frame.inv]
  exact f.price (i:=0) (j:=j) d (by positivity) h (by simpa)

#print axioms Turn.cap
#print axioms split_loss
#print axioms first_loss
#print axioms lowest
#print axioms Lowest.start
#print axioms Lowest.twos
#print axioms Lowest.price
#print axioms Lowest.attained
#print axioms Lowest.trit
#print axioms Lowest.upper
#print axioms Lowest.nonzero
#print axioms Lowest.inverse_price
end CollatzConjecture.PowerPairedPropagation
