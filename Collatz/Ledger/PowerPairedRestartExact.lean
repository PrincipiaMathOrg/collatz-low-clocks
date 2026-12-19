import Collatz.Ledger.PowerPairedRestartTrit

/-!
# The least stripped cofactor is attained at a genuine blocked trit

The binary orientation of the inverse hinge determines which
of two successive rejected values is a multiple of three.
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


theorem behind (i : Inv P) (p : P b) (g : ¬P (2*b+1)) :
    ¬P (4*b+3) := by
  rcases PowerSixTriple.triple i (by omega : (2*b+1)%2=1) with e|e
  · rw [show (2*b+1)/2=b by omega] at e
    exact False.elim (g (e.mpr p))
  rw [show 2*(2*b+1)+1=4*b+3 by omega] at e
  exact fun h => g (e.mpr h)

theorem flagged (f : Lowest s t) (d : U s) (g : ¬s.P (3*a))
    (b : 3*a+1=2^(k+1)*toll t) : Break s a ∧ weight a=toll t := by
  have e:=weight_eq (toll_odd t) b
  have w:=f.start d
  have l:=toll_pos t
  have m:=d.anchor.price.high
  rw [pow_succ',mul_assoc] at b
  have o : a%2=1:=by omega
  refine ⟨⟨o,?_,g⟩,e⟩
  rw [weight_label d.frame.inv o,e]
  exact d.frame.first.earlier _ l (by omega)

theorem Lowest.trit_at (f : Lowest s t) (d : U s)
    (e : 4*t+1=3^h*toll t) :
    ∃ a, Break s a ∧ weight a=toll t ∧
      ((3*a+1=2^(h+1)*toll t ∧ s.P (3*a/2)) ∨
       (3*a+1=2^(h+2)*toll t ∧ ¬s.P (3*a/2))) := by
  have k:=toll_pos t
  have j : 0<2^h*toll t:=by positivity
  let b:=2^h*toll t-1
  have y : 2^h*toll t=b+1:=by unfold b;omega
  obtain ⟨p,n⟩:=f.toLoss.inverse e
  rw [pow_succ',mul_assoc,y,show 2*(b+1)-1=2*b+1 by omega] at n
  change s.P b at p
  have q : b%3≠2:=by
    obtain ⟨i,c⟩:=toll_spec t
    have a : 2^h*toll t%3≠0:=by
      intro z₀
      rcases (Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero z₀)) with a|a
      · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow a)
      exact c.2 (Nat.mod_eq_zero_of_dvd a)
    omega
  by_cases w : b%3=1
  · let a:=(2*b+1)/3
    have a₀ : 3*a=2*b+1:=by unfold a;omega
    have g : 3*a+1=2^(h+1)*toll t:=by rw [pow_succ',mul_assoc,y];omega
    obtain ⟨f₀,e₀⟩:=flagged f d (by rwa [a₀]) g
    exact ⟨a,f₀,e₀,.inl ⟨g,by rwa [show 3*a/2=b by omega]⟩⟩
  let a:=(4*b+3)/3
  have a₀ : 3*a=4*b+3:=by unfold a;omega
  have g : 3*a+1=2^(h+1+1)*toll t:=by
    rw [show h+1+1=2+h by omega,pow_add,mul_assoc,y]
    norm_num
    omega
  obtain ⟨f₀,e₀⟩:=flagged f d (by rw [a₀];exact behind d.frame.inv p n) g
  exact ⟨a,f₀,e₀,.inr ⟨g,by rwa [show 3*a/2=2*b+1 by omega]⟩⟩

theorem trit_min (d : U s) :
    ∃ t a, Lowest s t ∧ Break s a ∧ weight a=toll t ∧
      (∀ x, Break s x → weight a≤weight x) ∧
      (∀ n i j y : ℕ, 0<n → ¬s.P n → n+1=2^i*3^j*y → weight a≤y) := by
  obtain ⟨t,f⟩:=lowest d
  obtain ⟨_,e,_⟩:=toll_spec t
  obtain ⟨a,g,h,_⟩:=f.trit_at d e
  refine ⟨t,a,f,g,h,?_,?_⟩
  · intro x c
    rw [h]
    exact f.bound d c
  intro n i j y p b w
  rw [h]
  exact f.price d p b w

theorem Break.loss_double (g : Break s a) : Loss s.P (2*a) := by
  have i : Inv s.P:=inv
  have o:=g.odd
  refine ⟨by omega,(halves i a).mpr g.low,?_⟩
  rw [show 6*(2*a)+1=1+4^1*(3*a) by norm_num;omega,PowerRayUniversal.transport i]
  rw [pow_one,← PowerRayTernary.oddStep i (by omega : 3*a%2=1)]
  exact g.high

theorem missing_mode (g : Missing s.P a) : charge a%4=3 := by
  have u:=g.odd
  obtain ⟨k,z,w,h,e⟩:=account a
  have o:=odd_three w k
  have p : PowerPairedGaps.Opposed s.P a:=⟨u,.inl ⟨g.last,g.middle⟩⟩
  by_contra! j₀
  apply p.stop inv
  exact ⟨k+1,z,by rw [pow_succ',mul_assoc];omega,
    by rw [pow_succ',mul_assoc];omega⟩

#print axioms behind
#print axioms flagged
#print axioms Lowest.trit_at
#print axioms trit_min
#print axioms Break.loss_double
#print axioms missing_mode
end CollatzConjecture.PowerPairedPropagation
