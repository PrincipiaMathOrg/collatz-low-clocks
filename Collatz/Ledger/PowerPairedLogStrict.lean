import Collatz.Ledger.PowerPairedLogFirst
import Collatz.Ledger.PowerPairedLogReturn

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



/-! A strict cost increase at every immediate rejected rung, including
an unpaid final rung. This uses the actual caller's labels on both sides. -/

variable {j : ℕ}

theorem FirstColumn.rung (f : FirstColumn s t k) (d : U s)
    (e : t=2^j*u) (p : 0<u) (b : 2*i≤j)
    (bad : (¬s.P (3*(3^i*u))) ∨ (j=2*i ∧ ¬s.P (6*(3^i*u)+1))) :
    toll t < weight (3^i*u) := by
  obtain ⟨_,h,w⟩ := weight_spec (3^i*u)
  have r : 0<3^i*u := by positivity
  have v : 6*(3^i*u)+1+1=2^(h+1)*weight (3^i*u) := by
    rw [pow_succ',mul_assoc,← w]
    omega
  have lb : toll t ≤ weight (3^i*u) := by
    rcases bad with a|⟨_,a⟩
    · exact f.toLowest.twos d (by omega) a w
    exact f.toLowest.twos d (by omega) a v
  apply lt_of_le_of_ne lb
  intro eq
  rw [← eq] at w v
  have hgt : k<h ∨ (k≤h ∧ j=2*i) := by
    rcases bad with a|⟨hj,a⟩
    · have q := f.first _ _ (by omega) a w
      exact .inl q
    have q := f.first _ _ (by omega) a v
    exact .inr ⟨by omega,hj⟩
  have start : 2^(j+2)*u+1 = 3^k*toll t := by
    rw [← f.scale,e,pow_add]
    ring
  apply PowerPairedLog.no_return (d:=h-k) p b (by omega) start
  rw [show k+(h-k)=h by omega, pow_succ' 3 i, mul_assoc]
  exact w

theorem FirstColumn.chain (f : FirstColumn s t k) (d : U s)
    (o : u%2=1) (e : t=4^l*u ∨ t=2*4^l*u) :
    (∀ i, i≤l → ¬s.P (3*(3^i*u)) → toll t < weight (3^i*u)) ∧
    toll t < weight (3^l*u) := by
  have p : 0 < u := by omega
  rcases e with e|e
  · have ht : t=2^(2*l)*u := by rw [pow_mul]; exact e
    refine ⟨fun i b h => f.rung d ht p (by omega) (.inl h),?_⟩
    have ff : Loss s.P (4^l*u) := e ▸ f.toLoss
    exact f.rung d ht p le_rfl (.inr ⟨rfl,ff.one inv⟩)
  have ht : t=2^(2*l+1)*u := by rw [pow_succ',pow_mul];exact e
  have ff : Loss s.P (2*4^l*u) := e ▸ f.toLoss
  exact ⟨fun i b h => f.rung d ht p (by omega) (.inl h),
    f.rung d ht p (by omega) (.inl (ff.two inv o))⟩

theorem FirstColumn.forced (f : FirstColumn s t k) (d : U s)
    (o : u%2=1) (e : t=4^l*u ∨ t=2*4^l*u) :
    ∃ i x, i≤l ∧ Break s x ∧ (x=3^i*u ∨ (i=l ∧ x=4*(3^i*u)+1)) ∧
      weight x=weight (3^i*u) ∧ toll t<weight x ∧ 2*weight x≤3*(3^l*u)+1 := by
  obtain ⟨direct,last⟩ := f.chain d o e
  obtain ⟨i,x,z₀,g,c,w,a⟩ := f.toLoss.direct o e
  refine ⟨i,x,z₀,g,c,w,?_,a⟩
  rcases c with rfl|⟨rfl,_⟩
  · exact direct i z₀ g.high
  rwa [w]

theorem strict_pair (d : U s) :
    ∃ t k a x, FirstColumn s t k ∧ Break s a ∧ Break s x ∧
      weight a=toll t ∧ weight a<weight x ∧
      (3*a+1=2^(k+1)*toll t ∨ 3*a+1=2^(k+2)*toll t) ∧
      (∀ n i j y : ℕ, 0<n → ¬s.P n → n+1=2^i*3^j*y → weight a≤y) := by
  obtain ⟨t,k,f⟩ := first_column d
  obtain ⟨a,g,h,c⟩ := f.toLowest.trit_at d f.scale
  obtain ⟨l,u,o,e⟩ := norm f.pos
  obtain ⟨_,x,_,b,_,_,v,_⟩ := f.forced d o e
  refine ⟨t,k,a,x,f,g,b,h,h.trans_lt v,c.imp And.left And.left,?_⟩
  rw [h]
  exact fun _ _ _ _ p q r => f.toLowest.price d p q r

#print axioms FirstColumn.rung
#print axioms FirstColumn.chain
#print axioms FirstColumn.forced
#print axioms strict_pair
end CollatzConjecture.PowerPairedPropagation
