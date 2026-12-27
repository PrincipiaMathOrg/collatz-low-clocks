import Collatz.Ledger.PowerPairedRestartExact

/-!
# A price on the failed trit index itself

The sign decides whether a companion lift can be charged to the
earlier index. The definition has no dependence on the site or P.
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


noncomputable def cost (a : ℕ) : ℕ :=
  let y:=min (toll a) (toll (2*a))
  if charge a%4=3 then min y (toll (a/4)) else y

theorem cost_pos (a : ℕ) : 0<cost a := by
  have u:=toll_pos a
  have v:=toll_pos (2*a)
  have h:=toll_pos (a/4)
  unfold cost
  dsimp only
  split <;> omega

theorem cost_le (a : ℕ) : cost a≤toll a ∧ cost a≤toll (2*a) := by
  unfold cost
  dsimp only
  split <;> omega

theorem cost_lift (f : Missing s.P t) : cost (4*t+1)≤toll t := by
  have p:=missing_mode f
  have q:=charge_four f.odd
  unfold cost
  dsimp only
  rw [ite_eq_left (by omega),show (4*t+1)/4=t by omega]
  exact min_le_right _ _

theorem Loss.index (f : Loss s.P v) (p : v%4≠0) :
    ∃ x, Break s x ∧ cost x≤toll v ∧ (x=v ∨ 2*x=v ∨ x=4*v+1) := by
  by_cases g : v%2=1
  · rcases f.single g with a|⟨h,b⟩
    · exact ⟨_,a,(cost_le _).1,.inl rfl⟩
    exact ⟨_,b,cost_lift h,.inr (.inr rfl)⟩
  obtain ⟨u,rfl⟩ : ∃ u, v=2*u := ⟨v/2,by omega⟩
  have o : u%2=1:=by omega
  have h : Loss s.P (2*4^0*u):=by simpa using f
  have n : ¬s.P (3*u) := by simpa using h.two inv o
  exact ⟨u,⟨o,(halves inv _).mp f.low,n⟩,(cost_le _).2,.inr (.inl rfl)⟩

theorem Restart.improve (r : Restart s a v) (p : v%4≠0)
    (c : toll v<cost a) : ∃ x, Break s x ∧ cost x<cost a ∧ (x=v ∨ 2*x=v ∨ x=4*v+1) := by
  obtain ⟨x,g,y,h⟩:=r.loss.index p
  exact ⟨x,g,y.trans_lt c,h⟩

theorem Loss.twice_order (f : Loss s.P (2*a)) (d : U s) (y : 3*a≤ s.m)
    (c : 4*(2*a)+1=3^h*z) : h≤4 := by
  by_contra! e
  have b : 4*(2*a)+1=3^5*(3^(h-5)*z) := by
    rw [← mul_assoc (3^5),← pow_add,show 5+(h-5)=h by omega,c]
  have g:=f.floor d b
  norm_num at b g
  omega

theorem Restart.first_cost (r : Restart s a v) (d : U s)
    (e : s.m=3*a) (g : s.m%32=31) : toll v<cost a := by
  have f:=(at_minimum d e).1
  have p:=(r.from_break f).1
  obtain ⟨h,b,_⟩:=toll_spec a
  obtain ⟨j,w,_⟩:=toll_spec (2*a)
  have p₁:=Nat.mul_le_mul_right (toll a) (Nat.pow_le_pow_right
    (by decide : 0<3) (p.small_order d e.ge b))
  have p₂:=Nat.mul_le_mul_right (toll (2*a)) (Nat.pow_le_pow_right
    (by decide : 0<3) (f.loss_double.twice_order d e.ge w))
  obtain ⟨k,z,_⟩:=r.invoice f.odd
  have o:=toll_odd v
  have l : 4≤k := by
    by_contra! i₀
    rcases show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega with rfl|rfl|rfl|rfl <;>
      norm_num at z <;> omega
  have p₃:=Nat.mul_le_mul_right (toll v)
    (Nat.pow_le_pow_right (by decide : 0<2) (show 5≤k+1 by omega))
  norm_num at p₁ p₂ p₃
  have q:=r.value
  unfold cost
  dsimp only
  rw [ite_eq_right (by omega)]
  omega

theorem index_descent (d : U s) (e : s.m=3*a) (g : s.m%32=31)
    (r : Restart s a v) (p : v%4≠0) :
    ∃ x, Break s x ∧ a<x ∧ cost x<cost a ∧ (x=v ∨ 2*x=v ∨ x=4*v+1) := by
  obtain ⟨x,b,h,w⟩:=r.improve p (r.first_cost d e g)
  have c:=(b.cost d).1
  have n : x≠a := by intro j;rw [j] at h;omega
  exact ⟨x,b,by omega,h,w⟩

#print axioms cost_pos
#print axioms cost_le
#print axioms cost_lift
#print axioms Loss.index
#print axioms Restart.improve
#print axioms Loss.twice_order
#print axioms Restart.first_cost
#print axioms index_descent
end CollatzConjecture.PowerPairedPropagation
