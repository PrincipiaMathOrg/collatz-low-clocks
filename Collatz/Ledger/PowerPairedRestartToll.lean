import Collatz.Ledger.PowerPairedRestartPrice

/-!
# An inverse price across a full comparison starting at a loss

Only the origin is charged. A comparison may run for any number
of Pass steps before a genuinely blocked trit is encountered.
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


theorem strip_exists (e : 0<x) : ∃ c h : ℕ, x=3^h*c ∧ c%3≠0 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases u₀ : x%3=0
    · obtain ⟨c,h,d,w⟩:=ih (x/3) (by omega) (by omega)
      exact ⟨c,h+1,by rw [pow_succ',mul_assoc,← d];omega,w⟩
    exact ⟨x,0,by simp,u₀⟩

noncomputable def toll (t : ℕ) :=
  Classical.choose (strip_exists (by omega : 0<4*t+1))

theorem toll_spec (t : ℕ) : ∃ h, 4*t+1=3^h*toll t ∧ toll t%3≠0 :=
  Classical.choose_spec (strip_exists (by omega : 0<4*t+1))

theorem toll_eq (e : 4*t+1=3^h*z) (p : z%3≠0) : toll t=z := by
  obtain ⟨_,a,b⟩:=toll_spec t
  exact (strip b p (a.symm.trans e)).2

theorem toll_le (e : 4*t+1=3^h*z) : toll t≤z := by
  have p : 0<z:=by
    by_contra! d
    rw [show z=0 by omega,mul_zero] at e
    omega
  obtain ⟨r,i,k,b⟩:=strip_exists p
  rw [k,← mul_assoc,← pow_add] at e
  rw [toll_eq e b,k]
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem toll_pos (t : ℕ) : 0<toll t := by
  obtain ⟨_,_,h⟩:=toll_spec t
  omega

theorem toll_odd (t : ℕ) : toll t%2=1 := by
  obtain ⟨h,d,_⟩:=toll_spec t
  by_contra! g
  obtain ⟨u,b⟩:=Nat.dvd_of_mod_eq_zero (show toll t%2=0 by omega)
  rw [b,mul_left_comm] at d
  omega

theorem Loss.inverse (f : Loss s.P t) (e : 4*t+1=3^h*z) :
    s.P (2^h*z-1) ∧ ¬s.P (2^(h+1)*z-1) := by
  have a : 0<z:=by
    by_contra! g
    rw [show z=0 by omega,mul_zero] at e
    omega
  have p : 0<2^h*z:=by positivity
  obtain ⟨b,c⟩:=(Turn.labels (P:=s.P) (v:=t) (b:=2^h*z-1)
    ⟨h,z,by omega,e.symm⟩ inv)
  rw [pow_succ',mul_assoc,show 2*(2^h*z)-1=2*(2^h*z-1)+1 by omega]
  exact ⟨b.mpr f.low,fun d => f.high (c.mp d)⟩

theorem Loss.floor (f : Loss s.P t) (d : U s) (e : 4*t+1=3^h*z) :
    s.m+1≤2^(h+1)*z := by
  have a : 0<z:=(toll_pos t).trans_le (toll_le e)
  have p : 0<2^h*z:=by positivity
  have g:=(f.inverse e).2
  rw [pow_succ',mul_assoc] at g ⊢
  by_contra! k
  exact g (d.frame.first.earlier _ (by omega) (by omega))

theorem Restart.invoice (r : Restart s a v) (o : a%2=1) :
    ∃ k, 3*a+1=2^(k+1)*toll v ∧ 4*v+1=3^k*toll v := by
  obtain ⟨k,z,p,c⟩:=r.turn.data
  have z₀ : z%3≠0 := by
    intro g
    obtain ⟨u,b⟩:=Nat.dvd_of_mod_eq_zero g
    rw [b,mul_left_comm] at p
    omega
  rw [toll_eq c.symm z₀]
  exact ⟨k,by rw [pow_succ',mul_assoc];omega,c.symm⟩

theorem Restart.from_break (r : Restart s a v) (g : Break s a) :
    Loss s.P a ∧ Stuck s a := by
  obtain ⟨k,p,c⟩:=r.invoice g.odd
  have h : Exit (3*a+1) := ⟨k+1,toll v,p,by rw [pow_succ',mul_assoc,← c];omega⟩
  have b:=(h.free (P:=s.P) inv)
  rw [show 2*(3*a+1)-1=6*a+1 by omega,Nat.add_sub_cancel] at b
  have o:=g.odd
  refine ⟨⟨by omega,g.low,fun w => g.high (b.mp w)⟩,0,a,0,o,.inl (by simp),
    le_rfl,by simpa using g,?_⟩
  intro j y
  rw [show j=0 by omega,pow_zero,one_mul]
  exact g.low

theorem Loss.small_order (f : Loss s.P a) (d : U s) (y : 3*a≤ s.m)
    (c : 4*a+1=3^h*z) : h≤2 := by
  by_contra! e
  have b : 4*a+1=3^3*(3^(h-3)*z) := by
    rw [← mul_assoc,← pow_add,show 3+(h-3)=h by omega,c]
  have g:=f.floor d b
  norm_num at b g
  omega

theorem Restart.price (r : Restart s a v) (o : a%2=1)
    (e : 3*a+1=2^(k+1)*z) (w : z%2=1) :
    toll v=z ∧ ∀ t, (toll v<toll t ↔ 3*a+1<2^(k+1)*toll t) := by
  obtain ⟨j,b,_⟩:=r.invoice o
  obtain ⟨q,p⟩:=strip_two (toll_odd v) w (b.symm.trans e)
  refine ⟨p,fun t => ?_⟩
  rw [p,e]
  exact (Nat.mul_lt_mul_left (by positivity : 0<2^(k+1))).symm

theorem Restart.first (r : Restart s a v) (d : U s) (p : s.m=3*a) (b : a%8=5) :
    Loss s.P a ∧ Stuck s a ∧ toll v<toll a := by
  obtain ⟨g,f⟩:=r.from_break (at_minimum d p).1
  obtain ⟨h,c,q⟩:=toll_spec a
  have e:=g.small_order d p.ge c
  have w:=Nat.mul_le_mul_right (toll a) (Nat.pow_le_pow_right (by decide : 0<3) e)
  obtain ⟨k,l,_⟩:=r.invoice (by omega)
  have u:=toll_odd v
  have y : 2≤k := by
    by_contra! x
    rcases show k=0 ∨ k=1 by omega with rfl|rfl <;> norm_num at l <;> omega
  have j:=Nat.mul_le_mul_right (toll v)
    (Nat.pow_le_pow_right (by decide : 0<2) (show 3≤k+1 by omega))
  norm_num at j w
  exact ⟨g,f,by omega⟩

theorem first_price (d : U s) (p : s.m=3*a) (b : s.m%8=7) :
    Loss s.P a ∧ Stuck s a ∧ ∃ v, Restart s a v ∧ toll v<toll a ∧
      (Jam s v ∨ ∀ M, ∃ w, Track s v w ∧ M<w) := by
  obtain ⟨_,v,r⟩:=at_minimum d p
  obtain ⟨g,f,h⟩:=r.first d p (by omega)
  refine ⟨g,f,v,r,h,?_⟩
  by_cases e : Jam s v
  · exact .inl e
  exact .inr (grow r.loss r.depth e)

#print axioms strip_exists
#print axioms toll_spec
#print axioms toll_eq
#print axioms toll_le
#print axioms toll_pos
#print axioms toll_odd
#print axioms Loss.inverse
#print axioms Loss.floor
#print axioms Restart.invoice
#print axioms Restart.from_break
#print axioms Loss.small_order
#print axioms Restart.price
#print axioms Restart.first
#print axioms first_price
end CollatzConjecture.PowerPairedPropagation
