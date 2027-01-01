import Collatz.Ledger.PowerPairedDiscountPath

/-!
# The actual loss input and the only unpaid half on the positive branch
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
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}


def Inputs (s : Data) (a : ℕ) : Prop :=
  (3*a%8=1 ∧ ∃ x, 3*a=8*x+1 ∧ Direct s a x) ∨
  (3*a%16=3 ∧ ∃ x, a=4*x+1 ∧ Direct s a x) ∨
  (3*a%16=11 ∧ ∃ x, 9*a=16*x+1 ∧ Loss s.P x ∧
    (x%4≠3 → Direct s a x) ∧ (SmallStep s a ∨ Expansion s a x)) ∨
  3*a%8=7

theorem PositiveRow.five (f : PositiveRow s v j) : s.P (3^(j-1)*v-5) := by
  have h:=f.tall
  have y:=f.panels (j-3) (by omega) (by omega)
  have a : 9*(3^(j-3)*v)=3^(j-1)*v := by
    rw [←mul_assoc,show (9:ℕ)=3^2 by decide,←pow_add,show 2+(j-3)=j-1 by omega]
  rw [←a]
  exact y.2.2

theorem paid_inputs (d : U s) (b : Break s a) (o : a%8≠7)
    (p : s.P (a-1)) (g : s.P (a-5)) : Inputs s a := by
  have j:=b.odd
  have ny : 3*a%8≠5 := by
    intro h
    apply o
    have q : 3*(3*a)%8=7:=by omega
    omega
  rcases (show 3*a%8=1 ∨ 3*a%16=3 ∨ 3*a%16=11 ∨ 3*a%8=7 by omega)
      with h|h|h|h
  · obtain ⟨x,e⟩ : ∃ x, 3*a=8*x+1:=⟨(3*a-1)/8,by omega⟩
    obtain ⟨r,w,n,c⟩:=b.v_one e
    exact .inl ⟨h,x,e,direct_one d ⟨r,c p,n⟩ w⟩
  · obtain ⟨x,e⟩ : ∃ x, a=4*x+1:=⟨(a-1)/4,by omega⟩
    obtain ⟨r,w,n,c⟩:=b.v_three d e h
    exact .inr (.inl ⟨h,x,e,direct_three d ⟨r,c p,n⟩ w⟩)
  · obtain ⟨x,e⟩ : ∃ x, 9*a=16*x+1:=⟨(9*a-1)/16,by omega⟩
    obtain ⟨r,w,n,c⟩:=b.v_eleven e
    have f : Loss s.P x := ⟨r,c g,n⟩
    have u : 4*x+1=3*weight a := by omega
    exact .inr (.inr (.inl ⟨h,x,e,f,direct_eleven d f u,eleven_choice d f u e⟩))
  exact .inr (.inr (.inr h))

theorem PositiveRow.inputs (f : PositiveRow s v j) (g : FirstPositive s v j)
    (m : FirstColumn s t k) (d : U s)
    (b : v<toll t ∨ (v=toll t ∧ j≤k+2)) : Inputs s (3^(j-1)*v) :=
  paid_inputs d f.stop (f.source g).1 (f.prior g m d b).2 f.five

theorem PositiveRow.paid_half (f : PositiveRow s v j) (g : FirstPositive s v j)
    (m : FirstColumn s t k) (d : U s)
    (b : v<toll t ∨ (v=toll t ∧ j≤k+2)) :
    s.P (3*(3^(j-1)*v)/2) ↔ (v<toll t ∨ (v=toll t ∧ j≤k)) := by
  have i : Inv s.P := inv
  have y:=(f.prior g m d b).1
  have o:=g.odd
  have a:=f.stop.odd
  have l:=f.tall
  have h : 3*(3^(j-1)*v)=3^j*v := by
    rw [←mul_assoc,←pow_succ',show j-1+1=j by omega]
  rw [←half i (a:=3^j*v-1) (n:=3*(3^(j-1)*v)/2) (by omega)]
  refine ⟨?_,fun e => m.line d (by omega) e (by omega)⟩
  intro p
  by_contra! no
  have u : v=toll t := by omega
  have e : 3^j*v=3*(4*t+1) := by
    rw [m.scale,u,show j=k+1 by omega,pow_succ',mul_assoc]
  rw [e,show 3*(4*t+1)-1=2*(6*t+1) by omega,halves i] at p
  exact m.high p

theorem Inputs.half_failure (f : Inputs s a) (h : ¬s.P (3*a/2)) :
    3*a%16=3 ∨ 3*a%8=7 := by
  have i : Inv s.P := inv
  rcases f with ⟨o,x,e,u,_⟩|⟨o,_⟩|⟨o,x,e,u,_⟩|o
  · apply False.elim
    apply h
    rw [show 3*a/2=2*(2*x) by omega,halves i,halves i]
    exact u.low
  · exact .inl o
  · apply False.elim
    apply h
    apply (turn i (y:=2*(2*x)) (by omega) (by omega)).mpr
    rw [halves i,halves i]
    exact u.low
  exact .inr o

theorem high_seven (b : Break s a) (o : 3*a%8=7) (p : s.P (3*a/2))
    (g : 3 ∣ a) : s.P (9*a) ∧ 3*s.z ≤ a := by
  have i : Inv s.P:=inv
  have l : s.P (3*(3*a)) := (pure_seven i o).mp
    ((half i (n:=3*a/2) (by omega)).mpr p)
  rw [show 3*(3*a)=9*a by omega] at l
  refine ⟨l,?_⟩
  obtain ⟨x,h⟩:=g
  by_contra! small
  apply b.high
  rw [show 3*a=9*x by omega]
  rw [show 9*a=27*x by omega] at l
  exact .walk l (.base (.down (by omega) (by omega) .seed))

theorem PositiveRow.link (f : PositiveRow s v j) (g : FirstPositive s v j)
    (m : FirstColumn s t k) (d : U s)
    (b : v<toll t ∨ (v=toll t ∧ j≤k+2))
    (e : a=3^(j-1)*v) :
    Inputs s a ∧ ((v=toll t ∧ j=k+1 ∧ a=4*t+1 ∧ ¬s.P (3*a/2) ∧
      (3*a%16=3 ∨ 3*a%8=7)) ∨
      (s.P (3*a/2) ∧ (∃ x, Restart s a x) ∧ 3*a%16≠3 ∧
        (3*a%8=7 → s.P (9*a) ∧ 3*s.z ≤ a))) := by
  have c:=f.inputs g m d b
  have u:=f.paid_half g m d b
  have r:=f.stop
  rw [←e] at c u r
  have k₀:=f.tall
  refine ⟨c,?_⟩
  by_cases p : s.P (3*a/2)
  · right
    refine ⟨p,restart d r.odd r.high p,?_,fun w => high_seven r w p ?_⟩
    · intro h
      exact r.high ((pure_three inv h).mp ((half inv (n:=3*a/2) (by omega)).mpr p))
    exact ⟨3^(j-2)*v,by rw [e,←mul_assoc,←pow_succ',show j-2+1=j-1 by omega]⟩
  have w:=(f.prior g m d b).1
  have z:=mt u.mpr p
  refine .inl ⟨by omega,by omega,?_,p,c.half_failure p⟩
  rw [e,show j-1=k by omega,show v=toll t by omega,←m.scale]

#print axioms PositiveRow.five
#print axioms paid_inputs
#print axioms PositiveRow.inputs
#print axioms PositiveRow.paid_half
#print axioms Inputs.half_failure
#print axioms high_seven
#print axioms PositiveRow.link
end CollatzConjecture.PowerPairedPropagation
