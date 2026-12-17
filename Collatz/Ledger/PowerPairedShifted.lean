import Collatz.Ledger.PowerPairedThird

/-!
# The two exact price ties at exponent two

The transport at 1 reaches 3x or the earlier join 6x+1. In
two branches the final call is at the largest slope of the tree
certificate. The clearance theorem supplies the strict inequality.
-/
namespace CollatzConjecture.PowerPairedThird
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerSixShort (turn)
open PowerPairedHeight (Early)
open PowerPairedSlide (half)
open PowerPairedUnit (one_mod)
open PowerPairedClearance (strict)
open PowerShortWitness (Missing)
open PowerRayUniversal (transport)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {w m H x h v r : ℕ}

theorem odd_price (i : Inv P) (o : x%2=1) : P (1+9*x) ↔ P (3*x) := by
  apply (half i (n:=(9*x+1)/2) (by omega)).trans
  exact (turn i (by omega) (by omega)).symm

theorem easy (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (a : 16*x ≤ H) (o : x%2=1) (b : x%8≠5) : P (3*x) := by
  have q:=size i f e g z
  by_cases p : x%4=3
  · apply (turn i (y:=2*((9*x+1)/4)) (by omega) (by omega)).mpr
    apply (half i (n:=(9*x+1)/4) rfl).mpr
    exact one_mod i f e (by omega) (by unfold PowerPairedUnit.edge; omega)
  apply (PowerTriplingBand.step i (by omega)).mpr
  unfold PowerTriplingBand.next
  exact one_mod i f e (by omega) (by unfold PowerPairedUnit.edge; omega)

theorem price81 (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (n : ¬P (1+H)) : H%1024 ≠ 0 := by
  intro c
  obtain ⟨v,hv⟩ : ∃ v, H=1024*v := ⟨H/1024,by omega⟩
  have s:=size i f e g z
  apply n
  rw [hv]
  apply (transport i 5 v).mpr
  change P (1+243*v)
  by_cases p : v%2=1
  · rw [show 1+243*v=1+9*(27*v) by omega]
    apply (odd_price i (by omega)).mpr
    exact f.earlier _ (by omega) (by omega)
  have l:=strict (n:=243*(v/2)) (bound i f e g) (.inl (by omega))
  exact one_mod i f e (by omega) (by unfold PowerPairedUnit.edge; omega)

theorem price8 (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (n : ¬P (1+H)) : H%512 ≠ 256 := by
  intro c
  obtain ⟨v,hv⟩ : ∃ v, H=256*v := ⟨H/256,by omega⟩
  have s:=size i f e g z
  apply n
  rw [hv]
  apply (transport i 4 v).mpr
  change P (1+81*v)
  rw [show 1+81*v=1+9*(9*v) by omega]
  apply (odd_price i (by omega)).mpr
  exact f.earlier _ (by omega) (by omega)

theorem price225 (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (q : H=16*h) (b : 32*r=27*h+1)
    (n : ¬P (6*r+1)) : r%8=5 ∧ ¬P (3*r) := by
  have s:=size i f e g z
  have a : 0<h := by omega
  have o : r%2=1 := by
    by_contra t
    apply n
    by_cases p : r%4=0
    · have l:=strict (n:=9*(r/4)) (bound i f e g) (.inr (by omega))
      rw [show 6*r+1=1+4*(6*(r/4)) by omega]
      apply (PowerRayUniversal.two i _).mpr
      exact one_mod i f e (by omega) (by unfold PowerPairedUnit.edge; omega)
    rw [show 6*r+1=1+4*(3*(r/2)) by omega]
    apply (PowerRayUniversal.two i _).mpr
    rw [show 1+3*(3*(r/2))=1+9*(r/2) by omega]
    apply (odd_price i (by omega)).mpr
    exact f.earlier _ (by omega) (by omega)
  have l : ¬P (3*r) := fun p => n (e _ o (by omega) (f.earlier _ (by omega) (by omega)) p)
  exact ⟨by by_contra t;exact l (easy i f e g z (by omega) o t),l⟩

theorem odd_tail (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (q : H=16*h) (o : h%2=1) (n : ¬P (1+H)) :
    ¬P (3*h) ∧ (h%16=5 ∨ h%32=29 ∨
      (h%256=205 ∧ ∃ r, 32*r=27*h+1 ∧ ¬P (3*r) ∧ ¬P (6*r+1))) := by
  rw [q] at n
  have u : ¬P (3*h) := fun p => n ((transport i 2 h).mpr ((odd_price i o).mpr p))
  have c : h%8=5 := by
    by_contra t
    exact u (easy i f e g z (by omega) o t)
  refine ⟨u,?_⟩
  by_cases t : h%32=13
  · obtain ⟨r,b⟩ : ∃ r, 32*r=27*h+1 := ⟨(27*h+1)/32,by omega⟩
    have y : ¬P (6*r+1) := by
      intro a
      apply u
      apply (turn i (y:=(9*h+1)/2) (by omega) (by omega)).mpr
      apply (PowerTriplingBand.step i (by omega)).mpr
      rwa [show PowerTriplingBand.next ((9*h+1)/2)=6*r+1 by
        unfold PowerTriplingBand.next;omega]
    have k:=price225 i f e g z q b y
    exact .inr (.inr ⟨by omega,r,b,k.2,y⟩)
  omega

theorem six_tail (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (q : H=64*v) (o : v%2=1) (n : ¬P (1+H)) :
    v%8=7 ∧ ¬P (9*v) := by
  rw [q] at n
  have u : ¬P (9*v) := by
    intro p
    apply n
    apply (transport i 3 v).mpr
    change P (1+27*v)
    rw [show 1+27*v=1+9*(3*v) by omega]
    apply (odd_price i (by omega)).mpr
    rwa [show 3*(3*v)=9*v by omega]
  refine ⟨?_,u⟩
  by_contra t
  apply u
  rw [show 9*v=3*(3*v) by omega]
  exact easy i f e g z (by omega) (by omega) (by omega)

theorem nine_tail (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (q : H=512*v) (o : v%2=1) (n : ¬P (1+H)) :
    v%8=7 ∧ ¬P (81*v) := by
  have s:=size i f e g z
  rw [q] at n
  have u : ¬P (81*v) := by
    intro p
    apply n
    rw [show 512*v=256*(2*v) by omega]
    apply (transport i 4 (2*v)).mpr
    change P (1+81*(2*v))
    rw [show 1+81*(2*v)=6*(27*v)+1 by omega]
    exact e _ (by omega) (by omega) (f.earlier _ (by omega) (by omega))
      (by rwa [show 3*(27*v)=81*v by omega])
  refine ⟨?_,u⟩
  by_contra t
  apply u
  rw [show 81*v=3*(27*v) by omega]
  exact easy i f e g z (by omega) (by omega) (by omega)

#print axioms odd_price
#print axioms easy
#print axioms price81
#print axioms price8
#print axioms price225
#print axioms odd_tail
#print axioms six_tail
#print axioms nine_tail
end CollatzConjecture.PowerPairedThird
