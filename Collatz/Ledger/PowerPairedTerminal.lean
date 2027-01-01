import Collatz.Ledger.PowerPairedShifted

/-!
# A second descent through H+2

After extracting two threes on the first arm, H+2 contains at
least three factors of three. Extract them on the now unpaid arm
1+H. At each stop the unit test can rule out a ternary digit.
Every remaining case gives a smaller odd s with a paid 9s but
unpaid 3s and 6s+1.
-/
namespace CollatzConjecture.PowerPairedThird
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerSixShort (turn)
open PowerPairedHeight (Early)
open PowerPairedSlide (half)
open PowerPairedUnit (one_mod two_mod)
open PowerShortWitness (Missing)
open PowerRayUniversal (transport)
open Row314TowerZero (minus_line)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {w m H s v D : ℕ}

theorem seven_tail (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (q : H=128*v) (o : v%2=1) (n : ¬P (1+H)) :
    v%8=5 ∧ ¬P (27*v) := by
  have l:=size i f e g z
  have a : ¬P (27*v) := by
    intro p
    apply n
    rw [q,show 128*v=4^3*(2*v) by norm_num;omega]
    apply (transport i 3 (2*v)).mpr
    rw [show 1+3^3*(2*v)=6*(9*v)+1 by norm_num;omega]
    exact e _ (by omega) (by omega) (f.earlier _ (by omega) (by omega))
      (by rwa [show 3*(9*v)=27*v by omega])
  refine ⟨?_,a⟩
  by_contra t
  apply a
  by_cases p : v%4=3
  · apply (turn i (y:=2*((81*v+1)/4)) (by omega) (by omega)).mpr
    apply (half i (n:=(81*v+1)/4) rfl).mpr
    exact one_mod i f e (by omega) (by unfold PowerPairedUnit.edge;omega)
  apply (PowerTriplingBand.step i (by omega)).mpr
  rw [show PowerTriplingBand.next (27*v)=(243*v+5)/8 by
    unfold PowerTriplingBand.next;omega]
  by_cases b : v%16=1
  · have c:=PowerPairedClearance.earlier (n:=(243*v-3)/16) (bound i f e g) (by omega)
    exact one_mod i f e (by omega) (by unfold PowerPairedUnit.edge;omega)
  apply (half i (n:=(243*v+5)/16) (by omega)).mpr
  exact two_mod i f (by omega) (by unfold PowerPairedUnit.next;omega)

structure Debtor (P : ℕ → Prop) (m s : ℕ) : Prop where
  small : s < m
  bits : s%8=5
  paid : P s
  gap : ¬P (3*s)
  high : ¬P (6*s+1)
  last : P (9*s)

theorem debtor (i : Inv P) (f : First P m) (e : Early P w)
    (c : s < m) (l : s ≤ w) (o : s%8=5) (p : ¬P (3*s)) : Debtor P m s := by
  have y : P ((3*s-1)/2) := one_mod i f e (by omega)
    (by unfold PowerPairedUnit.edge;omega)
  refine ⟨c,o,f.earlier _ (by omega) c,p,?_,?_⟩
  · rcases PowerSixTriple.triple i (m:=3*s) (by omega) with a|a
    · exact (p (a.mpr (by rwa [show 3*s/2=(3*s-1)/2 by omega]))).elim
    intro u
    apply p
    apply a.mpr
    rwa [show 2*(3*s)+1=6*s+1 by omega]
  rw [show 9*s=3*(3*s) by omega]
  apply (PowerTriplingBand.seven i (by omega)).mpr
  exact (turn i (by omega) (by omega)).mp y

/-- The total price of the trit extraction, including the intercept. -/
def Rate (H s : ℕ) :=
  4*(H+2)=27*(3*s+1) ∨ 8*(H+2)=27*(3*s+1) ∨
  16*(H+2)=81*(3*s+1) ∨ 32*(H+2)=243*(3*s+1)

theorem through (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (a : (H+2)%27=0) (n : ¬P (1+H)) :
    ∃ s, Rate H s ∧ Debtor P m s := by
  have l:=size i f e g z
  have o:=g.odd
  obtain ⟨v,q⟩ : ∃ v, H+2=27*v := ⟨(H+2)/27,by omega⟩
  have u : ¬P (8*v-1) := by
    intro b
    have p:=(minus_line i 3 v (by omega)).mp b
    norm_num at p
    exact n (by rwa [show 1+H=27*v-1 by omega])
  by_cases b : v%3=1
  · have r : ¬P (4*v-1) := by
      intro p
      apply u
      obtain ⟨s,c⟩ : ∃ s, 3*s=4*v-1 := ⟨(4*v-1)/3,by omega⟩
      have paid : P s := (turn i (y:=2*v) (by omega) (by omega)).mpr
        ((half i (n:=v) rfl).mpr (f.earlier _ (by omega) (by omega)))
      rw [show 8*v-1=6*s+1 by omega]
      exact e _ (by omega) (by omega) paid (by rwa [c])
    refine ⟨(4*v-1)/3,.inl (by omega),debtor i f e (by omega) (by omega) (by omega) ?_⟩
    rwa [show 3*((4*v-1)/3)=4*v-1 by omega]
  by_cases d : v%3=2
  · refine ⟨(8*v-1)/3,.inr (.inl (by omega)),debtor i f e (by omega) (by omega) (by omega) ?_⟩
    rwa [show 3*((8*v-1)/3)=8*v-1 by omega]
  obtain ⟨y,c⟩ : ∃ y, v=3*y := ⟨v/3,by omega⟩
  have r : ¬P (16*y-1) := by
    intro p
    have h:=(minus_line i 4 y (by omega)).mp p
    norm_num at h
    exact n (by rwa [show 1+H=81*y-1 by omega])
  have a₁ : y%3≠2 := fun h => r (one_mod i f e (by omega)
    (by unfold PowerPairedUnit.edge;omega))
  by_cases a₂ : y%3=1
  · refine ⟨(16*y-1)/3,.inr (.inr (.inl (by omega))),
      debtor i f e (by omega) (by omega) (by omega) ?_⟩
    rwa [show 3*((16*y-1)/3)=16*y-1 by omega]
  obtain ⟨t,k⟩ : ∃ t, y=3*t := ⟨y/3,by omega⟩
  have h : ¬P (32*t-1) := by
    intro p
    have j:=(minus_line i 5 t (by omega)).mp p
    norm_num at j
    exact n (by rwa [show 1+H=243*t-1 by omega])
  have a₃ : t%3≠1 := fun u => h (one_mod i f e (by omega)
    (by unfold PowerPairedUnit.edge;omega))
  have a₄ : t%3≠0 := by
    intro u
    apply n
    rw [show 1+H=3^6*(t/3)-1 by norm_num;omega]
    apply (minus_line i 6 _ (by omega)).mp
    norm_num
    exact f.earlier _ (by omega) (by omega)
  refine ⟨(32*t-1)/3,.inr (.inr (.inr (by omega))),
    debtor i f e (by omega) (by omega) (by omega) ?_⟩
  rwa [show 3*((32*t-1)/3)=32*t-1 by omega]

theorem second (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (t : 4*H=9*D+1) (u : (4*D)%3=2) :
    ∃ s, Rate H s ∧ Debtor P m s :=
  through i f e g z (by omega) (two i e g z t u)

theorem first (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (t : 4*H=3*D+1) (u : (2*D)%3=2) :
    ∃ s, H=9*s+1 ∧ s < m ∧ ¬P (3*s) ∧ (H%8=6 → Debtor P m s) := by
  have l:=size i f e g z
  have o:=g.odd
  obtain ⟨s,c⟩ : ∃ s, H=9*s+1 := ⟨(H-1)/9,by omega⟩
  have a : ¬P (3*s) := by
    intro p
    apply unpaid i e g z (k:=1) (D:=D) (by simpa using t) (by simpa using u)
    apply (turn i (y:=2*H) (by omega) (by omega)).mpr
    apply (half i (n:=H) rfl).mpr
    rw [show H=2*(H/2) by omega]
    apply (half i (n:=H/2) rfl).mpr
    exact (turn i (by omega) (by omega)).mp p
  exact ⟨s,c,by omega,a,fun j => debtor i f e (by omega) (by omega) (by omega) a⟩

#print axioms seven_tail
#print axioms debtor
#print axioms through
#print axioms second
#print axioms first
end CollatzConjecture.PowerPairedThird
