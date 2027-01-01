import Collatz.Ledger.PowerPairedOffset

/-!
# Exact prices for the short columns

For u=32j+3 the two inputs meet at 9j+1. For u=32j+1 the
second input reaches 27j+1. These are earlier one-mod-three
entries even if the foot lies above the first failure.
-/
namespace CollatzConjecture.PowerPairedOffset
open PowerPairTransfer (Inv)
open PowerPairedHeight (Early)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerPairedUnit (one_mod edge)
open PowerPairedSlide (half)
open PowerSixShort (turn)

set_option maxHeartbeats 5200000
set_option maxRecDepth 64000
variable {P : ℕ → Prop} {w m b l n u x y j : ℕ}

theorem quarter (i : Inv P) (r : x%2=1) (q : 3*x+1=4*y) :
    P x ↔ P y :=
  (turn i r (y:=2*y) (by omega)).trans (half i rfl)

theorem both (i : Inv P) (r : u=32*j+3) (p : P (9*j+1)) : P u ∧ P (u-1) := by
  constructor
  · apply (turn i (y:=48*j+5) (by omega) (by omega)).mpr
    apply (turn i (y:=8*(9*j+1)) (by omega) (by omega)).mpr
    exact (Row314TowerZero.zero_line i 3 _).mpr p
  apply (half i (n:=16*j+1) (by omega)).mpr
  apply (quarter i (y:=12*j+1) (by omega) (by omega)).mpr
  exact (quarter i (by omega) (by omega)).mpr p

theorem even_leg (i : Inv P) (r : u=32*j+1) (p : P (27*j+1)) : P (2*u-1) := by
  apply (quarter i (y:=48*j+1) (by omega) (by omega)).mpr
  apply (quarter i (y:=36*j+1) (by omega) (by omega)).mpr
  exact (quarter i (by omega) (by omega)).mpr p

theorem funded (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (a : n%3=1) (b : 18*n≤w+3) : P n := by
  have q:=PowerPairedThird.bound i f e g
  unfold PowerPairedClearance.Bound at q
  have z:=PowerTriplingBand.large i f
  exact one_mod i f e a (by unfold edge; omega)

theorem five_or_seven (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (r : 81*u=16*w+3 ∨ 729*u=64*w+11) : P u ∧ P (u-1) := by
  have o:=g.odd
  obtain ⟨j,h⟩ : ∃ j, u=32*j+3 := ⟨u/32,by omega⟩
  exact both i h (funded i f e g (by omega) (by omega))

theorem six (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (r : 243*u=16*w+3) : P u ∧ P (2*u-1) := by
  have o:=g.odd
  obtain ⟨j,h⟩ : ∃ j, u=32*j+1 := ⟨u/32,by omega⟩
  have q:=PowerPairedThird.bound i f e g
  unfold PowerPairedClearance.Bound at q
  have z:=PowerTriplingBand.large i f
  exact ⟨(quarter i (y:=24*j+1) (by omega) (by omega)).mpr
      (one_mod i f e (by omega) (by unfold edge; omega)),
    even_leg i h (funded i f e g (by omega) (by omega))⟩

theorem short_options (a : 2≤b) (d : 5≤l) (s : l≤8)
    (r : 2^b*(6*w+1)+1=3^l*u) (h : 2^(b+l)≤2*3^l) :
    (l=5 ∧ 81*u=16*w+3) ∨ (l=6 ∧ 243*u=16*w+3) ∨
    (l=7 ∧ 729*u=64*w+11) ∨ 2187*u≤64*w+11 := by
  have z : b≤5 := by
    rw [pow_add] at h
    by_contra! no
    have p : 64≤2^b:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 6≤b)
    interval_cases l <;> norm_num at h <;> omega
  interval_cases b <;> interval_cases l <;> norm_num at r h <;> omega

theorem short (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (a : 2≤b) (d : 5≤l) (s : l≤8)
    (r : 2^b*(6*w+1)+1=3^l*u) (h : 2^(b+l)≤2*3^l)
    (p : (3^l*u)%4=1) (t : (2^l*u)%3=1) : P (3^l*u-1) := by
  have lt:=cost r h
  rcases short_options a d s r h with ⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|z
  · have v:=five_or_seven i f e g (.inl z)
    exact run i e (by decide) p t lt v.1 v.2
  · have v:=six i f e g z
    exact run i e (by decide) p t lt v.1 v.2
  · have v:=five_or_seven i f e g (.inr z)
    exact run i e (by decide) p t lt v.1 v.2
  have q:=PowerPairedThird.bound i f e g
  unfold PowerPairedClearance.Bound at q
  have v:=PowerTriplingBand.large i f
  exact small i f e (by omega) p t lt (by omega)

theorem close (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (a : 2≤b) (d : 5≤l) (r : 2^b*(6*w+1)+1=3^l*u)
    (h : 2^(b+l)≤2*3^l) (t : (2^l*u)%3=1) : False := by
  have p : (3^l*u)%4=1 := by
    obtain ⟨j,rfl⟩ : ∃ j, b=2+j := ⟨b-2,by omega⟩
    rw [← r,pow_add,mul_assoc]
    norm_num
  apply g.middle
  apply (align i r).mp
  by_cases s : l≤8
  · exact short i f e g a d s r h p t
  exact long i f e g (by omega) p t (cost r h)

#print axioms quarter
#print axioms both
#print axioms even_leg
#print axioms funded
#print axioms five_or_seven
#print axioms six
#print axioms short_options
#print axioms short
#print axioms close
end CollatzConjecture.PowerPairedOffset
