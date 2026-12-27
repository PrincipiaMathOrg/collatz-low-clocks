import Collatz.Ledger.PowerPairedClearanceData
import Collatz.Ledger.PowerPairedSlide
import Collatz.Ledger.PowerPairedUnit

/-!
# A transfer at one factor of three in the least paired failure

Write w+1=3H. Each extraction 4H−1=3^k D gives another preimage
on both arms, with a common price B=2^k D. If 4B−1 is 1 modulo
three, a join at the earlier odd (2B−1)/3 costs just the label of D.
The other premise is already paid by the label of w.
-/
namespace CollatzConjecture.PowerPairedThird
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerSixShort (turn)
open PowerPairedHeight (Early)
open PowerPairedSlide (half)
open PowerPairedUnit (one_mod two_mod large_seed)
open PowerPairedClearance (Bound strict row15)
open PowerShortWitness (Missing)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {w m H k D B s h v r : ℕ}

theorem bound (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w) :
    Bound m w := by
  by_cases a : m ≤ 3*w
  · have b:=large_seed i f e g a
    obtain ⟨j,rfl⟩ : ∃ j, m=48*j+15 := ⟨m/48,by omega⟩
    exact row15 j P i f w e
  have := f.high
  exact .inl (by omega)

theorem size (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) :
    (243*H ≤ 2048*m+1488 ∧ 15 ≤ m) ∨ 9*H ≤ m+2 := by
  by_cases a : m ≤ 3*w
  · have b:=large_seed i f e g a
    have c:=bound i f e g
    unfold Bound at c
    exact .inl ⟨by omega, by omega⟩
  exact .inr (by omega)

/-- The two arm identities are valid before one imposes the residue
    for a paired call. -/
theorem arms (i : Inv P) (z : w+1=3*H) (t : 4*H=3^k*D+1) (a : 0<D) :
    (P (4*(2^k*D)-1) ↔ P (6*w+1)) ∧
    (P (2*(2^k*D)-1) ↔ P w) := by
  have q:=Row314TowerZero.minus_line i k (4*D) (by omega)
  have l:=Row314TowerZero.minus_line i k (2*D) (by omega)
  rw [mul_left_comm (2^k) 4 D,mul_left_comm (3^k) 4 D,
    show 4*(3^k*D)-1=16*H-5 by omega] at q
  rw [mul_left_comm (2^k) 2 D,mul_left_comm (3^k) 2 D,
    show 2*(3^k*D)-1=8*H-3 by omega] at l
  constructor
  · apply q.trans
    apply (turn i (y:=24*H-7) (by omega) (by omega)).trans
    apply (turn i (y:=36*H-10) (by omega) (by omega)).trans
    exact half i (by omega)
  apply l.trans
  apply (turn i (y:=12*H-4) (by omega) (by omega)).trans
  apply (half i (n:=6*H-2) (by omega)).trans
  exact half i (by omega)

theorem transfer (i : Inv P) (e : Early P w) (p : P w) (z : w+1=3*H)
    (t : 4*H=3^k*D+1) (u : (2^k*D)%3=2) (d : P D) : P (6*w+1) := by
  have a : 0<D := by
    by_contra! no
    rw [show D=0 by omega,mul_zero] at t
    omega
  have low:=Nat.mul_le_mul_right D (Nat.pow_le_pow_left (show 2≤3 by decide) k)
  obtain ⟨s,eq⟩ : ∃ s, 3*s+1=2*(2^k*D) := ⟨(2*(2^k*D)-1)/3,by omega⟩
  obtain ⟨q,l⟩:=arms i z t a
  rw [show 4*(2^k*D)-1=6*s+1 by omega] at q
  rw [show 2*(2^k*D)-1=3*s by omega] at l
  exact q.mp (e s (by omega) (by omega)
    ((turn i (by omega) eq).mpr ((Row314TowerZero.zero_line i k D).mpr d)) (l.mpr p))

theorem unpaid (i : Inv P) (e : Early P w) (g : Missing P w) (z : w+1=3*H)
    (t : 4*H=3^k*D+1) (u : (2^k*D)%3=2) : ¬P D :=
  fun d => g.middle (transfer i e g.start z t u d)

theorem deep (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (t : 4*H=3^k*D+1) (u : (2^k*D)%3=2) : k ≤ 2 := by
  have l:=size i f e g z
  have a:=f.high
  have q:=unpaid i e g z t u
  by_contra! no
  apply q
  by_cases h : k=3
  · subst k
    norm_num at t
    apply (turn i (y:=2*((H+2)/9)) (by omega) (by omega)).mpr
    exact (half i (by rfl)).mpr (f.earlier _ (by omega) (by omega))
  have b : 81 ≤ 3^k :=
    Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 4≤k)
  have c:=Nat.mul_le_mul_right D b
  have o : 0<D := by
    by_contra! nd
    rw [show D=0 by omega,mul_zero] at t
    omega
  exact f.earlier _ o (by omega)

theorem one (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (t : 4*H=3*D+1) (u : (2*D)%3=2) : H%8 ≠ 0 := by
  have l:=size i f e g z
  have a:=f.high
  intro h
  apply unpaid i e g z (k:=1) (D:=D) (by simpa using t) (by simpa using u)
  apply (turn i (y:=2*H) (by omega) (by omega)).mpr
  apply (half i (n:=H) rfl).mpr
  rw [show H=2^3*(H/8) by norm_num;omega]
  apply (Row314TowerZero.zero_line i 3 _).mpr
  exact two_mod i f (by omega) (by unfold PowerPairedUnit.next;omega)

theorem two (i : Inv P) (e : Early P w) (g : Missing P w)
    (z : w+1=3*H) (t : 4*H=9*D+1) (u : (4*D)%3=2) : ¬P (1+H) := by
  have a:=g.odd
  intro h
  apply unpaid i e g z (k:=2) (D:=D) (by norm_num; exact t) (by norm_num; exact u)
  apply (turn i (y:=(3*D+1)/2) (by omega) (by omega)).mpr
  exact (turn i (by omega) (by omega)).mpr h

#print axioms bound
#print axioms size
#print axioms arms
#print axioms transfer
#print axioms unpaid
#print axioms deep
#print axioms one
#print axioms two
end CollatzConjecture.PowerPairedThird
