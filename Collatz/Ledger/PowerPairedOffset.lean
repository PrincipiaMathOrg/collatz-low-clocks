import Collatz.Ledger.PowerPairedColumnCut

/-!
# Move the endpoint before paying for its neighbour

Changing the odd part of the centre need not use the reverse middle
slot. Take a new endpoint 3^l u - 1 on the failed orbit. At the correct
exit and trit one whole column of earlier calls pays for it. The start
of the column depends on the parity of l.
-/
namespace CollatzConjecture.PowerPairedOffset
open PowerPairTransfer (Inv)
open PowerPairedHeight (Early)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit Column column)
open PowerPairedUnit (one_mod edge)
open Row314TowerZero (zero_line minus_line)

set_option maxHeartbeats 3600000
set_option maxRecDepth 64000

variable {P : ℕ → Prop} {w m b l n u : ℕ}

def foot (l u : ℕ) := if l%2=1 then u else 2*u

theorem locate (pos : 0<l) (s : (3^l*u)%4=1) :
    Exit (foot l u) ∧ ∃ k : ℕ, 2^l*u=2*4^k*foot l u := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases lo : l ≤ 2
    · rcases (show l=1 ∨ l=2 by omega) with rfl|rfl
      · change Exit u ∧ ∃ k : ℕ, 2^1*u=2*4^k*u
        norm_num at s
        exact ⟨⟨0,u,by simp,by norm_num; omega⟩,0,by ring⟩
      · change Exit (2*u) ∧ ∃ k : ℕ, 2^2*u=2*4^k*(2*u)
        norm_num at s
        exact ⟨⟨1,u,by simp,by norm_num; omega⟩,0,by ring⟩
    obtain ⟨j,rfl⟩ : ∃ j, l=j+2 := ⟨l-2,by omega⟩
    rw [show 3^(j+2)*u=9*(3^j*u) by ring] at s
    obtain ⟨a,k,q⟩:=ih j (by omega) (by omega) (by omega)
    rw [show foot (j+2) u=foot j u by unfold foot; rw [show (j+2)%2=j%2 by omega]]
    exact ⟨a,k+1,by rw [show 2^(j+2)*u=4*(2^j*u) by ring,q];ring⟩

theorem start (pos : 0<l) (s : (3^l*u)%4=1) (t : (2^l*u)%3=1) :
    (foot l u)%3=2 := by
  obtain ⟨_,k,h⟩:=locate pos s
  have a : (4:ℕ)^k%3=1 := by
    clear h
    induction k with
    | zero => decide
    | succ j ih => rw [pow_succ,Nat.mul_mod,ih]
  rw [h,Nat.mul_mod,Nat.mul_mod 2 (4^k),a] at t
  change (2*(foot l u%3))%3=1 at t
  omega

theorem run (i : Inv P) (e : Early P w) (pos : 0<l)
    (s : (3^l*u)%4=1) (t : (2^l*u)%3=1) (lt : 2^l*u < 12*w+4)
    (p : P u) (q : P (foot l u-1)) : P (3^l*u-1) := by
  have a:=start pos s t
  obtain ⟨h,k,r⟩:=locate pos s
  have pay : P (foot l u) := by
    unfold foot
    split
    · exact p
    · exact (PowerBoundaryQuartet.halves i u).mpr p
  have nz : 0<u := by
    by_contra! no
    rw [show u=0 by omega,mul_zero] at s
    omega
  exact (minus_line i l u nz).mp (column i e ⟨h,a,pay⟩ k r lt q)

theorem small (i : Inv P) (f : First P m) (e : Early P w)
    (a : 2≤l) (s : (3^l*u)%4=1) (t : (2^l*u)%3=1)
    (lt : 2^l*u < 12*w+4) (h : u < m) : P (3^l*u-1) := by
  have j := start (by omega) s t
  have d : foot l u ≤ 2*u := by unfold foot; split <;> omega
  have z : 4*u ≤ 2^l*u :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) a)
  exact run i e (by omega) s t lt (f.earlier _ (by omega) h)
    (one_mod i f e (by omega) (by unfold edge; omega))

/-- No additional starting label or reverse price is required. -/
theorem long (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (a : 9≤l) (s : (3^l*u)%4=1) (t : (2^l*u)%3=1)
    (lt : 2^l*u < 12*w+4) : P (3^l*u-1) := by
  have z : 512*u ≤ 2^l*u :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) a)
  have j:=PowerPairedThird.bound i f e g
  unfold PowerPairedClearance.Bound at j
  have h:=PowerTriplingBand.large i f
  exact small i f e (by omega) s t lt (by omega)

/-- The strict threshold is on the last paid call, even when 2^b n
    has no useful size bound. -/
theorem cost (r : 2^b*(6*w+1)+1=3^l*u) (h : 2^(b+l)≤2*3^l) :
    2^l*u < 12*w+4 := by
  have j : 3^l*(2^l*u) ≤ 3^l*(12*w+3) := by
    calc
      3^l*(2^l*u) = 2^l*(3^l*u) := by ring
      _ = 2^(b+l)*(6*w+1)+2^l := by rw [← r,pow_add]; ring
      _ ≤ 2*3^l*(6*w+1)+3^l :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.pow_le_pow_left (by decide) l)
      _ = 3^l*(12*w+3) := by ring
  have := Nat.le_of_mul_le_mul_left j (show 0<(3:ℕ)^l by positivity)
  omega

theorem align (i : Inv P) (r : 2^b*n+1=3^l*u) :
    P (3^l*u-1) ↔ P n := by
  rw [← r,Nat.add_sub_cancel]
  exact zero_line i b n

#print axioms locate
#print axioms start
#print axioms run
#print axioms small
#print axioms long
#print axioms cost
#print axioms align
end CollatzConjecture.PowerPairedOffset
