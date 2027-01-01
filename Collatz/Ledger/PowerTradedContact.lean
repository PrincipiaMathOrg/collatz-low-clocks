import Collatz.Ledger.PowerTradedSeventeen
import Collatz.Ledger.PowerTradedReplay

/-!
# A funded contact on each of the three signed cycles

At the fully funded tier a single signed entry is enough. For a
C contact the whole uncharged trit part of the index is strictly
smaller than the actual input. A nonempty trit remainder puts the
helper on the low schedule.
-/
namespace CollatzConjecture.PowerTradedContact
open PowerTradedPrice (Wide cap capR low high band)
open PowerTradedRank (Tab)
open PowerTradedReplay (wide)
open PowerTradedSeventeen (cycle leftover)
open PowerSignedEntry (Cycle atTime odds)
open PowerSignedLifts (level need height Entry)
open PowerCofactorJoins (A B C right second)
open PowerBridgePorts (Port connect)
open PowerDoorDrop (doorR)
open Row314CriticalTransfer (Inv)
open Row314SmallerTransfers (Meets)
open private contact from Collatz.Ledger.PowerSignedLifts
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
set_option maxHeartbeats 5500000
set_option maxRecDepth 60000

variable {u v w x k m H a e z r : ℕ} {P : ℕ → Prop}

def Room (u H w : ℕ) := 3*(2^H*w)≤4*(3^42*u)

theorem boundA (l : Room u H w) (b : e≤H+1) (h : 40≤e) :
    2^(e-40)*w≤2^28*u := by
  have t:=Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) b)
  rw [pow_succ',mul_assoc] at t
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 40)
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h]
  unfold Room at l
  omega

theorem boundC (p : 0<u) (l : Room u H w) (b : e≤H) (h : 67≤e) :
    2^(e-67)*w<u := by
  have t:=Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) b)
  apply (Nat.mul_lt_mul_left (Nat.two_pow_pos 67)).mp
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h]
  unfold Room at l
  omega

theorem rest (p : 0<u) (l : Room u H w) (b : e≤H) (h : 67≤e) (f : r<7)
    (j : 4≤r → e+4≤H) :
    2^(e-67)*(3^r*w)<64*u := by
  rw [mul_left_comm]
  by_cases c : r<4
  · have a:=boundC p l b h
    have g:=Nat.mul_le_mul_right (2^(e-67)*w)
      (Nat.pow_le_pow_right (show 0<3 by decide) (show r≤3 by omega))
    omega
  have g:=Nat.mul_le_mul_right (2^(e-67)*w)
    (Nat.pow_le_pow_right (show 0<3 by decide) (show r≤6 by omega))
  have a:=boundC p l (j (by omega)) (by omega)
  rw [show e+4-67=4+(e-67) by omega,pow_add,mul_assoc] at a
  omega

theorem funded (p : 0<u) (s : Wide u) (q : 0<v) (l : v<64*u)
    (h : v<u ∨ 3∣v) : cap (right v)<cap (right u) := by
  rcases h with b|b
  · exact PowerTradedPrice.comparison q p b (by rw [high s];exact (band v).2)
  rw [capR q,capR p,low b,high s]
  unfold right
  omega

theorem signedC (p : 0<u) (s : Wide u) (q : 0<w) (l : Room u H w)
    (b : e≤H) (h : 67≤e) (f : r<7) (j : 4≤r → e+4≤H)
    (t : Meets x (2^e*(3^r*w)-17)) (i : Inv P) (g : Tab P (right u)) : P x ↔ P (A w) := by
  have cost:=rest p l b h f j
  have pos : 0<2^(e-67)*(3^r*w) := by positivity
  have z : 2^(e-67)*(3^r*w)<u ∨ 3∣2^(e-67)*(3^r*w) := by
    by_cases y : r=0
    · left
      rw [y,pow_zero,one_mul]
      exact boundC p l b h
    exact .inr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ y) _) _)
  have k:=second i pos (g _ (doorR pos) (funded p s pos cost z))
  have y:=PowerRightSupply.beta (k:=e-67) (m:=r) i (wide p s g) q (by omega)
  unfold C at k
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h] at k
  exact (meet_labels i t).trans (k.trans y)

theorem signed (p : 0<u) (s : Wide u) (q : 0<w) (l : Room u H w)
    (f : Entry m z H) (j : z≤1) (n : z=1 → m≠25)
    (eq : x+m=2^H*(3^z*w)) (i : Inv P) (g : Tab P (right u)) : P x ↔ P (A w) := by
  obtain ⟨a,r,b,c,y,h,k,t⟩:=f
  have o:=contact y h k t q eq
  have hgt:=height y h k j
  rcases y with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · change 40≤level H a 1 1 m z at t
    refine connect i (wide p s g) q (Port.minus (k:=level H a 1 1 m z-40) (m:=0)
      ?_ (by rw [add_zero];exact boundA l (by omega) t))
    unfold A
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le t]
    simpa only [Nat.mod_one] using o
  · have b : PowerRightFive.Five m z H := ⟨a,h,k,t⟩
    unfold Room at l
    have v:=PowerRightFive.port b j q eq (by omega : 2^H*w≤4*(3^42*u))
    exact connect i (PowerDoorDrop.ladder_down (wide p s g) (by omega)) q v
  have small : level H a 11 7 m z≤H := by
    by_cases d : z=1
    · have a':=n d
      rw [d]
      exact le_of_not_gt fun e => a' (PowerTradedSeventeen.extra h k e)
    omega
  exact signedC p s q l small t (Nat.mod_lt _ (by decide))
    (PowerTradedSeventeen.leftover h k j) o i g

#print axioms boundA
#print axioms boundC
#print axioms rest
#print axioms funded
#print axioms signedC
#print axioms signed
end CollatzConjecture.PowerTradedContact
