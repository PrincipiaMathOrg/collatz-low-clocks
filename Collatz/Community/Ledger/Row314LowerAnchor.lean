import Collatz.Community.Ledger.Row314LocalSix
import Collatz.Community.Ledger.Row314NegativeUnit
import Collatz.Community.Ledger.Row314SignBridge

namespace CollatzConjecture.Row314LowerAnchor
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Pool)
open Row314CostedPointed (K)
open Row314CriticalOriginal (L)
open Row314DyadicAnchor (align)
open Row314TowerZero (minus_line zero_line)
open Row314MinusSpan (descend)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314LocalSix (six)
set_option maxRecDepth 80000
set_option maxHeartbeats 38000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {M R w i : ℕ}

theorem live (n : ℕ) : Live (946+9216*n) := by
  refine ⟨Or.inr (Or.inr ⟨3+32*n,by omega,?_⟩),Or.inr (by omega)⟩
  rintro (a|a|⟨g,t,e,-⟩)
  · omega
  · omega
  · have dv : 4^5 ∣ 4^(g+11)*t :=
      dvd_mul_of_dvd_left (Nat.pow_dvd_pow 4 (by omega)) _
    omega

theorem reduced (inv : Inv P) (pool : Pool P M) (n : ℕ)
    (fit : K*(2^416*(946+9216*n)) < M) : Q P (50+486*n) := by
  have ok : Q P (946+9216*n) := six inv pool (live n) (by omega) fit
  have g := align inv ⟨946,9216⟩ ⟨50,486⟩ ⟨449,4374⟩ 9 9 0 0 n (by decide +kernel) ok
  change P (50+486*n) ↔ P (449+4374*n) at g
  unfold Q
  rw [show 9*(50+486*n)-1=449+4374*n by omega]
  exact g

theorem lift_zero (inv : Inv P) (pool : Pool P M) (wp : 0 < w)
    (ip : 1 ≤ i) (res : (2^i*w)%243=50)
    (fit : K*(2^416*(32*(2^i*w))) ≤ M) :
    P w ↔ P (3^(i+2)*w-1) := by
  have even : 2 ∣ 2^i*w := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : i≠0)) _
  obtain ⟨n,eq⟩ : ∃ n, 2^i*w=50+486*n := ⟨(2^i*w)/486,by omega⟩
  have small : K*(2^416*(946+9216*n)) < M :=
    (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
      (show 946+9216*n < 32*(2^i*w) by omega) (Nat.two_pow_pos 416))
      (show 0 < K from Nat.succ_pos _)).trans_le fit
  have a := reduced inv pool n small
  rw [← eq] at a
  unfold Q at a
  rw [Nat.mul_left_comm 9] at a
  have endpt := (zero_line inv i w).symm.trans (a.trans (minus_line inv i (9*w) (by omega)))
  rw [pow_add,Nat.mul_assoc]
  exact endpt

theorem anchor (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3 ≠ 0)
    (fit : K*(2^666*w) ≤ R) : P w ↔ P (2^86*w-1) := by
  obtain ⟨i,lo,hi,res,-⟩ := Row314TowerLog.pick_both w u
  have room : K*(2^416*(32*(2^i*w))) ≤ R := by
    apply le_trans _ fit
    refine Nat.mul_le_mul_left _ ?_
    have eq : 2^416*(32*(2^i*w))=2^(421+i)*w := by
      rw [pow_add];ring
    rw [eq]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have later : K*(2^68*(2^(i+2)*w)) ≤ R := by
    apply le_trans _ fit
    refine Nat.mul_le_mul_left _ ?_
    rw [←Nat.mul_assoc,←pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have first := lift_zero inv pool wp (by omega : 1 ≤ i) res room
  exact (first.trans (minus_line inv (i+2) w wp).symm).trans
    (descend inv pool wp (by omega : 86 ≤ i+2) later)

theorem high (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3≠0)
    (fit : K*(2^666*w) ≤ R) :
    (P (3^86*w-1) ↔ P w) ∧ (P (1+3^65*w) ↔ P w) := by
  have small : K*(2^645*w) ≤ R := by
    exact (Nat.mul_le_mul_left K (Nat.mul_le_mul_right w
      (by decide +kernel : (2:ℕ)^645 ≤ 2^666))).trans fit
  have e := (anchor inv pool wp u fit).symm
  exact ⟨(minus_line inv 86 w wp).symm.trans e,
    (Row314SignBridge.joined inv pool wp u small).trans e⟩

#print axioms live
#print axioms reduced
#print axioms lift_zero
#print axioms anchor
#print axioms high
end CollatzConjecture.Row314LowerAnchor
