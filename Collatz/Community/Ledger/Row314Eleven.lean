import Collatz.Community.Ledger.Row314PositiveFloor

namespace CollatzConjecture.Row314Eleven
open Row314CriticalOriginal (L)
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Pool Ticket cap line at_center descend)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 49000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 8192

abbrev C := 1460531+2^129*9
variable {P : ℕ → Prop} {w j M : ℕ}

theorem ticket (u : ℕ) : Ticket (1460530+2^129*(9*u)) := by
  change Ticket (1460530+680564733841876926926749214863536422912*(9*u))
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised;omega,?_⟩
  apply Or.inl;apply Or.inr;apply Or.inl
  refine ⟨Row314JointInterior.b41472_100,.b41472_100Path,
    Row314JointInterior.b41472_100[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (1460530+680564733841876926926749214863536422912*(9*u))%603979776=1209420082%603979776
  omega

theorem issue (pool : Pool P M) (wp : 0 < w) (room : K*(C*w) ≤ M) :
    Q P (1460530+2^129*(9*w)) := by
  have receipt := ticket w
  have form := receipt.1
  apply pool _ (by omega) (by omega)
  refine (cap receipt).trans_lt (lt_of_lt_of_le ?_ room)
  apply Nat.mul_lt_mul_of_pos_left _ (show 0 < K from Nat.succ_pos _)
  unfold C
  omega

theorem shift (inv : Inv P) (pool : Pool P M) (wp : 0 < w)
    (room : K*(C*w) ≤ M) : P (2+3^71*w) ↔ P (2+3^60*w) := by
  have h := at_center inv (9*w) 1460530 129 2 58 2 69 (by decide +kernel) (issue pool wp room)
  rw [show 3^58*(9*w)=3^60*w by ring,show 3^69*(9*w)=3^71*w by ring] at h
  exact h.symm

theorem shift_one (inv : Inv P) (pool : Pool P M) (wp : 0 < w)
    (room : K*(C*(2*w)) ≤ M) : P (1+3^71*w) ↔ P (1+3^60*w) := by
  have q := issue pool (by omega : 0 < 2*w) room
  rw [show 2^129*(9*(2*w))=2^130*(9*w) by ring] at q
  have h := at_center inv (9*w) 1460530 130 1 58 1 69 (by decide +kernel) q
  rw [show 3^58*(9*w)=3^60*w by ring,show 3^69*(9*w)=3^71*w by ring] at h
  exact h.symm

theorem less (room : K*(C*(3^j*w)) ≤ M) : L*(3^(60+j)*w) ≤ M := by
  rw [pow_add,Nat.mul_assoc (3^60),←Nat.mul_assoc L]
  rw [←Nat.mul_assoc K] at room
  exact (Nat.mul_le_mul_right _ (by decide +kernel : L*3^60 ≤ K*C)).trans room

theorem two (inv : Inv P) (pool : Pool P M) (wp : 0 < w) (lo : 5 ≤ j)
    (room : K*(C*(3^j*w)) ≤ M) : P (2+3^(71+j)*w) ↔ P (2+3^65*w) := by
  have h := shift inv pool (by positivity) room
  rw [←Nat.mul_assoc (3^71),←Nat.mul_assoc (3^60),←pow_add,←pow_add] at h
  exact h.trans (descend inv pool wp (by omega : 65 ≤ 60+j) (less room)).2

theorem one (inv : Inv P) (pool : Pool P M) (wp : 0 < w) (lo : 5 ≤ j)
    (room : K*(C*(2*(3^j*w))) ≤ M) : P (1+3^(71+j)*w) ↔ P (1+3^65*w) := by
  have h := shift_one inv pool (by positivity) room
  rw [←Nat.mul_assoc (3^71),←Nat.mul_assoc (3^60),←pow_add,←pow_add] at h
  have half : K*(C*(3^j*w)) ≤ M := (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (by omega : 3^j*w ≤ 2*(3^j*w)))).trans room
  exact h.trans (descend inv pool wp (by omega : 65 ≤ 60+j) (less half)).1

theorem rates : C < 2^20*3^71 ∧ 2*C < 2^21*3^71 := by decide +kernel

#print axioms ticket
#print axioms issue
#print axioms shift
#print axioms shift_one
#print axioms less
#print axioms two
#print axioms one
#print axioms rates
end CollatzConjecture.Row314Eleven
