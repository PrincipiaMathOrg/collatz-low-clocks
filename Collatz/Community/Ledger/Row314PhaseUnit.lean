import Collatz.Community.Ledger.Row314NegativeUnit
import Collatz.Community.Ledger.Row314SignBridge
import Collatz.Community.Ledger.Row314TernarySpan
import Collatz.Community.Ledger.Row314LowMinus

namespace CollatzConjecture.Row314PhaseUnit
open Row314CriticalTransfer (Inv)
open Row314CostedPointed (K)
open Row314CriticalOriginal (L)
open Row314PositiveFloor (Pool merge weaken)
open Row314TowerZero (zero_line)
set_option maxHeartbeats 42000000
set_option maxRecDepth 78000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {R w j : ℕ}

theorem small {a b : ℕ} (lo : a ≤ b) (room : K*(2^b*w) ≤ R) :
    K*(2^a*w) ≤ R :=
  (Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lo))).trans room

theorem plus (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3 ≠ 0)
    (cash : K*(2^856*w) ≤ R) (lo : 17 ≤ j) (room : L*(3^j*w) ≤ R) :
    P (1+3^j*w) ↔ P w :=
  (Row314TernarySpan.plus inv pool wp cash lo room).trans
    ((Row314SignBridge.joined inv pool wp u (small (by decide) cash)).trans
      (Row314NegativeUnit.anchor inv pool wp u (small (by decide) cash)).symm)

theorem second (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3 ≠ 0)
    (cash : K*(2^856*w) ≤ R) (lo : 76 ≤ j) (room : L*(3^j*w) ≤ R) :
    P (2+3^j*w) ↔ P w :=
  (merge inv pool wp (by omega : 65 ≤ j) lo room room).symm.trans
    (plus inv pool wp u cash (by omega) room)

theorem minus (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3 ≠ 0)
    (cash : K*(2^856*w) ≤ R) (lo : 17 ≤ j) (room : L*(3^j*w) ≤ R) :
    P (3^j*w-1) ↔ P w :=
  (Row314LowMinus.lift inv pool cash wp lo room).trans
    (Row314NegativeUnit.anchor inv pool wp u (small (by decide) cash)).symm

theorem center (inv : Inv P) (pool : Pool P R) (wp : 0 < w) (u : w%3 ≠ 0)
    (cash : K*(2^856*w) ≤ R) (lo : 16 ≤ j) (room : L*(3^(j+1)*w) ≤ R) :
    P (3^j*w) ↔ P w := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases odd : w%2=1
    · exact (Row314TernarySpan.odd_arm inv odd j).trans
        (plus inv pool wp u cash (by omega) room)
    obtain ⟨v,h⟩ : ∃ v, w=2*v := ⟨w/2,by omega⟩
    have lt : v < w := by omega
    have receipt := ih v lt (by omega) (by omega)
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lt.le)).trans cash)
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lt.le)).trans room)
    rw [h,Nat.mul_left_comm (3^j) 2]
    exact (zero_line inv 1 (3^j*v)).trans (receipt.trans (zero_line inv 1 v).symm)

def Triple (P : ℕ → Prop) (x v : ℕ) : Prop :=
  (P (x-1) ↔ P v) ∧ (P x ↔ P v) ∧ (P (1+x) ↔ P v)

/-- No parity or ternary hypothesis on the multiplier. The common endpoint
is precisely its factor left after removing all powers of three. -/
theorem reduce (inv : Inv P) (pool : Pool P R) (wp : 0 < w)
    (cash : K*(2^856*w) ≤ R) (lo : 17 ≤ j) (room : L*(3^(j+1)*w) ≤ R) :
    ∃ v s : ℕ, 0 < v ∧ v%3 ≠ 0 ∧ v ≤ w ∧ w=3^s*v ∧ Triple P (3^j*w) v := by
  induction w using Nat.strong_induction_on generalizing j with
  | _ w ih =>
    by_cases u : w%3 ≠ 0
    · have e := weaken (by omega : j ≤ j+1) room
      exact ⟨w,0,wp,u,le_rfl,by simp,minus inv pool wp u cash lo e,
        center inv pool wp u cash (by omega) room,plus inv pool wp u cash lo e⟩
    obtain ⟨v,h⟩ : ∃ v, w=3*v := ⟨w/3,by omega⟩
    have lt : v < w := by omega
    have next : L*(3^(j+1+1)*v) ≤ R := by
      rw [pow_succ 3 (j+1),Nat.mul_assoc (3^(j+1)),←h]
      exact room
    obtain ⟨y,s,p,q,r,e,f⟩ := ih v lt (j:=j+1) (by omega)
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lt.le)).trans cash) (by omega) next
    refine ⟨y,s+1,p,q,r.trans lt.le,?_,?_⟩
    · rw [h,e,pow_succ',Nat.mul_assoc]
    rw [h,←Nat.mul_assoc,←pow_succ]
    exact f

#print axioms plus
#print axioms second
#print axioms minus
#print axioms center
#print axioms reduce
end CollatzConjecture.Row314PhaseUnit
