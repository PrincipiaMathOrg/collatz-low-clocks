import Collatz.Ledger.PowerTradedRank

/-!
# Exact cost of all three families after the change

Split the C budget at zero residual trits. In the other six cases
the index itself is divisible by three, so the largest factor
never enters the old stock calculation.
-/
namespace CollatzConjecture.PowerTradedSupply
open PowerTradedPrice (cap capL capT capR factor band base low)
open PowerTradedRank (Tab)
open PowerRightSupply (binary beta)
open PowerCofactorPaths (Fits)
open PowerCofactorJoins (A right second b_cycle c_cycle)
open PowerDoorDrop (doorL doorT doorR Ladder)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open private normalize from Collatz.Ledger.PowerCofactorPaths
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
set_option maxHeartbeats 4500000
set_option maxRecDepth 60000

variable {P : ℕ → Prop} {u v d k m x N : ℕ}

theorem stock (h : Tab P d) : Ladder P (d/2^46/2^40) := by
  have b:=base d
  constructor
  · intro u p cost
    apply h _ (doorL p)
    rw [capL p]
    unfold PowerCofactorJoins.left
    omega
  intro u p cost
  apply h _ (doorT p)
  rw [capT p]
  unfold PowerCofactorJoins.turn
  omega

theorem no_trit (p : 0<v) (b : 2^67*v≤d/2^46) : cap (right v)<cap d := by
  refine lt_of_lt_of_le ?_ (base d)
  rw [capR p]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (band v).2))
  unfold right
  omega

theorem remaining (p : 0<v) (b : 2^67*v≤d/2^46) (h : m≤6) :
    cap (right (3^m*v))<cap d := by
  by_cases n : m=0
  · rw [n,pow_zero,one_mul]
    exact no_trit p b
  have z : 3∣3^m*v :=
    dvd_mul_of_dvd_left (dvd_pow_self _ n) _
  have f:=Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0<3) h)
  refine lt_of_lt_of_le ?_ (base d)
  rw [capR (by positivity),low z]
  unfold right
  have a : 0<3^m*v := by positivity
  omega

theorem tail (_p : 0<u) (r : m≤6) (b : 2^63*(2^k*u)≤d/2^46) :
    2^k*(3^m*u)≤d/2^46/2^40 := by
  have e:=Nat.mul_le_mul_right (2^k*u) (Nat.pow_le_pow_right (by decide : 0<3) r)
  rw [show 2^k*(3^m*u)=3^m*(2^k*u) by ring]
  omega

theorem fit (i : Inv P) (s : Tab P d) (p : 0<u) (a : Fits (d/2^46) u x) : P x ↔ P (A u) := by
  obtain ⟨k,m,⟨e,h⟩|⟨e,h⟩|⟨e,h⟩⟩:=a
  · exact (meet_labels i e).trans (binary i (stock s) p (by omega))
  · have b:=normalize (P:=P) (f:=PowerCofactorJoins.B) (i:=2) (l:=3) (fun _ z => b_cycle i z) p k m
    exact (meet_labels i e).trans (b.trans (beta i (stock s) p (tail p (by omega) h)))
  have c:=normalize (P:=P) (f:=PowerCofactorJoins.C) (i:=7) (l:=11) (fun _ z => c_cycle i z) p k m
  have need (k m : ℕ) (r : m≤6) (b : 2^67*(2^k*u)≤d/2^46) :
      P (PowerCofactorJoins.C (2^k*(3^m*u))) ↔ P (A u) := by
    have q:=remaining (m:=m) (by positivity : 0<2^k*u) b r
    rw [mul_left_comm (3^m) (2^k) u] at q
    exact (second i (by positivity) (s _ (doorR (by positivity)) q)).trans
      (beta i (stock s) p (tail p r (by omega)))
  exact (meet_labels i e).trans (c.trans (need _ _ (by omega) h))

#print axioms stock
#print axioms no_trit
#print axioms remaining
#print axioms fit
end CollatzConjecture.PowerTradedSupply
