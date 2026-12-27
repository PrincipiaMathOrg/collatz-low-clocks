import Collatz.Community.Ledger.CompatibleCentreCashNow

namespace CollatzConjecture.CompatibleCentreHeadroomNow
open DirectCentreCarryNow (centreNum)
open DirectGeneralCentrePairNow (Compatible)
open CompatibleCentreCashNow (R debt_bound)
open DirectJointCentreNow (m)
open PureIntegerRelayTail (a B)
set_option maxHeartbeats 5000000

theorem numerator_bound (w : List Bool) : centreNum w≤3^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have hc : w.count true≤w.length := List.count_le_length
    have hp : (3:ℕ)^w.count true≤3^w.length := Nat.pow_le_pow_right (by decide) hc
    cases b
    · change 3^w.count true+2*centreNum w≤3^(w.length+1)
      rw [pow_succ]
      omega
    · change 2*centreNum w≤3^(w.length+1)
      rw [pow_succ]
      omega

theorem source_bound {L U : List Bool} {k A : ℕ}
    (c : Compatible L U k A) : A≤3^k := by
  obtain ⟨hl,_,hn,_⟩ := c
  have h := numerator_bound L
  rw [hl,hn] at h
  have hp := Nat.two_pow_pos k
  omega

private theorem pow_le_exponent (i j : ℕ) (h : (2:ℕ)^i≤2^j) : i≤j := by
  by_contra! bad
  have hji : j + 1 ≤ i := by omega
  have h' := Nat.pow_le_pow_right (show 1≤(2:ℕ) by decide) hji
  rw [pow_succ] at h'
  have hp := Nat.two_pow_pos j
  omega

private theorem grow (n : ℕ) : n+1≤(3:ℕ)^n := by
  induction n with
  | zero => decide
  | succ k ih => rw [pow_succ];omega

/-- Whole-tail headroom depends only on the common ternary period and
the cash inequality. It allows arbitrarily long compatible suffixes:
no bounded-height assumption or grade enumeration. -/
theorem compact_head (row : Bool) (H I d k A t : ℕ)
    (hk : k≤I) (hm : 7+m row≤I) (ha : A≤3^k)
    (root : 3^H≤t) (cash : (2:ℕ)^(I+d)≤3^(H+2)) :
    I<a t ∧ 0<B t ∧ A<2^k*B t ∧
    6*(A+2^d*2^k*R row)≤2^k*B t := by
  have hpow : (3:ℕ)^(H+2)≤2^(2*(H+2)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hc := pow_le_exponent _ _ (cash.trans hpow)
  have ht := grow H
  have hexp : 2*I+d+5≤a t := by unfold a;omega
  have hP : (2:ℕ)^(2*I+d+5)≤2^a t := Nat.pow_le_pow_right (by decide) hexp
  have hP' : (2:ℕ)^(2*I+d+5)=32*2^(2*I+d) := by rw [pow_add];norm_num <;> ring
  rw [hP'] at hP
  have pos := Nat.two_pow_pos (2*I+d)
  have lower : 16*2^(2*I+d)≤B t := by unfold B;omega
  have hA : A≤2^(2*I+d) := calc
    _ ≤ 3^k := ha
    _ ≤ 4^k := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*k) := by rw [pow_mul];rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hR : R row≤2^I := (debt_bound row).trans (Nat.pow_le_pow_right (by decide) hm)
  have hK : (2:ℕ)^k≤2^I := Nat.pow_le_pow_right (by decide) hk
  have hRterm : 2^d*2^k*R row≤2^(2*I+d) := calc
    _ ≤ (2^d*2^I)*2^I := Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) hR
    _ = _ := by
      have e : 2*I+d=d+I+I := by omega
      rw [e,pow_add,pow_add]
  have head : 6*(A+2^d*2^k*R row)≤B t := by omega
  have bpos : 0<B t := by omega
  have bA : A<B t := by omega
  have hone : 1≤(2:ℕ)^k := Nat.succ_le_of_lt (Nat.two_pow_pos k)
  have hprod : B t≤2^k*B t := by simpa only [one_mul] using Nat.mul_le_mul_right (B t) hone
  exact ⟨by omega,bpos,bA.trans_le hprod,head.trans hprod⟩

#print axioms numerator_bound
#print axioms source_bound
#print axioms compact_head
end CollatzConjecture.CompatibleCentreHeadroomNow
