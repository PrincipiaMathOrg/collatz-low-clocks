import Mathlib

/-! A parity-aware original-height criterion. GPT-6.1-Sol, C9.
No search, trajectory data, or convergence hypothesis. -/
namespace CollatzConjecture.OddAffinePriceCriterion
set_option autoImplicit false
set_option maxHeartbeats 100000

theorem necessary (A K Q L n x : ℕ)
    (hn : Odd n) (hx : Even x) (hsmall : x-1<n)
    (hK : K ≤ Q) (hL : 0<L) (hid : A*x+K=Q*n+L) : Q<A := by
  have hnpos : 1 ≤ n := by obtain ⟨k,hk⟩ := hn; omega
  have hxbound : x ≤ n-1 := by
    obtain ⟨k,hk⟩ := hn
    obtain ⟨r,hr⟩ := hx
    omega
  by_contra hbad
  have hAQ : A ≤ Q := Nat.le_of_not_gt hbad
  have hbound : A*x+K ≤ Q*n := by
    calc
      _ ≤ A*(n-1)+K := Nat.add_le_add_right (Nat.mul_le_mul_left A hxbound) K
      _ ≤ Q*(n-1)+Q := Nat.add_le_add (Nat.mul_le_mul_right (n-1) hAQ) hK
      _ = Q*((n-1)+1) := by ring
      _ = Q*n := by rw [Nat.sub_add_cancel hnpos]
  have hstrict : Q*n < A*x+K := by
    rw [hid]
    exact Nat.lt_add_of_pos_right hL
  exact (not_lt_of_ge hbound) hstrict

theorem iff_budget (A K Q L n x : ℕ)
    (hn : Odd n) (hx : Even x) (hK : K ≤ Q)
    (hL : 0<L) (hoff : L<K+Q) (hid : A*x+K=Q*n+L) :
    (x-1<n ↔ Q<A) := by
  constructor
  · exact fun hsmall => necessary A K Q L n x hn hx hsmall hK hL hid
  · intro hQA
    have hnpos : 1 ≤ n := by obtain ⟨k,hk⟩ := hn; omega
    have hsmall : A*x < Q*(n+1) := by
      have hh : A*x+K<Q*(n+1)+K := by
        calc
          _ = Q*n+L := hid
          _ < Q*n+(K+Q) := Nat.add_lt_add_left hoff _
          _ = _ := by ring
      exact Nat.lt_of_add_lt_add_right hh
    have hprod : A*x < A*(n+1) :=
      hsmall.trans (Nat.mul_lt_mul_of_pos_right hQA (by omega))
    have hval : x<n+1 := Nat.lt_of_mul_lt_mul_left hprod
    omega

#print axioms necessary
#print axioms iff_budget
end CollatzConjecture.OddAffinePriceCriterion
