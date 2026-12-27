import Mathlib.Tactic.Ring

namespace CollatzConjecture.HeightOneWindowPower

/-- Choose the power of 2 used for the exceptional fraction. Each increment
of its exponent increases the permissible window threshold by 35 binary digits. -/
private theorem bracket (A N : ℕ) (pos : 0 < A) (start : A ≤ N) :
    ∃ k : ℕ, A*2^(35*k) ≤ N ∧ N < 2^35*(A*2^(35*k)) := by
  refine Nat.le_induction ?_ ?_ N start
  · exact ⟨0, by simp, by simp only [Nat.mul_zero,pow_zero,Nat.mul_one]; omega⟩
  · intro n _ ih
    obtain ⟨k,lo,hi⟩ := ih
    by_cases next : n+1 < 2^35*(A*2^(35*k))
    · exact ⟨k, lo.trans (Nat.le_succ _), next⟩
    · have eq : n+1 = 2^35*(A*2^(35*k)) := by omega
      have up : A*2^(35*(k+1)) = 2^35*(A*2^(35*k)) := by
        rw [show 35*(k+1) = 35+35*k by ring,pow_add]
        ac_rfl
      refine ⟨k+1, by rw [up, ← eq], ?_⟩
      rw [up, ← eq]
      omega

/-- All bounds are integer inequalities, including at N=0. -/
theorem power {E A N : ℕ} (pos : 0 < A) (card : E ≤ N)
    (rate : ∀ k : ℕ, A*2^(35*k) ≤ N → 2^k*E ≤ N) :
    E^35 ≤ (2^35*A)*N^34 := by
  by_cases start : A ≤ N
  · obtain ⟨k,lo,hi⟩ := bracket A N pos start
    let Q := 2^(35*k)
    have qpos : 0 < Q := Nat.pow_pos (by decide)
    have powers : Q*E^35 ≤ N^35 := by
      have b := Nat.pow_le_pow_left (rate k lo) 35
      rw [mul_pow, ← pow_mul, Nat.mul_comm k 35] at b
      exact b
    refine Nat.le_of_mul_le_mul_left ?_ qpos
    calc Q*E^35 ≤ N^35 := powers
      _ = N*N^34 := by rw [show (35:ℕ)=34+1 by decide,pow_succ,Nat.mul_comm]
      _ ≤ (2^35*(A*Q))*N^34 := Nat.mul_le_mul_right _ hi.le
      _ = Q*((2^35*A)*N^34) := by ac_rfl
  · have bound : N ≤ 2^35*A :=
      (Nat.le_of_lt (Nat.lt_of_not_ge start)).trans (Nat.le_mul_of_pos_left _ (by decide))
    calc E^35 ≤ N^35 := Nat.pow_le_pow_left card _
      _ = N*N^34 := by rw [show (35:ℕ)=34+1 by decide,pow_succ,Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ bound

#print axioms power
end CollatzConjecture.HeightOneWindowPower
