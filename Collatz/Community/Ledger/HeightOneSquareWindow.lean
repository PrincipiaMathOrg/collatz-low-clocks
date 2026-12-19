import Mathlib.Tactic.Ring

namespace CollatzConjecture.HeightOneSquareWindow

/-- The two physical ports have relative tariffs 1 and 9. -/
theorem arms {D B l h E : ℕ} (both : E ≤ l+h)
    (lower : D*l^2 ≤ B) (upper : D*h^2 ≤ 9*B) : D*E^2 ≤ 16*B := by
  by_cases dom : h ≤ 3*l
  · have le : E ≤ 4*l := by omega
    calc D*E^2 ≤ D*(4*l)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
      _ = 16*(D*l^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ lower
  · have le : 3*E ≤ 4*h := by omega
    refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 9)
    calc 9*(D*E^2) = D*(3*E)^2 := by ring
      _ ≤ D*(4*h)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
      _ = 16*(D*h^2) := by ring
      _ ≤ 16*(9*B) := Nat.mul_le_mul_left _ upper
      _ = 9*(16*B) := by ring

/-- A dyadic interval containing a positive window has at most twice its length. -/
theorem bracket {N : ℕ} (pos : 0 < N) : ∃ n : ℕ, 0 < n ∧ N ≤ 2^n ∧ 2^n ≤ 2*N := by
  refine Nat.le_induction ?_ ?_ N pos
  · exact ⟨1,by decide,by decide,by decide⟩
  · intro x _ ih
    obtain ⟨n,hn,lo,hi⟩ := ih
    by_cases ok : x+1 ≤ 2^n
    · exact ⟨n,hn,ok,by omega⟩
    · have eq : 2^n=x := by omega
      exact ⟨n+1,by omega,by rw [pow_succ,eq]; omega,by rw [pow_succ,eq]; omega⟩

private theorem exchange (x a b : ℕ) : (x^a)^b = (x^b)^a := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm a b]

/-- The integer estimate holds at all depths, including the initial ones. -/
theorem power {N d F E : ℕ} (fee : 0 < F) (size : E ≤ N)
    (budget : ∀ n : ℕ, 0 < n → N ≤ 2^n → d ≤ n →
      450^n*E^2 ≤ (16*F*(2^d)^2)*1681^n) :
    E^42 ≤ (16*F*(2^d)^2)^21*(2*N)^40 := by
  by_cases zero : N=0
  · have es : E=0 := by omega
    simp [zero,es]
  obtain ⟨n,hn,lo,hi⟩ := bracket (by omega : 0 < N)
  let A := 16*F*(2^d)^2
  have one : 1 ≤ 16*F := by omega
  by_cases depth : d ≤ n
  · have ratio : (1681:ℕ)^21 ≤ 450^21*2^40 := by decide +kernel
    have growth := Nat.pow_le_pow_left ratio n
    have charge := Nat.pow_le_pow_left (budget n hn lo depth) 21
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (450^21)^n from Nat.pow_pos (Nat.pow_pos (by decide)))
    calc
      (450^21)^n*E^42 = (450^n*E^2)^21 := by
        rw [mul_pow,exchange 450 21 n,←pow_mul E 2 21]
      _ ≤ (A*1681^n)^21 := charge
      _ = A^21*(1681^21)^n := by
        rw [mul_pow,exchange 1681 n 21]
      _ ≤ A^21*(450^21*2^40)^n := Nat.mul_le_mul_left _ growth
      _ = (450^21)^n*(A^21*(2^n)^40) := by
        rw [mul_pow (450^21) (2^40) n,exchange 2 40 n]
        ac_rfl
      _ ≤ (450^21)^n*(A^21*(2*N)^40) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _))
  · have le : E ≤ 2^d := size.trans (lo.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have a : (2^d)^2 ≤ A := Nat.le_mul_of_pos_left _ one
    have pos : 0 < A := Nat.mul_pos one (Nat.pow_pos (Nat.pow_pos (by decide)))
    have big : A ≤ A^21 := by simpa only [pow_one] using (Nat.pow_le_pow_right pos (by decide : 1 ≤ 21))
    calc E^42 = E^2*E^40 := by rw [←pow_add]
      _ ≤ A^21*(2*N)^40 := Nat.mul_le_mul ((Nat.pow_le_pow_left le 2).trans (a.trans big))
        (Nat.pow_le_pow_left (by omega : E ≤ 2*N) 40)

#print axioms arms
#print axioms bracket
#print axioms power
end CollatzConjecture.HeightOneSquareWindow
