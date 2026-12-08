import Mathlib

/-! # The class `4672 mod 9216` is the physical profile `(3;6,8)`

For an admitted parent `B = 2^d u` (`u` odd, `B ≡ 1 mod 9`) in its physical phase
`D ∈ {d+2, d+3}` with `3^D u = 1 + 2^g v` (`v` odd, `g ≥ 2`):
`B ≡ 4672 (mod 9216)` exactly when `(g,d,D) = (3,6,8)`.
This identifies the class charged by `TriplingClockThreeSixEight.banned` with one whole profile. -/

namespace CollatzConjecture.TriplingClockThreeSixEightClass

theorem marked_iff {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%9216=4672 ↔ g=3 ∧ d=6 ∧ D=8 := by
  constructor
  · intro mark
    have small : d≤6 := by
      by_contra! hd
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 7≤d by omega)
      rw [pow_add, Nat.mul_assoc] at mark
      norm_num at mark
      omega
    have hd : d=6 := by
      obtain ⟨i,hi⟩ := ou
      interval_cases d <;> norm_num at mark ⊢ <;> omega
    subst d
    norm_num at mark phase
    have umod : u%16=9 := by omega
    have four : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape, e, pow_add, Nat.mul_assoc]
      simp
    have eight : D=8 := by
      rcases phase with rfl | rfl
      · rfl
      · norm_num at four; omega
    subst D
    refine ⟨?_,rfl,rfl⟩
    obtain ⟨i,hi⟩ := ov
    rcases (show g=2 ∨ g=3 ∨ 4≤g by omega) with h|h|h
    · subst g; norm_num at shape; omega
    · exact h
    · exfalso
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
      rw [e,pow_add,Nat.mul_assoc] at shape
      norm_num at shape
      omega
  · rintro ⟨rfl,rfl,rfl⟩
    obtain ⟨i,hi⟩ := ov
    norm_num at shape adm ⊢
    omega

#print axioms marked_iff

end CollatzConjecture.TriplingClockThreeSixEightClass
