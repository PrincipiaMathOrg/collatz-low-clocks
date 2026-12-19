import Mathlib

/-! # Clock-three profile classes

The classes charged by `TriplingClockThreeProfile`.

For an admitted parent `B = 2^d u` (`u` odd, `B ≡ 1 mod 9`) in its physical phase
`D ∈ {d+2, d+3}` with `3^D u = 1 + 2^g v` (`v` odd, `g ≥ 2`), each theorem below says that one
residue class modulo `9·2^(d+4)` holds exactly the parents of one profile `(g,d,D)` with `g = 3`. -/

namespace CollatzConjecture.TriplingClockThreeProfileClass

/-- `4672 mod 9216` is exactly the physical profile `(3;6,8)`. -/
theorem marked_6_8 {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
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
    have hD : D=8 := by
      rcases phase with rfl | rfl <;> norm_num at four ⊢ <;> omega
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

#print axioms marked_6_8

/-- `352 mod 4608` is exactly the physical profile `(3;5,7)`. -/
theorem marked_5_7 {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%4608=352 ↔ g=3 ∧ d=5 ∧ D=7 := by
  constructor
  · intro mark
    have small : d≤5 := by
      by_contra! hd
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 6≤d by omega)
      rw [pow_add, Nat.mul_assoc] at mark
      norm_num at mark
      omega
    have hd : d=5 := by
      obtain ⟨i,hi⟩ := ou
      interval_cases d <;> norm_num at mark ⊢ <;> omega
    subst d
    norm_num at mark phase
    have umod : u%16=11 := by omega
    have four : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape, e, pow_add, Nat.mul_assoc]
      simp
    have hD : D=7 := by
      rcases phase with rfl | rfl <;> norm_num at four ⊢ <;> omega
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

#print axioms marked_5_7

/-- `784 mod 2304` is exactly the physical profile `(3;4,6)`. -/
theorem marked_4_6 {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%2304=784 ↔ g=3 ∧ d=4 ∧ D=6 := by
  constructor
  · intro mark
    have small : d≤4 := by
      by_contra! hd
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 5≤d by omega)
      rw [pow_add, Nat.mul_assoc] at mark
      norm_num at mark
      omega
    have hd : d=4 := by
      obtain ⟨i,hi⟩ := ou
      interval_cases d <;> norm_num at mark ⊢ <;> omega
    subst d
    norm_num at mark phase
    have umod : u%16=1 := by omega
    have four : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape, e, pow_add, Nat.mul_assoc]
      simp
    have hD : D=6 := by
      rcases phase with rfl | rfl <;> norm_num at four ⊢ <;> omega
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

#print axioms marked_4_6

/-- `4384 mod 4608` is exactly the physical profile `(3;5,8)`. -/
theorem marked_5_8 {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%4608=4384 ↔ g=3 ∧ d=5 ∧ D=8 := by
  constructor
  · intro mark
    have small : d≤5 := by
      by_contra! hd
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 6≤d by omega)
      rw [pow_add, Nat.mul_assoc] at mark
      norm_num at mark
      omega
    have hd : d=5 := by
      obtain ⟨i,hi⟩ := ou
      interval_cases d <;> norm_num at mark ⊢ <;> omega
    subst d
    norm_num at mark phase
    have umod : u%16=9 := by omega
    have four : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape, e, pow_add, Nat.mul_assoc]
      simp
    have hD : D=8 := by
      rcases phase with rfl | rfl <;> norm_num at four ⊢ <;> omega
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

#print axioms marked_5_8

/-- `136 mod 1152` is exactly the physical profile `(3;3,6)`. -/
theorem marked_3_6 {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%1152=136 ↔ g=3 ∧ d=3 ∧ D=6 := by
  constructor
  · intro mark
    have small : d≤3 := by
      by_contra! hd
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤d by omega)
      rw [pow_add, Nat.mul_assoc] at mark
      norm_num at mark
      omega
    have hd : d=3 := by
      obtain ⟨i,hi⟩ := ou
      interval_cases d <;> norm_num at mark ⊢ <;> omega
    subst d
    norm_num at mark phase
    have umod : u%16=1 := by omega
    have four : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape, e, pow_add, Nat.mul_assoc]
      simp
    have hD : D=6 := by
      rcases phase with rfl | rfl <;> norm_num at four ⊢ <;> omega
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

#print axioms marked_3_6

/-- `2224 mod 2304` is exactly the physical profile `(3;4,7)`. -/
theorem marked_4_7 {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%2304=2224 ↔ g=3 ∧ d=4 ∧ D=7 := by
  constructor
  · intro mark
    have small : d≤4 := by
      by_contra! hd
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 5≤d by omega)
      rw [pow_add, Nat.mul_assoc] at mark
      norm_num at mark
      omega
    have hd : d=4 := by
      obtain ⟨i,hi⟩ := ou
      interval_cases d <;> norm_num at mark ⊢ <;> omega
    subst d
    norm_num at mark phase
    have umod : u%16=11 := by omega
    have four : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape, e, pow_add, Nat.mul_assoc]
      simp
    have hD : D=7 := by
      rcases phase with rfl | rfl <;> norm_num at four ⊢ <;> omega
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

#print axioms marked_4_7

/-- `100 mod 576` is exactly the physical profile `(3;2,4)`. -/
theorem marked_2_4 {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%576=100 ↔ g=3 ∧ d=2 ∧ D=4 := by
  constructor
  · intro mark
    have small : d≤2 := by
      by_contra! hd
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤d by omega)
      rw [pow_add, Nat.mul_assoc] at mark
      norm_num at mark
      omega
    have hd : d=2 := by
      obtain ⟨i,hi⟩ := ou
      interval_cases d <;> norm_num at mark ⊢ <;> omega
    subst d
    norm_num at mark phase
    have umod : u%16=9 := by omega
    have four : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape, e, pow_add, Nat.mul_assoc]
      simp
    have hD : D=4 := by
      rcases phase with rfl | rfl <;> norm_num at four ⊢ <;> omega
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

#print axioms marked_2_4

/-- `460 mod 576` is exactly the physical profile `(3;2,5)`. -/
theorem marked_2_5 {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%576=460 ↔ g=3 ∧ d=2 ∧ D=5 := by
  constructor
  · intro mark
    have small : d≤2 := by
      by_contra! hd
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤d by omega)
      rw [pow_add, Nat.mul_assoc] at mark
      norm_num at mark
      omega
    have hd : d=2 := by
      obtain ⟨i,hi⟩ := ou
      interval_cases d <;> norm_num at mark ⊢ <;> omega
    subst d
    norm_num at mark phase
    have umod : u%16=3 := by omega
    have four : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape, e, pow_add, Nat.mul_assoc]
      simp
    have hD : D=5 := by
      rcases phase with rfl | rfl <;> norm_num at four ⊢ <;> omega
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

#print axioms marked_2_5

/-- `280 mod 1152` is exactly the physical profile `(3;3,5)`. -/
theorem marked_3_5 {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%1152=280 ↔ g=3 ∧ d=3 ∧ D=5 := by
  constructor
  · intro mark
    have small : d≤3 := by
      by_contra! hd
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤d by omega)
      rw [pow_add, Nat.mul_assoc] at mark
      norm_num at mark
      omega
    have hd : d=3 := by
      obtain ⟨i,hi⟩ := ou
      interval_cases d <;> norm_num at mark ⊢ <;> omega
    subst d
    norm_num at mark phase
    have umod : u%16=3 := by omega
    have four : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape, e, pow_add, Nat.mul_assoc]
      simp
    have hD : D=5 := by
      rcases phase with rfl | rfl <;> norm_num at four ⊢ <;> omega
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

#print axioms marked_3_5

/-- `118 mod 288` is exactly the physical profile `(3;1,3)`. -/
theorem marked_1_3 {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%288=118 ↔ g=3 ∧ d=1 ∧ D=3 := by
  constructor
  · intro mark
    have small : d≤1 := by
      by_contra! hd
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤d by omega)
      rw [pow_add, Nat.mul_assoc] at mark
      norm_num at mark
      omega
    have hd : d=1 := by
      obtain ⟨i,hi⟩ := ou
      interval_cases d <;> norm_num at mark ⊢ <;> omega
    subst d
    norm_num at mark phase
    have umod : u%16=11 := by omega
    have four : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape, e, pow_add, Nat.mul_assoc]
      simp
    have hD : D=3 := by
      rcases phase with rfl | rfl <;> norm_num at four ⊢ <;> omega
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

#print axioms marked_1_3

/-- `82 mod 288` is exactly the physical profile `(3;1,4)`. -/
theorem marked_1_4 {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%288=82 ↔ g=3 ∧ d=1 ∧ D=4 := by
  constructor
  · intro mark
    have small : d≤1 := by
      by_contra! hd
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤d by omega)
      rw [pow_add, Nat.mul_assoc] at mark
      norm_num at mark
      omega
    have hd : d=1 := by
      obtain ⟨i,hi⟩ := ou
      interval_cases d <;> norm_num at mark ⊢ <;> omega
    subst d
    norm_num at mark phase
    have umod : u%16=9 := by omega
    have four : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape, e, pow_add, Nat.mul_assoc]
      simp
    have hD : D=4 := by
      rcases phase with rfl | rfl <;> norm_num at four ⊢ <;> omega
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

#print axioms marked_1_4

/-- `91 mod 144` is exactly the physical profile `(3;0,3)`. -/
theorem marked_0_3 {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%144=91 ↔ g=3 ∧ d=0 ∧ D=3 := by
  constructor
  · intro mark
    have small : d≤0 := by
      by_contra! hd
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤d by omega)
      rw [pow_add, Nat.mul_assoc] at mark
      norm_num at mark
      omega
    have hd : d=0 := by
      obtain ⟨i,hi⟩ := ou
      interval_cases d <;> norm_num at mark ⊢ <;> omega
    subst d
    norm_num at mark phase
    have umod : u%16=11 := by omega
    have four : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape, e, pow_add, Nat.mul_assoc]
      simp
    have hD : D=3 := by
      rcases phase with rfl | rfl <;> norm_num at four ⊢ <;> omega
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

#print axioms marked_0_3

end CollatzConjecture.TriplingClockThreeProfileClass
