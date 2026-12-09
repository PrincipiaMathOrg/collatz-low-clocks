import Collatz.Community.Ledger.TriplingLowClockFreeProfiles

namespace CollatzConjecture.TriplingLowClockNinthClassification

open TriplingLowClockRank TriplingLowClockFreeProfiles

theorem marked_iff {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%4608=3520 ↔ g=2 ∧ d=6 ∧ D=9 := by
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
    have umod : u%8=7 := by omega
    have four : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape, e, pow_add, Nat.mul_assoc]
      simp
    have nine : D=9 := by
      rcases phase with rfl | rfl
      · norm_num at four ⊢; omega
      · rfl
    subst D
    refine ⟨?_,rfl,rfl⟩
    by_contra! hx
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 3≤g by omega)
    rw [e,pow_add,Nat.mul_assoc] at shape
    norm_num at shape
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    obtain ⟨i,hi⟩ := ov
    norm_num at shape adm ⊢
    omega

/-- A free physical parent outside the new charged progression belongs to one of
the original thirty-six coordinate profiles other than (2,6,9). -/
theorem of_free {d D g u v : ℕ} (free : Free (2^d*u)) (off : (2^d*u)%4608≠3520)
    (ou : Odd u) (ov : Odd v) (hg : 2≤g) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    Profile g d D ∧ ¬(g=2 ∧ d=6 ∧ D=9) :=
  ⟨TriplingLowClockFreeProfiles.of_free free adm phase hg ov shape,
    fun h => off ((marked_iff ou ov hg adm phase shape).2 h)⟩

#print axioms marked_iff
#print axioms of_free

end CollatzConjecture.TriplingLowClockNinthClassification
