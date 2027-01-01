import Collatz.Community.Ledger.TriplingClockThreeSixthClassification

namespace CollatzConjecture.TriplingClockThreeDepthSixClassification
open TriplingLowClockFreeProfiles
open TriplingClockThreeSixthClassification (baseBanned)

/-- The additional residue identified by Erichou is exactly the other free depth-six row. -/
theorem marked_iff {d D g u v : ℕ} (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (2^d*u)%9216=4672 ↔ g=3 ∧ d=6 ∧ D=8 := by
  constructor
  · intro mark
    have bound : d≤6 := by
      by_contra! h
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 7≤d by omega)
      rw [pow_add,Nat.mul_assoc] at mark
      norm_num at mark
      omega
    have hd : d=6 := by
      obtain ⟨i,hi⟩ := ou
      interval_cases d <;> norm_num at mark ⊢ <;> omega
    subst d
    norm_num at mark phase
    have h16 : u%16=9 := by omega
    have h4 : (3^D*u)%4=1 := by
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hg
      rw [shape,e,pow_add,Nat.mul_assoc]; simp
    have he : D=8 := by
      rcases phase with rfl|rfl
      · rfl
      · norm_num at h4; omega
    subst D
    refine ⟨?_,rfl,rfl⟩
    have lower : 3≤g := by
      by_contra! h
      have : g=2 := by omega
      obtain ⟨w,hw⟩ := ov
      rw [this] at shape
      norm_num at shape
      omega
    by_contra! h
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 4≤g by omega)
    rw [e,pow_add,Nat.mul_assoc] at shape
    norm_num at shape
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    obtain ⟨w,hw⟩ := ov
    norm_num at shape adm ⊢
    omega

/-- Under the merged mask, there are ten depth-one-to-five clock-two phase rows and
eleven clock-three rows: depth zero with phase three and both phases at depths one to five. -/
theorem of_free {d D g u v : ℕ} (free : ∀ t ∈ baseBanned, (2^d*u)%t.1 ≠ t.2)
    (off3520 : (2^d*u)%4608≠3520) (off2368 : (2^d*u)%4608≠2368)
    (off4672 : (2^d*u)%9216≠4672)
    (ou : Odd u) (ov : Odd v) (hg : 2≤g) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    Profile g d D ∧ g≤3 ∧ d≤5 := by
  obtain ⟨p,sg,sd⟩ := TriplingClockThreeSixthClassification.of_free
    free off3520 off2368 ou ov hg adm phase shape
  refine ⟨p,sg,?_⟩
  by_cases two : g=2
  · exact sd two
  have three : g=3 := by omega
  by_contra! large
  have last : d=6 ∧ D=8 := by
    unfold Profile at p
    rcases p with p | ⟨_,p|p|p⟩ <;> omega
  exact off4672 ((marked_iff ou ov hg adm phase shape).2 ⟨three,last⟩)

#print axioms marked_iff
#print axioms of_free
end CollatzConjecture.TriplingClockThreeDepthSixClassification
