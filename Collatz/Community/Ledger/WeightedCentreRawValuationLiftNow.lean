import Collatz.Community.Ledger.WeightedCentrePhysicalPhaseRebaseNow

namespace CollatzConjecture.WeightedCentreRawValuationLiftNow
open WeightedCentreGradeDigitLiftNow
open WeightedCentrePhysicalPhaseRebaseNow
set_option maxHeartbeats 4000000

/-- Solve one ternary digit for a unit coefficient. -/
private theorem next_digit (a b : ℕ) (ha : a%3≠0) :
    ∃ j : ℕ, j<3 ∧ (b+a*j)%3=0 := by
  have am := Nat.mod_lt a (by decide : 0<3)
  have bm := Nat.mod_lt b (by decide : 0<3)
  rcases (by omega : a%3=1 ∨ a%3=2) with h1|h2
  · rcases (by omega : b%3=0 ∨ b%3=1 ∨ b%3=2) with h0|h1b|h2b
    · exact ⟨0,by decide,by simpa using h0⟩
    · exact ⟨2,by decide,by rw [Nat.add_mod,Nat.mul_mod,h1,h1b]⟩
    · exact ⟨1,by decide,by rw [Nat.add_mod,Nat.mul_mod,h1,h2b]⟩
  · rcases (by omega : b%3=0 ∨ b%3=1 ∨ b%3=2) with h0|h1b|h2b
    · exact ⟨0,by decide,by simpa using h0⟩
    · exact ⟨1,by decide,by rw [Nat.add_mod,Nat.mul_mod,h2,h1b]⟩
    · exact ⟨2,by decide,by rw [Nat.add_mod,Nat.mul_mod,h2,h2b]⟩

/-- All raw centred valuations are attainable for a unit affine
coefficient. The proof chooses one trit at a time, never a grade census. -/
theorem zero_residue (a b : ℕ) (ha : a%3≠0) (R : ℕ) :
    ∃ r : ℕ, r<3^R ∧ 3^R∣a*r+b := by
  induction R with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ R ih =>
    obtain ⟨r,hr,v,hv⟩ := ih
    obtain ⟨j,hj,hmod⟩ := next_digit a v ha
    obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero hmod
    refine ⟨r+3^R*j,?_,w,?_⟩
    · rw [pow_succ]
      have h := Nat.mul_le_mul_left (3^R) (by omega : j≤2)
      omega
    · calc
        a*(r+3^R*j)+b = (a*r+b)+3^R*(a*j) := by ring
        _ = 3^R*(v+a*j) := by rw [hv];ring
        _ = 3^(R+1)*w := by rw [hw,pow_succ];ring

/-- The whole physical phase refines to the raw centered valuation.
There is no additional constraint on the quotient after division. -/
theorem whole_raw {q J : ℕ} {f g : ℕ→ℕ} (P : Phase q J f g)
    (a b R : ℕ) (ha : a%3≠0) :
    ∃ j : ℕ, j<3^R ∧ ∀ v : ℕ, 3^R∣a*P.x (j+3^R*v)+b := by
  obtain ⟨r,_,hzero⟩ := zero_residue a b ha R
  obtain ⟨j,hj,hp⟩ := quotient_lift q R P.w P.c P.x P.wunit P.affineX r
  refine ⟨j,hj,?_⟩
  intro v
  have h := ((hp v).mul_left a).add_right b
  have h0 := Nat.mod_eq_zero_of_dvd hzero
  change (a*P.x (j+3^R*v)+b)%3^R=(a*r+b)%3^R at h
  rw [h0] at h
  exact Nat.dvd_of_mod_eq_zero h

#print axioms zero_residue
#print axioms whole_raw
end CollatzConjecture.WeightedCentreRawValuationLiftNow
