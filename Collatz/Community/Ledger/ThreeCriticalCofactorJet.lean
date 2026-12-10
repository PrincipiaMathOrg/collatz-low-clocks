import Collatz.Community.Ledger.ThreeRetainedPositive26Residual

/-! # The critical cofactor comparison and the height-five 303 boundary

The retained 224 and 303 comparisons identify the critical coordinate with a
smaller cofactor comparison. An ordinary return to a retained 224 parent
supplies the entire tail on which 16384 divides 221+2187m. The remaining
smaller comparisons are open.
-/

namespace CollatzConjecture.ThreeCriticalCofactorJet

open ThreeHeightSixPositiveResidual
open ThreeRetainedNegative12Residual (Low224)
open private run from Collatz.Community.Ledger.ThreeShallowMergeResidual
open private shallow_recovery from Collatz.Community.Ledger.ThreePositiveGradeProjection

private theorem coordinate_phase (t w : ℕ) (odd : w%2=1)
    (affine : 8*w=4039+6561*t) : t%16=1 := by
  have form : w=1+2*(w/2) := by clear affine; omega
  have red : (4039+6561*t)%16=8 := by
    rw [← affine, form, show 8*(1+2*(w/2))=8+16*(w/2) by ring]
    simp
  rw [Nat.add_mod, Nat.mul_mod] at red
  norm_num at red
  clear odd affine form
  omega

private theorem sub_one {x y : ℕ} (eq : x=y+1) : x-1=y := by
  rw [eq, Nat.add_sub_cancel]

private theorem critical_coordinates (t u w : ℕ) :
    Coordinates t 1 u 3 w ↔ ∃ m : ℕ,
      t = 1+16*m ∧ u = 589+5832*m ∧ w = 1325+13122*m := by
  constructor
  · rintro ⟨-, -, -, -, odd, -, -, first, second⟩
    change 2*u = 449+729*t at first
    change 1+4*w = 9*u at second
    have affine : 8*w=4039+6561*t := by linear_combination 2*second+9*first
    have phase := coordinate_phase t w odd affine
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, t=1+16*m := ⟨t/16, by clear first second odd affine; omega⟩
    refine ⟨m, rfl, ?_, ?_⟩
    · clear second odd affine phase
      omega
    · clear first second odd phase
      omega
  · rintro ⟨m, rfl, rfl, rfl⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by decide, ?_, ?_⟩
    · change 2*(589+5832*m)=449+729*(1+16*m)
      ring
    · change 1+4*(1325+13122*m)=9*(589+5832*m)
      ring

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem donor_q (l224 : Low224 P) (l303 : Low303 P) (m : ℕ) :
    Q P (1396+13824*m) := by
  let k := 4+48*m
  have paid : Q P (244+288*k) := by
    by_cases sh : Shallow k
    · exact shallow_recovery hp l303 k sh
    · apply l224 k _ sh
      · dsimp [k]
        omega
      · intro bad
        have small : 16 ∣ 56+72*k := dvd_trans (by decide : 16 ∣ (2:ℕ)^28) bad
        dsimp [k] at small
        omega
  rwa [show 244+288*k=1396+13824*m by dsimp [k]; ring] at paid

private theorem smaller_at (m : ℕ) (donor : Q P (1396+13824*m)) :
    A P 3 (1325+13122*m) ↔ (P (49+486*m) ↔ P (1569+15552*m)) := by
  have donorLower := run hp 9 1396 13824 74 729 (by decide +kernel) m
  have smallLower := run hp 1 49 486 74 729 (by decide +kernel) m
  have donorUpper := run hp 5 12563 124416 10601 104976 (by decide +kernel) m
  have smallUpper := run hp 5 1569 15552 1325 13122 (by decide +kernel) m
  change P (1396+13824*m) ↔ P (9*(1396+13824*m)-1) at donor
  rw [show 9*(1396+13824*m)-1=12563+124416*m by omega] at donor
  have cross := smallLower.trans (donorLower.symm.trans (donor.trans donorUpper))
  change (P (1325+13122*m) ↔ P (1+8*(1325+13122*m))) ↔ _
  rw [show 1+8*(1325+13122*m)=10601+104976*m by ring]
  exact (iff_congr smallUpper.symm cross.symm).trans iff_comm

private theorem tail_at (l224 : Low224 P) (m : ℕ) (divides : 2^14 ∣ 221+2187*m) :
    A P 3 (1325+13122*m) := by
  obtain ⟨t, ht⟩ := divides
  change 221+2187*m=16384*t at ht
  cases t with
  | zero => omega
  | succ s =>
    let k := 441+4374*m
    have index : k=32767+32768*s := by dsimp [k]; omega
    have wform : 1325+13122*m=98303+98304*s := by clear index; omega
    have cap : ¬2^28 ∣ 56+72*k := by
      intro bad
      have small : 32 ∣ 56+72*k := dvd_trans (by decide : 32 ∣ (2:ℕ)^28) bad
      rw [index] at small
      clear bad index ht wform
      omega
    have nonshallow : ¬ Shallow k := by
      dsimp [Shallow, k]
      clear cap index ht wform
      omega
    have donor := l224 k cap nonshallow (by rw [index]; clear cap nonshallow index ht wform; omega)
    change P (244+288*k) ↔ P (9*(244+288*k)-1) at donor
    rw [index, show 244+288*(32767+32768*s)=9437140+9437184*s by ring,
        show 9*(9437140+9437184*s)-1=84934259+84934656*s from sub_one (by ring)] at donor
    have lower := run hp 2 98303 98304 221183 221184 (by decide +kernel) s
    have donorLower := run hp 7 9437140 9437184 221183 221184 (by decide +kernel) s
    have upper := run hp 18 786425 786432 1594316 1594323 (by decide +kernel) s
    have donorUpper := run hp 20 84934259 84934656 1594316 1594323 (by decide +kernel) s
    change P (1325+13122*m) ↔ P (1+8*(1325+13122*m))
    rw [wform,
        show 1+8*(98303+98304*s)=786425+786432*s by ring]
    exact lower.trans (donorLower.symm.trans (donor.trans (donorUpper.trans upper.symm)))

/-- The critical coordinate is equivalent to the smaller comparisons outside the paid tail. -/
theorem critical_iff_bounded_smaller
    (l224 : ThreeRetainedNegative12Residual.Low224 P)
    (l303 : ThreeHeightSixPositiveResidual.Low303 P) :
    ThreeRetainedPositive26Residual.CoordinateOneThree P ↔
      ∀ m : ℕ, (¬ 2^14 ∣ 221 + 2187*m) →
        (P (49 + 486*m) ↔ P (1569 + 15552*m)) := by
  constructor
  · intro critical m _
    have donor := donor_q hp l224 l303 m
    apply (smaller_at hp m donor).mp
    have co := (critical_coordinates (1+16*m) (589+5832*m) (1325+13122*m)).mpr
      ⟨m, rfl, rfl, rfl⟩
    by_cases sh : Shallow (9+16*(1+16*m))
    · have source := shallow_recovery hp l303 _ sh
      change Q P (244+288*(9+16*(1+16*m))) at source
      rw [show 244+288*(9+16*(1+16*m))=2836+4608*(1+16*m) by ring] at source
      have originalDonor : Q P (532+864*(1+16*m)) := by
        rwa [show 532+864*(1+16*m)=1396+13824*m by ring]
      exact (transport hp _ _ _ _ _ co originalDonor).mp source
    · exact critical _ _ _ co sh
  · intro remaining t u w co _
    obtain ⟨m, rfl, rfl, rfl⟩ := (critical_coordinates t u w).mp co
    by_cases divides : 2^14 ∣ 221+2187*m
    · exact tail_at hp l224 m divides
    · exact (smaller_at hp m (donor_q hp l224 l303 m)).mpr (remaining m divides)

/-- Both physical endpoints have six-step ordinary paths on the entire height-five row. -/
theorem height_five_iff_negative_one (s : ℕ) :
    ThreeHeightSixPositiveResidual.Q P (523 + 576*s) ↔
      (P (221 + 243*s) ↔ P (3*(221 + 243*s) - 1)) := by
  have lower := run hp 6 523 576 221 243 (by decide +kernel) s
  have upper := run hp 6 4706 5184 662 729 (by decide +kernel) s
  change (P (523+576*s) ↔ P (9*(523+576*s)-1)) ↔ _
  rw [show 9*(523+576*s)-1=4706+5184*s by omega,
      show 3*(221+243*s)-1=662+729*s by omega, lower, upper]

#print axioms critical_iff_bounded_smaller
#print axioms height_five_iff_negative_one

end CollatzConjecture.ThreeCriticalCofactorJet
