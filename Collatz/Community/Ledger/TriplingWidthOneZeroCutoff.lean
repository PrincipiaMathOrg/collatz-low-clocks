import Collatz.Community.Ledger.TriplingAmendmentAudit
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CollatzConjecture.TriplingAmendmentAudit

private theorem quarter_mul {q : ℕ} (phase : q % 32 = 9) :
    32 * ((3*q+5)/32) = 3*q+5 := by omega

/-- The exact dyadic test on the odd-run exit, before division by 32. -/
theorem quarter_cutoff_iff {J q : ℕ} (phase : q % 32 = 9) :
    2^J ∣ (3*q+5)/32 ↔ 2^(J+5) ∣ 3*q+5 := by
  calc
    _ ↔ 32 * 2^J ∣ 32 * ((3*q+5)/32) :=
      (Nat.mul_dvd_mul_iff_left (by decide : (0:ℕ) < 32)).symm
    _ ↔ _ := by rw [quarter_mul phase, pow_add, show (2:ℕ)^5=32 by decide, mul_comm 32]

/-- In the charged branch the lookup at the quarter gate is available
exactly at the stated strict price in the original parent's rank. -/
theorem quarter_charged_price_iff {J b q : ℕ}
    (phase : q % 32 = 9) (charged : 2^(J+5) ∣ 3*q+5) :
    raised J ((3*q+5)/32) < raised J b ↔
      32768*(3*q+5) < raised J b := by
  have hc := Nat.mod_eq_zero_of_dvd ((quarter_cutoff_iff phase).mpr charged)
  calc
    raised J ((3*q+5)/32) < raised J b ↔
        1048576*((3*q+5)/32) < raised J b := by
      rw [show raised J ((3*q+5)/32) = 1048576*((3*q+5)/32) by simp [raised, hc]]
    _ ↔ 32768*(3*q+5) < raised J b := by
      have cost : 1048576*((3*q+5)/32) = 32768*(3*q+5) := by
        calc
          _ = 32768*(32*((3*q+5)/32)) := by ring
          _ = _ := by rw [quarter_mul phase]
      rw [cost]

/-- The exact failure guard at a shallow parent with unchanged unit rank. -/
theorem quarter_shallow_failure_iff {J b q : ℕ}
    (phase : q % 32 = 9) (charged : 2^(J+5) ∣ 3*q+5)
    (shallow : b % 2^J ≠ 0) (unit : extendedTriplingWeight b = b) :
    ¬ raised J ((3*q+5)/32) < raised J b ↔ b ≤ 32768*(3*q+5) := by
  rw [quarter_charged_price_iff phase charged, raised, ite_eq_right shallow, unit, not_lt]

/-- A fully charged parent retains the quarter lookup precisely when the
quarter still lies strictly below the original parent in raw size. -/
theorem quarter_full_parent_price_iff {J b q : ℕ}
    (phase : q % 32 = 9) (charged : 2^(J+5) ∣ 3*q+5)
    (full : raised J b = 1048576*b) :
    raised J ((3*q+5)/32) < raised J b ↔ (3*q+5)/32 < b := by
  have hc := Nat.mod_eq_zero_of_dvd ((quarter_cutoff_iff phase).mpr charged)
  rw [show raised J ((3*q+5)/32) = 1048576*((3*q+5)/32) by simp [raised, hc], full]
  omega

/-- Eliminate the intermediate cofactor and secondary run from the physical
width-one branch, keeping the original parent as the cost reference. -/
theorem quarter_physical_equation {d D g s h u v w t b : ℕ}
    (hg : 2 ≤ g) (hb : b=2^d*u) (upper : 3^D*u=1+2^g*v)
    (steps : 3*v+1=2^(s+1)*w) (oddRun : 2^h*t=w+1) :
    2^(d+(g+s+1)+h)*t = 3^(D+1)*b + 2^d*(2^(g+s+1)+(2^g-3)) := by
  have hpow : 3 ≤ (2:ℕ)^g :=
    (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hg)
  have replay : 3^(D+1)*u+(2^g-3)=2^(g+s+1)*w := by
    calc
      _ = 3*(3^D*u)+(2^g-3) := by rw [pow_succ]; ring
      _ = 2^g*(3*v+1) := by
        rw [upper, Nat.mul_add _ (3*v) 1, show 2^g*(3*v)=3*(2^g*v) by ring]
        omega
      _ = _ := by rw [steps, ← mul_assoc, ← pow_add, show g+(s+1)=g+s+1 by omega]
  rw [show d+(g+s+1)+h=d+((g+s+1)+h) by omega, pow_add (2:ℕ) d, pow_add (2:ℕ) (g+s+1),
    mul_assoc, mul_assoc, oddRun, mul_add, mul_one, ← replay, hb]
  ring

/-- The original parent congruence, expressed on the same free parameter
as the charged-quarter congruence. -/
theorem quarter_parent_congruence_iff {d D g s h t b : ℕ}
    (physical : 2^(d+(g+s+1)+h)*t = 3^(D+1)*b+2^d*(2^(g+s+1)+(2^g-3))) :
    b % 9 = 1 ↔
      2^(d+(g+s+1)+h)*t ≡
        3^(D+1)+2^d*(2^(g+s+1)+(2^g-3)) [MOD 3^(D+1)*9] := by
  rw [physical]
  have positive : 3^(D+1) ≠ 0 := by positivity
  constructor
  · intro h
    have equiv : b ≡ 1 [MOD 9] := by simpa [Nat.ModEq] using h
    simpa only [mul_one] using
      (equiv.mul_left' (3^(D+1))).add_right (2^d*(2^(g+s+1)+(2^g-3)))
  · intro h
    have cancel := Nat.ModEq.add_right_cancel' (2^d*(2^(g+s+1)+(2^g-3))) h
    have equiv : b ≡ 1 [MOD 9] := Nat.ModEq.mul_left_cancel' positive (by simpa only [mul_one] using cancel)
    simpa [Nat.ModEq] using equiv

/-- Every old covered quarter loses its lookup exactly when the new zero
class charges it and the new strict price exceeds the available budget. -/
theorem covered_quarter_obstruction_iff {J b q : ℕ} (phase : q % 32 = 9)
    (covered : TriplingLowSecondaryQuarterFits b ((3*q+5)/32)) :
    ¬ raised J ((3*q+5)/32) < raised J b ↔
      2^(J+5) ∣ 3*q+5 ∧ raised J b ≤ 32768*(3*q+5) := by
  let c := (3*q+5)/32
  have cap (n : ℕ) : extendedTriplingWeight n ≤ 1048576*n := by
    unfold extendedTriplingWeight
    split_ifs <;> omega
  have lower : extendedTriplingWeight b ≤ raised J b := by
    unfold raised
    split_ifs
    · exact cap _
    · exact le_rfl
  by_cases charged : 2^(J+5) ∣ 3*q+5
  · rw [quarter_charged_price_iff phase charged, not_lt]
    simp [charged]
  · have off : c % 2^J ≠ 0 := by
      intro h
      exact charged ((quarter_cutoff_iff phase).mp (Nat.dvd_of_mod_eq_zero h))
    have old : raised J c = extendedTriplingWeight c := ite_eq_right off
    have price : raised J c < raised J b := by
      rw [old]
      rcases covered with capped | ⟨size,unit,_,_⟩
      · exact (cap c).trans_lt (capped.trans_le lower)
      · exact (unit.le.trans_lt size).trans_le lower
    exact ⟨fun h => False.elim (h price), fun h => False.elim (charged h.1)⟩

/-- The protected prefixes of the stable-prefix and even-gap restart
branches cannot fire on the same quarter exit. -/
theorem quarter_excludes_restart_prefixes {q : ℕ} (phase : q % 32 = 9) :
    ¬ 2^24 ∣ 5*q-1 ∧ ¬ 2^32 ∣ 5*q-37 := by
  constructor
  · intro h
    have h32 : 32 ∣ 5*q-1 := (by decide : 32 ∣ 2^24).trans h
    omega
  · intro h
    have h32 : 32 ∣ 5*q-37 := (by decide : 32 ∣ 2^32).trans h
    omega

#print axioms quarter_excludes_restart_prefixes
#print axioms covered_quarter_obstruction_iff
#print axioms quarter_cutoff_iff
#print axioms quarter_charged_price_iff
#print axioms quarter_shallow_failure_iff
#print axioms quarter_full_parent_price_iff
#print axioms quarter_physical_equation
#print axioms quarter_parent_congruence_iff

end CollatzConjecture.TriplingAmendmentAudit
