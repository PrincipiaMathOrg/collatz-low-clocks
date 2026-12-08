import Collatz.Ledger.FiniteSyracuseKernel

/-! # One-step legal and low-parent weights -/

namespace CollatzConjecture

open Erdos1135.Tao Erdos1135.ND.PositiveDensity

/-- The geometric mass of legal reverse exponents depends only on the
positive target modulo three. -/
theorem syracuse_legal_exponent_weight_sum (y : ℕ) (hy : 0 < y) :
    (∑' e : ℕ+, if 3 ∣ 2 ^ (e : ℕ) * y - 1 then 1 / (2 : ℝ) ^ (e : ℕ) else 0) =
      if y % 3 = 0 then 0 else if y % 3 = 1 then 1 / 3 else 2 / 3 := by
  classical
  have hsub : Subsingleton (ZMod (3 ^ 0)) := ZMod.subsingleton_iff.mpr (by decide)
  have hlegal (e : ℕ+) : (y : ZMod (3 ^ 1)) = syracStep 0 (0 : ZMod (3 ^ 0)) e ↔
      3 ∣ 2 ^ (e : ℕ) * y - 1 := by
    have hstep := syracStep_eq_natCast_iff_reversePredecessor hy (0 : ZMod (3 ^ 0)) e
    exact ⟨fun h => (hstep.mp h.symm).1,
      fun h => (hstep.mpr ⟨h, @Subsingleton.elim _ hsub _ _⟩).symm⟩
  calc
    _ = (syracPMF 1 (y : ZMod (3 ^ 1))).toReal := by
      rw [syracPMF_one_eq_map, pmf_map_apply_toReal_tsum]
      apply tsum_congr
      intro e
      rw [geom2PNat_apply_toReal, div_pow, one_pow]
      simp only [hlegal e]
    _ = _ := by
      have hzero : (y : ZMod (3 ^ 1)) = 0 ↔ y % 3 = 0 := by
        change (y : ZMod (3 ^ 1)) = ((0 : ℕ) : ZMod (3 ^ 1)) ↔ _
        rw [ZMod.natCast_eq_natCast_iff]
        norm_num [Nat.ModEq]
      have hone : (y : ZMod (3 ^ 1)) = 1 ↔ y % 3 = 1 := by
        change (y : ZMod (3 ^ 1)) = ((1 : ℕ) : ZMod (3 ^ 1)) ↔ _
        rw [ZMod.natCast_eq_natCast_iff]
        norm_num [Nat.ModEq]
      rw [syracPMF_one_apply]
      simp only [hzero, hone]
      split_ifs <;> norm_num

/-- From above a cutoff, a legal parent can cross below it only at
exponent one, and exactly within the stated height range. -/
theorem syracuse_legal_parent_le_cutoff_iff {R y : ℕ} (hy : R < y) (e : ℕ+)
    (hlegal : 3 ∣ 2 ^ (e : ℕ) * y - 1) :
    ndSyracuseFullReversePredecessor y e ≤ R ↔ (e : ℕ) = 1 ∧ y ≤ (3 * R + 1) / 2 := by
  obtain ⟨_, haff, _⟩ := odd_predecessor_of_reverse_divisibility (by omega : 0 < y) e hlegal
  change 3 * ndSyracuseFullReversePredecessor y e + 1 = 2 ^ (e : ℕ) * y at haff
  have hone (he : (e : ℕ) = 1) : 2 ^ (e : ℕ) * y = 2 * y := by
    calc
      _ = 2 ^ (1 : ℕ) * y := congrArg (fun k : ℕ => (2 : ℕ) ^ k * y) he
      _ = _ := by simp
  constructor
  · intro hlow
    have he : (e : ℕ) = 1 := by
      by_contra hne
      have hepos : 0 < (e : ℕ) := e.2
      have hge : 2 ≤ (e : ℕ) := by omega
      have hpow : 4 ≤ (2 : ℕ) ^ (e : ℕ) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hge
      have hg := Nat.mul_le_mul_right y hpow
      omega
    rw [hone he] at haff
    exact ⟨he, by omega⟩
  · rintro ⟨he, hlow⟩
    rw [hone he] at haff
    omega

/-- The geometric mass of legal exponents crossing below a cutoff is
either zero or the weight of the single exponent-one branch. -/
theorem syracuse_low_parent_weight_sum {R y : ℕ} (hy : R < y) :
    (∑' e : ℕ+, if 3 ∣ 2 ^ (e : ℕ) * y - 1 ∧ ndSyracuseFullReversePredecessor y e ≤ R then
        1 / (2 : ℝ) ^ (e : ℕ) else 0) =
      if y % 3 = 2 ∧ y ≤ (3 * R + 1) / 2 then 1 / 2 else 0 := by
  classical
  rw [tsum_eq_single (1 : ℕ+)]
  · have hlegal : (3 ∣ 2 ^ ((1 : ℕ+) : ℕ) * y - 1) ↔ y % 3 = 2 := by
      change (3 ∣ 2 * y - 1) ↔ _
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have hpred : (3 ∣ 2 * y - 1 ∧ ndSyracuseFullReversePredecessor y 1 ≤ R) ↔
        y % 3 = 2 ∧ y ≤ (3 * R + 1) / 2 := by
      constructor
      · rintro ⟨hl, hw⟩
        exact ⟨hlegal.mp hl, ((syracuse_legal_parent_le_cutoff_iff hy 1 hl).mp hw).2⟩
      · rintro ⟨hm, hw⟩
        exact ⟨hlegal.mpr hm, (syracuse_legal_parent_le_cutoff_iff hy 1 (hlegal.mpr hm)).mpr ⟨rfl, hw⟩⟩
    simp only [show ((1 : ℕ+) : ℕ) = 1 from rfl, pow_one]
    by_cases h : y % 3 = 2 ∧ y ≤ (3 * R + 1) / 2
    · rw [ite_eq_left (hpred.mpr h), ite_eq_left h]
    · have hn := fun hp => h (hpred.mp hp)
      rw [ite_eq_right hn, ite_eq_right h]
  · intro e hne
    have hnot : ¬ (3 ∣ 2 ^ (e : ℕ) * y - 1 ∧ ndSyracuseFullReversePredecessor y e ≤ R) := by
      rintro ⟨hl, hw⟩
      exact hne (Subtype.ext ((syracuse_legal_parent_le_cutoff_iff hy e hl).mp hw).1)
    exact ite_eq_right hnot

end CollatzConjecture
