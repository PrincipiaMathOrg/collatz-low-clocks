import Mathlib
import Collatz.Community.Ledger.InitialSiblingDepth

/-!
# A later-window barrier for the sibling visitor grammar

The obstruction covers every sibling index and every visitor depth throughout
the late protected window. It does not exclude other visitor grammars or the
early phases `1 ≤ h < J`, and does not prove the universal merger theorem.
-/

namespace CollatzConjecture.LaterSiblingBarrier

set_option maxHeartbeats 2000000

/-- The exact constant after a positive protected target shift has an LTE formula. -/
theorem shifted_constant_multiplicity (s : ℕ) :
    multiplicity 3 (2 * 4 ^ s + 1) = 1 + multiplicity 3 (2 * s + 1) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : multiplicity 3 (3 : ℕ) = 1 := Nat.multiplicity_self (by decide)
  have he : (2 : ℕ) ^ (2 * s + 1) + 1 = 2 * 4 ^ s + 1 := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  have hh := Nat.multiplicity_pow_add_pow (p := 3) (x := 2) (y := 1)
    (by decide : Odd (3 : ℕ)) (by decide : (3 : ℕ) ∣ 2 + 1)
    (by decide : ¬(3 : ℕ) ∣ 2) (show Odd (2 * s + 1) from ⟨s, by omega⟩)
  simpa only [one_pow, he, show (2 + 1 : ℕ) = 3 from rfl, h3] using hh

private theorem nat_lt_three_pow (a : ℕ) : a < (3 : ℕ) ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [pow_succ]
    have hp : 0 < (3 : ℕ) ^ a := by positivity
    omega

/-- A successful later switch forces ternary resonance in its shifted sibling
index. The required depth inequality is derived, rather than assumed. -/
theorem successful_late_switch_resonance {n y h s t q : ℕ}
    (hs : 0 < s) (ht : 3 ≤ t) (hny : n ≤ y) (hy : 3 ^ h ∣ y + 1)
    (hV : 4 ^ s * (3 * y + 1) = 3 ^ t * q + 1)
    (hsmall : 2 ^ (t - 2) * q ≤ n) :
    3 ^ h ∣ 2 * s + 1 ∧ h + 1 < t := by
  have hcount := InitialSiblingBarrier.successful_switch_count_gap hs ht hV
    (hsmall.trans hny)
  let k := min t (h + 1)
  have hkt : k ≤ t := min_le_left _ _
  have hkh : k ≤ h + 1 := min_le_right _ _
  have hkV : 3 ^ k ∣ 3 ^ t * q :=
    (pow_dvd_pow (3 : ℕ) hkt).trans (dvd_mul_right _ _)
  have htop : 3 ^ (h + 1) ∣ 3 * 4 ^ s * (y + 1) := by
    obtain ⟨a, ha⟩ := hy
    refine ⟨4 ^ s * a, ?_⟩
    rw [ha, pow_succ]
    ring
  have hkTop : 3 ^ k ∣ 3 * 4 ^ s * (y + 1) :=
    (pow_dvd_pow (3 : ℕ) hkh).trans htop
  have heq : 3 * 4 ^ s * (y + 1) = 3 ^ t * q + (2 * 4 ^ s + 1) := by
    nlinarith only [hV]
  have hconst : 3 ^ k ∣ 2 * 4 ^ s + 1 := by
    have hh := Nat.dvd_sub hkTop hkV
    simpa only [heq, Nat.add_sub_cancel_left] using hh
  have hval : k ≤ 1 + multiplicity 3 (2 * s + 1) := by
    have hh := (Nat.pow_dvd_iff_le_multiplicity
      (by decide : (3 : ℕ) ≠ 1) (by positivity : 2 * 4 ^ s + 1 ≠ 0)).mp hconst
    rwa [shifted_constant_multiplicity s] at hh
  have hvdiv : 3 ^ multiplicity 3 (2 * s + 1) ∣ 2 * s + 1 :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : (3 : ℕ) ≠ 1)
      (by omega : 2 * s + 1 ≠ 0)).mpr le_rfl
  have hvsmall : multiplicity 3 (2 * s + 1) < 2 * s + 1 :=
    (nat_lt_three_pow _).trans_le (Nat.le_of_dvd (by omega) hvdiv)
  have hvt : 1 + multiplicity 3 (2 * s + 1) < t := by
    rcases hcount with hs1 | hst
    · subst s
      have h3 : multiplicity 3 (3 : ℕ) = 1 := Nat.multiplicity_self (by decide)
      norm_num only [show (2 * 1 + 1 : ℕ) = 3 from rfl, h3]
      omega
    · omega
  have hhv : h ≤ multiplicity 3 (2 * s + 1) := by
    dsimp only [k] at hval
    omega
  constructor
  · exact (Nat.pow_dvd_iff_le_multiplicity (by decide : (3 : ℕ) ≠ 1)
      (by omega : 2 * s + 1 ≠ 0)).mpr hhv
  · omega

theorem three_pow_height_budget (J : ℕ) (hJ : 3 ≤ J) :
    4 * J + 3 ≤ (3 : ℕ) ^ J := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hJ
  induction r with
  | zero => norm_num
  | succ r ih =>
    have he : 3 + (r + 1) = (3 + r) + 1 := by omega
    rw [he, pow_succ]
    omega

/-- The entire late protected window is immune to this visitor grammar, with
no finite upper bound on either the sibling index or the visitor depth. -/
theorem no_late_switch_of_height_bound {J c n y h s t q : ℕ}
    (hJ : 3 ≤ J) (hh : J ≤ h) (hc : c < 4 ^ J)
    (hn : n + 1 = 2 ^ (3 ^ J - 1) * c)
    (hny : n ≤ y) (hy : 3 ^ h ∣ y + 1)
    (hs : 0 < s) (ht : 3 ≤ t) (hq : 0 < q)
    (hV : 4 ^ s * (3 * y + 1) = 3 ^ t * q + 1) :
    ¬ 2 ^ (t - 2) * q ≤ n := by
  intro hsmall
  obtain ⟨hres, _⟩ := successful_late_switch_resonance hs ht hny hy hV hsmall
  have hJbudget := three_pow_height_budget J hJ
  have hreslo : 3 ^ J ≤ 2 * s + 1 :=
    (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hh).trans
      (Nat.le_of_dvd (by omega) hres)
  have hcount := InitialSiblingBarrier.successful_switch_count_gap hs ht hV
    (hsmall.trans hny)
  have hst : 3 * s < t := by
    rcases hcount with hs1 | hst
    · subst s
      omega
    · exact hst
  have hexp : 3 ^ J - 1 + 2 * J ≤ t - 2 := by omega
  have hc' : c < (2 : ℕ) ^ (2 * J) := by
    simpa only [pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl] using hc
  have hheight : n < 2 ^ (3 ^ J - 1 + 2 * J) := by
    have hm := Nat.mul_lt_mul_of_pos_left hc' (by positivity : 0 < (2 : ℕ) ^ (3 ^ J - 1))
    rw [← pow_add, ← hn] at hm
    omega
  have hpow : 2 ^ (3 ^ J - 1 + 2 * J) ≤ (2 : ℕ) ^ (t - 2) :=
    Nat.pow_le_pow_right (by decide) hexp
  have hqmul : 2 ^ (t - 2) ≤ 2 ^ (t - 2) * q := Nat.le_mul_of_pos_right _ hq
  exact (not_lt_of_ge (hpow.trans (hqmul.trans hsmall))) hheight

/-- Closed-form protected-family wrapper. The late-window assertion is stronger
than needed here: its arithmetic does not require that `J` be even. -/
theorem no_late_switch_for_family {J h y s t q : ℕ}
    (hJ : 8 ≤ J) (hh : J ≤ h) (_hF : h < 3 ^ J - 1)
    (hshape : y + 1 = 2 ^ (3 ^ J - 1 - h) * 3 ^ h * (3 ^ J - 2))
    (hny : 2 ^ (3 ^ J - 1) * (3 ^ J - 2) - 1 ≤ y)
    (hs : 0 < s) (ht : 3 ≤ t) (hq : 0 < q)
    (hV : 4 ^ s * (3 * y + 1) = 3 ^ t * q + 1) :
    ¬ 2 ^ (t - 2) * q ≤ 2 ^ (3 ^ J - 1) * (3 ^ J - 2) - 1 := by
  have h3pow : 0 < (3 : ℕ) ^ J - 2 := by
    have hh := three_pow_height_budget J (by omega)
    omega
  have hnpos : 0 < 2 ^ (3 ^ J - 1) * (3 ^ J - 2) := by positivity
  apply no_late_switch_of_height_bound (by omega) hh
    (lt_of_lt_of_le (Nat.sub_lt (by positivity) (by omega))
      (Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 4) J))
    (Nat.sub_add_cancel (Nat.succ_le_of_lt hnpos)) hny
    (show 3 ^ h ∣ y + 1 by
      rw [hshape]
      exact ⟨2 ^ (3 ^ J - 1 - h) * (3 ^ J - 2), by ring⟩)
    hs ht hq hV

#print axioms successful_late_switch_resonance
#print axioms no_late_switch_of_height_bound
#print axioms no_late_switch_for_family

end CollatzConjecture.LaterSiblingBarrier
