import Mathlib.Data.Nat.PadicValNat
import Mathlib.Tactic.Positivity

namespace CollatzConjecture.MixedBundleRow303Guard

def exponent (t : ℕ) : ℕ := 814 + 66 * t

def bound (t : ℕ) : ℕ := 2 ^ (290 + 24 * t)

def Helper (C : ℕ) : Prop :=
  ∃ t i : ℕ, 1 + 9 * i ≤ bound t ∧ C = 9 * 2 ^ exponent t * (1 + 9 * i) - 53

def guard (C : ℕ) : Bool :=
  let y := (C + 53) / 9
  let h := padicValNat 2 y
  let t := (h - 814) / 66
  let q := y / 2 ^ exponent t
  decide ((C + 53) % 9 = 0 ∧ 0 < y ∧ 814 ≤ h ∧ q % 9 = 1 ∧ q ≤ bound t)

private theorem pow_mod_nine (d : ℕ) : 2 ^ (66 * d) % 9 = 1 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

/-- The largest admissible exponent recognizes precisely the assigned first-helper class. -/
theorem helper_iff_guard (C : ℕ) : Helper C ↔ guard C = true := by
  let y := (C + 53) / 9
  let h := padicValNat 2 y
  let s := (h - 814) / 66
  let q := y / 2 ^ exponent s
  have exp_le (hh : 814 ≤ h) : exponent s ≤ h := by
    dsimp [exponent, s]
    omega
  have factor (hy : 0 < y) (hh : 814 ≤ h) : 2 ^ exponent s * q = y := by
    have hd : 2 ^ exponent s ∣ y := by
      apply (Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.ne_of_gt hy)).mpr
      rw [← Nat.padicValNat_def]
      exact exp_le hh
    exact Nat.mul_div_cancel' hd
  change Helper C ↔ decide ((C + 53) % 9 = 0 ∧ 0 < y ∧ 814 ≤ h ∧
    q % 9 = 1 ∧ q ≤ bound s) = true
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨t, i, hi, hC⟩
    have hp : 2 ^ 6 ≤ (2 : ℕ) ^ exponent t :=
      Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)
    have ha : C + 53 = 9 * 2 ^ exponent t * (1 + 9 * i) := by
      rw [hC]
      apply Nat.sub_add_cancel
      calc
        53 ≤ 9 * 2 ^ 6 * 1 := by decide
        _ ≤ 9 * 2 ^ exponent t * (1 + 9 * i) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 9 hp) (by omega)
    have hy : y = 2 ^ exponent t * (1 + 9 * i) := by
      dsimp [y]
      rw [ha, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    have hy0 : 0 < y := by rw [hy]; positivity
    have ht : exponent t ≤ h := by
      change exponent t ≤ padicValNat 2 y
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.ne_of_gt hy0)).mp
        ⟨1 + 9 * i, hy⟩
    have hh : 814 ≤ h := by dsimp [exponent] at ht; omega
    have hts : t ≤ s := by dsimp [exponent] at ht; dsimp [s]; omega
    have hex : exponent s = exponent t + 66 * (s - t) := by
      simp only [exponent]
      omega
    have heq : 2 ^ (66 * (s - t)) * q = 1 + 9 * i := by
      have hf := factor hy0 hh
      rw [hex, pow_add, mul_assoc, hy] at hf
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hf
    refine ⟨?_, hy0, hh, ?_, ?_⟩
    · rw [ha, mul_assoc]
      simp
    · have hm := congrArg (· % 9) heq
      rw [Nat.mul_mod, pow_mod_nine, one_mul, Nat.mod_mod] at hm
      omega
    · calc
        q ≤ 2 ^ (66 * (s - t)) * q := by
          have hp : 1 ≤ (2 : ℕ) ^ (66 * (s - t)) := Nat.succ_le_of_lt (by positivity)
          simpa using Nat.mul_le_mul_right q hp
        _ = 1 + 9 * i := heq
        _ ≤ bound t := hi
        _ ≤ bound s := by
          apply Nat.pow_le_pow_right (by decide)
          omega
  · rintro ⟨hm, hy, hh, hq, hu⟩
    have ha : 9 * y = C + 53 := by dsimp [y]; omega
    have hv : q = 1 + 9 * (q / 9) := by omega
    refine ⟨s, q / 9, hv ▸ hu, ?_⟩
    calc
      C = 9 * y - 53 := by omega
      _ = 9 * 2 ^ exponent s * (1 + 9 * (q / 9)) - 53 := by
        rw [mul_assoc, ← hv, factor hy hh]

end CollatzConjecture.MixedBundleRow303Guard

#print axioms CollatzConjecture.MixedBundleRow303Guard.helper_iff_guard
