import Collatz.Ledger.TriplingAdjacentStableTernary
import Collatz.Ledger.TriplingContractingComparison

namespace CollatzConjecture

open Function

/-- Each certified contraction halves the raw budget and multiplies the
signed ternary coordinate by exactly three after clearing the denominator. -/
theorem triplingContractingStep_iterateMetric {x r : ℕ} (hx : 0 < x)
    (hdiv : 8 ^ r ∣ 5 * x - 1) :
    let y := triplingContractingStep^[r] x
    0 < y ∧ 2 ^ r * y ≤ x ∧ 8 ^ r * (5 * y - 1) = 3 ^ r * (5 * x - 1) := by
  induction r generalizing x with
  | zero => simpa using And.intro hx (And.intro (le_refl x) (rfl : 5 * x - 1 = 5 * x - 1))
  | succ r ih =>
    obtain ⟨m, hm⟩ := hdiv
    have he : 5 * x - 1 = 8 * (8 ^ r * m) := by rw [hm, pow_succ]; ring
    have hmod : x % 8 = 5 := by omega
    let z := triplingContractingStep x
    have hzmetric := triplingContractingStep_metric hmod
    change 0 < z ∧ z < x ∧ 8 * (5 * z - 1) = 3 * (5 * x - 1) at hzmetric
    obtain ⟨hz, _, hstep⟩ := hzmetric
    have hzhalf : 2 * z ≤ x := by clear * - hx hz hstep; omega
    have hdivz : 8 ^ r ∣ 5 * z - 1 := by
      refine ⟨3 * m, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
      rw [hstep, he]
      ring
    obtain ⟨hy, hbound, hmetric⟩ := ih hz hdivz
    let y := triplingContractingStep^[r] z
    change 0 < (triplingContractingStep^[r.succ]) x ∧ _ ∧ _
    rw [iterate_succ_apply]
    change 0 < y ∧ 2 ^ (r + 1) * y ≤ x ∧ 8 ^ (r + 1) * (5 * y - 1) = _
    refine ⟨hy, ?_, ?_⟩
    · calc
        2 ^ (r + 1) * y = 2 * (2 ^ r * y) := by rw [pow_succ]; ring
        _ ≤ 2 * z := Nat.mul_le_mul_left 2 hbound
        _ ≤ x := hzhalf
    · calc
        8 ^ (r + 1) * (5 * y - 1) = 8 * (8 ^ r * (5 * y - 1)) := by rw [pow_succ]; ring
        _ = 8 * (3 ^ r * (5 * z - 1)) := congrArg (8 * ·) hmetric
        _ = 3 ^ r * (8 * (5 * z - 1)) := by ring
        _ = 3 ^ r * (3 * (5 * x - 1)) := by rw [hstep]
        _ = 3 ^ (r + 1) * (5 * x - 1) := by rw [pow_succ]; ring

/-- The exact ternary residue improves by one digit per contraction. -/
theorem triplingContractingStep_iterateTernary {x r s : ℕ} (hx : 0 < x)
    (hdiv : 8 ^ r ∣ 5 * x - 1) (hternary : 3 ^ s ∣ 5 * x - 1) :
    3 ^ (r + s) ∣ 5 * (triplingContractingStep^[r] x) - 1 := by
  have hmetric := (triplingContractingStep_iterateMetric hx hdiv).2.2
  have hd : 3 ^ (r + s) ∣ 8 ^ r * (5 * (triplingContractingStep^[r] x) - 1) := by
    rw [hmetric, pow_add]
    exact Nat.mul_dvd_mul_left _ hternary
  exact (((by decide : Nat.Coprime 3 8).pow_left (r + s)).pow_right r).dvd_of_dvd_mul_left hd

def TriplingContractingAdjacentStableCovered (b x : ℕ) : Prop :=
  ∃ r s : ℕ, 0 < x ∧ x ≤ b ∧ 8 ^ r ∣ 5 * x - 1 ∧ 3 ^ s ∣ 5 * x - 1 ∧
    5 ≤ r ∧ 8 ≤ r + s ∧ triplingContractingStep^[r] x % 8 = 1

/-- The whole adjacent terminal after enough contraction steps is funded
from the original base regardless of the two labels' incoming order. -/
theorem triplingAgreement_of_contractingAdjacentStableCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (h : TriplingContractingAdjacentStableCovered b x)
    (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (9 * x - 1) := by
  obtain ⟨r, s, hx, hxb, hdiv, hternary, hr, hrs, hexit⟩ := h
  let y := triplingContractingStep^[r] x
  let k := y / 8
  have hform : y = 8 * k + 1 := by change y % 8 = 1 at hexit; dsimp only [k]; omega
  obtain ⟨hy, hbound, _⟩ := triplingContractingStep_iterateMetric hx hdiv
  have hpow : (32 : ℕ) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hr
  have hbudget : 32 * y ≤ b :=
    (Nat.mul_le_mul_right y hpow).trans (hbound.trans hxb)
  have hstable : 6561 ∣ 5 * y - 1 :=
    (Nat.pow_dvd_pow 3 hrs).trans (triplingContractingStep_iterateTernary hx hdiv hternary)
  have hcompare : P (9 * k + 1) ↔ P (9 * k + 2) := by
    have h := triplingAgreement_of_adjacentStableContraction hp hW hy
      (a := 9 * k + 1) (by omega) hstable hbudget hbelow
    exact h
  apply (triplingAgreement_iff_contractingSteps hp hx hdiv).mpr
  change P y ↔ P (9 * y - 1)
  rw [hform]
  exact (triplingAgreement_iff_contractingAdjacentExit hp k).mpr hcompare.symm

theorem triplingContractingAdjacentStableCovered_clockTwo (k : ℕ) {r : ℕ}
    (hr : 7 ≤ r) (hdiv : 8 ^ r ∣ 5 * (14 + 27 * k) - 1)
    (hexit : triplingContractingStep^[r] (14 + 27 * k) % 8 = 1) :
    TriplingContractingAdjacentStableCovered (37 + 72 * k) (14 + 27 * k) := by
  refine ⟨r, 1, by omega, by omega, hdiv, ⟨23 + 45 * k, by omega⟩, by omega, by omega, hexit⟩

theorem triplingContractingAdjacentStableCovered_clockFour (k : ℕ) {r : ℕ}
    (hr : 7 ≤ r) (hdiv : 8 ^ r ∣ 5 * (62 + 243 * k) - 1)
    (hexit : triplingContractingStep^[r] (62 + 243 * k) % 8 = 1) :
    TriplingContractingAdjacentStableCovered (73 + 288 * k) (62 + 243 * k) := by
  refine ⟨r, 1, by omega, by omega, hdiv, ⟨103 + 405 * k, by omega⟩, by omega, by omega, hexit⟩

theorem triplingContractingAdjacentStableCovered_phaseSix {d u v z r : ℕ}
    (hd : d = 3 ∨ d = 4) (hshape : 729 * u = 1 + 8 * v) (hv : Odd v)
    (hTv : shortcutStep v = 8 * (6 * z + 1)) (hz : Odd z)
    (hr : 6 ≤ r) (hdiv : 8 ^ r ∣ 5 * shortcutStep z - 1)
    (hexit : triplingContractingStep^[r] (shortcutStep z) % 8 = 1) :
    TriplingContractingAdjacentStableCovered (2 ^ d * u) (shortcutStep z) := by
  let x := shortcutStep z
  have hv2 := Nat.odd_iff.mp hv
  have hz2 := Nat.odd_iff.mp hz
  simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)] at hTv
  have hx := show x = (3 * z + 1) / 2 by
    simp only [x, shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hz)]
  have hvform : v = 32 * z + 5 := by clear * - hv2 hTv; omega
  have hzform : 2 * x = 3 * z + 1 := by clear * - hz2 hx; omega
  have huform : 729 * u = 256 * z + 41 := by
    clear * - hshape hvform
    omega
  have hlin : 2187 * u + 133 = 512 * x := by
    clear * - huform hzform
    omega
  have hu : 0 < u := by clear * - huform; omega
  have hxpos : 0 < x := by clear * - hzform; omega
  have hxb : x ≤ 2 ^ d * u := by
    have h : x ≤ 8 * u := by clear * - hu hlin; omega
    have hpow : (8 : ℕ) ≤ 2 ^ d := by rcases hd with rfl | rfl <;> decide
    exact h.trans (Nat.mul_le_mul_right u hpow)
  have hmod : Nat.ModEq 9 (512 * x) (512 * 2) := by
    change (512 * x) % 9 = (512 * 2) % 9
    rw [← hlin, Nat.add_mod, Nat.mul_mod, show (2187 : ℕ) % 9 = 0 by decide, zero_mul]
    decide
  have hx9 := Nat.ModEq.cancel_left_of_coprime (by decide) hmod
  change x % 9 = 2 at hx9
  have hternary : (3 : ℕ) ^ 2 ∣ 5 * x - 1 := by
    refine ⟨1 + 5 * (x / 9), ?_⟩
    clear * - hx9
    omega
  exact ⟨r, 2, hxpos, hxb, hdiv, hternary, by omega, by omega, hexit⟩

def TriplingLowClockAdjacentStableCovered (b : ℕ) : Prop :=
  TriplingLowClockContractingEntry TriplingContractingAdjacentStableCovered b

theorem triplingAgreement_of_lowClockAdjacentStableCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hadm : b % 9 = 1) (h : TriplingLowClockAdjacentStableCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) :=
  triplingAgreement_of_lowClockContractingEntry hp hW
    (fun ht hb => triplingAgreement_of_contractingAdjacentStableCovered hp hW ht hb)
    hadm h hbelow

#print axioms triplingContractingStep_iterateMetric
#print axioms triplingContractingStep_iterateTernary
#print axioms triplingAgreement_of_contractingAdjacentStableCovered
#print axioms triplingContractingAdjacentStableCovered_clockTwo
#print axioms triplingContractingAdjacentStableCovered_clockFour
#print axioms triplingContractingAdjacentStableCovered_phaseSix
#print axioms triplingAgreement_of_lowClockAdjacentStableCovered

end CollatzConjecture
