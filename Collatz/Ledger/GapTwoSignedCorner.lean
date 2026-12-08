import Collatz.Ledger.GapTwoInverseSwap

/-! Signed translation at the simultaneous dyadic and ternary limit. An
integer signed bridge with contracting inverse slope supplies smaller
positive comparisons on a whole ternary neighborhood of minus one. -/

namespace CollatzConjecture

open Function

/-- The shortcut on signed integers, including the two reference orbits. -/
def gapTwoSignedStep (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The number of odd inputs in a finite signed shortcut history. -/
def gapTwoSignedOddCount (n : ℕ) (x : ℤ) : ℕ :=
  match n with
  | 0 => 0
  | n + 1 => (if x % 2 = 0 then 0 else 1) + gapTwoSignedOddCount n (gapTwoSignedStep x)

private theorem gapTwoSignedStep_add_double (x t : ℤ) :
    gapTwoSignedStep (x + 2 * t) =
      gapTwoSignedStep x + (if x % 2 = 0 then 1 else 3) * t := by
  have h : (x + 2 * t) % 2 = 0 ↔ x % 2 = 0 := by omega
  simp only [gapTwoSignedStep, h]
  split_ifs <;> omega

/-- Translations by a whole binary block preserve the signed odd count and
translate the endpoint by the corresponding ternary block. -/
theorem gapTwoSignedIterate_add_pow (n : ℕ) (x t : ℤ) :
    gapTwoSignedOddCount n (x + 2 ^ n * t) = gapTwoSignedOddCount n x ∧
      gapTwoSignedStep^[n] (x + 2 ^ n * t) =
        gapTwoSignedStep^[n] x + 3 ^ (gapTwoSignedOddCount n x) * t := by
  induction n generalizing x t with
  | zero => simp [gapTwoSignedOddCount]
  | succ n ih =>
    have h : (x + 2 ^ (n + 1) * t) % 2 = 0 ↔ x % 2 = 0 := by
      rw [pow_succ, show x + 2 ^ n * 2 * t = x + 2 * (2 ^ n * t) by ring]
      omega
    have hs :
        gapTwoSignedStep (x + 2 ^ (n + 1) * t) =
          gapTwoSignedStep x + 2 ^ n * ((if x % 2 = 0 then 1 else 3) * t) := by
      rw [pow_succ, show x + 2 ^ n * 2 * t = x + 2 * (2 ^ n * t) by ring,
        gapTwoSignedStep_add_double]
      ring
    obtain ⟨hc, he⟩ := ih (gapTwoSignedStep x) ((if x % 2 = 0 then 1 else 3) * t)
    constructor
    · simp only [gapTwoSignedOddCount, h, hs, hc]
    · simp only [iterate_succ_apply, hs, he, gapTwoSignedOddCount]
      split_ifs
      · simp
      · simp [pow_add]
        ring

private theorem gapTwoSignedStep_natCast (a : ℕ) :
    gapTwoSignedStep a = (shortcutStep a : ℤ) := by
  simp only [gapTwoSignedStep, shortcutStep, Nat.even_iff]
  have h : (a : ℤ) % 2 = 0 ↔ a % 2 = 0 := by omega
  simp only [h]
  split_ifs <;> omega

private theorem gapTwoSignedIterate_natCast (n a : ℕ) :
    gapTwoSignedStep^[n] a = (shortcutStep^[n] a : ℤ) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply, gapTwoSignedStep_natCast, ih]

/-- A signed inverse history with synchronized clocks and the required
four-odd-step difference. -/
def GapTwoSignedBridge (n k : ℕ) (u : ℤ) : Prop :=
  u % 3 = 2 ∧
    gapTwoSignedOddCount n (9 * u + 2) = k ∧ gapTwoSignedOddCount n u = k + 4 ∧
    gapTwoSignedStep^[n] u = -7 ∧ gapTwoSignedStep^[n] (9 * u + 2) = -1

/-- At the ternary center, a signed bridge and an integral affine
inverse swap are related by an exact two-way translation. -/
theorem gapTwoSignedBridge_iff_translated (n k : ℕ) (u j : ℤ) :
    let z := 3 ^ (k + 3) * j - 1
    let w := u + 2 ^ n * (3 * j)
    GapTwoSignedBridge n k u ↔
      w % 3 = 2 ∧
        gapTwoSignedOddCount n (9 * w + 2) = k ∧ gapTwoSignedOddCount n w = k + 4 ∧
        gapTwoSignedStep^[n] w = 9 * z + 2 ∧ gapTwoSignedStep^[n] (9 * w + 2) = z := by
  dsimp only
  rw [show 9 * (u + 2 ^ n * (3 * j)) + 2 = 9 * u + 2 + 2 ^ n * (27 * j) by ring]
  obtain ⟨hlc, hl⟩ := gapTwoSignedIterate_add_pow n u (3 * j)
  obtain ⟨hrc, hr⟩ := gapTwoSignedIterate_add_pow n (9 * u + 2) (27 * j)
  rw [hlc, hrc, hl, hr]
  have hm : (u + 2 ^ n * (3 * j)) % 3 = 2 ↔ u % 3 = 2 := by
    rw [show u + 2 ^ n * (3 * j) = u + 3 * (2 ^ n * j) by ring]
    omega
  rw [hm]
  constructor
  · rintro ⟨hm, hrk, hlk, hl, hr⟩
    refine ⟨hm, hrk, hlk, ?_, ?_⟩
    · rw [hl, hlk, pow_add, pow_add]
      ring
    · rw [hr, hrk, pow_add]
      ring
  · rintro ⟨hm, hrk, hlk, hl, hr⟩
    rw [hlk, pow_add, pow_add] at hl
    rw [hrk, pow_add] at hr
    have hL : gapTwoSignedStep^[n] u = -7 := by linarith
    have hR : gapTwoSignedStep^[n] (9 * u + 2) = -1 := by linarith
    exact ⟨hm, hrk, hlk, hL, hR⟩

/-- One signed bridge with shrinking inverse slope closes the least
boundedness comparison for every sufficiently large base in the full
ternary class centered at minus one. -/
theorem gapTwoSignedBridge_smaller {n k : ℕ} {u : ℤ}
    (h : GapTwoSignedBridge n k u) (hu : u < 0) (hgrade : (2 : ℤ) ^ n < 3 ^ (k + 2))
    {z : ℕ} {j : ℤ} (hz : (z : ℤ) = 3 ^ (k + 3) * j - 1) (hj : -u < j) :
    ∃ w : ℕ, 0 < w ∧ w < z ∧ w % 3 = 2 ∧
      shortcutStep^[n] w = 9 * z + 2 ∧ shortcutStep^[n] (9 * w + 2) = z := by
  let a : ℤ := u + 2 ^ n * (3 * j)
  have hjp : 0 < j := by omega
  have ha : 0 < a := by
    have hp : 0 < (2 : ℤ) ^ n := by positivity
    have hg : 1 ≤ (2 : ℤ) ^ n := by omega
    have hgain := mul_le_mul_of_nonneg_right hg (show 0 ≤ 3 * j by omega)
    dsimp only [a]
    linarith
  have halt : a < z := by
    have hlt := mul_lt_mul_of_pos_right hgrade (show 0 < 3 * j by omega)
    have hshift : 3 ^ (k + 2) * (3 * j) = (3 : ℤ) ^ (k + 3) * j := by
      rw [show k + 3 = k + 2 + 1 by omega, pow_succ]
      ring
    rw [hshift] at hlt
    dsimp only [a]
    omega
  obtain ⟨hm, _, _, hl, hr⟩ := (gapTwoSignedBridge_iff_translated n k u j).mp h
  change a % 3 = 2 at hm
  rw [← hz] at hl hr
  change gapTwoSignedStep^[n] a = 9 * (z : ℤ) + 2 at hl
  change gapTwoSignedStep^[n] (9 * a + 2) = (z : ℤ) at hr
  have hc : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
  rw [← hc, gapTwoSignedIterate_natCast] at hl
  rw [← hc, ← show ((9 * a.toNat + 2 : ℕ) : ℤ) = 9 * (a.toNat : ℤ) + 2 by norm_cast,
    gapTwoSignedIterate_natCast] at hr
  refine ⟨a.toNat, by omega, by omega, by omega, ?_, ?_⟩
  · exact_mod_cast hl
  · exact_mod_cast hr

/-- A real signed bridge can have an expanding inverse slope. -/
theorem gapTwoSignedBridge_negTen : GapTwoSignedBridge 8 1 (-10) := by
  unfold GapTwoSignedBridge
  decide

#print axioms gapTwoSignedIterate_add_pow
#print axioms gapTwoSignedBridge_iff_translated
#print axioms gapTwoSignedBridge_smaller
#print axioms gapTwoSignedBridge_negTen

end CollatzConjecture
