import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Grade-stratum first affordable clocks (arithmetic core)

Part `lean-453014fb12dc`, formalizing tcejvan19's post-boundary
horizon arithmetic in note `n-388447d897` (not a new mechanism).

Plain statement: on the m=0 obstruction family, an unmarked
non-Shield helper of grade `g ∈ 1..8` is affordable only if
`2^(66+32g) * c < B`.  An arm iterate at clock `s` with `o` odd
steps satisfies the lower bound `3^(25+o) * B < 2^(54+s) * c`
(right arm; `26+o` on the left).  Combining the two forces
`3^(25+o) * 2^(12+32g) < 2^s`.  With the minimum odd counts
`o ≥ 7` (right) / `o ≥ 8` (left), improving by one when `6 ∤ s`,
this gives the first possible clocks
right: 96, 129, 161, 192, 225, 257, 288, 321;
left: 100, 132, 162, 196, 228, 258, 292, 324,
and the key inequality is sharp at those clocks.

Explicit external links (not proved here): the affordability
criterion at the actual `Ray40IntervalCorePrice.old` tariff, the
arm lower bounds and minimum odd counts at actual iterates,
Mark/Shield/grade membership, construction of a helper attaining
each first clock, rank/External certificates, and any transfer to
`Row314Ray40ThreeGates.Remaining`.  No callback is discharged.
-/

namespace GradeStratumClocks

/-- The m=0 buyer family `B(z)` from `n-388447d897`. -/
def buyer (z : ℕ) : ℕ :=
  5576921113398906744762130 + 2 ^ 69 * 3 ^ 9 * z

theorem buyer_mod_576 (z : ℕ) : buyer z % 576 = 82 := by
  unfold buyer
  omega

/-- First phase-82 right-arm class `c(w)`, `z = 56 + 512w`. -/
def firstRight (w : ℕ) : ℕ :=
  257499315475717126546 + 2334271768138930329792 * w

theorem firstRight_mod_576 (w : ℕ) : firstRight w % 576 = 82 := by
  unfold firstRight
  omega

/-- First phase-82 left-arm class `c(w)`, `z = 288 + 512w`. -/
def firstLeft (w : ℕ) : ℕ :=
  11836945893723029390098 + 21008445913250372968128 * w

theorem firstLeft_mod_576 (w : ℕ) : firstLeft w % 576 = 82 := by
  unfold firstLeft
  omega

/-- Grade-`g` affordability, cross-multiplied: `c / B < 2^-(66+32g)`. -/
def Affordable (g c B : ℕ) : Prop :=
  2 ^ (66 + 32 * g) * c < B

/-- Arm lower bound, cross-multiplied: `c / B > 3^(a+o) / 2^(54+s)`
with `a = 25` (right arm) or `a = 26` (left arm). -/
def ArmLower (a o s c B : ℕ) : Prop :=
  3 ^ (a + o) * B < 2 ^ (54 + s) * c

/-- Key combination: affordability plus the arm lower bound force
`3^(a+o) * 2^(12+32g) < 2^s`. -/
theorem key {a o s g c B : ℕ}
    (haff : Affordable g c B) (hlow : ArmLower a o s c B) :
    3 ^ (a + o) * 2 ^ (12 + 32 * g) < 2 ^ s := by
  unfold Affordable at haff
  unfold ArmLower at hlow
  have h1 : 3 ^ (a + o) * (2 ^ (66 + 32 * g) * c) < 2 ^ (54 + s) * c :=
    lt_trans (mul_lt_mul_of_pos_left haff (pow_pos (by norm_num) _)) hlow
  have h2 : (3 ^ (a + o) * 2 ^ (12 + 32 * g)) * (2 ^ 54 * c)
      < 2 ^ s * (2 ^ 54 * c) := by
    have e1 : 3 ^ (a + o) * (2 ^ (66 + 32 * g) * c)
        = (3 ^ (a + o) * 2 ^ (12 + 32 * g)) * (2 ^ 54 * c) := by
      rw [show 66 + 32 * g = 54 + (12 + 32 * g) by omega,
        pow_add (2 : ℕ) 54 (12 + 32 * g)]
      ring
    have e2 : 2 ^ (54 + s) * c = 2 ^ s * (2 ^ 54 * c) := by
      rw [pow_add (2 : ℕ) 54 s]
      ring
    rw [e1, e2] at h1
    exact h1
  exact lt_of_mul_lt_mul_right h2 (Nat.zero_le _)

/-- Right-arm first-clock table, grades `1..8`. -/
def rTable : ℕ → ℕ
  | 1 => 96
  | 2 => 129
  | 3 => 161
  | 4 => 192
  | 5 => 225
  | 6 => 257
  | 7 => 288
  | 8 => 321
  | _ => 0

/-- Left-arm first-clock table, grades `1..8`. -/
def lTable : ℕ → ℕ
  | 1 => 100
  | 2 => 132
  | 3 => 162
  | 4 => 196
  | 5 => 228
  | 6 => 258
  | 7 => 292
  | 8 => 324
  | _ => 0

/-- Right-arm minimum odd count at clock `s`. -/
def oMinR (s : ℕ) : ℕ := if 6 ∣ s then 7 else 8

/-- Left-arm minimum odd count at clock `s`. -/
def oMinL (s : ℕ) : ℕ := if 6 ∣ s then 8 else 9

/-- Numeric gap, right arm: clocks strictly between `62+32g` and the
table entry are non-multiples of `6` and satisfy the `o ≥ 8` bound. -/
theorem r_numeric {g s : ℕ} (hg : 1 ≤ g) (hg8 : g ≤ 8)
    (hgt : 62 + 32 * g < s) (hs : s < rTable g) :
    2 ^ s ≤ 3 ^ 33 * 2 ^ (12 + 32 * g) ∧ ¬ 6 ∣ s := by
  interval_cases g <;> simp only [rTable] at hs <;>
    interval_cases s <;> constructor <;> decide +kernel

/-- Numeric gap, left arm. -/
theorem l_numeric {g s : ℕ} (hg : 1 ≤ g) (hg8 : g ≤ 8)
    (hgt : 65 + 32 * g < s) (hs : s < lTable g) :
    2 ^ s ≤ 3 ^ 35 * 2 ^ (12 + 32 * g) ∧ ¬ 6 ∣ s := by
  interval_cases g <;> simp only [lTable] at hs <;>
    interval_cases s <;> constructor <;> decide +kernel

/-- Right arm: a grade-`g` affordable helper first occurs at clock
at least `rTable g`, given the minimum odd counts. -/
theorem r_clock_ge {g s o c B : ℕ} (hg : 1 ≤ g) (hg8 : g ≤ 8)
    (_hc : 0 < c) (haff : Affordable g c B)
    (hlow : ArmLower 25 o s c B)
    (ho : 7 ≤ o) (ho6 : ¬ 6 ∣ s → 8 ≤ o) :
    rTable g ≤ s := by
  by_contra hs
  push Not at hs
  have hkey := key haff hlow
  -- `o ≥ 7` and `3^32 > 2^50` give `s > 62 + 32g`.
  have hgt : 62 + 32 * g < s := by
    have h1 : 2 ^ (62 + 32 * g) < 2 ^ s := by
      calc 2 ^ (62 + 32 * g) = 2 ^ 50 * 2 ^ (12 + 32 * g) := by
              rw [← pow_add]; congr 1; omega
        _ < 3 ^ 32 * 2 ^ (12 + 32 * g) :=
              mul_lt_mul_of_pos_right (by decide) (pow_pos (by norm_num) _)
        _ ≤ 3 ^ (25 + o) * 2 ^ (12 + 32 * g) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ < 2 ^ s := hkey
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
  obtain ⟨hnum, h6⟩ := r_numeric hg hg8 hgt hs
  have ho8 : 8 ≤ o := ho6 h6
  have hmono : 3 ^ 33 * 2 ^ (12 + 32 * g) ≤
      3 ^ (25 + o) * 2 ^ (12 + 32 * g) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  omega

/-- Left arm: a grade-`g` affordable helper first occurs at clock
at least `lTable g`, given the minimum odd counts. -/
theorem l_clock_ge {g s o c B : ℕ} (hg : 1 ≤ g) (hg8 : g ≤ 8)
    (_hc : 0 < c) (haff : Affordable g c B)
    (hlow : ArmLower 26 o s c B)
    (ho : 8 ≤ o) (ho6 : ¬ 6 ∣ s → 9 ≤ o) :
    lTable g ≤ s := by
  by_contra hs
  push Not at hs
  have hkey := key haff hlow
  -- `o ≥ 8` and `3^34 > 2^53` give `s > 65 + 32g`.
  have hgt : 65 + 32 * g < s := by
    have h1 : 2 ^ (65 + 32 * g) < 2 ^ s := by
      calc 2 ^ (65 + 32 * g) = 2 ^ 53 * 2 ^ (12 + 32 * g) := by
              rw [← pow_add]; congr 1; omega
        _ < 3 ^ 34 * 2 ^ (12 + 32 * g) :=
              mul_lt_mul_of_pos_right (by decide) (pow_pos (by norm_num) _)
        _ ≤ 3 ^ (26 + o) * 2 ^ (12 + 32 * g) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ < 2 ^ s := hkey
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
  obtain ⟨hnum, h6⟩ := l_numeric hg hg8 hgt hs
  have ho9 : 9 ≤ o := ho6 h6
  have hmono : 3 ^ 35 * 2 ^ (12 + 32 * g) ≤
      3 ^ (26 + o) * 2 ^ (12 + 32 * g) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  omega

/-- Sharpness of the key inequality at each right-arm table clock,
at the minimum odd count.  (Attainment by an actual helper is the
explicit external construction in `n-388447d897`.) -/
theorem r_sharp {g : ℕ} (hg : 1 ≤ g) (hg8 : g ≤ 8) :
    3 ^ (25 + oMinR (rTable g)) * 2 ^ (12 + 32 * g) < 2 ^ (rTable g) := by
  interval_cases g <;> decide +kernel

/-- Sharpness of the key inequality at each left-arm table clock,
at the minimum odd count. -/
theorem l_sharp {g : ℕ} (hg : 1 ≤ g) (hg8 : g ≤ 8) :
    3 ^ (26 + oMinL (lTable g)) * 2 ^ (12 + 32 * g) < 2 ^ (lTable g) := by
  interval_cases g <;> decide +kernel

/-- Consumer: below the right-arm table clock, no grade-`g`
affordable helper exists on the arm, under the stated bounds. -/
theorem r_not_affordable_below {g s o c B : ℕ} (hg : 1 ≤ g) (hg8 : g ≤ 8)
    (hc : 0 < c) (hlow : ArmLower 25 o s c B)
    (ho : 7 ≤ o) (ho6 : ¬ 6 ∣ s → 8 ≤ o) (hs : s < rTable g) :
    ¬ Affordable g c B :=
  fun haff => absurd (r_clock_ge hg hg8 hc haff hlow ho ho6) (by omega)

end GradeStratumClocks

#print axioms GradeStratumClocks.key
#print axioms GradeStratumClocks.r_clock_ge
#print axioms GradeStratumClocks.l_clock_ge
#print axioms GradeStratumClocks.r_sharp
#print axioms GradeStratumClocks.l_sharp
