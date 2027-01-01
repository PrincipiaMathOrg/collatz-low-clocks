import Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
import Collatz.Community.Ledger.OriginalPairReturnCriterion

/-! # Gcd on a dyadic cylinder of original pairs

Fix the clocks on the two arms of a positive original pair. The observed
endpoints are affine in the cylinder parameter. The absolute determinant
of these two affine functions bounds their gcd unless it vanishes.
Vanishing forces the observed endpoints to differ by a power of two,
with a synchronous meeting at the larger clock for every parameter.
-/
namespace CollatzConjecture.OriginalPairDyadicCylinderGcd

open Function
open OriginalPairReturnCriterion (input)
open OriginalPairSimultaneousHalvings (odd_difference)
open TriplingPhysicalBitHorizonWords (odds itinerary)
open private lift_arm from Collatz.Community.Ledger.OriginalPairReturnCriterion
open private words eliminate compare from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
local notation "T" => shortcutStep

def lower (B i j t : ℕ) := T^[i] (input B i j t)
def upper (B i j t : ℕ) := T^[j] (9*input B i j t-1)
def lowerStride (B i j : ℕ) := 2^(max i j-i)*shortcutSlope i B
def upperStride (B i j : ℕ) := 2^(max i j-j)*(9*shortcutSlope j (9*B-1))
def gcdAt (B i j t : ℕ) := (lower B i j t).gcd (upper B i j t)
def determinant (B i j : ℕ) :=
  Nat.dist (lowerStride B i j*upper B i j 0) (upperStride B i j*lower B i j 0)

theorem endpoints {B : ℕ} (pos : 0 < B) (i j t : ℕ) :
    lower B i j t = lower B i j 0+lowerStride B i j*t ∧
    upper B i j t = upper B i j 0+upperStride B i j*t := by
  have hi : 9*(B+2^(max i j)*t)-1 = (9*B-1)+2^(max i j)*(9*t) := by
    rw [Nat.mul_add, show 9*(2^(max i j)*t) = 2^(max i j)*(9*t) by ring]
    omega
  constructor
  · simpa [lower, input, lowerStride] using lift_arm B i (max i j) 1 t (le_max_left ..)
  · simpa [upper, input, upperStride, hi] using lift_arm (9*B-1) j (max i j) 9 t (le_max_right ..)

private theorem affine_gcd_dvd (x y p q t : ℕ) :
    (x+p*t).gcd (y+q*t) ∣ Nat.dist (p*y) (q*x) := by
  have l := (Nat.gcd_dvd_right (x+p*t) (y+q*t)).mul_left p
  have r := (Nat.gcd_dvd_left (x+p*t) (y+q*t)).mul_left q
  have shift : Nat.dist (p*(y+q*t)) (q*(x+p*t)) = Nat.dist (p*y) (q*x) := by
    rw [Nat.mul_add, Nat.mul_add, show q*(p*t) = p*(q*t) by ring, Nat.dist_add_add_right]
  rw [← shift]
  exact dvd_add (Nat.dvd_sub l r) (Nat.dvd_sub r l)

theorem gcd_dvd_determinant {B : ℕ} (pos : 0 < B) (i j t : ℕ) :
    gcdAt B i j t ∣ determinant B i j := by
  obtain ⟨l, r⟩ := endpoints pos i j t
  simpa only [gcdAt, l, r, determinant] using
    affine_gcd_dvd (lower B i j 0) (upper B i j 0) (lowerStride B i j) (upperStride B i j) t

/-- Parameters congruent modulo the determinant have equal gcds. -/
theorem gcd_congr {B i j t u : ℕ} (pos : 0 < B) (phase : t ≡ u [MOD determinant B i j]) :
    gcdAt B i j t = gcdAt B i j u := by
  have lx : lower B i j t ≡ lower B i j u [MOD determinant B i j] := by
    rw [(endpoints pos i j t).1, (endpoints pos i j u).1]
    exact (phase.mul_left _).add_left _
  have uy : upper B i j t ≡ upper B i j u [MOD determinant B i j] := by
    rw [(endpoints pos i j t).2, (endpoints pos i j u).2]
    exact (phase.mul_left _).add_left _
  have dt := gcd_dvd_determinant pos i j t
  have du := gcd_dvd_determinant pos i j u
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd ((lx.dvd_iff dt).mp (Nat.gcd_dvd_left ..))
      ((uy.dvd_iff dt).mp (Nat.gcd_dvd_right ..)))
    (Nat.dvd_gcd ((lx.dvd_iff du).mpr (Nat.gcd_dvd_left ..))
      ((uy.dvd_iff du).mpr (Nat.gcd_dvd_right ..)))

private theorem stride_scale {i m : ℕ} (fit : i ≤ m) (a : ℕ) :
    2^i*(2^(m-i)*a) = 2^m*a := by
  rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le fit]

private theorem zero_ratios {B i j : ℕ} (pos : 0 < B) (zero : determinant B i j = 0) :
    2^i*lower B i j 0 = 2^j*upper B i j 0 ∧
    2^i*lowerStride B i j = 2^j*upperStride B i j := by
  obtain ⟨u, ul, lo⟩ := words i B
  obtain ⟨v, vl, hi⟩ := words j (9*B-1)
  have lc : shortcutOddCount i B = odds u := by simpa only [ul] using (itinerary lo).2
  have uc : shortcutOddCount j (9*B-1) = odds v := by simpa only [vl] using (itinerary hi).2
  have ls : 2^i*lowerStride B i j = 2^(max i j)*3^(odds u) := by
    rw [lowerStride, stride_scale (le_max_left ..), shortcutSlope_eq_three_pow, lc]
  have us : 2^j*upperStride B i j = 2^(max i j)*(9*3^(odds v)) := by
    rw [upperStride, stride_scale (le_max_right ..), shortcutSlope_eq_three_pow, uc]
  have cross := Nat.eq_of_dist_eq_zero zero
  have rel : 3^(odds u)*(2^j*upper B i j 0) = (9*3^(odds v))*(2^i*lower B i j 0) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(max i j))
    calc
      _ = (2^i*lowerStride B i j)*(2^j*upper B i j 0) := by rw [ls]; ring
      _ = (2^i*2^j)*(lowerStride B i j*upper B i j 0) := by ring
      _ = (2^i*2^j)*(upperStride B i j*lower B i j 0) := by rw [cross]
      _ = (2^j*upperStride B i j)*(2^i*lower B i j 0) := by ring
      _ = _ := by rw [us]; ring
  have raw := eliminate pos lo hi
  rw [ul, vl] at raw
  change 3^(odds u)*(2^j*upper B i j 0)+_ = (9*3^(odds v))*(2^i*lower B i j 0)+_ at raw
  rw [rel] at raw
  have diff := odd_difference (Nat.add_left_cancel raw).symm
  have same : 3^(odds u) = 9*3^(odds v) := by rw [diff, pow_add]; ring
  rw [same] at rel
  exact ⟨(Nat.eq_of_mul_eq_mul_left (by positivity) rel).symm, by rw [ls, us, same]⟩

private theorem gcd_of_ratio {i j x y : ℕ} (ratio : 2^i*x = 2^j*y) :
    x.gcd y = if i ≤ j then y else x := by
  have factor {i j x y : ℕ} (fit : i ≤ j) (r : 2^i*x = 2^j*y) : y ∣ x := by
    refine ⟨2^(j-i), Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^i) ?_⟩
    rw [Nat.mul_comm y, stride_scale fit, r]
  split_ifs with fit
  · exact Nat.dvd_antisymm (Nat.gcd_dvd_right ..) (Nat.dvd_gcd (factor fit ratio) (dvd_refl _))
  · exact Nat.dvd_antisymm (Nat.gcd_dvd_left ..) (Nat.dvd_gcd (dvd_refl _) (factor (by omega) ratio.symm))

/-- Vanishing gives an exact dyadic ratio and a synchronous meeting
throughout the cylinder. The gcd itself is an affine function of the parameter. -/
theorem zero_case {B i j : ℕ} (pos : 0 < B) (zero : determinant B i j = 0) (t : ℕ) :
    2^i*lower B i j t = 2^j*upper B i j t ∧
    T^[max i j] (input B i j t) = T^[max i j] (9*input B i j t-1) ∧
    gcdAt B i j t = gcdAt B i j 0 + (lowerStride B i j).gcd (upperStride B i j)*t := by
  obtain ⟨base, step⟩ := zero_ratios pos zero
  obtain ⟨lo, hi⟩ := endpoints pos i j t
  have ratio : 2^i*lower B i j t = 2^j*upper B i j t := by
    rw [lo, hi, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, base, step]
  refine ⟨ratio, compare (x := lower B i j t) (y := upper B i j t) rfl rfl ratio, ?_⟩
  rw [gcdAt, gcdAt, gcd_of_ratio ratio, gcd_of_ratio base, gcd_of_ratio step]
  split_ifs <;> assumption

theorem unbounded_iff {B i j : ℕ} (pos : 0 < B) :
    (∀ L, ∃ t, L < gcdAt B i j t) ↔ determinant B i j = 0 := by
  constructor
  · intro unbounded
    by_contra nonzero
    obtain ⟨t, large⟩ := unbounded (determinant B i j)
    exact large.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) (gcd_dvd_determinant pos i j t))
  · intro zero L
    have lp : 0 < lowerStride B i j := Nat.mul_pos (by positivity) (shortcutSlope_pos ..)
    have gp := Nat.gcd_pos_of_pos_left (upperStride B i j) lp
    have grow := Nat.le_mul_of_pos_left (L+1) gp
    refine ⟨L+1, ?_⟩
    rw [(zero_case pos zero _).2.2]
    omega

/-- The zero determinant gives unbounded gcds and synchronous meetings.
The positive determinant is simultaneously a multiple of every gcd and
a period of the entire gcd sequence. -/
theorem dichotomy {B : ℕ} (pos : 0 < B) (i j : ℕ) :
    (determinant B i j = 0 ∧ (∀ L, ∃ t, L < gcdAt B i j t) ∧
      ∀ t, 2^i*lower B i j t = 2^j*upper B i j t ∧
        T^[max i j] (input B i j t) = T^[max i j] (9*input B i j t-1)) ∨
    (0 < determinant B i j ∧ (∀ t, gcdAt B i j t ∣ determinant B i j) ∧
      Periodic (gcdAt B i j) (determinant B i j)) := by
  rcases Nat.eq_zero_or_pos (determinant B i j) with zero | positive
  · exact .inl ⟨zero, (unbounded_iff pos).mpr zero, fun t =>
      ⟨(zero_case pos zero t).1, (zero_case pos zero t).2.1⟩⟩
  · exact .inr ⟨positive, gcd_dvd_determinant pos i j,
      fun _ => gcd_congr pos Nat.add_modEq_right⟩

/-- An admitted subprogression of the full cylinder at 217. -/
theorem admitted_217 (t : ℕ) :
    let B := 217+576*t
    (T^[4] B).gcd (T^[6] (9*B-1)) = 92+243*t ∧ T^[6] B = T^[6] (9*B-1) := by
  have data : determinant 217 4 6 = 0 ∧ gcdAt 217 4 6 0 = 92 ∧
      (lowerStride 217 4 6).gcd (upperStride 217 4 6) = 27 := by decide +kernel
  obtain ⟨_, meet, grow⟩ := zero_case (by decide : 0 < 217) data.1 (9*t)
  rw [data.2.1, data.2.2] at grow
  have parent : input 217 4 6 (9*t) = 217+576*t := by
    change 217+64*(9*t) = 217+576*t
    ring
  change (T^[4] (input 217 4 6 (9*t))).gcd (T^[6] (9*input 217 4 6 (9*t)-1)) = _ at grow
  rw [parent] at grow meet
  exact ⟨grow.trans (by ring), meet⟩

#print axioms zero_case
#print axioms unbounded_iff
#print axioms dichotomy
#print axioms admitted_217
end CollatzConjecture.OriginalPairDyadicCylinderGcd
