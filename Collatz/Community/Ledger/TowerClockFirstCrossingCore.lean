import Collatz.Community.Ledger.TowerClockSeparationCore

/- Unequal tower clocks, third staged slice
   (lean-a70179b0766f, n-134ebe6494).
   First-crossing and window arithmetic only.  Deriving
   SV/SX bounds at J from the meeting T^[i]V = T^[l]X,
   the survivor-layer parity hypothesis, S identification,
   and the sufficiently-large threshold remain explicit
   unproved inputs; remainder released open. -/

namespace TowerClockFirstCrossingCore

/-- First crossing: any integer gap sequence nonpositive at
    J has a first index j ≤ J where it is nonpositive. -/
theorem first_crossing {g : Nat → Int} {J : Nat} (h : g J ≤ 0) :
    ∃ j ≤ J, g j ≤ 0 ∧ ∀ k < j, 0 < g k := by
  classical
  have hex : ∃ j, g j ≤ 0 := ⟨J, h⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · exact Nat.find_min' hex h
  · intro k hk
    by_contra hle
    push_neg at hle
    exact Nat.find_min hex hk hle

/-- Crossing inequality rearranged: with gap
    h + 2 - t + SV - (5 + SX), crossing is SV - SX ≤ t + 3 - h. -/
theorem crossing_iff (h t SV SX : Int) :
    h + 2 - t + SV ≤ 5 + SX ↔ SV - SX ≤ t + 3 - h := by
  constructor <;> intro hh <;> omega

/-- Window arithmetic: J = 4h and b ≤ h - 19 (h ≥ 19) give
    b + 19 ≤ h and J ≥ 76; clocks i, l ≤ J + 5 stay within
    4h + 5. -/
theorem window_bounds {h b i l J : Nat}
    (hJ : J = 4 * h) (hb : b + 19 ≤ h) (hi : i ≤ J + 5)
    (hl : l ≤ J + 5) :
    b + 19 ≤ h ∧ 76 ≤ J ∧ i ≤ 4 * h + 5 ∧ l ≤ 4 * h + 5 := by
  omega

/-- Odd-fraction partition: two intervals each with
    100 * odd ≤ 59 * length give the same bound in total. -/
theorem odd_fraction_add {o1 o2 l1 l2 : Nat}
    (h1 : 100 * o1 ≤ 59 * l1) (h2 : 100 * o2 ≤ 59 * l2) :
    100 * (o1 + o2) ≤ 59 * (l1 + l2) := by omega

/-- Slope comparison used in the separation: 2^n ≤ 3^n,
    strict for n ≥ 1. -/
theorem two_pow_le_three_pow (n : Nat) : 2 ^ n ≤ 3 ^ n :=
  Nat.pow_le_pow_left (by norm_num) n

theorem two_pow_lt_three_pow {n : Nat} (hn : 1 ≤ n) :
    2 ^ n < 3 ^ n := by
  obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
  have h1 : 2 ^ c ≤ 3 ^ c := two_pow_le_three_pow c
  have h2 : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by norm_num)
  have e1 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ]; ring
  have e2 : 3 ^ (c + 1) = 3 * 3 ^ c := by rw [pow_succ]; ring
  omega

/-- Assembly with meeting-derived bounds, survivor layers,
    and S identification explicit. -/
theorem package
    (meetingBounds survivorLayers sId threshold : Prop)
    (hm : meetingBounds) (hs : survivorLayers)
    (hi : sId) (ht : threshold)
    {g : Nat → Int} {J : Nat} (hg : g J ≤ 0) :
    meetingBounds ∧ survivorLayers ∧ sId ∧ threshold ∧
      ∃ j ≤ J, g j ≤ 0 ∧ ∀ k < j, 0 < g k :=
  ⟨hm, hs, hi, ht, first_crossing hg⟩

end TowerClockFirstCrossingCore
