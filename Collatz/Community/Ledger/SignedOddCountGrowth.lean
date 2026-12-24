import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Signed odd-count growth and pure-term bounds.
   Part lean-77a705c38ae4: full statements (a)(b)(c). -/

namespace SignedOddCountGrowth

def sT (x : Int) : Int := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def oddCnt (b : Nat) (u : Int) : Nat :=
  ((List.range b).filter (fun j => (sT^[j] u) % 2 = 1)).length

def shortcutStep (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def oddCntN (l x : Nat) : Nat :=
  ((List.range l).filter (fun j => (shortcutStep^[j] x) % 2 = 1)).length

theorem oddCnt_succ (b : Nat) (u : Int) :
    oddCnt (b + 1) u =
      oddCnt b u + (if (sT^[b] u) % 2 = 1 then 1 else 0) := by
  by_cases h : (sT^[b] u) % 2 = 1 <;> simp [oddCnt, List.range_succ, h]

theorem oddCntN_succ (l x : Nat) :
    oddCntN (l + 1) x =
      oddCntN l x + (if (shortcutStep^[l] x) % 2 = 1 then 1 else 0) := by
  by_cases h : (shortcutStep^[l] x) % 2 = 1 <;> simp [oddCntN, List.range_succ, h]

/-- One signed step: 2(|sT y|+1) ≤ 3(|y|+1), and if y even
    |sT y|+1 ≤ |y|+1. -/
theorem sT_step (y : Int) : 2 * (|sT y| + 1) ≤ 3 * (|y| + 1) := by
  unfold sT
  by_cases h : y % 2 = 0
  · rw [if_pos h]
    have h1 : |y / 2| ≤ |y| := by
      have hy : y = 2 * (y / 2) := by omega
      have : |y| = 2 * |y / 2| := by rw [hy]; simp [abs_mul]
      have hnn : 0 ≤ |y / 2| := abs_nonneg _
      omega
    have h2 : 0 ≤ |y| := abs_nonneg y
    omega
  · rw [if_neg h]
    have hodd : (3 * y + 1) % 2 = 0 := by omega
    have hdiv : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by
      omega
    have h3 : |3 * y + 1| ≤ 3 * |y| + 1 := by
      rw [abs_le]
      have ha := neg_abs_le y
      have hb := le_abs_self y
      constructor <;> omega
    have h4 : 2 * |(3 * y + 1) / 2| = |3 * y + 1| := by
      rw [← hdiv]; simp [abs_mul]
    omega

theorem sT_even (y : Int) (h : y % 2 = 0) : |sT y| + 1 ≤ |y| + 1 := by
  unfold sT; rw [if_pos h]
  have h1 : |y / 2| ≤ |y| := by
    have hy : y = 2 * (y / 2) := by omega
    have : |y| = 2 * |y / 2| := by rw [hy]; simp [abs_mul]
    have hnn : 0 ≤ |y / 2| := abs_nonneg _
    omega
  omega

/-- (a) Signed odd-count growth. -/
theorem signed_growth (u : Int) (b : Nat) :
    2 ^ (oddCnt b u) * (|sT^[b] u| + 1) ≤
      3 ^ (oddCnt b u) * (|u| + 1) := by
  induction b with
  | zero => simp [oddCnt]
  | succ b ih =>
    rw [oddCnt_succ, Function.iterate_succ_apply']
    by_cases h : (sT^[b] u) % 2 = 1
    · rw [if_pos h]
      have hstep := sT_step (sT^[b] u)
      have hpos : 0 ≤ (2 : Int) ^ (oddCnt b u) := by positivity
      have hpos3 : 0 ≤ (3 : Int) ^ (oddCnt b u) := by positivity
      have h1 : (2 : Int) ^ (oddCnt b u + 1) * (|sT (sT^[b] u)| + 1)
          = 2 ^ (oddCnt b u) * (2 * (|sT (sT^[b] u)| + 1)) := by
        rw [pow_succ]; ring
      have h2 : (3 : Int) ^ (oddCnt b u + 1) * (|u| + 1)
          = 3 * (3 ^ (oddCnt b u) * (|u| + 1)) := by
        rw [pow_succ]; ring
      rw [h1, h2]
      calc (2 : Int) ^ (oddCnt b u) * (2 * (|sT (sT^[b] u)| + 1))
          ≤ 2 ^ (oddCnt b u) * (3 * (|sT^[b] u| + 1)) :=
            by apply mul_le_mul_of_nonneg_left hstep hpos
        _ = 3 * (2 ^ (oddCnt b u) * (|sT^[b] u| + 1)) := by ring
        _ ≤ 3 * (3 ^ (oddCnt b u) * (|u| + 1)) := by
            apply mul_le_mul_of_nonneg_left ih (by norm_num)
    · rw [if_neg h]
      have hev : (sT^[b] u) % 2 = 0 := by omega
      have hstep := sT_even (sT^[b] u) hev
      simp only [add_zero]
      calc (2 : Int) ^ (oddCnt b u) * (|sT (sT^[b] u)| + 1)
          ≤ 2 ^ (oddCnt b u) * (|sT^[b] u| + 1) := by
            apply mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ 3 ^ (oddCnt b u) * (|u| + 1) := ih

/-- One natural step bounds. -/
theorem step_le (y : Nat) : 2 * (shortcutStep y + 1) ≤ 3 * (y + 1) := by
  unfold shortcutStep
  by_cases h : y % 2 = 0
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem step_even (y : Nat) (h : y % 2 = 0) :
    shortcutStep y + 1 ≤ y + 1 := by
  unfold shortcutStep; rw [if_pos h]; omega

theorem step_odd_ge (y : Nat) (h : y % 2 = 1) :
    3 * y ≤ 2 * shortcutStep y := by
  unfold shortcutStep
  rw [if_neg (by omega : ¬ y % 2 = 0)]; omega

theorem step_even_eq (y : Nat) (h : y % 2 = 0) :
    y = 2 * shortcutStep y := by
  unfold shortcutStep; rw [if_pos h]; omega

/-- (c) Pure-term bound. -/
theorem pure_term (x l : Nat) :
    2 ^ l * (shortcutStep^[l] x + 1) ≤ 3 ^ l * (x + 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    have hstep := step_le (shortcutStep^[l] x)
    calc 2 ^ (l + 1) * (shortcutStep (shortcutStep^[l] x) + 1)
        = 2 ^ l * (2 * (shortcutStep (shortcutStep^[l] x) + 1)) := by
          rw [pow_succ]; ring
      _ ≤ 2 ^ l * (3 * (shortcutStep^[l] x + 1)) :=
          Nat.mul_le_mul_left _ hstep
      _ = 3 * (2 ^ l * (shortcutStep^[l] x + 1)) := by ring
      _ ≤ 3 * (3 ^ l * (x + 1)) := Nat.mul_le_mul_left _ ih
      _ = 3 ^ (l + 1) * (x + 1) := by rw [pow_succ]; ring

/-- (b) Odd-count lower growth. -/
theorem odd_growth (x l : Nat) (hx : 0 < x) :
    3 ^ (oddCntN l x) * x ≤ 2 ^ l * shortcutStep^[l] x := by
  induction l with
  | zero => simp [oddCntN]
  | succ l ih =>
    rw [oddCntN_succ, Function.iterate_succ_apply']
    by_cases h : (shortcutStep^[l] x) % 2 = 1
    · rw [if_pos h]
      have hstep := step_odd_ge (shortcutStep^[l] x) h
      calc 3 ^ (oddCntN l x + 1) * x
          = 3 * (3 ^ (oddCntN l x) * x) := by rw [pow_succ]; ring
        _ ≤ 3 * (2 ^ l * shortcutStep^[l] x) :=
            Nat.mul_le_mul_left _ ih
        _ ≤ 2 ^ l * (2 * shortcutStep (shortcutStep^[l] x)) := by
            have : 3 * (2 ^ l * shortcutStep^[l] x)
                = 2 ^ l * (3 * shortcutStep^[l] x) := by ring
            rw [this]; exact Nat.mul_le_mul_left _ hstep
        _ = 2 ^ (l + 1) * shortcutStep (shortcutStep^[l] x) := by
            rw [pow_succ]; ring
    · rw [if_neg h, add_zero]
      have hev : (shortcutStep^[l] x) % 2 = 0 := by omega
      have heq := step_even_eq (shortcutStep^[l] x) hev
      calc 3 ^ (oddCntN l x) * x
          ≤ 2 ^ l * shortcutStep^[l] x := ih
        _ = 2 ^ (l + 1) * shortcutStep (shortcutStep^[l] x) := by
            have hfin : 2 ^ (l + 1) * shortcutStep (shortcutStep^[l] x)
                = 2 ^ l * shortcutStep^[l] x := by
              rw [pow_succ, mul_assoc, ← heq]
            exact hfin.symm

end SignedOddCountGrowth
