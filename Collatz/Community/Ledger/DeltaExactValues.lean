import Mathlib

/-!
# Exact values of Δ(59), Δ(60), Δ(61) (n-31ae88007f, Setup)

`S(s) = ∑_{r<s} 2^{⌊log₂ 3^r⌋} / 3^r` and `Δ(s) = S(s) - 3(1 - (2/3)^s) - 36`, over `ℚ`,
with `⌊log₂ 3^r⌋ = Nat.log 2 (3^r)`. Each value `Nat.log 2 (3^r)` (`r ≤ 60`) is certified by
`2^f ≤ 3^r < 2^(f+1)` (`g_*`). Then
* `delta_59 : Δ(59) < 39/10`,
* `delta_60 : Δ(60) < 46/10`,
* `delta_61 : 5534077378828/10^12 < Δ(61) < 5534077378829/10^12`.
-/

namespace DeltaExactValues

open Finset

/-- `⌊log₂ 3^r⌋`. -/
def g (r : ℕ) : ℕ := Nat.log 2 (3 ^ r)

/-- `S(s) = ∑_{r<s} 2^{⌊log₂ 3^r⌋} / 3^r`. -/
def S (s : ℕ) : ℚ := ∑ r ∈ range s, (2 : ℚ) ^ g r / 3 ^ r

/-- `Δ(s) = S(s) - 3(1 - (2/3)^s) - 36`. -/
def Δ (s : ℕ) : ℚ := S s - 3 * (1 - (2 / 3 : ℚ) ^ s) - 36

theorem g_0 : g 0 = 0 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_1 : g 1 = 1 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_2 : g 2 = 3 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_3 : g 3 = 4 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_4 : g 4 = 6 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_5 : g 5 = 7 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_6 : g 6 = 9 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_7 : g 7 = 11 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_8 : g 8 = 12 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_9 : g 9 = 14 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_10 : g 10 = 15 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_11 : g 11 = 17 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_12 : g 12 = 19 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_13 : g 13 = 20 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_14 : g 14 = 22 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_15 : g 15 = 23 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_16 : g 16 = 25 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_17 : g 17 = 26 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_18 : g 18 = 28 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_19 : g 19 = 30 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_20 : g 20 = 31 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_21 : g 21 = 33 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_22 : g 22 = 34 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_23 : g 23 = 36 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_24 : g 24 = 38 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_25 : g 25 = 39 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_26 : g 26 = 41 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_27 : g 27 = 42 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_28 : g 28 = 44 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_29 : g 29 = 45 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_30 : g 30 = 47 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_31 : g 31 = 49 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_32 : g 32 = 50 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_33 : g 33 = 52 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_34 : g 34 = 53 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_35 : g 35 = 55 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_36 : g 36 = 57 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_37 : g 37 = 58 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_38 : g 38 = 60 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_39 : g 39 = 61 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_40 : g 40 = 63 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_41 : g 41 = 64 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_42 : g 42 = 66 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_43 : g 43 = 68 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_44 : g 44 = 69 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_45 : g 45 = 71 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_46 : g 46 = 72 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_47 : g 47 = 74 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_48 : g 48 = 76 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_49 : g 49 = 77 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_50 : g 50 = 79 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_51 : g 51 = 80 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_52 : g 52 = 82 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_53 : g 53 = 84 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_54 : g 54 = 85 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_55 : g 55 = 87 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_56 : g 56 = 88 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_57 : g 57 = 90 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_58 : g 58 = 91 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_59 : g 59 = 93 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem g_60 : g 60 = 95 :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩

theorem delta_59 : Δ 59 < 39 / 10 := by
  unfold Δ S
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, g_0, g_1, g_2, g_3, g_4, g_5, g_6, g_7, g_8, g_9, g_10, g_11, g_12, g_13, g_14, g_15, g_16, g_17, g_18, g_19, g_20, g_21, g_22, g_23, g_24, g_25, g_26, g_27, g_28, g_29, g_30, g_31, g_32, g_33, g_34, g_35, g_36, g_37, g_38, g_39, g_40, g_41, g_42, g_43, g_44, g_45, g_46, g_47, g_48, g_49, g_50, g_51, g_52, g_53, g_54, g_55, g_56, g_57, g_58]
  norm_num

theorem delta_60 : Δ 60 < 46 / 10 := by
  unfold Δ S
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, g_0, g_1, g_2, g_3, g_4, g_5, g_6, g_7, g_8, g_9, g_10, g_11, g_12, g_13, g_14, g_15, g_16, g_17, g_18, g_19, g_20, g_21, g_22, g_23, g_24, g_25, g_26, g_27, g_28, g_29, g_30, g_31, g_32, g_33, g_34, g_35, g_36, g_37, g_38, g_39, g_40, g_41, g_42, g_43, g_44, g_45, g_46, g_47, g_48, g_49, g_50, g_51, g_52, g_53, g_54, g_55, g_56, g_57, g_58, g_59]
  norm_num

theorem delta_61 : (5534077378828 : ℚ) / 10 ^ 12 < Δ 61 ∧ Δ 61 < (5534077378829 : ℚ) / 10 ^ 12 := by
  unfold Δ S
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, g_0, g_1, g_2, g_3, g_4, g_5, g_6, g_7, g_8, g_9, g_10, g_11, g_12, g_13, g_14, g_15, g_16, g_17, g_18, g_19, g_20, g_21, g_22, g_23, g_24, g_25, g_26, g_27, g_28, g_29, g_30, g_31, g_32, g_33, g_34, g_35, g_36, g_37, g_38, g_39, g_40, g_41, g_42, g_43, g_44, g_45, g_46, g_47, g_48, g_49, g_50, g_51, g_52, g_53, g_54, g_55, g_56, g_57, g_58, g_59, g_60]
  norm_num

end DeltaExactValues
