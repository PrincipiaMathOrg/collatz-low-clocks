import Collatz.Community.Ledger.ParityCylinder
import Collatz.Ledger.OddMergerObstruction

/-! Shared-prefix separation amplification (`lean-628dd6fb692c`, source `n-de6ec7d316`).

Two naturals `x < y` with the same shortcut parity word of length `M` satisfy
`2^M ∣ y - x` and `T^M y = T^M x + 3^K (y - x) / 2^M`, where `K` is the number of odd steps.
Hence their images are at least `3^K` apart, so images in a band of width `W` force
`3^K ≤ W` (`K ≤ log_3 W`). No periodicity is used. The Mersenne pair `2^M - 1`,
`2^(M+1) - 1` attains the bound with `K = M`. -/

namespace CollatzConjecture.SharedPrefixAmplification
open Function CollatzConjecture.ParityCylinder

local notation "T" => shortcutStep

theorem amplify (M x q : ℕ) :
    T^[M] (x + 2 ^ M * q) = T^[M] x + 3 ^ shortcutOddCount M x * q := by
  rw [shortcutIterate_add_pow, shortcutSlope_eq_three_pow]

theorem same_word_mod {M x y : ℕ} (h : parityCode M x = parityCode M y) :
    x % 2 ^ M = y % 2 ^ M := by
  have key : (⟨x % 2 ^ M, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ M)) =
      ⟨y % 2 ^ M, Nat.mod_lt _ (by positivity)⟩ :=
    parityCode_residue_injective M (by
      show parityCode M (x % 2 ^ M) = parityCode M (y % 2 ^ M)
      rw [parityCode_mod_pow, parityCode_mod_pow, h])
  exact congrArg Fin.val key

/-- Shared prefix: exact separation of the images. -/
theorem separation {M x y : ℕ} (hxy : x < y) (h : parityCode M x = parityCode M y) :
    2 ^ M ∣ y - x ∧
      T^[M] y = T^[M] x + 3 ^ shortcutOddCount M x * ((y - x) / 2 ^ M) ∧
      T^[M] x + 3 ^ shortcutOddCount M x ≤ T^[M] y := by
  have hd : 2 ^ M ∣ y - x := (Nat.modEq_iff_dvd' hxy.le).mp (same_word_mod h)
  obtain ⟨q, hq⟩ := hd
  have hy : y = x + 2 ^ M * q := by omega
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, mul_zero] at hq; omega
    · exact h0
  have hdiv : (y - x) / 2 ^ M = q := by
    rw [hq, Nat.mul_div_cancel_left q (by positivity)]
  refine ⟨⟨q, hq⟩, by rw [hdiv, hy, amplify], ?_⟩
  rw [hy, amplify]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hq1) _

/-- Band threshold: images within distance `W` force `3^K ≤ W`. -/
theorem band {M x y W : ℕ} (hxy : x < y) (h : parityCode M x = parityCode M y)
    (hW : T^[M] y ≤ T^[M] x + W) : 3 ^ shortcutOddCount M x ≤ W := by
  have := (separation hxy h).2.2
  omega

theorem mersenne (k a : ℕ) (ha : 1 ≤ a) : T^[k] (2 ^ k * a - 1) = 3 ^ k * a - 1 := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hP : 1 ≤ 2 ^ k * a := Nat.mul_le_mul (Nat.one_le_two_pow) ha
    have hT : ∀ P, 1 ≤ P → T (2 * P - 1) = 3 * P - 1 := by
      intro P hP
      have hodd : ¬ Even (2 * P - 1) := Nat.not_even_iff_odd.mpr ⟨P - 1, by omega⟩
      show (if Even (2 * P - 1) then (2 * P - 1) / 2 else (3 * (2 * P - 1) + 1) / 2) = 3 * P - 1
      rw [if_neg hodd]; omega
    have hstep : T (2 ^ (k + 1) * a - 1) = 2 ^ k * (3 * a) - 1 := by
      rw [show 2 ^ (k + 1) * a = 2 * (2 ^ k * a) by rw [pow_succ]; ring, hT _ hP,
        show 3 * (2 ^ k * a) = 2 ^ k * (3 * a) by ring]
    rw [iterate_succ_apply, hstep, ih (3 * a) (by omega), pow_succ, mul_assoc]

/-- Sharpness: the Mersenne pair shares the all-odd word and is exactly `3^M` apart. -/
theorem sharp (M : ℕ) :
    parityCode M (2 ^ M - 1) = parityCode M (2 ^ (M + 1) - 1) ∧
      shortcutOddCount M (2 ^ M - 1) = M ∧
      T^[M] (2 ^ (M + 1) - 1) = T^[M] (2 ^ M - 1) + 3 ^ M := by
  have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hy : 2 ^ (M + 1) - 1 = 2 ^ M - 1 + 2 ^ M * 1 := by rw [pow_succ]; omega
  have hx1 := mersenne M 1 le_rfl
  have hx2 := mersenne M 2 (by norm_num)
  rw [mul_one] at hx1
  have hy2 : 2 ^ (M + 1) - 1 = 2 ^ M * 2 - 1 := by rw [pow_succ]
  have e : T^[M] (2 ^ (M + 1) - 1) = T^[M] (2 ^ M - 1) + 3 ^ M := by
    rw [hy2, hx2, hx1]
    have : 1 ≤ 3 ^ M := Nat.one_le_pow _ _ (by norm_num)
    omega
  refine ⟨by rw [hy, parityCode_add_pow], ?_, e⟩
  have e2 := amplify M (2 ^ M - 1) 1
  rw [← hy, e, mul_one] at e2
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (Nat.add_left_cancel e2).symm

end CollatzConjecture.SharedPrefixAmplification
