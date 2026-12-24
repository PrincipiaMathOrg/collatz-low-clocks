import Mathlib
import Collatz.Community.Ledger.TwoLevelNoCycle7
import Collatz.Community.Ledger.TwoLevelD0Harm

/-!
# No two-level cycle, with the sharper `D_0` bound (part 29)

Same assembly as `TwoLevelNoCycle7.no_two_level_cycle_ks`, but `D_0` is bounded by
`TwoLevelD0Harm.d0_lam` (`D_0 Λ ≤ (2/3)(log 2 + 1/K)`, `Λ = S log 2 - K log 3`) instead of
`K D_0 ≤ Y_0 < B`. The hypothesis `hT` asks for a natural `T` with
`(2/3)(log 2 + 1/K) ≤ T Λ`, and the main inequality becomes
`T N + 3^n (N(n+1) + 2L + n) < 3^n K`, `N = 7^k 3^{n-2k}`.
The element bound (`hU`, `hB`, `8B < 3^L`) is still used, only for `4 x_i < 3^L` and `3K ≤ 2S`.

A float estimate (not a proof) with `KΛ` at the table rows `0.1, 0.06, 0.012, 0.00025` of
n-87a4d9ef0f and `L = 900` gives right-side/left-side ratios about `0.92, 0.53, 0.78, <0.01` at
the rows' lower ends, so the two windows missed by `no_two_level_cycle_ks` are now covered,
provided the `KΛ` lower bounds hold there. Those bounds are not formalized here.
-/

namespace CollatzConjecture.TwoLevelNoCycleLam
open Finset TwoLevelOneSign TwoLevelSetup TwoLevelNoCycle7

theorem no_two_level_cycle_lam {K S L n k U B T : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K)
    (hk : K * k + (n - 1) * S ≤ 2 * (n - 1) * K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hU2 : 2 ≤ U) (hU : 3 ^ K * U ^ K < 2 ^ S * (U - 2) ^ K) (hB : U ^ K ≤ 2 ^ S * B ^ K)
    (hBL : 8 * B < 3 ^ L)
    (hsp : ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K)
    (hT : 2 / 3 * (Real.log 2 + 1 / K) ≤ (T : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3))
    (hnum : T * (7 ^ k * 3 ^ (n - 2 * k)) +
      3 ^ n * ((7 ^ k * 3 ^ (n - 2 * k)) * (n + 1) + 2 * L + n) < 3 ^ n * K) :
    False := by
  have hK : 0 < K := by omega
  have hK1 : 1 < K := by omega
  have : NeZero K := ⟨by omega⟩
  set u := ((S : ZMod K)⁻¹).val with hudef
  have hu' : S * u % K = 1 % K := by
    have h1 : ((S * u : ℕ) : ZMod K) = ((1 : ℕ) : ZMod K) := by
      push_cast
      rw [hudef, ZMod.natCast_zmod_val]
      exact ZMod.coe_mul_inv_eq_one S hcop
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  set Y : ℕ → ℤ := fun n => (Yn K u x h n : ℤ) with hY
  set F : ℕ → ℤ := fun n => (Fn K u h n : ℤ) with hF
  have hYd : ∀ n, Y (n + K) = 2 * Y n := fun n => by
    simp only [hY]; exact_mod_cast Yn_wrap hK u x h n
  have hFd : ∀ n, F (n + K) = 2 * F n := fun n => by
    simp only [hF]; exact_mod_cast Fn_wrap hK u h n
  have hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r := fun r hr => by
    simp only [hY, hF]; exact_mod_cast rank_rec hK hu' hx hstep hh hhp he hr
  have hF12 : ∀ r < K, F r = 1 ∨ F r = 2 := fun r hr => by
    simp only [hF]
    rw [Fn_lt hr]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hh (idx K u r)) with h0 | h0
    · right; rw [h0]; norm_num
    · left; rw [h0]; norm_num
  have hY0 : 0 < Y 0 := by
    simp only [hY]
    rw [Yn_lt hK]
    have := hodd (idx K u 0)
    have hx0 : 0 < x (idx K u 0) := by omega
    exact_mod_cast Nat.mul_pos (by positivity) hx0
  have hpos : ∀ r < K, 0 < Y r := fun r hr => by
    simp only [hY]
    rw [Yn_lt hr]
    have := hodd (idx K u r)
    have hx0 : 0 < x (idx K u r) := by omega
    exact_mod_cast Nat.mul_pos (by positivity) hx0
  have hUz : (2 : ℤ) ≤ (U : ℤ) := by exact_mod_cast hU2
  have hUz' : (3 : ℤ) ^ K * (U : ℤ) ^ K < 2 ^ S * ((U : ℤ) - 2) ^ K := by
    have : ((U - 2 : ℕ) : ℤ) = (U : ℤ) - 2 := by omega
    rw [← this]; exact_mod_cast hU
  have hBz : (U : ℤ) ^ K ≤ 2 ^ S * (B : ℤ) ^ K := by exact_mod_cast hB
  obtain ⟨hY0B, hYB⟩ := TwoLevelYBound.y_bound hK (by omega) hS2 hYd hrec hF12 hpos hUz
    (Nat.cast_nonneg B) hUz' hBz
  have h32 : 3 * K ≤ 2 * S := TwoLevelYBound.three_two hUz hUz'
  have hX4 : ∀ i, 4 * x i < 3 ^ L := by
    intro i
    have hr : i * S % K < K := Nat.mod_lt _ hK
    have hyb := hYB _ hr
    simp only [hY] at hyb
    rw [Yn_lt hr, idx_rank hu', per_mod hx] at hyb
    have h1 : x i ≤ 2 ^ (1 - h (i % K)) * x i := Nat.le_mul_of_pos_left _ (by positivity)
    have hyb' : 2 ^ (1 - h (i % K)) * x i < 2 * B := by exact_mod_cast hyb
    omega
  have hDne : ∀ r < K, TwoLevelConvex.D Y r ≠ 0 := fun r hr => by
    simp only [TwoLevelConvex.D, hY]
    have := D_ne (by omega) hu' hodd hinj (h := h) hr
    intro h0
    apply this
    exact_mod_cast (sub_eq_zero.1 h0)
  have hDL : ∀ r < K, |TwoLevelConvex.D Y r| < 3 ^ L := fun r hr => by
    simp only [TwoLevelConvex.D, hY]
    have h1 : ((Yn K u x h (r + 1) : ℕ) : ℤ) < (3 : ℤ) ^ L := by
      exact_mod_cast Y_le hK hX4 (by omega)
    have h2 : ((Yn K u x h r : ℕ) : ℤ) < (3 : ℤ) ^ L := by exact_mod_cast Y_le hK hX4 (by omega)
    have h3 : (0 : ℤ) ≤ (Yn K u x h (r + 1) : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℤ) ≤ (Yn K u x h r : ℕ) := Nat.cast_nonneg _
    rw [abs_sub_lt_iff]; constructor <;> linarith
  obtain ⟨hE, hD0, hDb⟩ :=
    TwoLevelOneSign.two_level_convexity hKS hS2 hcop hYd hFd hrec hF12 hY0 hDne hDL hsp
  have hmono : ∀ i j, i ≤ j → j ≤ K → dif Y i ≤ dif Y j := TwoLevelConvex.D_mono hE
  have hup : ∀ j < K, (j + S) / K = 1 → F j ≤ F ((j + S) % K) := fun j hj hb => by
    simp only [hF]; exact_mod_cast up_step hK hu' hx hodd hstep hh hhp he hj hb
  have hwin := TwoLevelPairs.window_cycle7 (n := n) (k := k) hK (by omega) hS2 h32 hk hYd hFd hrec
    hF12 hup hmono
  have hzc := TwoLevelZeroCount.zero_count (L := L) hK (by omega) hYd hFd hrec hF12
    (fun r hr => hDne r hr) (fun r hr => hDL r hr)
  have hDK : dif Y K = 2 * dif Y 0 := by
    have := dif_dbl hYd 0; rwa [zero_add] at this
  have hd0 := TwoLevelNoCycle.d0_le hYd (fun j hj => hmono 0 j (Nat.zero_le j) hj.le)
  set N : ℕ := 7 ^ k * 3 ^ (n - 2 * k) with hN
  have hdiv : (3 : ℤ) ^ n * (dif Y 0 / 3 ^ n) ≤ dif Y 0 := Int.mul_ediv_self_le (by positivity)
  rw [hDK, show 2 * dif Y 0 - dif Y 0 = dif Y 0 by ring] at hwin
  have hzc' : (((range K).filter (fun j => dif Y (j + 1) = dif Y j)).card : ℤ) ≤ 2 * L := by
    exact_mod_cast hzc
  have hmain : (K : ℤ) - n ≤ (N : ℤ) * (dif Y 0 / 3 ^ n) + N * (n + 1) + 2 * L := by
    linarith
  have hDT : dif Y 0 ≤ T := by
    by_cases hD : dif Y 0 ≤ 0
    · exact le_trans hD (Nat.cast_nonneg T)
    · push_neg at hD
      have hl := TwoLevelD0Harm.d0_lam hK hYd hrec hF12 hpos
        (fun j hj => hmono 0 j (Nat.zero_le j) hj.le) hD
      have hpos2 : (0 : ℝ) < 2 / 3 * (Real.log 2 + 1 / K) := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      have hTl : (0 : ℝ) < (T : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) := by linarith
      have hlam : (0 : ℝ) < (S : ℝ) * Real.log 2 - K * Real.log 3 := by
        rcases lt_or_ge 0 ((S : ℝ) * Real.log 2 - K * Real.log 3) with h0 | h0
        · exact h0
        · nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
      have : (dif Y 0 : ℝ) ≤ T := le_of_mul_le_mul_right (by linarith) hlam
      exact_mod_cast this
  have h3n : (0 : ℤ) ≤ 3 ^ n := by positivity
  have hNz : (0 : ℤ) ≤ N := Nat.cast_nonneg N
  have m1 := mul_le_mul_of_nonneg_left hmain h3n
  have a1 := mul_le_mul_of_nonneg_left hdiv hNz
  have a2 := mul_le_mul_of_nonneg_left hDT hNz
  have hnum' : (T * N : ℤ) + 3 ^ n * (N * (n + 1) + 2 * L + n) < 3 ^ n * K := by
    exact_mod_cast hnum
  nlinarith

end CollatzConjecture.TwoLevelNoCycleLam
