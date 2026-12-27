import Mathlib
import Collatz.Community.Ledger.TwoLevelSetup
import Collatz.Community.Ledger.TwoLevelZeroCount

/-!
# No two-level cycle, with the numeric range as explicit hypotheses (part 29)

Assembly of n-87a4d9ef0f (@alfredrossi) on cycle data. Cycle data as in
`TwoLevelSetup.cycle_convexity`: odd `x` of period `K`, distinct mod `K`,
`2^{e_i} x_{i+1} = 3 x_i + 1`, advances `h_i ∈ {0,1}` of period `K` with
`e_i + h_{i+1} = (⌊(i+1)S/K⌋ - ⌊iS/K⌋) + h_i`, `gcd(S,K) = 1`, `K + 3 ≤ S < 2K`.

Chain: rank model (`TwoLevelSetup`), convexity `E ≥ 0`, `0 < D_0 ≤ D_j ≤ 2D_0`
(@mali's `TwoLevelOneSign.two_level_convexity`), the window count without the seven-pair saving
(`TwoLevelWindowCycle.window_cycle`), at most `2L` zeros of `E` (`TwoLevelZeroCount.zero_count`),
and `K D_0 ≤ ∑_{j<K} D_j = Y_0 ≤ 2X` (`d0_le`). Together:
`K (K - n) ≤ 2X + K (3^n (n+1) + 2L)`.

**Which hypotheses replace the range `10^10 ≤ K ≤ 10^200`.** `hX`/`hXL` (every element at most
`X`, `4X < 3^L`) stand for `3^L > 4Z`; `hsp` (`3 ≤ ℓS mod K ≤ K - 3`, `1 ≤ ℓ ≤ L`) stands for
`dist(ℓS, KZ) > 2`; `hnum` (`2X + K(3^n(n+1) + 2L + n) < K²`) stands for the table of §4.
`hnum` uses the count with `3^n` digit lists, not `7^k 3^{n-2k}`, and the elementary `D_0 ≤ 2X/K`
in place of the §1 bound on `D_0`. So it holds only when `X` is well below `K²`; the seven-pair
saving and the §1 bound are still needed for the full range of the note.
-/

namespace CollatzConjecture.TwoLevelNoCycle

open Finset TwoLevelOneSign TwoLevelSetup

theorem d0_le {K : ℕ} {Y : ℕ → ℤ} (hYd : ∀ n, Y (n + K) = 2 * Y n)
    (hmono : ∀ j < K, dif Y 0 ≤ dif Y j) : (K : ℤ) * dif Y 0 ≤ Y 0 := by
  have hs : ∑ j ∈ range K, dif Y j = Y K - Y 0 := by
    unfold dif; exact sum_range_sub Y K
  have h2 : Y K = 2 * Y 0 := by have := hYd 0; rwa [zero_add] at this
  have h3 : ∑ j ∈ range K, dif Y 0 ≤ ∑ j ∈ range K, dif Y j :=
    sum_le_sum (fun j hj => hmono j (mem_range.1 hj))
  rw [sum_const, card_range, nsmul_eq_mul] at h3
  linarith

/-- **No two-level cycle** under the explicit numeric hypotheses `hXL`, `hsp`, `hnum`
(they replace `10^10 ≤ K ≤ 10^200` of n-87a4d9ef0f; see the module docstring). -/
theorem no_two_level_cycle {K S L n X : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hX : ∀ i, x i ≤ X) (hXL : 4 * X < 3 ^ L)
    (hsp : ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K)
    (hnum : 2 * X + K * (3 ^ n * (n + 1) + 2 * L + n) < K * K) : False := by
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
  have hX4 : ∀ i, 4 * x i < 3 ^ L := fun i => lt_of_le_of_lt (by linarith [hX i]) hXL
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
  have hY0X : Y 0 ≤ 2 * X := by
    simp only [hY]
    rw [Yn_lt hK]
    have a := hX (idx K u 0)
    have b : 2 ^ (1 - h (idx K u 0)) ≤ 2 := by
      calc 2 ^ (1 - h (idx K u 0)) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 := by norm_num
    have : 2 ^ (1 - h (idx K u 0)) * x (idx K u 0) ≤ 2 * X := Nat.mul_le_mul b a
    exact_mod_cast this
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
  have hwin := TwoLevelWindowCycle.window_cycle (n := n) hK (by omega) hS2 hYd hFd hrec hF12 hmono
  have hzc := TwoLevelZeroCount.zero_count (L := L) hK (by omega) hYd hFd hrec hF12
    (fun r hr => hDne r hr) (fun r hr => hDL r hr)
  have hDK : dif Y K = 2 * dif Y 0 := by
    have := dif_dbl hYd 0; rwa [zero_add] at this
  have hd0 := d0_le hYd (fun j hj => hmono 0 j (Nat.zero_le j) hj.le)
  have hdiv : (3 : ℤ) ^ n * (dif Y 0 / 3 ^ n) ≤ dif Y 0 := Int.mul_ediv_self_le (by positivity)
  rw [hDK, show 2 * dif Y 0 - dif Y 0 = dif Y 0 by ring, mul_add] at hwin
  have hzc' : (((range K).filter (fun j => dif Y (j + 1) = dif Y j)).card : ℤ) ≤ 2 * L := by
    exact_mod_cast hzc
  have hmain : (K : ℤ) - n ≤ dif Y 0 + 3 ^ n * (n + 1) + 2 * L := by linarith
  have hKz : (0 : ℤ) ≤ K := Nat.cast_nonneg K
  have hm2 := mul_le_mul_of_nonneg_left hmain hKz
  have hnum' : (2 * X : ℤ) + K * (3 ^ n * (n + 1) + 2 * L + n) < K * K := by exact_mod_cast hnum
  nlinarith

end CollatzConjecture.TwoLevelNoCycle
