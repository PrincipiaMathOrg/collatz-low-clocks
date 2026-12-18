import Collatz.Community.Ledger.Row314ShieldFloorCuts
import Collatz.Community.Ledger.Row314DriftZeroCutAll

/-!
# Uniform same-clock drift-zero fusion across all 11 classes `L mod 11` (`c ∈ {5, 6, 7, 9, 10}`)

Formalizes all sibling minimal same-clock drift-zero fusion cells of `n-582d507a5d`
(`c ∈ {6, 7, 9, 10}`, covering all 9 remaining residue classes `m = L mod 11 ∈ {0,1,3,4,5,7,8,9,10}`
and all 1,504 sibling cells uniformly for every `L ≥ 14`), together with the uniform `c = 5`
families (`m ∈ {2, 6}`, subsuming all 16 cells of `Row314DriftZeroCutAll.FusedAll`).

Parametrizing `3*h + 2 = 2^(L0 + 11*j) * w` with `U = 2187^j * w ≡ U0 (mod 2^c)`:
- `m = 0` (`L0 = 22, c = 6, U0 = 29 mod 64`, clock `L + 11`, 32 cells mod 176)
- `m = 1` (`L0 = 23, c = 9, U0 = 423 mod 512`, clock `L + 14`, 256 cells mod 1408)
- `m = 2` (`L0 = 24, c = 5, U0 = 27 mod 32`, clock `L + 10`, 8 cells mod 88)
- `m = 3` (`L0 = 14, c = 6, U0 = 31 mod 64`, clock `L + 11`, 32 cells mod 176)
- `m = 4` (`L0 = 15, c = 6, U0 = 45 mod 64`, clock `L + 11`, 32 cells mod 176)
- `m = 5` (`L0 = 16, c = 9, U0 = 287 mod 512`, clock `L + 14`, 256 cells mod 1408)
- `m = 6` (`L0 = 17, c = 5, U0 = 1 mod 32`, clock `L + 10`, 8 cells mod 88)
- `m = 7` (`L0 = 18, c = 7, U0 = 51 mod 128`, clock `L + 12`, 64 cells mod 352)
- `m = 8` (`L0 = 19, c = 7, U0 = 3 mod 128`, clock `L + 12`, 64 cells mod 352)
- `m = 9` (`L0 = 20, c = 10, U0 = 895 mod 1024`, clock `L + 15`, 512 cells mod 2816)
- `m = 10` (`L0 = 21, c = 9, U0 = 323 mod 512`, clock `L + 14`, 256 cells mod 1408)

Every fused caller satisfies `shortcutStep^[L + 5 + c] (parent h) = shortcutStep^[L + 5 + c] (9 * parent h - 1)`
and therefore `P (parent h) ↔ P (9 * parent h - 1)` for every shortcut-invariant `P`, at every
rank with no rank comparison. All fused `h` satisfy `h % 16 = 10` (guarded even-`h` / height-1
`Shield` half). We attach `FusedMinimal` cleanly to narrow:
1. `Row314ShieldFloor.open_steps_iff_remaining'` (`open_steps_iff_remaining'_cut`),
2. `Row314ShieldFloorCuts.open_steps_iff_suite` (`open_steps_iff_suite_cut`), and
3. `Row314DriftZeroCutAll.open_steps_iff_cutAll` (`open_steps_iff_cutMinimal`).
-/

namespace CollatzConjecture.Row314DriftZeroSiblings
open Function
open Row314TariffBottom (parent Goal Tight Sparse)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314CommonRank (Paid)
set_option maxRecDepth 100000

private theorem lap55 (K : ℕ) (hK : 1 ≤ K) :
    shortcutStep^[11] (2048*K-55) = 2187*K-55 := by
  have h1 : shortcutStep (2048*K-55) = 3072*K-82 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (3072*K-82) = 1536*K-41 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1536*K-41) = 2304*K-61 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2304*K-61) = 3456*K-91 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3456*K-91) = 5184*K-136 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (5184*K-136) = 2592*K-68 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (2592*K-68) = 1296*K-34 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1296*K-34) = 648*K-17 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (648*K-17) = 972*K-25 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (972*K-25) = 1458*K-37 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1458*K-37) = 2187*K-55 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem laps55 : ∀ n K, 1 ≤ K →
    shortcutStep^[11*n] (2048^n * K - 55) = 2187^n * K - 55
  | 0, K, _ => by simp
  | n + 1, K, hK => by
    rw [show 11*(n+1) = 11*n + 11 by omega, iterate_add_apply,
      show 2048^(n+1) * K - 55 = 2048 * (2048^n * K) - 55 by congr 1; rw [pow_succ]; ring,
      lap55 (2048^n * K) (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hK),
      show 2187 * (2048^n * K) - 55 = 2048^n * (2187 * K) - 55 by congr 1; ring,
      laps55 n (2187 * K) (by omega),
      show 2187^n * (2187 * K) - 55 = 2187^(n+1) * K - 55 by congr 1; rw [pow_succ]; ring]

private theorem lap37 (K : ℕ) (hK : 1 ≤ K) :
    shortcutStep^[11] (2048*K-37) = 2187*K-37 := by
  have h1 : shortcutStep (2048*K-37) = 3072*K-55 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (3072*K-55) = 4608*K-82 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (4608*K-82) = 2304*K-41 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2304*K-41) = 3456*K-61 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3456*K-61) = 5184*K-91 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (5184*K-91) = 7776*K-136 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (7776*K-136) = 3888*K-68 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (3888*K-68) = 1944*K-34 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1944*K-34) = 972*K-17 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (972*K-17) = 1458*K-25 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1458*K-25) = 2187*K-37 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem laps37 : ∀ n K, 1 ≤ K →
    shortcutStep^[11*n] (2048^n * K - 37) = 2187^n * K - 37
  | 0, K, _ => by simp
  | n + 1, K, hK => by
    rw [show 11*(n+1) = 11*n + 11 by omega, iterate_add_apply,
      show 2048^(n+1) * K - 37 = 2048 * (2048^n * K) - 37 by congr 1; rw [pow_succ]; ring,
      lap37 (2048^n * K) (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hK),
      show 2187 * (2048^n * K) - 37 = 2048^n * (2187 * K) - 37 by congr 1; ring,
      laps37 n (2187 * K) (by omega),
      show 2187^n * (2187 * K) - 37 = 2187^(n+1) * K - 37 by congr 1; rw [pow_succ]; ring]

private theorem yhead (M : ℕ) (hM : 1 ≤ M) :
    shortcutStep^[19] (524288*M-991) = 19683*M-37 := by
  have h1 : shortcutStep (524288*M-991) = 786432*M-1486 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (786432*M-1486) = 393216*M-743 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (393216*M-743) = 589824*M-1114 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (589824*M-1114) = 294912*M-557 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (294912*M-557) = 442368*M-835 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (442368*M-835) = 663552*M-1252 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (663552*M-1252) = 331776*M-626 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (331776*M-626) = 165888*M-313 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (165888*M-313) = 248832*M-469 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (248832*M-469) = 373248*M-703 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (373248*M-703) = 559872*M-1054 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (559872*M-1054) = 279936*M-527 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (279936*M-527) = 419904*M-790 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (419904*M-790) = 209952*M-395 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (209952*M-395) = 314928*M-592 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (314928*M-592) = 157464*M-296 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (157464*M-296) = 78732*M-148 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (78732*M-148) = 39366*M-74 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (39366*M-74) = 19683*M-37 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]

private theorem step55_0 (M : ℕ) : shortcutStep^[0] (1*M-55) = 1*M-55 := rfl

private theorem step55_1 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[1] (2*M-55) = 3*M-82 := by
  rw [Function.iterate_succ_apply', show 2*M-55 = 1*(2*M)-55 by omega, step55_0 (2*M)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step55_2 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[2] (4*M-55) = 3*M-41 := by
  rw [Function.iterate_succ_apply', show 4*M-55 = 2*(2*M)-55 by omega, step55_1 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step55_3 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[3] (8*M-55) = 9*M-61 := by
  rw [Function.iterate_succ_apply', show 8*M-55 = 4*(2*M)-55 by omega, step55_2 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step55_4 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[4] (16*M-55) = 27*M-91 := by
  rw [Function.iterate_succ_apply', show 16*M-55 = 8*(2*M)-55 by omega, step55_3 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step55_5 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[5] (32*M-55) = 81*M-136 := by
  rw [Function.iterate_succ_apply', show 32*M-55 = 16*(2*M)-55 by omega, step55_4 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step55_6 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[6] (64*M-55) = 81*M-68 := by
  rw [Function.iterate_succ_apply', show 64*M-55 = 32*(2*M)-55 by omega, step55_5 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step55_7 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[7] (128*M-55) = 81*M-34 := by
  rw [Function.iterate_succ_apply', show 128*M-55 = 64*(2*M)-55 by omega, step55_6 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step55_8 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[8] (256*M-55) = 81*M-17 := by
  rw [Function.iterate_succ_apply', show 256*M-55 = 128*(2*M)-55 by omega, step55_7 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step55_9 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[9] (512*M-55) = 243*M-25 := by
  rw [Function.iterate_succ_apply', show 512*M-55 = 256*(2*M)-55 by omega, step55_8 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step55_10 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[10] (1024*M-55) = 729*M-37 := by
  rw [Function.iterate_succ_apply', show 1024*M-55 = 512*(2*M)-55 by omega, step55_9 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step37_0 (M : ℕ) : shortcutStep^[0] (1*M-37) = 1*M-37 := rfl

private theorem step37_1 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[1] (2*M-37) = 3*M-55 := by
  rw [Function.iterate_succ_apply', show 2*M-37 = 1*(2*M)-37 by omega, step37_0 (2*M)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step37_2 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[2] (4*M-37) = 9*M-82 := by
  rw [Function.iterate_succ_apply', show 4*M-37 = 2*(2*M)-37 by omega, step37_1 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step37_3 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[3] (8*M-37) = 9*M-41 := by
  rw [Function.iterate_succ_apply', show 8*M-37 = 4*(2*M)-37 by omega, step37_2 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step37_4 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[4] (16*M-37) = 27*M-61 := by
  rw [Function.iterate_succ_apply', show 16*M-37 = 8*(2*M)-37 by omega, step37_3 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step37_5 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[5] (32*M-37) = 81*M-91 := by
  rw [Function.iterate_succ_apply', show 32*M-37 = 16*(2*M)-37 by omega, step37_4 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step37_6 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[6] (64*M-37) = 243*M-136 := by
  rw [Function.iterate_succ_apply', show 64*M-37 = 32*(2*M)-37 by omega, step37_5 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step37_7 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[7] (128*M-37) = 243*M-68 := by
  rw [Function.iterate_succ_apply', show 128*M-37 = 64*(2*M)-37 by omega, step37_6 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step37_8 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[8] (256*M-37) = 243*M-34 := by
  rw [Function.iterate_succ_apply', show 256*M-37 = 128*(2*M)-37 by omega, step37_7 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step37_9 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[9] (512*M-37) = 243*M-17 := by
  rw [Function.iterate_succ_apply', show 512*M-37 = 256*(2*M)-37 by omega, step37_8 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

private theorem step37_10 (M : ℕ) (hM : 136 ≤ M) :
    shortcutStep^[10] (1024*M-37) = 729*M-25 := by
  rw [Function.iterate_succ_apply', show 1024*M-37 = 512*(2*M)-37 by omega, step37_9 (2*M) (by omega)]
  simp only [shortcutStep, Nat.even_iff]; split <;> omega

/-! ### Residue class `m = 0` (`L = 22 + 11*j`, `c = 6`, `2^c = 64`, `U0 = 29`, clock `L + 11`) -/

private theorem btail_0 (R : ℕ) :
    shortcutStep^[6] (24794911296*R+11235194090) = 1162261467*R+526649723 := by
  have h1 : shortcutStep (24794911296*R+11235194090) = 12397455648*R+5617597045 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (12397455648*R+5617597045) = 18596183472*R+8426395568 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (18596183472*R+8426395568) = 9298091736*R+4213197784 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (9298091736*R+4213197784) = 4649045868*R+2106598892 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (4649045868*R+2106598892) = 2324522934*R+1053299446 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (2324522934*R+1053299446) = 1162261467*R+526649723 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

private theorem ytail_0 (R : ℕ) :
    shortcutStep^[6] (8264970432*R+3745064693) = 1162261467*R+526649723 := by
  have h1 : shortcutStep (8264970432*R+3745064693) = 12397455648*R+5617597040 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (12397455648*R+5617597040) = 6198727824*R+2808798520 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (6198727824*R+2808798520) = 3099363912*R+1404399260 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (3099363912*R+1404399260) = 1549681956*R+702199630 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1549681956*R+702199630) = 774840978*R+351099815 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (774840978*R+351099815) = 1162261467*R+526649723 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

/-- Exact same-clock drift-zero fusion for `L = 22 + 11*j` (`L ≡ 0 mod 11`, `c = 6`). -/
theorem fusion_0 (j w : ℕ) (hw : 2187^j * w % 64 = 29) :
    shortcutStep^[33 + 11*j] (96 * 2^(22 + 11*j) * w - 110) =
      shortcutStep^[33 + 11*j] (9 * (96 * 2^(22 + 11*j) * w - 110) - 1) := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw
    · exact hpos
  let U := 2187^j * w
  let R := U / 64
  have hU : U = 64 * R + 29 := by dsimp only [U, R]; omega
  have hU1 : 1 ≤ U := by omega
  let X := 2^(22 + 11*j) * w
  have hXpow : X = 4194304 * 2048^j * w := by
    dsimp only [X]
    rw [pow_add, pow_mul, show (2 : ℕ)^11 = 2048 by norm_num]
    ring
  have hX2 : 2 ≤ X := by
    have hp : 1 ≤ 2048^j := Nat.one_le_pow _ _ (by decide)
    rw [hXpow, Nat.mul_assoc]
    have : 1 ≤ 2048^j * w := Nat.mul_pos hp hw1
    omega
  have hB1 : shortcutStep^[1] (96 * X - 110) = 48 * X - 55 := by
    simp only [Function.iterate_one, shortcutStep, Nat.even_iff]; split <;> omega
  have hBprep : 48 * X - 55 = 2048^(j + 2) * (48 * w) - 55 := by
    congr 1; rw [hXpow, pow_add, show (2048 : ℕ)^2 = 4194304 by norm_num]; ring
  have hBmid : 2187^(j + 2) * (48 * w) - 55 = 16 * (14348907 * U) - 55 := by
    congr 1; dsimp only [U]
    rw [pow_add, show (2187 : ℕ)^2 = 4782969 by norm_num]; ring
  have hBend : 27 * (14348907 * U) - 91 = 24794911296 * R + 11235194090 := by
    rw [hU]; omega
  have bside : shortcutStep^[33 + 11*j] (96 * X - 110) = 1162261467 * R + 526649723 := by
    rw [show 33 + 11*j = 6 + (4 + (11 * (j + 2) + 1)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hB1, hBprep, laps55 (j + 2) (48 * w) (by omega), hBmid,
      step55_4 (14348907 * U) (by omega), hBend]
    exact btail_0 R
  have hY0 : 9 * (96 * X - 110) - 1 = 524288 * (6912 * 2048^j * w) - 991 := by
    have h1 : 9 * (96 * X - 110) - 1 = 864 * X - 991 := by omega
    rw [h1]; congr 1; rw [hXpow]; ring
  have hY1 : 19683 * (6912 * 2048^j * w) - 37 = 2048^j * (136048896 * w) - 37 := by
    congr 1; ring
  have hYmid : 2187^j * (136048896 * w) - 37 = 256 * (531441 * U) - 37 := by
    congr 1; dsimp only [U]; ring
  have hYend : 243 * (531441 * U) - 34 = 8264970432 * R + 3745064693 := by
    rw [hU]; omega
  have hYpos : 1 ≤ 6912 * 2048^j * w :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ _ (by decide))) hw1
  have yside : shortcutStep^[33 + 11*j] (9 * (96 * X - 110) - 1) = 1162261467 * R + 526649723 := by
    rw [show 33 + 11*j = 6 + (8 + (11 * j + 19)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hY0, yhead _ hYpos, hY1, laps37 j (136048896 * w) (by omega), hYmid,
      step37_8 (531441 * U) (by omega), hYend]
    exact ytail_0 R
  rw [show 96 * 2^(22 + 11*j) * w = 96 * X by dsimp only [X]; ring, bside, yside]


/-! ### Residue class `m = 1` (`L = 23 + 11*j`, `c = 9`, `2^c = 512`, `U0 = 423`, clock `L + 14`) -/

private theorem btail_1 (R : ℕ) :
    shortcutStep^[9] (595077871104*R+491636600405) = 10460353203*R+8642049617 := by
  have h1 : shortcutStep (595077871104*R+491636600405) = 892616806656*R+737454900608 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (892616806656*R+737454900608) = 446308403328*R+368727450304 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (446308403328*R+368727450304) = 223154201664*R+184363725152 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (223154201664*R+184363725152) = 111577100832*R+92181862576 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (111577100832*R+92181862576) = 55788550416*R+46090931288 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (55788550416*R+46090931288) = 27894275208*R+23045465644 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (27894275208*R+23045465644) = 13947137604*R+11522732822 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (13947137604*R+11522732822) = 6973568802*R+5761366411 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (6973568802*R+5761366411) = 10460353203*R+8642049617 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem ytail_1 (R : ℕ) :
    shortcutStep^[9] (66119763456*R+54626288932) = 10460353203*R+8642049617 := by
  have h1 : shortcutStep (66119763456*R+54626288932) = 33059881728*R+27313144466 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (33059881728*R+27313144466) = 16529940864*R+13656572233 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (16529940864*R+13656572233) = 24794911296*R+20484858350 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (24794911296*R+20484858350) = 12397455648*R+10242429175 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (12397455648*R+10242429175) = 18596183472*R+15363643763 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (18596183472*R+15363643763) = 27894275208*R+23045465645 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (27894275208*R+23045465645) = 41841412812*R+34568198468 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (41841412812*R+34568198468) = 20920706406*R+17284099234 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (20920706406*R+17284099234) = 10460353203*R+8642049617 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Exact same-clock drift-zero fusion for `L = 23 + 11*j` (`L ≡ 1 mod 11`, `c = 9`). -/
theorem fusion_1 (j w : ℕ) (hw : 2187^j * w % 512 = 423) :
    shortcutStep^[37 + 11*j] (96 * 2^(23 + 11*j) * w - 110) =
      shortcutStep^[37 + 11*j] (9 * (96 * 2^(23 + 11*j) * w - 110) - 1) := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw
    · exact hpos
  let U := 2187^j * w
  let R := U / 512
  have hU : U = 512 * R + 423 := by dsimp only [U, R]; omega
  have hU1 : 1 ≤ U := by omega
  let X := 2^(23 + 11*j) * w
  have hXpow : X = 8388608 * 2048^j * w := by
    dsimp only [X]
    rw [pow_add, pow_mul, show (2 : ℕ)^11 = 2048 by norm_num]
    ring
  have hX2 : 2 ≤ X := by
    have hp : 1 ≤ 2048^j := Nat.one_le_pow _ _ (by decide)
    rw [hXpow, Nat.mul_assoc]
    have : 1 ≤ 2048^j * w := Nat.mul_pos hp hw1
    omega
  have hB1 : shortcutStep^[1] (96 * X - 110) = 48 * X - 55 := by
    simp only [Function.iterate_one, shortcutStep, Nat.even_iff]; split <;> omega
  have hBprep : 48 * X - 55 = 2048^(j + 2) * (96 * w) - 55 := by
    congr 1; rw [hXpow, pow_add, show (2048 : ℕ)^2 = 4194304 by norm_num]; ring
  have hBmid : 2187^(j + 2) * (96 * w) - 55 = 32 * (14348907 * U) - 55 := by
    congr 1; dsimp only [U]
    rw [pow_add, show (2187 : ℕ)^2 = 4782969 by norm_num]; ring
  have hBend : 81 * (14348907 * U) - 136 = 595077871104 * R + 491636600405 := by
    rw [hU]; omega
  have bside : shortcutStep^[37 + 11*j] (96 * X - 110) = 10460353203 * R + 8642049617 := by
    rw [show 37 + 11*j = 9 + (5 + (11 * (j + 2) + 1)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hB1, hBprep, laps55 (j + 2) (96 * w) (by omega), hBmid,
      step55_5 (14348907 * U) (by omega), hBend]
    exact btail_1 R
  have hY0 : 9 * (96 * X - 110) - 1 = 524288 * (13824 * 2048^j * w) - 991 := by
    have h1 : 9 * (96 * X - 110) - 1 = 864 * X - 991 := by omega
    rw [h1]; congr 1; rw [hXpow]; ring
  have hY1 : 19683 * (13824 * 2048^j * w) - 37 = 2048^j * (272097792 * w) - 37 := by
    congr 1; ring
  have hYmid : 2187^j * (272097792 * w) - 37 = 512 * (531441 * U) - 37 := by
    congr 1; dsimp only [U]; ring
  have hYend : 243 * (531441 * U) - 17 = 66119763456 * R + 54626288932 := by
    rw [hU]; omega
  have hYpos : 1 ≤ 13824 * 2048^j * w :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ _ (by decide))) hw1
  have yside : shortcutStep^[37 + 11*j] (9 * (96 * X - 110) - 1) = 10460353203 * R + 8642049617 := by
    rw [show 37 + 11*j = 9 + (9 + (11 * j + 19)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hY0, yhead _ hYpos, hY1, laps37 j (272097792 * w) (by omega), hYmid,
      step37_9 (531441 * U) (by omega), hYend]
    exact ytail_1 R
  rw [show 96 * 2^(23 + 11*j) * w = 96 * X by dsimp only [X]; ring, bside, yside]


/-! ### Residue class `m = 2` (`L = 24 + 11*j`, `c = 5`, `2^c = 32`, `U0 = 27`, clock `L + 10`) -/

private theorem btail_2 (R : ℕ) :
    shortcutStep^[5] (37192366944*R+31381059541) = 3486784401*R+2941974332 := by
  have h1 : shortcutStep (37192366944*R+31381059541) = 55788550416*R+47071589312 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (55788550416*R+47071589312) = 27894275208*R+23535794656 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (27894275208*R+23535794656) = 13947137604*R+11767897328 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (13947137604*R+11767897328) = 6973568802*R+5883948664 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (6973568802*R+5883948664) = 3486784401*R+2941974332 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5]

private theorem ytail_2 (R : ℕ) :
    shortcutStep^[5] (12397455648*R+10460353178) = 3486784401*R+2941974332 := by
  have h1 : shortcutStep (12397455648*R+10460353178) = 6198727824*R+5230176589 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (6198727824*R+5230176589) = 9298091736*R+7845264884 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (9298091736*R+7845264884) = 4649045868*R+3922632442 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (4649045868*R+3922632442) = 2324522934*R+1961316221 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (2324522934*R+1961316221) = 3486784401*R+2941974332 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5]

/-- Exact same-clock drift-zero fusion for `L = 24 + 11*j` (`L ≡ 2 mod 11`, `c = 5`). -/
theorem fusion_2 (j w : ℕ) (hw : 2187^j * w % 32 = 27) :
    shortcutStep^[34 + 11*j] (96 * 2^(24 + 11*j) * w - 110) =
      shortcutStep^[34 + 11*j] (9 * (96 * 2^(24 + 11*j) * w - 110) - 1) := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw
    · exact hpos
  let U := 2187^j * w
  let R := U / 32
  have hU : U = 32 * R + 27 := by dsimp only [U, R]; omega
  have hU1 : 1 ≤ U := by omega
  let X := 2^(24 + 11*j) * w
  have hXpow : X = 16777216 * 2048^j * w := by
    dsimp only [X]
    rw [pow_add, pow_mul, show (2 : ℕ)^11 = 2048 by norm_num]
    ring
  have hX2 : 2 ≤ X := by
    have hp : 1 ≤ 2048^j := Nat.one_le_pow _ _ (by decide)
    rw [hXpow, Nat.mul_assoc]
    have : 1 ≤ 2048^j * w := Nat.mul_pos hp hw1
    omega
  have hB1 : shortcutStep^[1] (96 * X - 110) = 48 * X - 55 := by
    simp only [Function.iterate_one, shortcutStep, Nat.even_iff]; split <;> omega
  have hBprep : 48 * X - 55 = 2048^(j + 2) * (192 * w) - 55 := by
    congr 1; rw [hXpow, pow_add, show (2048 : ℕ)^2 = 4194304 by norm_num]; ring
  have hBmid : 2187^(j + 2) * (192 * w) - 55 = 64 * (14348907 * U) - 55 := by
    congr 1; dsimp only [U]
    rw [pow_add, show (2187 : ℕ)^2 = 4782969 by norm_num]; ring
  have hBend : 81 * (14348907 * U) - 68 = 37192366944 * R + 31381059541 := by
    rw [hU]; omega
  have bside : shortcutStep^[34 + 11*j] (96 * X - 110) = 3486784401 * R + 2941974332 := by
    rw [show 34 + 11*j = 5 + (6 + (11 * (j + 2) + 1)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hB1, hBprep, laps55 (j + 2) (192 * w) (by omega), hBmid,
      step55_6 (14348907 * U) (by omega), hBend]
    exact btail_2 R
  have hY0 : 9 * (96 * X - 110) - 1 = 524288 * (27648 * 2048^j * w) - 991 := by
    have h1 : 9 * (96 * X - 110) - 1 = 864 * X - 991 := by omega
    rw [h1]; congr 1; rw [hXpow]; ring
  have hY1 : 19683 * (27648 * 2048^j * w) - 37 = 2048^j * (544195584 * w) - 37 := by
    congr 1; ring
  have hYmid : 2187^j * (544195584 * w) - 37 = 1024 * (531441 * U) - 37 := by
    congr 1; dsimp only [U]; ring
  have hYend : 729 * (531441 * U) - 25 = 12397455648 * R + 10460353178 := by
    rw [hU]; omega
  have hYpos : 1 ≤ 27648 * 2048^j * w :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ _ (by decide))) hw1
  have yside : shortcutStep^[34 + 11*j] (9 * (96 * X - 110) - 1) = 3486784401 * R + 2941974332 := by
    rw [show 34 + 11*j = 5 + (10 + (11 * j + 19)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hY0, yhead _ hYpos, hY1, laps37 j (544195584 * w) (by omega), hYmid,
      step37_10 (531441 * U) (by omega), hYend]
    exact ytail_2 R
  rw [show 96 * 2^(24 + 11*j) * w = 96 * X by dsimp only [X]; ring, bside, yside]


/-! ### Residue class `m = 3` (`L = 14 + 11*j`, `c = 6`, `2^c = 64`, `U0 = 31`, clock `L + 11`) -/

private theorem btail_3 (R : ℕ) :
    shortcutStep^[6] (34012224*R+16474637) = 4782969*R+2316746 := by
  have h1 : shortcutStep (34012224*R+16474637) = 51018336*R+24711956 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (51018336*R+24711956) = 25509168*R+12355978 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (25509168*R+12355978) = 12754584*R+6177989 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (12754584*R+6177989) = 19131876*R+9266984 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (19131876*R+9266984) = 9565938*R+4633492 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (9565938*R+4633492) = 4782969*R+2316746 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

private theorem ytail_3 (R : ℕ) :
    shortcutStep^[6] (34012224*R+16474634) = 4782969*R+2316746 := by
  have h1 : shortcutStep (34012224*R+16474634) = 17006112*R+8237317 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (17006112*R+8237317) = 25509168*R+12355976 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (25509168*R+12355976) = 12754584*R+6177988 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (12754584*R+6177988) = 6377292*R+3088994 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (6377292*R+3088994) = 3188646*R+1544497 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (3188646*R+1544497) = 4782969*R+2316746 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

/-- Exact same-clock drift-zero fusion for `L = 14 + 11*j` (`L ≡ 3 mod 11`, `c = 6`). -/
theorem fusion_3 (j w : ℕ) (hw : 2187^j * w % 64 = 31) :
    shortcutStep^[25 + 11*j] (96 * 2^(14 + 11*j) * w - 110) =
      shortcutStep^[25 + 11*j] (9 * (96 * 2^(14 + 11*j) * w - 110) - 1) := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw
    · exact hpos
  let U := 2187^j * w
  let R := U / 64
  have hU : U = 64 * R + 31 := by dsimp only [U, R]; omega
  have hU1 : 1 ≤ U := by omega
  let X := 2^(14 + 11*j) * w
  have hXpow : X = 16384 * 2048^j * w := by
    dsimp only [X]
    rw [pow_add, pow_mul, show (2 : ℕ)^11 = 2048 by norm_num]
    ring
  have hX2 : 2 ≤ X := by
    have hp : 1 ≤ 2048^j := Nat.one_le_pow _ _ (by decide)
    rw [hXpow, Nat.mul_assoc]
    have : 1 ≤ 2048^j * w := Nat.mul_pos hp hw1
    omega
  have hB1 : shortcutStep^[1] (96 * X - 110) = 48 * X - 55 := by
    simp only [Function.iterate_one, shortcutStep, Nat.even_iff]; split <;> omega
  have hBprep : 48 * X - 55 = 2048^(j + 1) * (384 * w) - 55 := by
    congr 1; rw [hXpow, pow_add, show (2048 : ℕ)^1 = 2048 by norm_num]; ring
  have hBmid : 2187^(j + 1) * (384 * w) - 55 = 128 * (6561 * U) - 55 := by
    congr 1; dsimp only [U]
    rw [pow_add, show (2187 : ℕ)^1 = 2187 by norm_num]; ring
  have hBend : 81 * (6561 * U) - 34 = 34012224 * R + 16474637 := by
    rw [hU]; omega
  have bside : shortcutStep^[25 + 11*j] (96 * X - 110) = 4782969 * R + 2316746 := by
    rw [show 25 + 11*j = 6 + (7 + (11 * (j + 1) + 1)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hB1, hBprep, laps55 (j + 1) (384 * w) (by omega), hBmid,
      step55_7 (6561 * U) (by omega), hBend]
    exact btail_3 R
  have hY0 : 9 * (96 * X - 110) - 1 = 524288 * (27 * 2048^j * w) - 991 := by
    have h1 : 9 * (96 * X - 110) - 1 = 864 * X - 991 := by omega
    rw [h1]; congr 1; rw [hXpow]; ring
  have hY1 : 19683 * (27 * 2048^j * w) - 37 = 2048^j * (531441 * w) - 37 := by
    congr 1; ring
  have hYmid : 2187^j * (531441 * w) - 37 = 1 * (531441 * U) - 37 := by
    congr 1; dsimp only [U]; ring
  have hYend : 1 * (531441 * U) - 37 = 34012224 * R + 16474634 := by
    rw [hU]; omega
  have hYpos : 1 ≤ 27 * 2048^j * w :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ _ (by decide))) hw1
  have yside : shortcutStep^[25 + 11*j] (9 * (96 * X - 110) - 1) = 4782969 * R + 2316746 := by
    rw [show 25 + 11*j = 6 + (0 + (11 * j + 19)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hY0, yhead _ hYpos, hY1, laps37 j (531441 * w) (by omega), hYmid,
      step37_0 (531441 * U), hYend]
    exact ytail_3 R
  rw [show 96 * 2^(14 + 11*j) * w = 96 * X by dsimp only [X]; ring, bside, yside]


/-! ### Residue class `m = 4` (`L = 15 + 11*j`, `c = 6`, `2^c = 64`, `U0 = 45`, clock `L + 11`) -/

private theorem btail_4 (R : ℕ) :
    shortcutStep^[6] (34012224*R+23914828) = 4782969*R+3363023 := by
  have h1 : shortcutStep (34012224*R+23914828) = 17006112*R+11957414 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (17006112*R+11957414) = 8503056*R+5978707 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (8503056*R+5978707) = 12754584*R+8968061 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (12754584*R+8968061) = 19131876*R+13452092 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (19131876*R+13452092) = 9565938*R+6726046 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (9565938*R+6726046) = 4782969*R+3363023 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

private theorem ytail_4 (R : ℕ) :
    shortcutStep^[6] (102036672*R+71744480) = 4782969*R+3363023 := by
  have h1 : shortcutStep (102036672*R+71744480) = 51018336*R+35872240 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (51018336*R+35872240) = 25509168*R+17936120 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (25509168*R+17936120) = 12754584*R+8968060 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (12754584*R+8968060) = 6377292*R+4484030 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (6377292*R+4484030) = 3188646*R+2242015 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (3188646*R+2242015) = 4782969*R+3363023 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

/-- Exact same-clock drift-zero fusion for `L = 15 + 11*j` (`L ≡ 4 mod 11`, `c = 6`). -/
theorem fusion_4 (j w : ℕ) (hw : 2187^j * w % 64 = 45) :
    shortcutStep^[26 + 11*j] (96 * 2^(15 + 11*j) * w - 110) =
      shortcutStep^[26 + 11*j] (9 * (96 * 2^(15 + 11*j) * w - 110) - 1) := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw
    · exact hpos
  let U := 2187^j * w
  let R := U / 64
  have hU : U = 64 * R + 45 := by dsimp only [U, R]; omega
  have hU1 : 1 ≤ U := by omega
  let X := 2^(15 + 11*j) * w
  have hXpow : X = 32768 * 2048^j * w := by
    dsimp only [X]
    rw [pow_add, pow_mul, show (2 : ℕ)^11 = 2048 by norm_num]
    ring
  have hX2 : 2 ≤ X := by
    have hp : 1 ≤ 2048^j := Nat.one_le_pow _ _ (by decide)
    rw [hXpow, Nat.mul_assoc]
    have : 1 ≤ 2048^j * w := Nat.mul_pos hp hw1
    omega
  have hB1 : shortcutStep^[1] (96 * X - 110) = 48 * X - 55 := by
    simp only [Function.iterate_one, shortcutStep, Nat.even_iff]; split <;> omega
  have hBprep : 48 * X - 55 = 2048^(j + 1) * (768 * w) - 55 := by
    congr 1; rw [hXpow, pow_add, show (2048 : ℕ)^1 = 2048 by norm_num]; ring
  have hBmid : 2187^(j + 1) * (768 * w) - 55 = 256 * (6561 * U) - 55 := by
    congr 1; dsimp only [U]
    rw [pow_add, show (2187 : ℕ)^1 = 2187 by norm_num]; ring
  have hBend : 81 * (6561 * U) - 17 = 34012224 * R + 23914828 := by
    rw [hU]; omega
  have bside : shortcutStep^[26 + 11*j] (96 * X - 110) = 4782969 * R + 3363023 := by
    rw [show 26 + 11*j = 6 + (8 + (11 * (j + 1) + 1)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hB1, hBprep, laps55 (j + 1) (768 * w) (by omega), hBmid,
      step55_8 (6561 * U) (by omega), hBend]
    exact btail_4 R
  have hY0 : 9 * (96 * X - 110) - 1 = 524288 * (54 * 2048^j * w) - 991 := by
    have h1 : 9 * (96 * X - 110) - 1 = 864 * X - 991 := by omega
    rw [h1]; congr 1; rw [hXpow]; ring
  have hY1 : 19683 * (54 * 2048^j * w) - 37 = 2048^j * (1062882 * w) - 37 := by
    congr 1; ring
  have hYmid : 2187^j * (1062882 * w) - 37 = 2 * (531441 * U) - 37 := by
    congr 1; dsimp only [U]; ring
  have hYend : 3 * (531441 * U) - 55 = 102036672 * R + 71744480 := by
    rw [hU]; omega
  have hYpos : 1 ≤ 54 * 2048^j * w :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ _ (by decide))) hw1
  have yside : shortcutStep^[26 + 11*j] (9 * (96 * X - 110) - 1) = 4782969 * R + 3363023 := by
    rw [show 26 + 11*j = 6 + (1 + (11 * j + 19)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hY0, yhead _ hYpos, hY1, laps37 j (1062882 * w) (by omega), hYmid,
      step37_1 (531441 * U) (by omega), hYend]
    exact ytail_4 R
  rw [show 96 * 2^(15 + 11*j) * w = 96 * X by dsimp only [X]; ring, bside, yside]


/-! ### Residue class `m = 5` (`L = 16 + 11*j`, `c = 9`, `2^c = 512`, `U0 = 287`, clock `L + 14`) -/

private theorem btail_5 (R : ℕ) :
    shortcutStep^[9] (816293376*R+457570676) = 43046721*R+24129704 := by
  have h1 : shortcutStep (816293376*R+457570676) = 408146688*R+228785338 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (408146688*R+228785338) = 204073344*R+114392669 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (204073344*R+114392669) = 306110016*R+171589004 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (306110016*R+171589004) = 153055008*R+85794502 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (153055008*R+85794502) = 76527504*R+42897251 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (76527504*R+42897251) = 114791256*R+64345877 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (114791256*R+64345877) = 172186884*R+96518816 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (172186884*R+96518816) = 86093442*R+48259408 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (86093442*R+48259408) = 43046721*R+24129704 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem ytail_5 (R : ℕ) :
    shortcutStep^[9] (2448880128*R+1372712021) = 43046721*R+24129704 := by
  have h1 : shortcutStep (2448880128*R+1372712021) = 3673320192*R+2059068032 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (3673320192*R+2059068032) = 1836660096*R+1029534016 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1836660096*R+1029534016) = 918330048*R+514767008 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (918330048*R+514767008) = 459165024*R+257383504 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (459165024*R+257383504) = 229582512*R+128691752 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (229582512*R+128691752) = 114791256*R+64345876 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (114791256*R+64345876) = 57395628*R+32172938 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (57395628*R+32172938) = 28697814*R+16086469 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (28697814*R+16086469) = 43046721*R+24129704 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Exact same-clock drift-zero fusion for `L = 16 + 11*j` (`L ≡ 5 mod 11`, `c = 9`). -/
theorem fusion_5 (j w : ℕ) (hw : 2187^j * w % 512 = 287) :
    shortcutStep^[30 + 11*j] (96 * 2^(16 + 11*j) * w - 110) =
      shortcutStep^[30 + 11*j] (9 * (96 * 2^(16 + 11*j) * w - 110) - 1) := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw
    · exact hpos
  let U := 2187^j * w
  let R := U / 512
  have hU : U = 512 * R + 287 := by dsimp only [U, R]; omega
  have hU1 : 1 ≤ U := by omega
  let X := 2^(16 + 11*j) * w
  have hXpow : X = 65536 * 2048^j * w := by
    dsimp only [X]
    rw [pow_add, pow_mul, show (2 : ℕ)^11 = 2048 by norm_num]
    ring
  have hX2 : 2 ≤ X := by
    have hp : 1 ≤ 2048^j := Nat.one_le_pow _ _ (by decide)
    rw [hXpow, Nat.mul_assoc]
    have : 1 ≤ 2048^j * w := Nat.mul_pos hp hw1
    omega
  have hB1 : shortcutStep^[1] (96 * X - 110) = 48 * X - 55 := by
    simp only [Function.iterate_one, shortcutStep, Nat.even_iff]; split <;> omega
  have hBprep : 48 * X - 55 = 2048^(j + 1) * (1536 * w) - 55 := by
    congr 1; rw [hXpow, pow_add, show (2048 : ℕ)^1 = 2048 by norm_num]; ring
  have hBmid : 2187^(j + 1) * (1536 * w) - 55 = 512 * (6561 * U) - 55 := by
    congr 1; dsimp only [U]
    rw [pow_add, show (2187 : ℕ)^1 = 2187 by norm_num]; ring
  have hBend : 243 * (6561 * U) - 25 = 816293376 * R + 457570676 := by
    rw [hU]; omega
  have bside : shortcutStep^[30 + 11*j] (96 * X - 110) = 43046721 * R + 24129704 := by
    rw [show 30 + 11*j = 9 + (9 + (11 * (j + 1) + 1)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hB1, hBprep, laps55 (j + 1) (1536 * w) (by omega), hBmid,
      step55_9 (6561 * U) (by omega), hBend]
    exact btail_5 R
  have hY0 : 9 * (96 * X - 110) - 1 = 524288 * (108 * 2048^j * w) - 991 := by
    have h1 : 9 * (96 * X - 110) - 1 = 864 * X - 991 := by omega
    rw [h1]; congr 1; rw [hXpow]; ring
  have hY1 : 19683 * (108 * 2048^j * w) - 37 = 2048^j * (2125764 * w) - 37 := by
    congr 1; ring
  have hYmid : 2187^j * (2125764 * w) - 37 = 4 * (531441 * U) - 37 := by
    congr 1; dsimp only [U]; ring
  have hYend : 9 * (531441 * U) - 82 = 2448880128 * R + 1372712021 := by
    rw [hU]; omega
  have hYpos : 1 ≤ 108 * 2048^j * w :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ _ (by decide))) hw1
  have yside : shortcutStep^[30 + 11*j] (9 * (96 * X - 110) - 1) = 43046721 * R + 24129704 := by
    rw [show 30 + 11*j = 9 + (2 + (11 * j + 19)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hY0, yhead _ hYpos, hY1, laps37 j (2125764 * w) (by omega), hYmid,
      step37_2 (531441 * U) (by omega), hYend]
    exact ytail_5 R
  rw [show 96 * 2^(16 + 11*j) * w = 96 * X by dsimp only [X]; ring, bside, yside]


/-! ### Residue class `m = 6` (`L = 17 + 11*j`, `c = 5`, `2^c = 32`, `U0 = 1`, clock `L + 10`) -/

private theorem btail_6 (R : ℕ) :
    shortcutStep^[5] (153055008*R+4782932) = 14348907*R+448400 := by
  have h1 : shortcutStep (153055008*R+4782932) = 76527504*R+2391466 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (76527504*R+2391466) = 38263752*R+1195733 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (38263752*R+1195733) = 57395628*R+1793600 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (57395628*R+1793600) = 28697814*R+896800 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (28697814*R+896800) = 14348907*R+448400 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5]

private theorem ytail_6 (R : ℕ) :
    shortcutStep^[5] (153055008*R+4782928) = 14348907*R+448400 := by
  have h1 : shortcutStep (153055008*R+4782928) = 76527504*R+2391464 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (76527504*R+2391464) = 38263752*R+1195732 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (38263752*R+1195732) = 19131876*R+597866 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (19131876*R+597866) = 9565938*R+298933 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (9565938*R+298933) = 14348907*R+448400 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5]

/-- Exact same-clock drift-zero fusion for `L = 17 + 11*j` (`L ≡ 6 mod 11`, `c = 5`). -/
theorem fusion_6 (j w : ℕ) (hw : 2187^j * w % 32 = 1) :
    shortcutStep^[27 + 11*j] (96 * 2^(17 + 11*j) * w - 110) =
      shortcutStep^[27 + 11*j] (9 * (96 * 2^(17 + 11*j) * w - 110) - 1) := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw
    · exact hpos
  let U := 2187^j * w
  let R := U / 32
  have hU : U = 32 * R + 1 := by dsimp only [U, R]; omega
  have hU1 : 1 ≤ U := by omega
  let X := 2^(17 + 11*j) * w
  have hXpow : X = 131072 * 2048^j * w := by
    dsimp only [X]
    rw [pow_add, pow_mul, show (2 : ℕ)^11 = 2048 by norm_num]
    ring
  have hX2 : 2 ≤ X := by
    have hp : 1 ≤ 2048^j := Nat.one_le_pow _ _ (by decide)
    rw [hXpow, Nat.mul_assoc]
    have : 1 ≤ 2048^j * w := Nat.mul_pos hp hw1
    omega
  have hB1 : shortcutStep^[1] (96 * X - 110) = 48 * X - 55 := by
    simp only [Function.iterate_one, shortcutStep, Nat.even_iff]; split <;> omega
  have hBprep : 48 * X - 55 = 2048^(j + 1) * (3072 * w) - 55 := by
    congr 1; rw [hXpow, pow_add, show (2048 : ℕ)^1 = 2048 by norm_num]; ring
  have hBmid : 2187^(j + 1) * (3072 * w) - 55 = 1024 * (6561 * U) - 55 := by
    congr 1; dsimp only [U]
    rw [pow_add, show (2187 : ℕ)^1 = 2187 by norm_num]; ring
  have hBend : 729 * (6561 * U) - 37 = 153055008 * R + 4782932 := by
    rw [hU]; omega
  have bside : shortcutStep^[27 + 11*j] (96 * X - 110) = 14348907 * R + 448400 := by
    rw [show 27 + 11*j = 5 + (10 + (11 * (j + 1) + 1)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hB1, hBprep, laps55 (j + 1) (3072 * w) (by omega), hBmid,
      step55_10 (6561 * U) (by omega), hBend]
    exact btail_6 R
  have hY0 : 9 * (96 * X - 110) - 1 = 524288 * (216 * 2048^j * w) - 991 := by
    have h1 : 9 * (96 * X - 110) - 1 = 864 * X - 991 := by omega
    rw [h1]; congr 1; rw [hXpow]; ring
  have hY1 : 19683 * (216 * 2048^j * w) - 37 = 2048^j * (4251528 * w) - 37 := by
    congr 1; ring
  have hYmid : 2187^j * (4251528 * w) - 37 = 8 * (531441 * U) - 37 := by
    congr 1; dsimp only [U]; ring
  have hYend : 9 * (531441 * U) - 41 = 153055008 * R + 4782928 := by
    rw [hU]; omega
  have hYpos : 1 ≤ 216 * 2048^j * w :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ _ (by decide))) hw1
  have yside : shortcutStep^[27 + 11*j] (9 * (96 * X - 110) - 1) = 14348907 * R + 448400 := by
    rw [show 27 + 11*j = 5 + (3 + (11 * j + 19)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hY0, yhead _ hYpos, hY1, laps37 j (4251528 * w) (by omega), hYmid,
      step37_3 (531441 * U) (by omega), hYend]
    exact ytail_6 R
  rw [show 96 * 2^(17 + 11*j) * w = 96 * X by dsimp only [X]; ring, bside, yside]


/-! ### Residue class `m = 7` (`L = 18 + 11*j`, `c = 7`, `2^c = 128`, `U0 = 51`, clock `L + 12`) -/

private theorem btail_7 (R : ℕ) :
    shortcutStep^[7] (1836660096*R+731794202) = 129140163*R+51454280 := by
  have h1 : shortcutStep (1836660096*R+731794202) = 918330048*R+365897101 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (918330048*R+365897101) = 1377495072*R+548845652 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1377495072*R+548845652) = 688747536*R+274422826 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (688747536*R+274422826) = 344373768*R+137211413 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (344373768*R+137211413) = 516560652*R+205817120 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (516560652*R+205817120) = 258280326*R+102908560 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (258280326*R+102908560) = 129140163*R+51454280 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

private theorem ytail_7 (R : ℕ) :
    shortcutStep^[7] (1836660096*R+731794196) = 129140163*R+51454280 := by
  have h1 : shortcutStep (1836660096*R+731794196) = 918330048*R+365897098 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (918330048*R+365897098) = 459165024*R+182948549 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (459165024*R+182948549) = 688747536*R+274422824 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (688747536*R+274422824) = 344373768*R+137211412 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (344373768*R+137211412) = 172186884*R+68605706 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (172186884*R+68605706) = 86093442*R+34302853 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (86093442*R+34302853) = 129140163*R+51454280 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

/-- Exact same-clock drift-zero fusion for `L = 18 + 11*j` (`L ≡ 7 mod 11`, `c = 7`). -/
theorem fusion_7 (j w : ℕ) (hw : 2187^j * w % 128 = 51) :
    shortcutStep^[30 + 11*j] (96 * 2^(18 + 11*j) * w - 110) =
      shortcutStep^[30 + 11*j] (9 * (96 * 2^(18 + 11*j) * w - 110) - 1) := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw
    · exact hpos
  let U := 2187^j * w
  let R := U / 128
  have hU : U = 128 * R + 51 := by dsimp only [U, R]; omega
  have hU1 : 1 ≤ U := by omega
  let X := 2^(18 + 11*j) * w
  have hXpow : X = 262144 * 2048^j * w := by
    dsimp only [X]
    rw [pow_add, pow_mul, show (2 : ℕ)^11 = 2048 by norm_num]
    ring
  have hX2 : 2 ≤ X := by
    have hp : 1 ≤ 2048^j := Nat.one_le_pow _ _ (by decide)
    rw [hXpow, Nat.mul_assoc]
    have : 1 ≤ 2048^j * w := Nat.mul_pos hp hw1
    omega
  have hB1 : shortcutStep^[1] (96 * X - 110) = 48 * X - 55 := by
    simp only [Function.iterate_one, shortcutStep, Nat.even_iff]; split <;> omega
  have hBprep : 48 * X - 55 = 2048^(j + 2) * (3 * w) - 55 := by
    congr 1; rw [hXpow, pow_add, show (2048 : ℕ)^2 = 4194304 by norm_num]; ring
  have hBmid : 2187^(j + 2) * (3 * w) - 55 = 1 * (14348907 * U) - 55 := by
    congr 1; dsimp only [U]
    rw [pow_add, show (2187 : ℕ)^2 = 4782969 by norm_num]; ring
  have hBend : 1 * (14348907 * U) - 55 = 1836660096 * R + 731794202 := by
    rw [hU]; omega
  have bside : shortcutStep^[30 + 11*j] (96 * X - 110) = 129140163 * R + 51454280 := by
    rw [show 30 + 11*j = 7 + (0 + (11 * (j + 2) + 1)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hB1, hBprep, laps55 (j + 2) (3 * w) (by omega), hBmid,
      step55_0 (14348907 * U), hBend]
    exact btail_7 R
  have hY0 : 9 * (96 * X - 110) - 1 = 524288 * (432 * 2048^j * w) - 991 := by
    have h1 : 9 * (96 * X - 110) - 1 = 864 * X - 991 := by omega
    rw [h1]; congr 1; rw [hXpow]; ring
  have hY1 : 19683 * (432 * 2048^j * w) - 37 = 2048^j * (8503056 * w) - 37 := by
    congr 1; ring
  have hYmid : 2187^j * (8503056 * w) - 37 = 16 * (531441 * U) - 37 := by
    congr 1; dsimp only [U]; ring
  have hYend : 27 * (531441 * U) - 61 = 1836660096 * R + 731794196 := by
    rw [hU]; omega
  have hYpos : 1 ≤ 432 * 2048^j * w :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ _ (by decide))) hw1
  have yside : shortcutStep^[30 + 11*j] (9 * (96 * X - 110) - 1) = 129140163 * R + 51454280 := by
    rw [show 30 + 11*j = 7 + (4 + (11 * j + 19)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hY0, yhead _ hYpos, hY1, laps37 j (8503056 * w) (by omega), hYmid,
      step37_4 (531441 * U) (by omega), hYend]
    exact ytail_7 R
  rw [show 96 * 2^(18 + 11*j) * w = 96 * X by dsimp only [X]; ring, bside, yside]


/-! ### Residue class `m = 8` (`L = 19 + 11*j`, `c = 7`, `2^c = 128`, `U0 = 3`, clock `L + 12`) -/

private theorem btail_8 (R : ℕ) :
    shortcutStep^[7] (5509980288*R+129140081) = 387420489*R+9080162 := by
  have h1 : shortcutStep (5509980288*R+129140081) = 8264970432*R+193710122 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (8264970432*R+193710122) = 4132485216*R+96855061 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (4132485216*R+96855061) = 6198727824*R+145282592 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (6198727824*R+145282592) = 3099363912*R+72641296 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3099363912*R+72641296) = 1549681956*R+36320648 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (1549681956*R+36320648) = 774840978*R+18160324 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (774840978*R+18160324) = 387420489*R+9080162 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

private theorem ytail_8 (R : ℕ) :
    shortcutStep^[7] (5509980288*R+129140072) = 387420489*R+9080162 := by
  have h1 : shortcutStep (5509980288*R+129140072) = 2754990144*R+64570036 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (2754990144*R+64570036) = 1377495072*R+32285018 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1377495072*R+32285018) = 688747536*R+16142509 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (688747536*R+16142509) = 1033121304*R+24213764 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1033121304*R+24213764) = 516560652*R+12106882 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (516560652*R+12106882) = 258280326*R+6053441 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (258280326*R+6053441) = 387420489*R+9080162 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

/-- Exact same-clock drift-zero fusion for `L = 19 + 11*j` (`L ≡ 8 mod 11`, `c = 7`). -/
theorem fusion_8 (j w : ℕ) (hw : 2187^j * w % 128 = 3) :
    shortcutStep^[31 + 11*j] (96 * 2^(19 + 11*j) * w - 110) =
      shortcutStep^[31 + 11*j] (9 * (96 * 2^(19 + 11*j) * w - 110) - 1) := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw
    · exact hpos
  let U := 2187^j * w
  let R := U / 128
  have hU : U = 128 * R + 3 := by dsimp only [U, R]; omega
  have hU1 : 1 ≤ U := by omega
  let X := 2^(19 + 11*j) * w
  have hXpow : X = 524288 * 2048^j * w := by
    dsimp only [X]
    rw [pow_add, pow_mul, show (2 : ℕ)^11 = 2048 by norm_num]
    ring
  have hX2 : 2 ≤ X := by
    have hp : 1 ≤ 2048^j := Nat.one_le_pow _ _ (by decide)
    rw [hXpow, Nat.mul_assoc]
    have : 1 ≤ 2048^j * w := Nat.mul_pos hp hw1
    omega
  have hB1 : shortcutStep^[1] (96 * X - 110) = 48 * X - 55 := by
    simp only [Function.iterate_one, shortcutStep, Nat.even_iff]; split <;> omega
  have hBprep : 48 * X - 55 = 2048^(j + 2) * (6 * w) - 55 := by
    congr 1; rw [hXpow, pow_add, show (2048 : ℕ)^2 = 4194304 by norm_num]; ring
  have hBmid : 2187^(j + 2) * (6 * w) - 55 = 2 * (14348907 * U) - 55 := by
    congr 1; dsimp only [U]
    rw [pow_add, show (2187 : ℕ)^2 = 4782969 by norm_num]; ring
  have hBend : 3 * (14348907 * U) - 82 = 5509980288 * R + 129140081 := by
    rw [hU]; omega
  have bside : shortcutStep^[31 + 11*j] (96 * X - 110) = 387420489 * R + 9080162 := by
    rw [show 31 + 11*j = 7 + (1 + (11 * (j + 2) + 1)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hB1, hBprep, laps55 (j + 2) (6 * w) (by omega), hBmid,
      step55_1 (14348907 * U) (by omega), hBend]
    exact btail_8 R
  have hY0 : 9 * (96 * X - 110) - 1 = 524288 * (864 * 2048^j * w) - 991 := by
    have h1 : 9 * (96 * X - 110) - 1 = 864 * X - 991 := by omega
    rw [h1]; congr 1; rw [hXpow]; ring
  have hY1 : 19683 * (864 * 2048^j * w) - 37 = 2048^j * (17006112 * w) - 37 := by
    congr 1; ring
  have hYmid : 2187^j * (17006112 * w) - 37 = 32 * (531441 * U) - 37 := by
    congr 1; dsimp only [U]; ring
  have hYend : 81 * (531441 * U) - 91 = 5509980288 * R + 129140072 := by
    rw [hU]; omega
  have hYpos : 1 ≤ 864 * 2048^j * w :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ _ (by decide))) hw1
  have yside : shortcutStep^[31 + 11*j] (9 * (96 * X - 110) - 1) = 387420489 * R + 9080162 := by
    rw [show 31 + 11*j = 7 + (5 + (11 * j + 19)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hY0, yhead _ hYpos, hY1, laps37 j (17006112 * w) (by omega), hYmid,
      step37_5 (531441 * U) (by omega), hYend]
    exact ytail_8 R
  rw [show 96 * 2^(19 + 11*j) * w = 96 * X by dsimp only [X]; ring, bside, yside]


/-! ### Residue class `m = 9` (`L = 20 + 11*j`, `c = 10`, `2^c = 1024`, `U0 = 895`, clock `L + 15`) -/

private theorem btail_9 (R : ℕ) :
    shortcutStep^[10] (44079842304*R+38526815254) = 3486784401*R+3047531285 := by
  have h1 : shortcutStep (44079842304*R+38526815254) = 22039921152*R+19263407627 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (22039921152*R+19263407627) = 33059881728*R+28895111441 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (33059881728*R+28895111441) = 49589822592*R+43342667162 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (49589822592*R+43342667162) = 24794911296*R+21671333581 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (24794911296*R+21671333581) = 37192366944*R+32507000372 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (37192366944*R+32507000372) = 18596183472*R+16253500186 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (18596183472*R+16253500186) = 9298091736*R+8126750093 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (9298091736*R+8126750093) = 13947137604*R+12190125140 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (13947137604*R+12190125140) = 6973568802*R+6095062570 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (6973568802*R+6095062570) = 3486784401*R+3047531285 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem ytail_9 (R : ℕ) :
    shortcutStep^[10] (132239526912*R+115580445749) = 3486784401*R+3047531285 := by
  have h1 : shortcutStep (132239526912*R+115580445749) = 198359290368*R+173370668624 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (198359290368*R+173370668624) = 99179645184*R+86685334312 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (99179645184*R+86685334312) = 49589822592*R+43342667156 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (49589822592*R+43342667156) = 24794911296*R+21671333578 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (24794911296*R+21671333578) = 12397455648*R+10835666789 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (12397455648*R+10835666789) = 18596183472*R+16253500184 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (18596183472*R+16253500184) = 9298091736*R+8126750092 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (9298091736*R+8126750092) = 4649045868*R+4063375046 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (4649045868*R+4063375046) = 2324522934*R+2031687523 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (2324522934*R+2031687523) = 3486784401*R+3047531285 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- Exact same-clock drift-zero fusion for `L = 20 + 11*j` (`L ≡ 9 mod 11`, `c = 10`). -/
theorem fusion_9 (j w : ℕ) (hw : 2187^j * w % 1024 = 895) :
    shortcutStep^[35 + 11*j] (96 * 2^(20 + 11*j) * w - 110) =
      shortcutStep^[35 + 11*j] (9 * (96 * 2^(20 + 11*j) * w - 110) - 1) := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw
    · exact hpos
  let U := 2187^j * w
  let R := U / 1024
  have hU : U = 1024 * R + 895 := by dsimp only [U, R]; omega
  have hU1 : 1 ≤ U := by omega
  let X := 2^(20 + 11*j) * w
  have hXpow : X = 1048576 * 2048^j * w := by
    dsimp only [X]
    rw [pow_add, pow_mul, show (2 : ℕ)^11 = 2048 by norm_num]
    ring
  have hX2 : 2 ≤ X := by
    have hp : 1 ≤ 2048^j := Nat.one_le_pow _ _ (by decide)
    rw [hXpow, Nat.mul_assoc]
    have : 1 ≤ 2048^j * w := Nat.mul_pos hp hw1
    omega
  have hB1 : shortcutStep^[1] (96 * X - 110) = 48 * X - 55 := by
    simp only [Function.iterate_one, shortcutStep, Nat.even_iff]; split <;> omega
  have hBprep : 48 * X - 55 = 2048^(j + 2) * (12 * w) - 55 := by
    congr 1; rw [hXpow, pow_add, show (2048 : ℕ)^2 = 4194304 by norm_num]; ring
  have hBmid : 2187^(j + 2) * (12 * w) - 55 = 4 * (14348907 * U) - 55 := by
    congr 1; dsimp only [U]
    rw [pow_add, show (2187 : ℕ)^2 = 4782969 by norm_num]; ring
  have hBend : 3 * (14348907 * U) - 41 = 44079842304 * R + 38526815254 := by
    rw [hU]; omega
  have bside : shortcutStep^[35 + 11*j] (96 * X - 110) = 3486784401 * R + 3047531285 := by
    rw [show 35 + 11*j = 10 + (2 + (11 * (j + 2) + 1)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hB1, hBprep, laps55 (j + 2) (12 * w) (by omega), hBmid,
      step55_2 (14348907 * U) (by omega), hBend]
    exact btail_9 R
  have hY0 : 9 * (96 * X - 110) - 1 = 524288 * (1728 * 2048^j * w) - 991 := by
    have h1 : 9 * (96 * X - 110) - 1 = 864 * X - 991 := by omega
    rw [h1]; congr 1; rw [hXpow]; ring
  have hY1 : 19683 * (1728 * 2048^j * w) - 37 = 2048^j * (34012224 * w) - 37 := by
    congr 1; ring
  have hYmid : 2187^j * (34012224 * w) - 37 = 64 * (531441 * U) - 37 := by
    congr 1; dsimp only [U]; ring
  have hYend : 243 * (531441 * U) - 136 = 132239526912 * R + 115580445749 := by
    rw [hU]; omega
  have hYpos : 1 ≤ 1728 * 2048^j * w :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ _ (by decide))) hw1
  have yside : shortcutStep^[35 + 11*j] (9 * (96 * X - 110) - 1) = 3486784401 * R + 3047531285 := by
    rw [show 35 + 11*j = 10 + (6 + (11 * j + 19)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hY0, yhead _ hYpos, hY1, laps37 j (34012224 * w) (by omega), hYmid,
      step37_6 (531441 * U) (by omega), hYend]
    exact ytail_9 R
  rw [show 96 * 2^(20 + 11*j) * w = 96 * X by dsimp only [X]; ring, bside, yside]


/-! ### Residue class `m = 10` (`L = 21 + 11*j`, `c = 9`, `2^c = 512`, `U0 = 323`, clock `L + 14`) -/

private theorem btail_10 (R : ℕ) :
    shortcutStep^[9] (66119763456*R+41712272588) = 3486784401*R+2199670625 := by
  have h1 : shortcutStep (66119763456*R+41712272588) = 33059881728*R+20856136294 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (33059881728*R+20856136294) = 16529940864*R+10428068147 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (16529940864*R+10428068147) = 24794911296*R+15642102221 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (24794911296*R+15642102221) = 37192366944*R+23463153332 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (37192366944*R+23463153332) = 18596183472*R+11731576666 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (18596183472*R+11731576666) = 9298091736*R+5865788333 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (9298091736*R+5865788333) = 13947137604*R+8798682500 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (13947137604*R+8798682500) = 6973568802*R+4399341250 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (6973568802*R+4399341250) = 3486784401*R+2199670625 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem ytail_10 (R : ℕ) :
    shortcutStep^[9] (66119763456*R+41712272581) = 3486784401*R+2199670625 := by
  have h1 : shortcutStep (66119763456*R+41712272581) = 99179645184*R+62568408872 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (99179645184*R+62568408872) = 49589822592*R+31284204436 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (49589822592*R+31284204436) = 24794911296*R+15642102218 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (24794911296*R+15642102218) = 12397455648*R+7821051109 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (12397455648*R+7821051109) = 18596183472*R+11731576664 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (18596183472*R+11731576664) = 9298091736*R+5865788332 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (9298091736*R+5865788332) = 4649045868*R+2932894166 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (4649045868*R+2932894166) = 2324522934*R+1466447083 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (2324522934*R+1466447083) = 3486784401*R+2199670625 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Exact same-clock drift-zero fusion for `L = 21 + 11*j` (`L ≡ 10 mod 11`, `c = 9`). -/
theorem fusion_10 (j w : ℕ) (hw : 2187^j * w % 512 = 323) :
    shortcutStep^[35 + 11*j] (96 * 2^(21 + 11*j) * w - 110) =
      shortcutStep^[35 + 11*j] (9 * (96 * 2^(21 + 11*j) * w - 110) - 1) := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw
    · exact hpos
  let U := 2187^j * w
  let R := U / 512
  have hU : U = 512 * R + 323 := by dsimp only [U, R]; omega
  have hU1 : 1 ≤ U := by omega
  let X := 2^(21 + 11*j) * w
  have hXpow : X = 2097152 * 2048^j * w := by
    dsimp only [X]
    rw [pow_add, pow_mul, show (2 : ℕ)^11 = 2048 by norm_num]
    ring
  have hX2 : 2 ≤ X := by
    have hp : 1 ≤ 2048^j := Nat.one_le_pow _ _ (by decide)
    rw [hXpow, Nat.mul_assoc]
    have : 1 ≤ 2048^j * w := Nat.mul_pos hp hw1
    omega
  have hB1 : shortcutStep^[1] (96 * X - 110) = 48 * X - 55 := by
    simp only [Function.iterate_one, shortcutStep, Nat.even_iff]; split <;> omega
  have hBprep : 48 * X - 55 = 2048^(j + 2) * (24 * w) - 55 := by
    congr 1; rw [hXpow, pow_add, show (2048 : ℕ)^2 = 4194304 by norm_num]; ring
  have hBmid : 2187^(j + 2) * (24 * w) - 55 = 8 * (14348907 * U) - 55 := by
    congr 1; dsimp only [U]
    rw [pow_add, show (2187 : ℕ)^2 = 4782969 by norm_num]; ring
  have hBend : 9 * (14348907 * U) - 61 = 66119763456 * R + 41712272588 := by
    rw [hU]; omega
  have bside : shortcutStep^[35 + 11*j] (96 * X - 110) = 3486784401 * R + 2199670625 := by
    rw [show 35 + 11*j = 9 + (3 + (11 * (j + 2) + 1)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hB1, hBprep, laps55 (j + 2) (24 * w) (by omega), hBmid,
      step55_3 (14348907 * U) (by omega), hBend]
    exact btail_10 R
  have hY0 : 9 * (96 * X - 110) - 1 = 524288 * (3456 * 2048^j * w) - 991 := by
    have h1 : 9 * (96 * X - 110) - 1 = 864 * X - 991 := by omega
    rw [h1]; congr 1; rw [hXpow]; ring
  have hY1 : 19683 * (3456 * 2048^j * w) - 37 = 2048^j * (68024448 * w) - 37 := by
    congr 1; ring
  have hYmid : 2187^j * (68024448 * w) - 37 = 128 * (531441 * U) - 37 := by
    congr 1; dsimp only [U]; ring
  have hYend : 243 * (531441 * U) - 68 = 66119763456 * R + 41712272581 := by
    rw [hU]; omega
  have hYpos : 1 ≤ 3456 * 2048^j * w :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ _ (by decide))) hw1
  have yside : shortcutStep^[35 + 11*j] (9 * (96 * X - 110) - 1) = 3486784401 * R + 2199670625 := by
    rw [show 35 + 11*j = 9 + (7 + (11 * j + 19)) by omega,
      iterate_add_apply, iterate_add_apply, iterate_add_apply,
      hY0, yhead _ hYpos, hY1, laps37 j (68024448 * w) (by omega), hYmid,
      step37_7 (531441 * U) (by omega), hYend]
    exact ytail_10 R
  rw [show 96 * 2^(21 + 11*j) * w = 96 * X by dsimp only [X]; ring, bside, yside]


private theorem inv_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n)
  | 0, _ => Iff.rfl
  | k + 1, n => by rw [iterate_succ_apply']; exact (inv_iter inv k n).trans (inv _)

private theorem agree_of_fusion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {k h L w : ℕ} (eq : 3*h + 2 = 2^L * w)
    (hf : shortcutStep^[k] (96 * 2^L * w - 110) = shortcutStep^[k] (9 * (96 * 2^L * w - 110) - 1)) :
    P (parent h) ↔ P (9 * parent h - 1) := by
  have hp : parent h = 96 * 2^L * w - 110 := by
    dsimp only [parent]
    have : 96 * (3*h + 2) = 96 * 2^L * w := by
      rw [Nat.mul_assoc]; exact congrArg (96 * ·) eq
    omega
  rw [hp, inv_iter inv k (96 * 2^L * w - 110), inv_iter inv k (9 * (96 * 2^L * w - 110) - 1), hf]

/-- One minimal same-clock drift-zero fusion family `(L0, mod, U0)`, written directly on `h`. -/
def Family (L0 mod U0 h : ℕ) : Prop :=
  ∃ j w, 2187^j * w % mod = U0 ∧ 3*h + 2 = 2^(L0 + 11*j) * w

/-- The 9 sibling minimal drift-zero fusion families (`c ∈ {6, 7, 9, 10}`, `m ∈ {0,1,3,4,5,7,8,9,10}`),
covering all 1,504 sibling cells of `n-582d507a5d` for every `L ≥ 14`. -/
def FusedSibling (h : ℕ) : Prop :=
  Family 22 64 29 h ∨
  Family 23 512 423 h ∨
  Family 14 64 31 h ∨
  Family 15 64 45 h ∨
  Family 16 512 287 h ∨
  Family 18 128 51 h ∨
  Family 19 128 3 h ∨
  Family 20 1024 895 h ∨
  Family 21 512 323 h

/-- All 11 minimal same-clock drift-zero fusion families (`c ∈ {5, 6, 7, 9, 10}`, all `m = L mod 11`). -/
def FusedMinimal (h : ℕ) : Prop :=
  Family 24 32 27 h ∨
  Family 17 32 1 h ∨
  FusedSibling h

theorem fusedSibling_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {h : ℕ} (hit : FusedSibling h) : Goal W P h := by
  intro _
  rcases hit with ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩
  · exact agree_of_fusion inv eq (fusion_0 j w hw)
  · exact agree_of_fusion inv eq (fusion_1 j w hw)
  · exact agree_of_fusion inv eq (fusion_3 j w hw)
  · exact agree_of_fusion inv eq (fusion_4 j w hw)
  · exact agree_of_fusion inv eq (fusion_5 j w hw)
  · exact agree_of_fusion inv eq (fusion_7 j w hw)
  · exact agree_of_fusion inv eq (fusion_8 j w hw)
  · exact agree_of_fusion inv eq (fusion_9 j w hw)
  · exact agree_of_fusion inv eq (fusion_10 j w hw)

theorem fusedMinimal_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {h : ℕ} (hit : FusedMinimal h) : Goal W P h := by
  rcases hit with ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | sib
  · intro _; exact agree_of_fusion inv eq (fusion_2 j w hw)
  · intro _; exact agree_of_fusion inv eq (fusion_6 j w hw)
  · exact fusedSibling_goal inv sib

/-- Every minimal fused caller lies in the even-`h` residue class `h ≡ 10 (mod 16)`
(the height-1 `Shield` callback; companion-five `h ≡ 7 (mod 8)` is untouched). -/
theorem fusedMinimal_mod16 {h : ℕ} (hit : FusedMinimal h) : h % 16 = 10 := by
  have ofFam : ∀ {L0 mod U0}, 4 ≤ L0 → Family L0 mod U0 h → h % 16 = 10 := by
    intro L0 mod U0 hL ⟨j, w, _, eq⟩
    have hdvd : 16 ∣ 2^(L0 + 11*j) := by
      rw [show (16 : ℕ) = 2^4 by norm_num]
      exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.mul_assoc] at eq
    omega
  dsimp only [FusedMinimal, FusedSibling] at hit
  rcases hit with f | f | f | f | f | f | f | f | f | f | f <;> exact ofFam (by decide) f

private theorem pow2187_mod32 (k : ℕ) : 2187^(8*k) % 32 = 1 := by
  rw [pow_mul, Nat.pow_mod, show 2187^8 % 32 = 1 by decide, one_pow]
  decide

private theorem lift_mod32 {r0 a j w target : ℕ} (hw : w % 96 = r0)
    (hcheck : (2187^a * r0) % 32 = target) :
    2187^(a + 8*j) * w % 32 = target := by
  have h1 : w % 32 = r0 % 32 := by omega
  calc 2187^(a + 8*j) * w % 32
      = (2187^a * 2187^(8*j) * w) % 32 := by rw [pow_add]
    _ = ((2187^a % 32) * (2187^(8*j) % 32) * (w % 32)) % 32 := by
        simp [Nat.mul_mod]
    _ = ((2187^a % 32) * 1 * (r0 % 32)) % 32 := by rw [pow2187_mod32, h1]
    _ = (2187^a * r0) % 32 := by simp [Nat.mul_mod]
    _ = target := hcheck

/-- All 16 clock-5 cells of `Row314DriftZeroCutAll.FusedAll` are strictly subsumed by
`FusedMinimal` (specifically the `m = 2` and `m = 6` families). -/
theorem fusedAll_subset_minimal {h : ℕ} (hit : Row314DriftZeroCutAll.FusedAll h) :
    FusedMinimal h := by
  dsimp only [Row314DriftZeroCutAll.FusedAll] at hit
  rcases hit with ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ |
    ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ |
    ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩ | ⟨j,w,hw,eq⟩
  · exact Or.inr (Or.inl ⟨0 + 8*j, w, lift_mod32 hw (by decide), by rw [show 17 + 11*(0 + 8*j) = 17 + 88*j by omega]; exact eq⟩)
  · exact Or.inl ⟨6 + 8*j, w, lift_mod32 hw (by decide), by rw [show 24 + 11*(6 + 8*j) = 90 + 88*j by omega]; exact eq⟩
  · exact Or.inr (Or.inl ⟨7 + 8*j, w, lift_mod32 hw (by decide), by rw [show 17 + 11*(7 + 8*j) = 94 + 88*j by omega]; exact eq⟩)
  · exact Or.inl ⟨7 + 8*j, w, lift_mod32 hw (by decide), by rw [show 24 + 11*(7 + 8*j) = 101 + 88*j by omega]; exact eq⟩
  · exact Or.inl ⟨0 + 8*j, w, lift_mod32 hw (by decide), by rw [show 24 + 11*(0 + 8*j) = 24 + 88*j by omega]; exact eq⟩
  · exact Or.inr (Or.inl ⟨1 + 8*j, w, lift_mod32 hw (by decide), by simpa [show 17 + 11*(1 + 8*j) = 28 + 88*j by omega] using eq⟩)
  · exact Or.inl ⟨1 + 8*j, w, lift_mod32 hw (by decide), by simpa [show 24 + 11*(1 + 8*j) = 35 + 88*j by omega] using eq⟩
  · exact Or.inr (Or.inl ⟨2 + 8*j, w, lift_mod32 hw (by decide), by simpa [show 17 + 11*(2 + 8*j) = 39 + 88*j by omega] using eq⟩)
  · exact Or.inl ⟨2 + 8*j, w, lift_mod32 hw (by decide), by simpa [show 24 + 11*(2 + 8*j) = 46 + 88*j by omega] using eq⟩
  · exact Or.inr (Or.inl ⟨3 + 8*j, w, lift_mod32 hw (by decide), by simpa [show 17 + 11*(3 + 8*j) = 50 + 88*j by omega] using eq⟩)
  · exact Or.inl ⟨3 + 8*j, w, lift_mod32 hw (by decide), by simpa [show 24 + 11*(3 + 8*j) = 57 + 88*j by omega] using eq⟩
  · exact Or.inr (Or.inl ⟨4 + 8*j, w, lift_mod32 hw (by decide), by simpa [show 17 + 11*(4 + 8*j) = 61 + 88*j by omega] using eq⟩)
  · exact Or.inl ⟨4 + 8*j, w, lift_mod32 hw (by decide), by simpa [show 24 + 11*(4 + 8*j) = 68 + 88*j by omega] using eq⟩
  · exact Or.inr (Or.inl ⟨5 + 8*j, w, lift_mod32 hw (by decide), by simpa [show 17 + 11*(5 + 8*j) = 72 + 88*j by omega] using eq⟩)
  · exact Or.inl ⟨5 + 8*j, w, lift_mod32 hw (by decide), by simpa [show 24 + 11*(5 + 8*j) = 79 + 88*j by omega] using eq⟩
  · exact Or.inr (Or.inl ⟨6 + 8*j, w, lift_mod32 hw (by decide), by simpa [show 17 + 11*(6 + 8*j) = 83 + 88*j by omega] using eq⟩)

/-- Rank-agnostic cutting lemma: any `Row314TariffBottom.Sparse` obligation may drop `FusedMinimal`. -/
theorem sparse_iff_cutMinimal {W : ℕ → ℕ} {F K Extra P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Sparse W F K Extra P ↔ Sparse W F K (fun h => Extra h ∨ FusedMinimal h) P := by
  constructor
  · intro sp h t s x p ne
    exact sp h t s x p (fun hE => ne (Or.inl hE))
  · intro sp h t s x p ne
    by_cases hit : FusedMinimal h
    · exact fusedMinimal_goal inv hit
    · exact sp h t s x p (fun hEF => hEF.elim ne hit)

private theorem reaches_inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- Narrowing `Row314ShieldFloor.open_steps_iff_remaining'` by all 11 minimal drift-zero fusion
families (`c ∈ {5, 6, 7, 9, 10}`). -/
theorem open_steps_iff_remaining'_cut {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Sparse (Row314ShieldFloor.weight' Row314MiddleFootprints.Allowed L)
        Shield Row314ShieldFloor.Kept' (fun h => Checked h ∨ FusedMinimal h) ReachesOne :=
  (Row314ShieldFloor.open_steps_iff_remaining' big).trans (sparse_iff_cutMinimal reaches_inv)

/-- Narrowing `Row314ShieldFloor.collatz_iff_remaining'` by all 11 minimal drift-zero fusion
families (`c ∈ {5, 6, 7, 9, 10}`). -/
theorem collatz_iff_remaining'_cut {L : ℕ} (big : 2^77 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
      Sparse (Row314ShieldFloor.joint L)
        Shield Row314ShieldFloor.Kept' (fun h => Checked h ∨ FusedMinimal h) ReachesOne :=
  (Row314ShieldFloor.collatz_iff_remaining' big).trans (sparse_iff_cutMinimal reaches_inv)

/-- Narrowing the strongest verified `ShieldFloor` suite (`Row314ShieldFloorCuts.open_steps_iff_suite`)
by all 11 minimal drift-zero fusion families (`c ∈ {5, 6, 7, 9, 10}`). -/
theorem open_steps_iff_suite_cut {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Sparse (Row314ShieldFloor.joint L)
        Shield Row314ShieldFloor.Kept'
        (fun h => Row314ShieldFloorCuts.Suite L h ∨ FusedMinimal h) ReachesOne :=
  (Row314ShieldFloorCuts.open_steps_iff_suite big).trans (sparse_iff_cutMinimal reaches_inv)

/-- The Middle-footprint obligation with all 11 minimal drift-zero fusion families removed
(strictly narrowing `Row314DriftZeroCutAll.CutAll`). -/
def CutMinimal (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬FusedMinimal h → Tight Shield Row314MiddleFootprints.Kept h → h%32768≠20871 →
    ¬Row314CompSixCuts.Six h → ¬Paid (Row314MiddleFootprints.weight L) h → ¬Checked h →
    Goal (Row314MiddleFootprints.weight L) P h

theorem cutAll_iff_cutMinimal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314DriftZeroCutAll.CutAll L P ↔ CutMinimal L P := by
  constructor
  · intro cut h nf t s x p c
    exact cut h (fun fa => nf (fusedAll_subset_minimal fa)) t s x p c
  · intro cut h _ t s x p c
    by_cases hit : FusedMinimal h
    · exact fusedMinimal_goal inv hit
    · exact cut h hit t s x p c

theorem open_steps_iff_cutMinimal {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ CutMinimal L ReachesOne :=
  (Row314DriftZeroCutAll.open_steps_iff_cutAll big).trans (cutAll_iff_cutMinimal reaches_inv L)

#print axioms fusedSibling_goal
#print axioms fusedMinimal_goal
#print axioms fusedMinimal_mod16
#print axioms fusedAll_subset_minimal
#print axioms open_steps_iff_remaining'_cut
#print axioms collatz_iff_remaining'_cut
#print axioms open_steps_iff_suite_cut
#print axioms open_steps_iff_cutMinimal

end CollatzConjecture.Row314DriftZeroSiblings
