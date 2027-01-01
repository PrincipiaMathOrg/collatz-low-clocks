import Mathlib
import Collatz.Community.Ledger.AlignedBlockAffineNonmeet

/-!
# Aligned blocks: the designated source survives through its bit length

Support for lean-744b471e5917 (n-b7df0be760, survival of `N`). With `T = shortcutStep` and
`o_i = shortcutOddCount i N`:

* `oc_window`: `o_a ≤ o_(a+d) ≤ o_a + d`.
* `survive`: suppose the prefix through `f` is protected (`2^i ≤ 3^(o_i)` for `i ≤ f`, that is,
  every prefix slope is at least `W`), the next `r` steps are all odd
  (`o_(f+r) = o_f + r`) and `2^k ≤ 3^r`. Then `N ≤ T^i N` for every `i ≤ f + k`, whatever
  the suffix after the odd run.
* `oc_residue` and `survive_class`: the hypotheses depend only on `N mod 2^(f+r)`, so one
  check on the base residue covers the whole progression `j = z + 2^r t`.
* `survive_size`: with `N < 2^L` and `L ≤ f + k`, survival holds through `Nat.size N`.
* `two_pow_950_le`: `2^950 ≤ 3^600`, the case `r = 600`, `k = 950`.

The base-residue checks for the 73 rays (prefix protection through `f`, the `r = 600` odd
run and `N < 2^(f+k-4)`) are instance data and remain hypotheses.
-/

namespace CollatzConjecture.AlignedBlockSourceSurvival
open Function

theorem oc_window (N a : ℕ) : ∀ d, shortcutOddCount a N ≤ shortcutOddCount (a + d) N ∧
    shortcutOddCount (a + d) N ≤ shortcutOddCount a N + d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, shortcutOddCount_succ_last]
    have : shortcutStep^[a + d] N % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega

/-- **Survival** from a protected prefix, an odd run of length `r` and `2^k ≤ 3^r`. -/
theorem survive {N f r k : ℕ} (pre : ∀ i ≤ f, 2 ^ i ≤ 3 ^ shortcutOddCount i N)
    (run : shortcutOddCount (f + r) N = shortcutOddCount f N + r) (hk : 2 ^ k ≤ 3 ^ r) :
    ∀ i ≤ f + k, N ≤ shortcutStep^[i] N := by
  intro i hi
  have key : 2 ^ i ≤ 3 ^ shortcutOddCount i N := by
    by_cases hif : i ≤ f
    · exact pre i hif
    · obtain ⟨d, rfl⟩ : ∃ d, i = f + d := ⟨i - f, by omega⟩
      have hf := pre f le_rfl
      have hlow : shortcutOddCount f N + min d r ≤ shortcutOddCount (f + d) N := by
        rcases le_total d r with hdr | hdr
        · obtain ⟨_, h2⟩ := oc_window N (f + d) (r - d)
          rw [show f + d + (r - d) = f + r by omega, run] at h2
          rw [min_eq_left hdr]; omega
        · obtain ⟨h1, _⟩ := oc_window N (f + r) (d - r)
          rw [show f + r + (d - r) = f + d by omega, run] at h1
          rw [min_eq_right hdr]; omega
      have h3 : 2 ^ d ≤ 3 ^ min d r := by
        rcases le_total d r with hdr | hdr
        · rw [min_eq_left hdr]; exact Nat.pow_le_pow_left (by norm_num) d
        · rw [min_eq_right hdr]
          exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hk
      calc 2 ^ (f + d) = 2 ^ f * 2 ^ d := pow_add _ _ _
        _ ≤ 3 ^ shortcutOddCount f N * 3 ^ min d r := Nat.mul_le_mul hf h3
        _ = 3 ^ (shortcutOddCount f N + min d r) := (pow_add _ _ _).symm
        _ ≤ 3 ^ shortcutOddCount (f + d) N := Nat.pow_le_pow_right (by norm_num) hlow
  obtain ⟨h1, _⟩ := AlignedBlockNonmeet.iterate_window i N
  have h2 : 2 ^ i * N ≤ 2 ^ i * shortcutStep^[i] N :=
    le_trans (Nat.mul_le_mul_right N key) h1
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-- The odd counts through `L` depend only on the residue mod `2^L`. -/
theorem oc_residue {L i : ℕ} (N M : ℕ) (hi : i ≤ L) (h : N % 2 ^ L = M % 2 ^ L) :
    shortcutOddCount i N = shortcutOddCount i M := by
  have hd : 2 ^ i ∣ 2 ^ L := pow_dvd_pow 2 hi
  rw [← shortcutOddCount_mod_pow i N, ← shortcutOddCount_mod_pow i M,
    ← Nat.mod_mod_of_dvd N hd, ← Nat.mod_mod_of_dvd M hd, h]

/-- **Whole progression.** One check on the base residue `b` covers every `N ≡ b mod 2^(f+r)`. -/
theorem survive_class {b N f r k : ℕ} (pre : ∀ i ≤ f, 2 ^ i ≤ 3 ^ shortcutOddCount i b)
    (run : shortcutOddCount (f + r) b = shortcutOddCount f b + r) (hk : 2 ^ k ≤ 3 ^ r)
    (hN : N % 2 ^ (f + r) = b % 2 ^ (f + r)) :
    ∀ i ≤ f + k, N ≤ shortcutStep^[i] N := by
  refine survive (fun i hi => ?_) ?_ hk
  · rw [oc_residue N b (by omega) hN]; exact pre i hi
  · rw [oc_residue N b le_rfl hN, oc_residue N b (by omega) hN]; exact run

/-- Survival through the bit length when `N < 2^L` and `L ≤ f + k`. -/
theorem survive_size {N L f k : ℕ} (hN : N < 2 ^ L) (hL : L ≤ f + k)
    (surv : ∀ i ≤ f + k, N ≤ shortcutStep^[i] N) :
    ∀ i ≤ Nat.size N, N ≤ shortcutStep^[i] N := by
  have hs : Nat.size N ≤ L := Nat.size_le.mpr hN
  intro i hi
  exact surv i (by omega)

set_option exponentiation.threshold 1000 in
theorem two_pow_950_le : 2 ^ 950 ≤ 3 ^ 600 := by norm_num

end CollatzConjecture.AlignedBlockSourceSurvival
