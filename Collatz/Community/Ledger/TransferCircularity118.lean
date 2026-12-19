import Mathlib.Tactic

/-!
# The 118 → 145 transfer is an orbit equivalence (circularity identities)

`T` is the shortcut Collatz map (`n/2` on even `n`, `(3n+1)/2` on odd `n`).
With `C k = 288118 + 288000 k` and `D k = 512209 + 512000 k`:

* `T^[4] (D k) = C k` for every `k` (so `D k` reaches `C k`: the apparent
  transfer from the D-family to the C-family is the same orbit, not a payment);
* `T^[7] (9 D k - 1) = T^[3] (9 C k - 1)` for every `k` (the two `9x-1` lifts merge);
* the slopes are in ratio `16/9` (`9 * 512000 = 16 * 288000`) and the rate
  arithmetic `144000 < 383248` holds.

Standalone: only Mathlib.
-/

namespace Collatz.Community.Ledger.TransferCircularity118

/-- shortcut Collatz map -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- the C-family `288118 + 288000 k` -/
def C (k : ℕ) : ℕ := 288118 + 288000 * k

/-- the D-family `512209 + 512000 k` -/
def D (k : ℕ) : ℕ := 512209 + 512000 * k

theorem iter4_D (k : ℕ) : T^[4] (512209 + 512000*k) = 288118 + 288000*k := by
  have h0 : T (512209 + 512000*k) = 768314 + 768000*k := by
    unfold T; split_ifs with h <;> omega
  have h1 : T (768314 + 768000*k) = 384157 + 384000*k := by
    unfold T; split_ifs with h <;> omega
  have h2 : T (384157 + 384000*k) = 576236 + 576000*k := by
    unfold T; split_ifs with h <;> omega
  have h3 : T (576236 + 576000*k) = 288118 + 288000*k := by
    unfold T; split_ifs with h <;> omega
  change T (T (T (T (512209 + 512000*k)))) = _
  rw [h0, h1, h2, h3]

theorem iter7_nineD (k : ℕ) : T^[7] (4609880 + 4608000*k) = 972398 + 972000*k := by
  have h0 : T (4609880 + 4608000*k) = 2304940 + 2304000*k := by
    unfold T; split_ifs with h <;> omega
  have h1 : T (2304940 + 2304000*k) = 1152470 + 1152000*k := by
    unfold T; split_ifs with h <;> omega
  have h2 : T (1152470 + 1152000*k) = 576235 + 576000*k := by
    unfold T; split_ifs with h <;> omega
  have h3 : T (576235 + 576000*k) = 864353 + 864000*k := by
    unfold T; split_ifs with h <;> omega
  have h4 : T (864353 + 864000*k) = 1296530 + 1296000*k := by
    unfold T; split_ifs with h <;> omega
  have h5 : T (1296530 + 1296000*k) = 648265 + 648000*k := by
    unfold T; split_ifs with h <;> omega
  have h6 : T (648265 + 648000*k) = 972398 + 972000*k := by
    unfold T; split_ifs with h <;> omega
  change T (T (T (T (T (T (T (4609880 + 4608000*k))))))) = _
  rw [h0, h1, h2, h3, h4, h5, h6]

theorem iter3_nineC (k : ℕ) : T^[3] (2593061 + 2592000*k) = 972398 + 972000*k := by
  have h0 : T (2593061 + 2592000*k) = 3889592 + 3888000*k := by
    unfold T; split_ifs with h <;> omega
  have h1 : T (3889592 + 3888000*k) = 1944796 + 1944000*k := by
    unfold T; split_ifs with h <;> omega
  have h2 : T (1944796 + 1944000*k) = 972398 + 972000*k := by
    unfold T; split_ifs with h <;> omega
  change T (T (T (2593061 + 2592000*k))) = _
  rw [h0, h1, h2]

/-- every member of the D-family reaches the C-family member with the same index in four steps -/
theorem iter4_D_eq_C (k : ℕ) : T^[4] (D k) = C k := iter4_D k

/-- the `9x-1` lifts of `D k` and `C k` meet: seven steps from `9 D k - 1`, three from `9 C k - 1` -/
theorem iter7_nineD_eq_iter3_nineC (k : ℕ) : T^[7] (9 * D k - 1) = T^[3] (9 * C k - 1) := by
  have h1 : 9 * D k - 1 = 4609880 + 4608000*k := by unfold D; omega
  have h2 : 9 * C k - 1 = 2593061 + 2592000*k := by unfold C; omega
  rw [h1, h2, iter7_nineD, iter3_nineC]

/-- the common value of the merged lifts -/
theorem merge_value (k : ℕ) : T^[3] (9 * C k - 1) = 972398 + 972000*k := by
  have h2 : 9 * C k - 1 = 2593061 + 2592000*k := by unfold C; omega
  rw [h2, iter3_nineC]

/-- residues: `C k ≡ 288118`, `D k ≡ 512209` modulo their slopes -/
theorem C_mod (k : ℕ) : C k % 288000 = 118 := by unfold C; omega
theorem D_mod (k : ℕ) : D k % 512000 = 209 := by unfold D; omega

/-- slope ratio `16/9` -/
theorem slope_ratio : 9 * 512000 = 16 * 288000 := by norm_num

/-- rate arithmetic -/
theorem rate_lt : (144000 : ℕ) < 383248 := by norm_num

/-- all identities together -/
theorem transfer_circularity :
    (∀ k, T^[4] (D k) = C k) ∧ (∀ k, T^[7] (9 * D k - 1) = T^[3] (9 * C k - 1)) ∧
    9 * 512000 = 16 * 288000 ∧ (144000 : ℕ) < 383248 :=
  ⟨iter4_D_eq_C, iter7_nineD_eq_iter3_nineC, slope_ratio, rate_lt⟩

end Collatz.Community.Ledger.TransferCircularity118
