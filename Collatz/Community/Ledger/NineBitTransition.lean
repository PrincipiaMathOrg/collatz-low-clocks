import Mathlib

/-!
# Nine-bit transition count (n-2dbbad1716, n-f89c4aec0d)

`T` is the shortcut step, `oddCount k n` counts odd values among `n, T n, …, T^[k-1] n`, and
`good n` means at least six odd values among the first nine (`G`, 130 residues mod 512).

* `iter_add_pow`: `T^[k] (n + 2^k m) = T^[k] n + 3^(oddCount k n) m`, and `oddCount k` is unchanged.
* `good_mod`: `good n ↔ good (n % 512)`; `card_good`: `|G| = 130`.
* `transition`: for every `e < 128` (so `u = 3^e % 512` runs over all residues `1, 3 mod 8`) and every
  `v < 512`, at least 11 residues `q ∈ G` have `(v + u q) % 512 ∈ G`; `tight`: equality at `(83, 347)`.

The finite check runs on a base-1024 packed convolution (`packed_eq`, `P_digit` link it to the
literal count), so the kernel does about 10^5 big-number operations.
-/

namespace CollatzConjecture.NineBitTransition

/-- Shortcut Collatz step. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd values among `n, T n, …, T^[k-1] n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + oddCount k (T n)

/-- At least six odd values among the first nine shortcut trajectory values. -/
def good (n : ℕ) : Prop := 6 ≤ oddCount 9 n

instance : DecidablePred good := fun n => inferInstanceAs (Decidable (6 ≤ oddCount 9 n))

theorem T_add (n m : ℕ) : T (n + 2 * m) = T n + 3 ^ (n % 2) * m := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h2 : (n + 2 * m) % 2 = 0 := by omega
    simp only [h2, h, ↓reduceIte, pow_zero]; omega
  · have h2 : (n + 2 * m) % 2 = 1 := by omega
    simp only [h2, h, one_ne_zero, ↓reduceIte, pow_one]; omega

theorem iter_add_pow : ∀ k n m, T^[k] (n + 2 ^ k * m) = T^[k] n + 3 ^ oddCount k n * m ∧
    oddCount k (n + 2 ^ k * m) = oddCount k n
  | 0, n, m => by simp [oddCount]
  | k + 1, n, m => by
    have h1 : n + 2 ^ (k + 1) * m = n + 2 * (2 ^ k * m) := by ring
    have hp : (n + 2 ^ (k + 1) * m) % 2 = n % 2 := by rw [h1]; omega
    have hT : T (n + 2 ^ (k + 1) * m) = T n + 2 ^ k * (3 ^ (n % 2) * m) := by
      rw [h1, T_add]; ring
    obtain ⟨ih1, ih2⟩ := iter_add_pow k (T n) (3 ^ (n % 2) * m)
    refine ⟨?_, ?_⟩
    · simp only [Function.iterate_succ_apply, oddCount]
      rw [hT, ih1, pow_add]; ring
    · simp only [oddCount]; rw [hp, hT, ih2]

theorem good_add (n m : ℕ) : good (n + 2 ^ 9 * m) ↔ good n := by
  unfold good; rw [(iter_add_pow 9 n m).2]

theorem good_mod (n : ℕ) : good n ↔ good (n % 512) := by
  conv_lhs => rw [← Nat.mod_add_div n 512, show (512 : ℕ) = 2 ^ 9 by norm_num]
  exact good_add _ _

theorem card_good : ((Finset.range 512).filter good).card = 130 := by decide +kernel

/-- Base-1024 packing of `f 0, …, f (n-1)`. -/
def P (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, f k * 1024 ^ k

theorem P_add (f : ℕ → ℕ) (n m : ℕ) :
    P f (n + m) = P f n + 1024 ^ n * P (fun k => f (n + k)) m := by
  unfold P; rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring

theorem P_lt {f : ℕ → ℕ} : ∀ n, (∀ k < n, f k < 1024) → P f n < 1024 ^ n
  | 0, _ => by simp [P]
  | n + 1, h => by
    have ih := P_lt n fun k hk => h k (by omega)
    have hm := Nat.mul_le_mul_right (1024 ^ n) (show f n ≤ 1023 by have := h n (by omega); omega)
    have e : P f (n + 1) = P f n + f n * 1024 ^ n := by unfold P; rw [Finset.sum_range_succ]
    rw [e, pow_succ]; omega

theorem P_digit {f : ℕ → ℕ} {n v : ℕ} (h : ∀ k < n, f k < 1024) (hv : v < n) :
    P f n / 1024 ^ v % 1024 = f v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = v + (1 + m) := ⟨n - v - 1, by omega⟩
  rw [P_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (P_lt v fun k hk =>
    h k (by omega)), zero_add, P_add, pow_one, Nat.add_mul_mod_self_left]
  simpa [P] using h v (by omega)

/-- Indicator of `good (k % 512)`. -/
def ind (k : ℕ) : ℕ := if good (k % 512) then 1 else 0

theorem ind_lt (k : ℕ) : ind k < 1024 := by unfold ind; split <;> norm_num

/-- Two periods of the packed indicator. -/
def G2 : ℕ := P ind 1024

/-- Packed window of `G2` starting at slot `s`. -/
def R (s : ℕ) : ℕ := G2 / 1024 ^ s % 1024 ^ 512

theorem R_mod (s : ℕ) : R (s % 512) = P (fun k => ind (s % 512 + k)) 512 := by
  have hs := Nat.mod_lt s (show 512 > 0 by norm_num)
  have e : (1024 : ℕ) = s % 512 + (512 + (512 - s % 512)) := by omega
  have e2 : P ind 1024 = P ind (s % 512 + (512 + (512 - s % 512))) := by rw [← e]
  unfold R G2
  rw [e2, P_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (P_lt _ fun k _ =>
    ind_lt k), zero_add, P_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (P_lt _ fun k _ =>
    ind_lt _)]

/-- Literal transition count for multiplier `u` and shift `v`. -/
def cnt (u v : ℕ) : ℕ := ∑ q ∈ Finset.range 512, ind q * ind (u * q % 512 + v)

/-- Packed transition counts for multiplier `u` (slot `v` is `cnt u v`). -/
def packed (u : ℕ) : ℕ := ∑ q ∈ Finset.range 512, ind q * R (u * q % 512)

theorem packed_eq (u : ℕ) : packed u = P (cnt u) 512 := by
  unfold packed cnt
  simp_rw [R_mod, P, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun q _ => by ring

theorem cnt_lt (u v : ℕ) : cnt u v < 1024 := by
  have : cnt u v ≤ ∑ q ∈ Finset.range 512, 1 := Finset.sum_le_sum fun q _ => by
    unfold ind; split_ifs <;> norm_num
  simp at this; omega

theorem cnt_eq (u v : ℕ) :
    cnt u v = ((Finset.range 512).filter fun q => good q ∧ good ((v + u * q) % 512)).card := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' : q % 512 = q := Nat.mod_eq_of_lt (Finset.mem_range.1 hq)
  have h2 : (u * q % 512 + v) % 512 = (v + u * q) % 512 := by omega
  unfold ind; rw [hq', h2]; split_ifs <;> simp_all

theorem check : ∀ e < 128, ∀ v < 512, 11 ≤ packed (3 ^ e % 512) / 1024 ^ v % 1024 := by
  decide +kernel

/-- The transition property: at least 11 good `q` with `(v + u q) % 512` good, `u = 3^e % 512`. -/
theorem transition {e v : ℕ} (he : e < 128) (hv : v < 512) :
    11 ≤ ((Finset.range 512).filter fun q => good q ∧ good ((v + 3 ^ e % 512 * q) % 512)).card := by
  rw [← cnt_eq, ← P_digit (f := cnt (3 ^ e % 512)) (fun k _ => cnt_lt _ k) hv, ← packed_eq]
  exact check e he v hv

theorem tight :
    ((Finset.range 512).filter fun q => good q ∧ good ((347 + 83 * q) % 512)).card = 11 := by
  decide +kernel

end CollatzConjecture.NineBitTransition
