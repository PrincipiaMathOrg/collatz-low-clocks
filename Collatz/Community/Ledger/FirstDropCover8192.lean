import Mathlib

/-!
# The 8192-residue first-drop cover (n-8550506bd7, part lean-02a6bd1768a6)

`DropAt j x`: along the shortcut parity word of `x`, the ratio `A_i/D_i` with
`A_i = 14534·3^(oddCount i x)`, `D_i = 4096·2^i` is `> 17/10` for every `i < j` and `≤ 99/100`
at `i = j` (multiplicative factors only, as in the note's enumeration).

* `dropAt_mod`: for `j ≤ 13`, `DropAt j n ↔ DropAt j (n % 8192)` (the word is fixed by 13 bits).
* `cover_all`: every `a < 8192` has `1 ≤ q ≤ 454` with `DropAt 13 ((a + 7121 q) % 8192)`.
* `first_drop_cover`: the note's certificate: `1 ≤ q ≤ 454`, `j ≤ 13`, `j > Nat.size (9 (q+1))`.
* `actual_drop`: for every `W₀` and every `β ≡ 7121 mod 8192` some `1 ≤ q ≤ 454` has
  `DropAt 13 (W₀ + β q)` and `Nat.size (9 (q+1)) < 13`.

Only depth 13 can pass the size test (`Nat.size (9 (q+1)) ≥ 5`); 143 residues drop there.
The kernel checks the cover as a base-1024 packed convolution (`cover_eq`, `P_digit`).
-/

namespace CollatzConjecture.FirstDropCover8192

/-- Shortcut Collatz step. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd values among `n, T n, …, T^[k-1] n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + oddCount k (T n)

/-- Ratio `> 17/10` before step `j` and `≤ 99/100` after it. -/
def DropAt (j x : ℕ) : Prop :=
  (∀ i < j, 17 * (4096 * 2 ^ i) < 10 * (14534 * 3 ^ oddCount i x)) ∧
    100 * (14534 * 3 ^ oddCount j x) ≤ 99 * (4096 * 2 ^ j)

instance (j x : ℕ) : Decidable (DropAt j x) := by unfold DropAt; infer_instance

theorem T_add (n m : ℕ) : T (n + 2 * m) = T n + 3 ^ (n % 2) * m := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h2 : (n + 2 * m) % 2 = 0 := by omega
    simp only [h2, h, ↓reduceIte, pow_zero]; omega
  · have h2 : (n + 2 * m) % 2 = 1 := by omega
    simp only [h2, h, one_ne_zero, ↓reduceIte, pow_one]; omega

theorem oddCount_add : ∀ k n m, oddCount k (n + 2 ^ k * m) = oddCount k n
  | 0, _, _ => rfl
  | k + 1, n, m => by
    have h1 : n + 2 ^ (k + 1) * m = n + 2 * (2 ^ k * m) := by ring
    have hT : T (n + 2 ^ (k + 1) * m) = T n + 2 ^ k * (3 ^ (n % 2) * m) := by
      rw [h1, T_add]; ring
    simp only [oddCount]
    rw [hT, oddCount_add k, h1]; omega

theorem oddCount_mod {i : ℕ} (n : ℕ) (hi : i ≤ 13) : oddCount i n = oddCount i (n % 8192) := by
  have e : n % 8192 + 2 ^ i * (2 ^ (13 - i) * (n / 8192)) = n := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]; norm_num; omega
  conv_lhs => rw [← e]
  exact oddCount_add _ _ _

theorem dropAt_mod {j : ℕ} (n : ℕ) (hj : j ≤ 13) : DropAt j n ↔ DropAt j (n % 8192) := by
  unfold DropAt
  rw [oddCount_mod n hj]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun i hi => ?_, h2⟩
  · rw [← oddCount_mod n (by omega : i ≤ 13)]; exact h1 i hi
  · rw [oddCount_mod n (by omega : i ≤ 13)]; exact h1 i hi

/-- Base-1024 packing. -/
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

/-- Indicator of a depth-13 drop at `k % 8192`. -/
def ind (k : ℕ) : ℕ := if DropAt 13 (k % 8192) then 1 else 0

/-- One period of the packed indicator. -/
def M : ℕ := P ind 8192

/-- Two periods. -/
def G2 : ℕ := M + 1024 ^ 8192 * M

theorem G2_eq : G2 = P ind (8192 + 8192) := by
  have hper : P (fun k => ind (8192 + k)) 8192 = P ind 8192 :=
    Finset.sum_congr rfl fun k _ => by simp only [ind, Nat.add_mod_left]
  unfold G2 M
  rw [P_add ind 8192 8192, hper]

/-- Packed window of `G2` starting at slot `s`. -/
def R (s : ℕ) : ℕ := G2 / 1024 ^ s % 1024 ^ 8192

theorem ind_lt (k : ℕ) : ind k < 1024 := by unfold ind; split <;> norm_num

theorem R_mod (s : ℕ) : R (s % 8192) = P (fun k => ind (s % 8192 + k)) 8192 := by
  have hs := Nat.mod_lt s (show 8192 > 0 by norm_num)
  have e2 : P ind (8192 + 8192) = P ind (s % 8192 + (8192 + (8192 - s % 8192))) := by
    congr 1; omega
  unfold R
  rw [G2_eq, e2, P_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (P_lt _ fun k _ =>
    ind_lt k), zero_add, P_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (P_lt _ fun k _ =>
    ind_lt _)]

/-- Number of `q ∈ [1, 454]` with a depth-13 drop at `(a + 7121 q) % 8192`. -/
def cnt (a : ℕ) : ℕ := ∑ q ∈ Finset.range 454, ind (7121 * (q + 1) % 8192 + a)

/-- Packed counts. -/
def cover : ℕ := ∑ q ∈ Finset.range 454, R (7121 * (q + 1) % 8192)

theorem cover_eq : cover = P cnt 8192 := by
  unfold cover cnt
  simp_rw [R_mod, P, Finset.sum_mul]
  exact Finset.sum_comm

theorem cnt_lt (a : ℕ) : cnt a < 1024 := by
  have : cnt a ≤ ∑ q ∈ Finset.range 454, 1 := Finset.sum_le_sum fun q _ => by
    unfold ind; split_ifs <;> norm_num
  simp at this; omega

theorem check : ∀ h < 64, ∀ l < 128, 1 ≤ cover / 1024 ^ (128 * h + l) % 1024 := by
  decide +kernel

theorem cover_all (a : ℕ) (ha : a < 8192) :
    ∃ q, 1 ≤ q ∧ q ≤ 454 ∧ DropAt 13 ((a + 7121 * q) % 8192) := by
  have h1 : 1 ≤ cnt a := by
    rw [← P_digit (f := cnt) (fun k _ => cnt_lt k) ha, ← cover_eq]
    have := check (a / 128) (by omega) (a % 128) (by omega)
    rwa [Nat.div_add_mod] at this
  unfold cnt at h1
  obtain ⟨q, hq, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ q ∈ Finset.range 454, ind (7121 * (q + 1) % 8192 + a) ≠ 0)
  refine ⟨q + 1, by omega, by simp at hq; omega, ?_⟩
  unfold ind at hpos
  split_ifs at hpos with h
  · rwa [show (7121 * (q + 1) % 8192 + a) % 8192 = (a + 7121 * (q + 1)) % 8192 by omega] at h
  · exact absurd rfl hpos

theorem size_le_twelve {q : ℕ} (hq : q ≤ 454) : (9 * (q + 1)).size ≤ 12 :=
  Nat.size_le.2 (by norm_num; omega)

/-- The note's finite certificate. -/
theorem first_drop_cover (a : ℕ) (ha : a < 8192) : ∃ q j, 1 ≤ q ∧ q ≤ 454 ∧ 1 ≤ j ∧ j ≤ 13 ∧
    (9 * (q + 1)).size < j ∧ DropAt j ((a + 7121 * q) % 8192) := by
  obtain ⟨q, h1, h2, h3⟩ := cover_all a ha
  exact ⟨q, 13, h1, h2, by norm_num, le_rfl, by have := size_le_twelve h2; omega, h3⟩

/-- The certificate at an actual endpoint `W₀ + β q` with `β ≡ 7121 mod 8192`. -/
theorem actual_drop (W₀ β : ℕ) (hβ : β % 8192 = 7121) :
    ∃ q, 1 ≤ q ∧ q ≤ 454 ∧ (9 * (q + 1)).size < 13 ∧ DropAt 13 (W₀ + β * q) := by
  obtain ⟨q, h1, h2, h3⟩ := cover_all (W₀ % 8192) (Nat.mod_lt _ (by norm_num))
  refine ⟨q, h1, h2, by have := size_le_twelve h2; omega, ?_⟩
  have hb : β ≡ 7121 [MOD 8192] := by unfold Nat.ModEq; simp [hβ]
  have e : W₀ + β * q ≡ W₀ % 8192 + 7121 * q [MOD 8192] :=
    Nat.ModEq.add (Nat.mod_modEq W₀ 8192).symm (Nat.ModEq.mul_right q hb)
  rw [dropAt_mod _ le_rfl, e]; exact h3

end CollatzConjecture.FirstDropCover8192
