import Mathlib

/- q_last pricing lemmas (abstract, lean-661d77adf1f0).

Words are represented by their odd positions `p 0 < p 1 < ...` (only the
pointwise bounds implied by strict increase and the first/last positions are
used, as explicit hypotheses).  `wordC k p = ∑ j<k, 3^(k-1-j) * 2^(p j)`.

Proved: last-gap upper bound, last-letter lower bound, `Ca > 2^(L-1)`,
the integer form of `(3/2)^oa > 1 + 2^(q-1)`, and the corollaries
`oa ≥ 3`, `q ≥ 4 → oa ≥ 6`, `oa ≤ 5 → q = 2` (q even, q ≥ 2).
`q_last = 2` globally is FALSE (q=4 example in the part) and is not claimed.
Gamma / census numbers are not established here.  Collatz not proved. -/

namespace QLastPricing

/-- Word value from odd positions. -/
def wordC (k : ℕ) (p : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ (p j)

theorem wordC_succ_last (n : ℕ) (p : ℕ → ℕ) :
    wordC (n + 1) p = 3 * wordC n p + 2 ^ (p n) := by
  unfold wordC
  rw [Finset.sum_range_succ]
  have h : (∑ j ∈ Finset.range n, 3 ^ (n + 1 - 1 - j) * 2 ^ (p j))
      = 3 * ∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ (p j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    have e : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
    rw [e, pow_succ]
    ring
  rw [h]
  have e2 : n + 1 - 1 - n = 0 := by omega
  rw [e2, pow_zero, one_mul]

/-- Upper bound: positions `p j ≤ m + j` give `C + 2^m * 2^k ≤ 2^m * 3^k`,
i.e. `C ≤ 2^m * (3^k - 2^k)`. -/
theorem wordC_upper_add (k m : ℕ) (p : ℕ → ℕ)
    (hp : ∀ j, j < k → p j ≤ m + j) :
    wordC k p + 2 ^ m * 2 ^ k ≤ 2 ^ m * 3 ^ k := by
  induction k generalizing m p with
  | zero =>
      simp [wordC]
  | succ n ih =>
      have hlast : p n ≤ m + n := hp n (by omega)
      have hpre : wordC n p + 2 ^ m * 2 ^ n ≤ 2 ^ m * 3 ^ n :=
        ih m p (fun j hj => hp j (by omega))
      rw [wordC_succ_last]
      have h2n : (2 : ℕ) ^ (m + n) = 2 ^ m * 2 ^ n := by rw [pow_add]
      have hple : (2 : ℕ) ^ (p n) ≤ 2 ^ m * 2 ^ n := by
        rw [← h2n]; exact Nat.pow_le_pow_right (by norm_num) hlast
      have e1 : (2 : ℕ) ^ m * 2 ^ (n + 1) = 2 * (2 ^ m * 2 ^ n) := by
        rw [pow_succ]; ring
      have e2 : (2 : ℕ) ^ m * 3 ^ (n + 1) = 3 * (2 ^ m * 3 ^ n) := by
        rw [pow_succ]; ring
      omega

theorem wordC_upper (k m : ℕ) (p : ℕ → ℕ)
    (hp : ∀ j, j < k → p j ≤ m + j) :
    wordC k p ≤ 2 ^ m * (3 ^ k - 2 ^ k) := by
  have h := wordC_upper_add k m p hp
  have hle : (2 : ℕ) ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have e : 2 ^ m * (3 ^ k - 2 ^ k) = 2 ^ m * 3 ^ k - 2 ^ m * 2 ^ k := by
    rw [Nat.mul_sub]
  omega

/-- Lower bound: positions `m + j ≤ p j` give `2^m * 3^k ≤ C + 2^m * 2^k`,
i.e. `2^m * (3^k - 2^k) ≤ C`. -/
theorem wordC_lower_add (k m : ℕ) (p : ℕ → ℕ)
    (hp : ∀ j, j < k → m + j ≤ p j) :
    2 ^ m * 3 ^ k ≤ wordC k p + 2 ^ m * 2 ^ k := by
  induction k generalizing m p with
  | zero =>
      simp [wordC]
  | succ n ih =>
      have hlast : m + n ≤ p n := hp n (by omega)
      have hpre : 2 ^ m * 3 ^ n ≤ wordC n p + 2 ^ m * 2 ^ n :=
        ih m p (fun j hj => hp j (by omega))
      rw [wordC_succ_last]
      have h2n : (2 : ℕ) ^ (m + n) = 2 ^ m * 2 ^ n := by rw [pow_add]
      have hple : 2 ^ m * 2 ^ n ≤ (2 : ℕ) ^ (p n) := by
        rw [← h2n]; exact Nat.pow_le_pow_right (by norm_num) hlast
      have e1 : (2 : ℕ) ^ m * 2 ^ (n + 1) = 2 * (2 ^ m * 2 ^ n) := by
        rw [pow_succ]; ring
      have e2 : (2 : ℕ) ^ m * 3 ^ (n + 1) = 3 * (2 ^ m * 3 ^ n) := by
        rw [pow_succ]; ring
      omega

theorem wordC_lower (k m : ℕ) (p : ℕ → ℕ)
    (hp : ∀ j, j < k → m + j ≤ p j) :
    2 ^ m * (3 ^ k - 2 ^ k) ≤ wordC k p := by
  have h := wordC_lower_add k m p hp
  have hle : (2 : ℕ) ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have e : 2 ^ m * (3 ^ k - 2 ^ k) = 2 ^ m * 3 ^ k - 2 ^ m * 2 ^ k := by
    rw [Nat.mul_sub]
  omega

/-- (1) Last-gap upper bound: if the last odd position is `L - 1 - q`
(so `p j ≤ (L - q - k) + j` by strict increase, taken as hypothesis with
`m = L - q - k`, `m + k + q = L`), then `C ≤ (3^k - 2^k) * 2^(L-q-k)`. -/
theorem last_gap_upper (k L q : ℕ) (p : ℕ → ℕ) (_hqk : q + k ≤ L)
    (hp : ∀ j, j < k → p j ≤ (L - q - k) + j) :
    wordC k p ≤ (3 ^ k - 2 ^ k) * 2 ^ (L - q - k) := by
  have h := wordC_upper k (L - q - k) p hp
  rwa [Nat.mul_comm] at h

/-- (2) Last-letter lower bound: last position `L - 1`, prefix positions
`≥ 1 + j` (first letter even), `k ≥ 2`:
`2^(L-1) + 2 * 3^k ≤ C + 3 * 2^k`, i.e. `C ≥ 2^(L-1) + 2*3^k - 3*2^k`. -/
theorem last_one_lower (k L : ℕ) (p : ℕ → ℕ) (hk : 2 ≤ k)
    (hlast : p (k - 1) = L - 1)
    (hpre : ∀ j, j < k - 1 → 1 + j ≤ p j) :
    2 ^ (L - 1) + 2 * 3 ^ k ≤ wordC k p + 3 * 2 ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hlow := wordC_lower_add n 1 p (fun j hj => hpre j (by omega))
  rw [wordC_succ_last]
  have hlast' : p n = L - 1 := by simpa using hlast
  rw [hlast']
  have e1 : (2 : ℕ) ^ (1 : ℕ) * 3 ^ n = 2 * 3 ^ n := by norm_num
  have e2 : (2 : ℕ) ^ (1 : ℕ) * 2 ^ n = 2 * 2 ^ n := by norm_num
  rw [e1, e2] at hlow
  have e3 : (3 : ℕ) ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ]; ring
  have e4 : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  omega

theorem three_mul_two_pow_lt (n : ℕ) (hn : 3 ≤ n) : 3 * 2 ^ n < 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have e1 : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      have e2 : (3 : ℕ) ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
      omega

/-- (3)+(4) Main pricing: swap0 pair, `ob = oa + d`, `d ≥ 2`, `oa ≥ 1`,
merge equation `Cb + 3^oa = Ca + 3^(oa+d)` (i.e. `Cb - Ca = 3^oa (3^d - 1)`),
`b` last letter 1, `a` last gap `q ≥ 1` with `m + oa + q = L`.
Then `Ca > 2^(L-1)` and `2^(oa + (q-1)) + 2^oa < 3^oa`
(integer form of `(3/2)^oa > 1 + 2^(q-1)`). -/
theorem pricing (oa d L q m : ℕ) (pa pb : ℕ → ℕ)
    (hoa : 1 ≤ oa) (hd : 2 ≤ d) (hq : 1 ≤ q) (hm : m + oa + q = L)
    (hpa : ∀ j, j < oa → pa j ≤ m + j)
    (hblast : pb (oa + d - 1) = L - 1)
    (hbpre : ∀ j, j < oa + d - 1 → 1 + j ≤ pb j)
    (hmerge : wordC (oa + d) pb + 3 ^ oa = wordC oa pa + 3 ^ (oa + d)) :
    2 ^ (L - 1) < wordC oa pa ∧ 2 ^ (oa + (q - 1)) + 2 ^ oa < 3 ^ oa := by
  have hlow := last_one_lower (oa + d) L pb (by omega) hblast hbpre
  have hpow : 3 * 2 ^ (oa + d) < 3 ^ (oa + d) :=
    three_mul_two_pow_lt (oa + d) (by omega)
  have hCa : 2 ^ (L - 1) < wordC oa pa := by
    have ha : 0 < 3 ^ oa := by positivity
    clear hpa hblast hbpre hm hoa hd hq
    omega
  refine ⟨hCa, ?_⟩
  have hup := wordC_upper_add oa m pa hpa
  -- 2^(L-1) = 2^m * 2^(oa + (q-1))
  have eL : L - 1 = m + (oa + (q - 1)) := by omega
  have h2L : (2 : ℕ) ^ (L - 1) = 2 ^ m * 2 ^ (oa + (q - 1)) := by
    rw [eL, pow_add]
  have hlt : 2 ^ m * 2 ^ (oa + (q - 1)) < 2 ^ m * 3 ^ oa := by
    have hpos : 0 < 2 ^ m * 2 ^ oa := by positivity
    omega
  -- sharpen using Ca ≤ 2^m (3^oa - 2^oa): actually from hup directly
  have hlt3 : 2 ^ m * (2 ^ (oa + (q - 1)) + 2 ^ oa) < 2 ^ m * 3 ^ oa := by
    have e : 2 ^ m * (2 ^ (oa + (q - 1)) + 2 ^ oa)
        = 2 ^ m * 2 ^ (oa + (q - 1)) + 2 ^ m * 2 ^ oa := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt3

/-- Corollary: `q ≥ 2` forces `oa ≥ 3`. -/
theorem oa_ge_three (oa q : ℕ) (hoa : 1 ≤ oa) (hq : 2 ≤ q)
    (h : 2 ^ (oa + (q - 1)) + 2 ^ oa < 3 ^ oa) : 3 ≤ oa := by
  by_contra hcon
  push Not at hcon
  have hge : (2 : ℕ) ^ (oa + 1) ≤ 2 ^ (oa + (q - 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  interval_cases oa <;> norm_num at hge h <;> omega

/-- Corollary: `q ≥ 4` forces `oa ≥ 6`. -/
theorem oa_ge_six_of_q_ge_four (oa q : ℕ) (hoa : 1 ≤ oa) (hq : 4 ≤ q)
    (h : 2 ^ (oa + (q - 1)) + 2 ^ oa < 3 ^ oa) : 6 ≤ oa := by
  by_contra hcon
  push Not at hcon
  have hge : (2 : ℕ) ^ (oa + 3) ≤ 2 ^ (oa + (q - 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  interval_cases oa <;> norm_num at hge h <;> omega

/-- Corollary: `oa ≤ 5` with `q` even, `q ≥ 2`, forces `q = 2`. -/
theorem q_eq_two_of_oa_le_five (oa q : ℕ) (hoa : 1 ≤ oa) (hoa5 : oa ≤ 5)
    (hq : 2 ≤ q) (hqeven : Even q)
    (h : 2 ^ (oa + (q - 1)) + 2 ^ oa < 3 ^ oa) : q = 2 := by
  by_contra hne
  obtain ⟨r, hr⟩ := hqeven
  have hq4 : 4 ≤ q := by omega
  have := oa_ge_six_of_q_ge_four oa q hoa hq4 h
  omega

end QLastPricing
