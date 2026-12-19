import Mathlib

/-! # Powers of two just above powers of three

`exists_two_pow_just_above`: for every `N ≥ 1` and every `M` there are `q ≥ M` and `a` with

  `3^q < 2^a ≤ (1 + 1/N) · 3^q`.

So the ratios `2^a / 3^q` come arbitrarily close to `1` from above, with `q` as large as wanted.
The proof stays in `ℕ`. Put `K · 3^i / 2^⌊log₂ 3^i⌋ ∈ [K, 2K)` into `K` boxes for
`i = 0, M, 2M, …, KM`; two indices share a box (`exists_close`), which gives `d ≥ M` and `e` with
`3^d / 2^e` within `1 ± 1/K` of `1` (`close_pair`, `ratio_close`). If the ratio is below `1` this
is the claim. If it is above `1`, a power `(3^d / 2^e)^m` lands in `[2 / (1 + 1/K), 2)`
(`growth`, `first_cross`) and `2^(e m + 1) / 3^(d m)` is the wanted ratio.
-/

namespace CollatzConjecture.PowTwoThreeDense

/-- From `c r < (c + 1) s` and `K ≤ c`: `K r < (K + 1) s`. -/
theorem shrink {K c r s : ℕ} (hc : K ≤ c) (h : c * r < (c + 1) * s) :
    K * r < (K + 1) * s := by
  have e4 : (K + 1) * s = K * s + s := by ring
  have e2 : (c + 1) * s = c * s + s := by ring
  by_cases hrs : r ≤ s
  · have h1 : K * r ≤ K * s := Nat.mul_le_mul_left K hrs
    have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · rw [h0] at h
        simp at h
      · exact h0
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, r = s + t := ⟨r - s, by omega⟩
    have e1 : c * (s + t) = c * s + c * t := by ring
    have e3 : K * (s + t) = K * s + K * t := by ring
    have h1 : K * t ≤ c * t := Nat.mul_le_mul_right t hc
    omega

/-- Two fractions `u / U` and `u r / (U s)` in the same box `[c / K, (c + 1) / K)` with `K ≤ c`
have `r / s` within `1 ± 1/K` of `1`. -/
theorem ratio_close {K c u U r s : ℕ} (hc : K ≤ c) (hr : 0 < r)
    (h1 : c * U ≤ K * u) (h2 : K * u < (c + 1) * U)
    (h3 : c * (U * s) ≤ K * (u * r)) (h4 : K * (u * r) < (c + 1) * (U * s)) :
    K * r < (K + 1) * s ∧ K * s < (K + 1) * r := by
  constructor
  · apply shrink hc
    refine lt_of_mul_lt_mul_left (a := U) ?_ (Nat.zero_le U)
    calc U * (c * r) = c * U * r := by ring
      _ ≤ K * u * r := Nat.mul_le_mul_right r h1
      _ = K * (u * r) := by ring
      _ < (c + 1) * (U * s) := h4
      _ = U * ((c + 1) * s) := by ring
  · apply shrink hc
    refine lt_of_mul_lt_mul_left (a := U) ?_ (Nat.zero_le U)
    calc U * (c * s) = c * (U * s) := by ring
      _ ≤ K * (u * r) := h3
      _ = K * u * r := by ring
      _ < (c + 1) * U * r := mul_lt_mul_of_pos_right h2 hr
      _ = U * ((c + 1) * r) := by ring

/-- Two powers `3^i`, `3^(i+d)` whose scaled leading parts share a box give `e` with `3^d / 2^e`
within `1 ± 1/K` of `1`. -/
theorem close_pair {K i d : ℕ}
    (hK : K ≤ K * 3 ^ i / 2 ^ Nat.log 2 (3 ^ i))
    (hf : K * 3 ^ i / 2 ^ Nat.log 2 (3 ^ i) =
      K * 3 ^ (i + d) / 2 ^ Nat.log 2 (3 ^ (i + d))) :
    ∃ e, K * 3 ^ d < (K + 1) * 2 ^ e ∧ K * 2 ^ e < (K + 1) * 3 ^ d := by
  have hmono : Nat.log 2 (3 ^ i) ≤ Nat.log 2 (3 ^ (i + d)) :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right i d))
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hmono
  refine ⟨e, ?_⟩
  have hU : 0 < 2 ^ Nat.log 2 (3 ^ i) := by positivity
  have hU' : 0 < 2 ^ Nat.log 2 (3 ^ (i + d)) := by positivity
  have hpow3 : 3 ^ (i + d) = 3 ^ i * 3 ^ d := pow_add 3 i d
  have hpow2 : 2 ^ Nat.log 2 (3 ^ (i + d)) = 2 ^ Nat.log 2 (3 ^ i) * 2 ^ e := by
    rw [he, pow_add]
  have h1 := Nat.div_mul_le_self (K * 3 ^ i) (2 ^ Nat.log 2 (3 ^ i))
  have h2 := Nat.lt_mul_div_succ (K * 3 ^ i) hU
  have h3 : K * 3 ^ i / 2 ^ Nat.log 2 (3 ^ i) * (2 ^ Nat.log 2 (3 ^ i) * 2 ^ e) ≤
      K * (3 ^ i * 3 ^ d) := by
    have h := Nat.div_mul_le_self (K * 3 ^ (i + d)) (2 ^ Nat.log 2 (3 ^ (i + d)))
    rw [← hf, hpow2, hpow3] at h
    exact h
  have h4 : K * (3 ^ i * 3 ^ d) <
      2 ^ Nat.log 2 (3 ^ i) * 2 ^ e * (K * 3 ^ i / 2 ^ Nat.log 2 (3 ^ i) + 1) := by
    have h := Nat.lt_mul_div_succ (K * 3 ^ (i + d)) hU'
    rw [← hf, hpow2, hpow3] at h
    exact h
  exact ratio_close hK (by positivity) h1 (lt_of_lt_of_eq h2 (Nat.mul_comm _ _)) h3
    (lt_of_lt_of_eq h4 (Nat.mul_comm _ _))

/-- Pigeonhole: some `d ≥ M` and `e` have `3^d / 2^e` within `1 ± 1/K` of `1`. -/
theorem exists_close (K M : ℕ) (hK : 0 < K) (hM : 0 < M) :
    ∃ d e, M ≤ d ∧ K * 3 ^ d < (K + 1) * 2 ^ e ∧ K * 2 ^ e < (K + 1) * 3 ^ d := by
  have hmem : ∀ t : ℕ, K ≤ K * 3 ^ (M * t) / 2 ^ Nat.log 2 (3 ^ (M * t)) ∧
      K * 3 ^ (M * t) / 2 ^ Nat.log 2 (3 ^ (M * t)) < 2 * K := by
    intro t
    have hU : 0 < 2 ^ Nat.log 2 (3 ^ (M * t)) := by positivity
    have hle : 2 ^ Nat.log 2 (3 ^ (M * t)) ≤ 3 ^ (M * t) :=
      Nat.pow_log_le_self 2 (by positivity)
    have hlt : 3 ^ (M * t) < 2 ^ (Nat.log 2 (3 ^ (M * t)) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    constructor
    · exact (Nat.le_div_iff_mul_le hU).2 (Nat.mul_le_mul_left K hle)
    · refine (Nat.div_lt_iff_lt_mul hU).2 ?_
      rw [pow_succ] at hlt
      calc K * 3 ^ (M * t) < K * (2 ^ Nat.log 2 (3 ^ (M * t)) * 2) :=
            mul_lt_mul_of_pos_left hlt hK
        _ = 2 * K * 2 ^ Nat.log 2 (3 ^ (M * t)) := by ring
  have main : ∀ x y : ℕ, x < y →
      K * 3 ^ (M * x) / 2 ^ Nat.log 2 (3 ^ (M * x)) =
        K * 3 ^ (M * y) / 2 ^ Nat.log 2 (3 ^ (M * y)) →
      ∃ d e, M ≤ d ∧ K * 3 ^ d < (K + 1) * 2 ^ e ∧ K * 2 ^ e < (K + 1) * 3 ^ d := by
    intro x y hlt h
    obtain ⟨w, hw⟩ : ∃ w, y = x + (w + 1) := ⟨y - x - 1, by omega⟩
    have hi : M * y = M * x + M * (w + 1) := by rw [hw]; ring
    rw [hi] at h
    obtain ⟨e, he1, he2⟩ := close_pair (hmem x).1 h
    exact ⟨M * (w + 1), e, Nat.le_mul_of_pos_right M (Nat.succ_pos w), he1, he2⟩
  obtain ⟨x, _, y, _, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (K + 1)) (t := Finset.Ico K (2 * K))
    (f := fun t => K * 3 ^ (M * t) / 2 ^ Nat.log 2 (3 ^ (M * t)))
    (by rw [Finset.card_range, Nat.card_Ico]; omega)
    (fun t _ => Finset.mem_Ico.2 (hmem t))
  have hxy' : K * 3 ^ (M * x) / 2 ^ Nat.log 2 (3 ^ (M * x)) =
      K * 3 ^ (M * y) / 2 ^ Nat.log 2 (3 ^ (M * y)) := hxy
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact main x y hlt hxy'
  · exact main y x hlt hxy'.symm

/-- Powers of a ratio above `1` pass `2`. -/
theorem growth {A B : ℕ} (hB : 0 < B) (hAB : B < A) : ∃ m, 2 * B ^ m ≤ A ^ m := by
  have key : ∀ m : ℕ, (B + m) * B ^ m ≤ B * (B + 1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : (B + m) * (B + 1) = (B + (m + 1)) * B + m := by ring
      calc (B + (m + 1)) * B ^ (m + 1) = (B + (m + 1)) * B * B ^ m := by ring
        _ ≤ (B + m) * (B + 1) * B ^ m := Nat.mul_le_mul_right _ (by omega)
        _ = (B + m) * B ^ m * (B + 1) := by ring
        _ ≤ B * (B + 1) ^ m * (B + 1) := Nat.mul_le_mul_right _ ih
        _ = B * (B + 1) ^ (m + 1) := by ring
  refine ⟨B, ?_⟩
  have h1 : B * (2 * B ^ B) ≤ B * (B + 1) ^ B := by
    calc B * (2 * B ^ B) = (B + B) * B ^ B := by ring
      _ ≤ B * (B + 1) ^ B := key B
  have h2 : 2 * B ^ B ≤ (B + 1) ^ B := Nat.le_of_mul_le_mul_left h1 hB
  exact le_trans h2 (Nat.pow_le_pow_left hAB B)

/-- The last power of a ratio in `(1, 2)` that stays below `2`. -/
theorem first_cross {A B : ℕ} (hA2 : A < 2 * B) :
    ∀ n, 2 * B ^ n ≤ A ^ n →
      ∃ m, 1 ≤ m ∧ A ^ m < 2 * B ^ m ∧ 2 * B ^ (m + 1) ≤ A ^ (m + 1) := by
  intro n
  induction n with
  | zero =>
    intro h
    simp at h
  | succ n ih =>
    intro h
    by_cases hn : 2 * B ^ n ≤ A ^ n
    · exact ih hn
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        rw [zero_add, pow_one, pow_one] at h
        omega
      · exact ⟨n, h0, by omega, h⟩

/-- **Powers of two just above powers of three.** For every `N ≥ 1` and every `M` there are
`q ≥ M` and `a` with `3^q < 2^a` and `N · 2^a ≤ (N + 1) · 3^q`. -/
theorem exists_two_pow_just_above (N M : ℕ) (hN : 0 < N) :
    ∃ q a, M ≤ q ∧ 3 ^ q < 2 ^ a ∧ N * 2 ^ a ≤ (N + 1) * 3 ^ q := by
  obtain ⟨d, e, hd, h1, h2⟩ := exists_close N (M + 1) hN (Nat.succ_pos M)
  have hne : 3 ^ d ≠ 2 ^ e := by
    intro h
    have ho : 3 ^ d % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
    cases e with
    | zero =>
      rw [pow_zero] at h
      have h3 : 3 ≤ 3 ^ d := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    | succ e =>
      rw [h, pow_succ] at ho
      omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨d, e, by omega, hlt, le_of_lt h2⟩
  · have hB : 0 < 2 ^ e := by positivity
    have hA2 : 3 ^ d < 2 * 2 ^ e := by
      have e2 : (N + 1) * 2 ^ e = N * 2 ^ e + 2 ^ e := by ring
      have e3 : N * (2 * 2 ^ e) = N * 2 ^ e + N * 2 ^ e := by ring
      have h5 : 2 ^ e ≤ N * 2 ^ e := Nat.le_mul_of_pos_left _ hN
      have h6 : N * 3 ^ d < N * (2 * 2 ^ e) := by omega
      exact lt_of_mul_lt_mul_left h6 (Nat.zero_le N)
    obtain ⟨n0, hn0⟩ := growth hB hgt
    obtain ⟨m, hm1, hm2, hm3⟩ := first_cross hA2 n0 hn0
    refine ⟨d * m, e * m + 1, ?_, ?_, ?_⟩
    · have h7 : d ≤ d * m := Nat.le_mul_of_pos_right d hm1
      omega
    · rw [pow_mul, pow_succ, pow_mul]
      omega
    · rw [pow_mul, pow_succ, pow_mul]
      have h7 : N * (2 * (2 ^ e) ^ m) * 2 ^ e ≤ (N + 1) * (3 ^ d) ^ m * 2 ^ e := by
        calc N * (2 * (2 ^ e) ^ m) * 2 ^ e = N * (2 * (2 ^ e) ^ (m + 1)) := by ring
          _ ≤ N * (3 ^ d) ^ (m + 1) := Nat.mul_le_mul_left N hm3
          _ = (3 ^ d) ^ m * (N * 3 ^ d) := by ring
          _ ≤ (3 ^ d) ^ m * ((N + 1) * 2 ^ e) := Nat.mul_le_mul_left _ (le_of_lt h1)
          _ = (N + 1) * (3 ^ d) ^ m * 2 ^ e := by ring
      have h8 := Nat.le_of_mul_le_mul_right h7 hB
      calc N * ((2 ^ e) ^ m * 2) = N * (2 * (2 ^ e) ^ m) := by ring
        _ ≤ (N + 1) * (3 ^ d) ^ m := h8

end CollatzConjecture.PowTwoThreeDense
