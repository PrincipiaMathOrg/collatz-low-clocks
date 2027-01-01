import Mathlib

/-!
Abstract `d`-invariant families `F_n` and their closure under the
`d`-maps `H, D, O, A, I, J`, plus the mod-8 entry lemmas and the
beta-bound arithmetic, from note `n-065a61a8ee`.

Abstract only: no `B`-reachability is claimed. The families are
`F3 = {0}`, `F2 = {9 * 2^t}`, `F1 = {(3 * 2^t + 9) * 2^k : t ≥ 1}`,
`F0 = {(2^s + 6 * 2^r + 9) * 2^j : s ≥ r + 2}` over the integers.
-/

namespace CollatzConjecture.DInvariantClosure

/-- `F3 = {0}`. -/
def F3 (d : ℤ) : Prop := d = 0

/-- `F2 = {9 * 2^t}`. -/
def F2 (d : ℤ) : Prop := ∃ t : ℕ, d = 9 * 2 ^ t

/-- `F1 = {(3 * 2^t + 9) * 2^k : t ≥ 1}`. -/
def F1 (d : ℤ) : Prop := ∃ t k : ℕ, 1 ≤ t ∧ d = (3 * 2 ^ t + 9) * 2 ^ k

/-- `F0 = {(2^s + 6 * 2^r + 9) * 2^j : s ≥ r + 2}`. -/
def F0 (d : ℤ) : Prop :=
  ∃ s r j : ℕ, r + 2 ≤ s ∧ d = (2 ^ s + 6 * 2 ^ r + 9) * 2 ^ j

private lemma pow2_pos (n : ℕ) : (0 : ℤ) < 2 ^ n := by positivity

private lemma pow2_succ (n : ℕ) : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by
  rw [pow_succ]; ring

/-- The `F1` inner factor `3 * 2^t + 9` is odd for `t ≥ 1`. -/
private lemma f1_inner_odd {t : ℕ} (ht : 1 ≤ t) : Odd (3 * (2 : ℤ) ^ t + 9) := by
  obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [pow2_succ]
  exact ⟨3 * 2 ^ t + 4, by ring⟩

/-- The `F0` inner factor `2^s + 6 * 2^r + 9` is odd for `s ≥ r + 2`. -/
private lemma f0_inner_odd {s r : ℕ} (h : r + 2 ≤ s) :
    Odd ((2 : ℤ) ^ s + 6 * 2 ^ r + 9) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
  have h1 : (2 : ℤ) ^ (u + 2) = 4 * 2 ^ u := by
    rw [pow_add]; norm_num; ring
  rw [h1]
  exact ⟨2 * 2 ^ u + 3 * 2 ^ r + 4, by ring⟩

/-! ### H: `d ↦ d / 2` for even `d`, staying in the same family -/

theorem H_F3 {d : ℤ} (h : F3 d) : F3 (d / 2) := by simp [F3] at h ⊢; omega

theorem H_F2 {d : ℤ} (h : F2 d) (he : Even d) : F2 (d / 2) := by
  obtain ⟨t, rfl⟩ := h
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · norm_num at he
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    refine ⟨u, ?_⟩
    rw [pow2_succ, show 9 * (2 * (2 : ℤ) ^ u) = 2 * (9 * 2 ^ u) by ring,
      Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]

theorem H_F1 {d : ℤ} (h : F1 d) (he : Even d) : F1 (d / 2) := by
  obtain ⟨t, k, ht, rfl⟩ := h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, mul_one] at he
    exact absurd he (Int.not_even_iff_odd.mpr (f1_inner_odd ht))
  · obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k - 1, by omega⟩
    refine ⟨t, u, ht, ?_⟩
    rw [pow2_succ]
    rw [show (3 * (2 : ℤ) ^ t + 9) * (2 * 2 ^ u)
        = 2 * ((3 * 2 ^ t + 9) * 2 ^ u) by ring,
      Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]

theorem H_F0 {d : ℤ} (h : F0 d) (he : Even d) : F0 (d / 2) := by
  obtain ⟨s, r, j, hs, rfl⟩ := h
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, mul_one] at he
    exact absurd he (Int.not_even_iff_odd.mpr (f0_inner_odd hs))
  · obtain ⟨u, rfl⟩ : ∃ u, j = u + 1 := ⟨j - 1, by omega⟩
    refine ⟨s, r, u, hs, ?_⟩
    rw [pow2_succ]
    rw [show ((2 : ℤ) ^ s + 6 * 2 ^ r + 9) * (2 * 2 ^ u)
        = 2 * ((2 ^ s + 6 * 2 ^ r + 9) * 2 ^ u) by ring,
      Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]

/-! ### D: `d ↦ 2 * d`, staying in the same family -/

theorem D_F3 {d : ℤ} (h : F3 d) : F3 (2 * d) := by simp [F3] at h ⊢; omega

theorem D_F2 {d : ℤ} (h : F2 d) : F2 (2 * d) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t + 1, by rw [pow2_succ]; ring⟩

theorem D_F1 {d : ℤ} (h : F1 d) : F1 (2 * d) := by
  obtain ⟨t, k, ht, rfl⟩ := h
  exact ⟨t, k + 1, ht, by rw [pow2_succ]; ring⟩

theorem D_F0 {d : ℤ} (h : F0 d) : F0 (2 * d) := by
  obtain ⟨s, r, j, hs, rfl⟩ := h
  exact ⟨s, r, j + 1, hs, by rw [pow2_succ]; ring⟩

/-! ### O: `d ↦ 3 * (d - 9) / 2` for odd `d`, `n0 → 1`, `1 → 2`, `2 → 3` -/

theorem O_F2 {d : ℤ} (h : F2 d) (ho : Odd d) : F3 (3 * (d - 9) / 2) := by
  obtain ⟨t, rfl⟩ := h
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · norm_num [F3]
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [pow2_succ] at ho
    obtain ⟨m, hm⟩ := ho
    have hpos := pow2_pos u
    omega

theorem O_F1 {d : ℤ} (h : F1 d) (ho : Odd d) : F2 (3 * (d - 9) / 2) := by
  obtain ⟨t, k, ht, rfl⟩ := h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, mul_one]
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    refine ⟨u, ?_⟩
    rw [pow2_succ]
    have : 3 * (3 * (2 * (2 : ℤ) ^ u) + 9 - 9) = 2 * (9 * 2 ^ u) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
  · obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k - 1, by omega⟩
    rw [pow2_succ] at ho
    obtain ⟨m, hm⟩ := ho
    have hev : Even ((3 * (2 : ℤ) ^ t + 9) * (2 * 2 ^ u)) :=
      ⟨(3 * 2 ^ t + 9) * 2 ^ u, by ring⟩
    rw [hm] at hev
    obtain ⟨n, hn⟩ := hev
    omega

theorem O_F0 {d : ℤ} (h : F0 d) (ho : Odd d) : F1 (3 * (d - 9) / 2) := by
  obtain ⟨s, r, j, hs, rfl⟩ := h
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, mul_one]
    refine ⟨s - r - 1, r, by omega, ?_⟩
    have hsplit : (2 : ℤ) ^ s = 2 ^ (s - r - 1) * 2 ^ (r + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h3 : 3 * ((2 : ℤ) ^ s + 6 * 2 ^ r + 9 - 9)
        = 2 * ((3 * 2 ^ (s - r - 1) + 9) * 2 ^ r) := by
      rw [hsplit, pow2_succ]
      ring
    rw [h3, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
  · obtain ⟨u, rfl⟩ : ∃ u, j = u + 1 := ⟨j - 1, by omega⟩
    rw [pow2_succ] at ho
    obtain ⟨m, hm⟩ := ho
    have hev : Even (((2 : ℤ) ^ s + 6 * 2 ^ r + 9) * (2 * 2 ^ u)) :=
      ⟨(2 ^ s + 6 * 2 ^ r + 9) * 2 ^ u, by ring⟩
    rw [hm] at hev
    obtain ⟨n, hn⟩ := hev
    omega

/-! ### A: `d ↦ 4 * d - 27` for odd `d`, staying in the same family -/

theorem A_F2 {d : ℤ} (h : F2 d) (ho : Odd d) : F2 (4 * d - 27) := by
  obtain ⟨t, rfl⟩ := h
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨0, by norm_num⟩
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [pow2_succ] at ho
    obtain ⟨m, hm⟩ := ho
    have hpos := pow2_pos u
    omega

theorem A_F1 {d : ℤ} (h : F1 d) (ho : Odd d) : F1 (4 * d - 27) := by
  obtain ⟨t, k, ht, rfl⟩ := h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, mul_one]
    refine ⟨t + 2, 0, by omega, ?_⟩
    have : (2 : ℤ) ^ (t + 2) = 4 * 2 ^ t := by
      rw [pow_add]; norm_num; ring
    rw [this]
    ring
  · obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k - 1, by omega⟩
    rw [pow2_succ] at ho
    obtain ⟨m, hm⟩ := ho
    have hev : Even ((3 * (2 : ℤ) ^ t + 9) * (2 * 2 ^ u)) :=
      ⟨(3 * 2 ^ t + 9) * 2 ^ u, by ring⟩
    rw [hm] at hev
    obtain ⟨n, hn⟩ := hev
    omega

theorem A_F0 {d : ℤ} (h : F0 d) (ho : Odd d) : F0 (4 * d - 27) := by
  obtain ⟨s, r, j, hs, rfl⟩ := h
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, mul_one]
    refine ⟨s + 2, r + 2, 0, by omega, ?_⟩
    have h1 : (2 : ℤ) ^ (s + 2) = 4 * 2 ^ s := by
      rw [pow_add]; norm_num; ring
    have h2 : (2 : ℤ) ^ (r + 2) = 4 * 2 ^ r := by
      rw [pow_add]; norm_num; ring
    rw [h1, h2]
    ring
  · obtain ⟨u, rfl⟩ : ∃ u, j = u + 1 := ⟨j - 1, by omega⟩
    rw [pow2_succ] at ho
    obtain ⟨m, hm⟩ := ho
    have hev : Even (((2 : ℤ) ^ s + 6 * 2 ^ r + 9) * (2 * 2 ^ u)) :=
      ⟨(2 ^ s + 6 * 2 ^ r + 9) * 2 ^ u, by ring⟩
    rw [hm] at hev
    obtain ⟨n, hn⟩ := hev
    omega

/-! ### I: `d ↦ (2 * d + 27) / 3`, `n3 → 2`, `2 → 1`, `1 → 0` -/

theorem I_F3 {d : ℤ} (h : F3 d) : F2 ((2 * d + 27) / 3) := by
  simp only [F3] at h
  subst h
  exact ⟨0, by norm_num⟩

theorem I_F2 {d : ℤ} (h : F2 d) : F1 ((2 * d + 27) / 3) := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t + 1, 0, by omega, ?_⟩
  have h3 : 2 * (9 * (2 : ℤ) ^ t) + 27 = 3 * ((3 * 2 ^ (t + 1) + 9) * 2 ^ (0 : ℕ)) := by
    rw [pow2_succ]
    simp
    ring
  rw [h3, Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0)]

theorem I_F1 {d : ℤ} (h : F1 d) : F0 ((2 * d + 27) / 3) := by
  obtain ⟨t, k, ht, rfl⟩ := h
  refine ⟨t + k + 1, k, 0, by omega, ?_⟩
  have hsplit : (2 : ℤ) ^ (t + k + 1) = 2 ^ t * 2 ^ k * 2 := by
    rw [pow_add, pow_add, pow_one]
  have h3 : 2 * ((3 * (2 : ℤ) ^ t + 9) * 2 ^ k) + 27
      = 3 * ((2 ^ (t + k + 1) + 6 * 2 ^ k + 9) * 2 ^ (0 : ℕ)) := by
    rw [hsplit]
    simp only [pow_zero, mul_one]
    ring
  rw [h3, Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0)]

/-! ### J: `d ↦ (d + 27) / 4` in the non-excluded cases -/

/-- `n2`, `d = 9`: `J` fixes `9 ∈ F2`. -/
theorem J_F2_nine : F2 ((9 + 27) / 4 : ℤ) := ⟨0, by norm_num⟩

/-- `n1`, `t ≥ 3` (odd case `k = 0`): `J` stays in `F1`. -/
theorem J_F1 {t : ℕ} (ht : 3 ≤ t) :
    F1 (((3 * (2 : ℤ) ^ t + 9) + 27) / 4) := by
  refine ⟨t - 2, 0, by omega, ?_⟩
  have hsplit : (2 : ℤ) ^ t = 4 * 2 ^ (t - 2) := by
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
    rw [pow_add]
    norm_num
    ring
  have h4 : (3 * (2 : ℤ) ^ t + 9) + 27
      = 4 * ((3 * 2 ^ (t - 2) + 9) * 2 ^ (0 : ℕ)) := by
    rw [hsplit]
    simp
    ring
  rw [h4, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) ≠ 0)]

/-- `n0`, `r ≥ 2`, `j = 0`: `J` stays in `F0`. -/
theorem J_F0 {s r : ℕ} (hs : r + 2 ≤ s) (hr : 2 ≤ r) :
    F0 (((2 : ℤ) ^ s + 6 * 2 ^ r + 9 + 27) / 4) := by
  refine ⟨s - 2, r - 2, 0, by omega, ?_⟩
  have hs4 : (2 : ℤ) ^ s = 4 * 2 ^ (s - 2) := by
    obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
    rw [pow_add]
    norm_num
    ring
  have hr4 : (2 : ℤ) ^ r = 4 * 2 ^ (r - 2) := by
    obtain ⟨u, rfl⟩ : ∃ u, r = u + 2 := ⟨r - 2, by omega⟩
    rw [pow_add]
    norm_num
    ring
  have h4 : (2 : ℤ) ^ s + 6 * 2 ^ r + 9 + 27
      = 4 * ((2 ^ (s - 2) + 6 * 2 ^ (r - 2) + 9) * 2 ^ (0 : ℕ)) := by
    rw [hs4, hr4]
    simp
    ring
  rw [h4, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) ≠ 0)]

/-! ### Mod-8 entry lemmas -/

/-- `n1`: `9a = 2^(i+1) - 2^t - 3`, `a ≥ 1`, `t = 1` gives `a ≡ 3 (mod 8)`. -/
theorem mod8_n1_t1 {a : ℤ} {i : ℕ} (ha : 1 ≤ a)
    (h : 9 * a = 2 ^ (i + 1) - 2 ^ (1 : ℕ) - 3) : a % 8 = 3 := by
  have hi : 3 ≤ i + 1 := by
    by_contra hc
    have hi2 : i ≤ 1 := by omega
    interval_cases i <;> norm_num at h <;> omega
  obtain ⟨u, hu⟩ : ∃ u, i + 1 = u + 3 := ⟨i + 1 - 3, by omega⟩
  rw [hu, pow_add] at h
  norm_num at h
  omega

/-- `n1`: `9a = 2^(i+1) - 2^t - 3`, `a ≥ 1`, `t = 2` gives `a ≡ 1 (mod 8)`. -/
theorem mod8_n1_t2 {a : ℤ} {i : ℕ} (ha : 1 ≤ a)
    (h : 9 * a = 2 ^ (i + 1) - 2 ^ (2 : ℕ) - 3) : a % 8 = 1 := by
  have hi : 3 ≤ i + 1 := by
    by_contra hc
    have hi2 : i ≤ 1 := by omega
    interval_cases i <;> norm_num at h <;> omega
  obtain ⟨u, hu⟩ : ∃ u, i + 1 = u + 3 := ⟨i + 1 - 3, by omega⟩
  rw [hu, pow_add] at h
  norm_num at h
  omega

/-- `n1`: `9a = 2^(i+1) - 2^t - 3`, `a ≥ 1`, `t ≥ 3` gives `a ≡ 5 (mod 8)`. -/
theorem mod8_n1_tge3 {a : ℤ} {i t : ℕ} (ha : 1 ≤ a) (ht : 3 ≤ t)
    (h : 9 * a = 2 ^ (i + 1) - 2 ^ t - 3) : a % 8 = 5 := by
  have hti : t < i + 1 := by
    by_contra hc
    push_neg at hc
    have hmono : (2 : ℤ) ^ (i + 1) ≤ 2 ^ t :=
      pow_le_pow_right₀ (by norm_num) hc
    omega
  obtain ⟨u, hu⟩ : ∃ u, i + 1 = u + 3 := ⟨i + 1 - 3, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, t = v + 3 := ⟨t - 3, by omega⟩
  rw [hu, hv, pow_add, pow_add] at h
  norm_num at h
  omega

/-- `n0`, `r = 1`: `27a = 2^(i+1) - 2^s - 21`, `s ≥ 3`, `a ≥ 1` gives
`a ≡ 1 (mod 8)`. -/
theorem mod8_n0_r1 {a : ℤ} {i s : ℕ} (ha : 1 ≤ a) (hs : 3 ≤ s)
    (h : 27 * a = 2 ^ (i + 1) - 2 ^ s - 21) : a % 8 = 1 := by
  have hsi : s < i + 1 := by
    by_contra hc
    push_neg at hc
    have hmono : (2 : ℤ) ^ (i + 1) ≤ 2 ^ s :=
      pow_le_pow_right₀ (by norm_num) hc
    omega
  obtain ⟨u, hu⟩ : ∃ u, i + 1 = u + 3 := ⟨i + 1 - 3, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, s = v + 3 := ⟨s - 3, by omega⟩
  rw [hu, hv, pow_add, pow_add] at h
  norm_num at h
  omega

/-! ### Beta-bound arithmetic -/

/-- `n1`: `beta = 1/18 - (1/36) / 2^(i-t)` with `i ≥ t + 1` gives
`beta ≥ 1/24`. -/
theorem beta_n1 {i t : ℕ} (h : t + 1 ≤ i) :
    (1 : ℝ) / 24 ≤ 1 / 18 - (1 / 36) / 2 ^ (i - t) := by
  have hpow : (2 : ℝ) ≤ 2 ^ (i - t) := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ (i - t) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using this
  have hpos : (0 : ℝ) < 2 ^ (i - t) := by positivity
  rw [le_sub_iff_add_le]
  have : (1 / 36 : ℝ) / 2 ^ (i - t) ≤ 1 / 72 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    nlinarith [hpow]
  linarith

/-- `n0`: `(2^s + 6 * 2^r) / 2^i ≤ 7/8` given `s ≥ r + 2`, `s ≤ i`,
`p = i - s` odd, and `p = 1 → s ≥ r + 3`. -/
theorem beta_n0 {s r i : ℕ} (hs : r + 2 ≤ s) (hsi : s ≤ i)
    (hp : Odd (i - s)) (hp1 : i - s = 1 → r + 3 ≤ s) :
    ((2 : ℝ) ^ s + 6 * 2 ^ r) / 2 ^ i ≤ 7 / 8 := by
  have hpos : (0 : ℝ) < 2 ^ i := by positivity
  rw [div_le_iff₀ hpos]
  rcases eq_or_ne (i - s) 1 with h1 | h1
  · have hr3 : r + 3 ≤ s := hp1 h1
    have hi : i = s + 1 := by omega
    have hr : (2 : ℝ) ^ r ≤ 2 ^ s / 8 := by
      have hmono : (2 : ℝ) ^ (r + 3) ≤ 2 ^ s :=
        pow_le_pow_right₀ (by norm_num) hr3
      rw [pow_add] at hmono
      norm_num at hmono
      linarith
    rw [hi, pow_succ]
    nlinarith [hr, pow_pos (show (0 : ℝ) < 2 by norm_num) s]
  · obtain ⟨m, hm⟩ := hp
    have hp3 : 3 ≤ i - s := by omega
    have hi : s + 3 ≤ i := by omega
    have hr : (2 : ℝ) ^ r ≤ 2 ^ s / 4 := by
      have hmono : (2 : ℝ) ^ (r + 2) ≤ 2 ^ s :=
        pow_le_pow_right₀ (by norm_num) hs
      rw [pow_add] at hmono
      norm_num at hmono
      linarith
    have hmono : (2 : ℝ) ^ (s + 3) ≤ 2 ^ i :=
      pow_le_pow_right₀ (by norm_num) hi
    rw [pow_add] at hmono
    norm_num at hmono
    nlinarith [hr, hmono, pow_pos (show (0 : ℝ) < 2 by norm_num) s]

end CollatzConjecture.DInvariantClosure
