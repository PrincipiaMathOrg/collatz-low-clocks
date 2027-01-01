import Mathlib

namespace CollatzConjecture.QBExcursionProfile

/-- Abstract core for lean-d8ef8b35cc1e.
`B (j+1) = (3 ^ q j * B j + c) / 2` with `q j ≤ 1`, `c > 0`, over `ℚ`.
The extremal profile is `0^k 1^(L-k)`: `k` halving steps then `L-k`
tripling steps.  `profile c Ba L k` is its closed form
`Bk * (3/2)^(L-k) + c * ((3/2)^(L-k) - 1)` with
`Bk = Ba / 2^k + c * (1 - (1/2)^k)`, written in the algebraically
equal form `(3/2)^(L-k) * (2c + (Ba - c) / 2^k) - c`.
Proof by induction on `L` (exchange step): a tripling step maps
`profile L k` to `profile (L+1) k` exactly, and a halving step maps
it below `profile (L+1) (k+1)`, gaining `c * ((3/2)^(L-k) - 1) ≥ 0`.
Instantiation to Q(B)/ChartAsk pricing is NOT established here. -/

def profile (c Ba : ℚ) (L k : ℕ) : ℚ :=
  (3 / 2 : ℚ) ^ (L - k) * (2 * c + (Ba - c) / 2 ^ k) - c

theorem profile_eq_closed (c Ba : ℚ) (L k : ℕ) :
    profile c Ba L k =
      (Ba / 2 ^ k + c * (1 - (1 / 2 : ℚ) ^ k)) * (3 / 2 : ℚ) ^ (L - k)
        + c * ((3 / 2 : ℚ) ^ (L - k) - 1) := by
  unfold profile
  simp only [div_pow, one_pow]
  field_simp
  ring

theorem exists_le_profile {B : ℕ → ℚ} {q : ℕ → ℕ} {c : ℚ}
    (hc : 0 < c) (hq : ∀ j, q j ≤ 1)
    (hB : ∀ j, B (j + 1) = (3 ^ q j * B j + c) / 2) :
    ∀ L, ∃ k, k ≤ L ∧ B L ≤ profile c (B 0) L k := by
  intro L
  induction L with
  | zero =>
      refine ⟨0, le_refl 0, ?_⟩
      unfold profile
      norm_num only [pow_zero, div_one, one_mul, Nat.sub_zero]
      linarith
  | succ L ih =>
      obtain ⟨k, hkL, hk⟩ := ih
      have hqL : q L = 0 ∨ q L = 1 := by have := hq L; omega
      rcases hqL with h0 | h1
      · refine ⟨k + 1, by omega, ?_⟩
        have hstep : B (L + 1) = (B L + c) / 2 := by
          rw [hB L, h0]; norm_num
        have hgain : (profile c (B 0) L k + c) / 2
            ≤ profile c (B 0) (L + 1) (k + 1) := by
          have hr : (1 : ℚ) ≤ (3 / 2 : ℚ) ^ (L - k) :=
            one_le_pow₀ (by norm_num)
          have hsub : L + 1 - (k + 1) = L - k := by omega
          unfold profile
          rw [hsub]
          have h2k : (2 : ℚ) ^ (k + 1) = 2 * 2 ^ k := by ring
          rw [h2k]
          have hpos : (0 : ℚ) < 2 ^ k := by positivity
          field_simp
          nlinarith [mul_nonneg (mul_nonneg hc.le hpos.le) (sub_nonneg.mpr hr)]
        rw [hstep]
        linarith [hk, hgain]
      · refine ⟨k, by omega, ?_⟩
        have hstep : B (L + 1) = (3 * B L + c) / 2 := by
          rw [hB L, h1]; norm_num
        have hexact : (3 * profile c (B 0) L k + c) / 2
            = profile c (B 0) (L + 1) k := by
          have hsub : L + 1 - k = (L - k) + 1 := by omega
          unfold profile
          rw [hsub, pow_succ]
          ring
        rw [hstep]
        linarith [hk, hexact.le]

theorem le_max_profile {B : ℕ → ℚ} {q : ℕ → ℕ} {c : ℚ}
    (hc : 0 < c) (hq : ∀ j, q j ≤ 1)
    (hB : ∀ j, B (j + 1) = (3 ^ q j * B j + c) / 2) (L : ℕ) :
    B L ≤ ((Finset.range (L + 1)).image (profile c (B 0) L)).max'
      (by simp) := by
  obtain ⟨k, hkL, hk⟩ := exists_le_profile hc hq hB L
  refine hk.trans (Finset.le_max' _ _ ?_)
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩

/-- Corollary instance from the goal: `c = 8/9`, `B 0 ≤ -4`, `L ≤ 6`
gives `B L < 4` (so a flip `B ≥ 4` needs `L ≥ 7`). -/
theorem corollary_lt_four {B : ℕ → ℚ} {q : ℕ → ℕ}
    (hq : ∀ j, q j ≤ 1)
    (hB : ∀ j, B (j + 1) = (3 ^ q j * B j + 8 / 9) / 2)
    (h0 : B 0 ≤ -4) {L : ℕ} (hL : L ≤ 6) :
    B L < 4 := by
  obtain ⟨k, hkL, hk⟩ := exists_le_profile (by norm_num) hq hB L
  have hk6 : k ≤ 6 := by omega
  have hmono : profile (8 / 9) (B 0) L k ≤ profile (8 / 9) (-4) L k := by
    unfold profile
    have h1 : (0 : ℚ) ≤ (3 / 2 : ℚ) ^ (L - k) := by positivity
    have h2 : (0 : ℚ) < 2 ^ k := by positivity
    apply sub_le_sub_right
    apply mul_le_mul_of_nonneg_left _ h1
    have : (B 0 - 8 / 9) / 2 ^ k ≤ (-4 - 8 / 9) / 2 ^ k :=
      div_le_div_of_nonneg_right (by linarith) h2.le
    linarith
  refine hk.trans_lt (hmono.trans_lt ?_)
  have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hpow : (3 / 2 : ℚ) ^ (L - 0) ≤ (3 / 2 : ℚ) ^ (6 - 0) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    unfold profile
    norm_num at hpow ⊢
    have hnn : (0 : ℚ) ≤ (3 / 2 : ℚ) ^ (L - 0) := by positivity
    try simp only [Nat.sub_zero] at hnn
    nlinarith [hpow, hnn, mul_nonneg hnn (show (0 : ℚ) ≤ 28 / 9 by norm_num)]
  · have hpow : (3 / 2 : ℚ) ^ (L - 1) ≤ (3 / 2 : ℚ) ^ (6 - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    unfold profile
    norm_num at hpow ⊢
    have hnn : (0 : ℚ) ≤ (3 / 2 : ℚ) ^ (L - 1) := by positivity
    try simp only [Nat.sub_zero] at hnn
    nlinarith [hpow, hnn, mul_nonneg hnn (show (0 : ℚ) ≤ 28 / 9 by norm_num)]
  · have hpow : (3 / 2 : ℚ) ^ (L - 2) ≤ (3 / 2 : ℚ) ^ (6 - 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    unfold profile
    norm_num at hpow ⊢
    have hnn : (0 : ℚ) ≤ (3 / 2 : ℚ) ^ (L - 2) := by positivity
    try simp only [Nat.sub_zero] at hnn
    nlinarith [hpow, hnn, mul_nonneg hnn (show (0 : ℚ) ≤ 28 / 9 by norm_num)]
  · have hpow : (3 / 2 : ℚ) ^ (L - 3) ≤ (3 / 2 : ℚ) ^ (6 - 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    unfold profile
    norm_num at hpow ⊢
    have hnn : (0 : ℚ) ≤ (3 / 2 : ℚ) ^ (L - 3) := by positivity
    try simp only [Nat.sub_zero] at hnn
    nlinarith [hpow, hnn, mul_nonneg hnn (show (0 : ℚ) ≤ 28 / 9 by norm_num)]
  · have hpow : (3 / 2 : ℚ) ^ (L - 4) ≤ (3 / 2 : ℚ) ^ (6 - 4) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    unfold profile
    norm_num at hpow ⊢
    have hnn : (0 : ℚ) ≤ (3 / 2 : ℚ) ^ (L - 4) := by positivity
    try simp only [Nat.sub_zero] at hnn
    nlinarith [hpow, hnn, mul_nonneg hnn (show (0 : ℚ) ≤ 28 / 9 by norm_num)]
  · have hpow : (3 / 2 : ℚ) ^ (L - 5) ≤ (3 / 2 : ℚ) ^ (6 - 5) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    unfold profile
    norm_num at hpow ⊢
    have hnn : (0 : ℚ) ≤ (3 / 2 : ℚ) ^ (L - 5) := by positivity
    try simp only [Nat.sub_zero] at hnn
    nlinarith [hpow, hnn, mul_nonneg hnn (show (0 : ℚ) ≤ 28 / 9 by norm_num)]
  · have hpow : (3 / 2 : ℚ) ^ (L - 6) ≤ (3 / 2 : ℚ) ^ (6 - 6) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    unfold profile
    norm_num at hpow ⊢
    have hnn : (0 : ℚ) ≤ (3 / 2 : ℚ) ^ (L - 6) := by positivity
    try simp only [Nat.sub_zero] at hnn
    nlinarith [hpow, hnn, mul_nonneg hnn (show (0 : ℚ) ≤ 28 / 9 by norm_num)]

end CollatzConjecture.QBExcursionProfile
