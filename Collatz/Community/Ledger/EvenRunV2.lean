import Mathlib.Tactic

namespace CollatzConjecture.EvenRunV2

/-- Exact even-run length `k` for `n`: divisible by `2^k` but not `2^(k+1)`.
    This is the `v₂` delta predicate without identifying it with any
    particular orbit quantity. -/
def EvenRun (k n : ℕ) : Prop := 2 ^ k ∣ n ∧ ¬ 2 ^ (k + 1) ∣ n

theorem evenRun_zero_iff {n : ℕ} : EvenRun 0 n ↔ n % 2 = 1 := by
  constructor
  · rintro ⟨-, hnot⟩
    norm_num at hnot
    omega
  · intro h
    constructor
    · simp
    · norm_num
      omega

theorem evenRun_pos_of_even {k n : ℕ} (h : EvenRun k n) (hk : 0 < k) :
    2 ∣ n := by
  obtain ⟨hdvd, -⟩ := h
  exact dvd_trans (by exact pow_dvd_pow 2 hk) hdvd

/-- Uniqueness of the exact even-run length. -/
theorem evenRun_unique {k l n : ℕ} (hk : EvenRun k n) (hl : EvenRun l n) :
    k = l := by
  by_contra hne
  wlog hlt : k < l generalizing k l with H
  · exact H hl hk (Ne.symm hne) (by omega)
  · obtain ⟨-, hnot⟩ := hk
    obtain ⟨hdvd, -⟩ := hl
    exact hnot (dvd_trans (pow_dvd_pow 2 (by omega : k + 1 ≤ l)) hdvd)

/-- One halving step consumes exactly one unit of even-run length. -/
theorem evenRun_half {k n : ℕ} (h : EvenRun (k + 1) n) :
    EvenRun k (n / 2) := by
  have heven : 2 ∣ n := evenRun_pos_of_even h (by omega)
  obtain ⟨hdvd, hnot⟩ := h
  obtain ⟨m, hm⟩ := hdvd
  constructor
  · refine ⟨m, ?_⟩
    rw [hm, pow_succ, mul_comm (2 ^ k) 2, mul_assoc,
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  · intro hdvd2
    obtain ⟨m', hm'⟩ := hdvd2
    apply hnot
    refine ⟨m', ?_⟩
    have hn2 : n = 2 * (n / 2) := by
      obtain ⟨t, ht⟩ := heven
      omega
    rw [hn2, hm', pow_succ, pow_succ]
    ring

/-- After `k` halvings an exact run of length `k` reaches an odd number:
    the even-only count is exactly `k`. -/
theorem evenRun_iterate_odd {k n : ℕ} (h : EvenRun k n) :
    (n / 2 ^ k) % 2 = 1 := by
  induction k generalizing n with
  | zero =>
      simpa using (evenRun_zero_iff.mp h)
  | succ k ih =>
      have hhalf : EvenRun k (n / 2) := evenRun_half h
      have := ih hhalf
      have hdiv : n / 2 ^ (k + 1) = (n / 2) / 2 ^ k := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
        ring_nf
      rw [hdiv]
      exact this

/-- Conditional BAL form: any quantity `B` that drops by at least `δ` per
    halving drops by at least `k * δ` over an exact even run of length `k`.
    The BAL hypothesis itself is explicit and unproved here. -/
theorem bal_drop_of_evenRun {k n : ℕ} (h : EvenRun k n)
    (B : ℕ → ℚ) (δ : ℚ)
    (hstep : ∀ m : ℕ, 2 ∣ m → m ≠ 0 → B (m / 2) ≤ B m - δ) :
    B (n / 2 ^ k) ≤ B n - k * δ := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      have hhalf : EvenRun k (n / 2) := evenRun_half h
      have hne : n ≠ 0 := by
        rintro rfl
        obtain ⟨-, hnot⟩ := h
        exact hnot (dvd_zero _)
      have heven : 2 ∣ n := evenRun_pos_of_even h (by omega)
      have h1 := ih hhalf
      have h2 := hstep n heven hne
      have hdiv : n / 2 ^ (k + 1) = (n / 2) / 2 ^ k := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
        ring_nf
      rw [hdiv]
      have hk : ((k + 1 : ℕ) : ℚ) * δ = k * δ + δ := by push_cast; ring
      rw [hk]
      linarith

end CollatzConjecture.EvenRunV2
