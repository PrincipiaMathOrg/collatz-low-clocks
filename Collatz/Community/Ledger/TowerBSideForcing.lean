import Mathlib

/-! Tower B-side v2 forcing (delegate lean-1d66b2983d47; source
thinking-h n-722fc747a4, script audit/verify_thinking_h_tower_bside2.py).

Abstract arithmetic only, 0-indexed form of the delegate statement:
e = k+1, J k = j_e, T k = t_e, b = b2, beta = beta2.  Hypotheses:
J k = T k + k (i.e. t_e = j_e - e + 1), T nondecreasing on [0,beta),
T k <= b, and 2^F divides S - 9*3^b in Z (the v2 >= F hypothesis;
v2 of a nonzero integer >= F iff 2^F divides it) or S = 9*3^b, where
S = sum_{k<beta} 3^(b-T k) 2^(J k).  Strict increase of j_e follows
from T nondecreasing and J k = T k + k, so it is not assumed separately.

Conclusion: every k < beta with 3k < F (equivalently
k+1 <= ceil(F/3), i.e. e <= min(beta2, ceil(F/3))) is forced:
J k = 3k and T k = 2k (j_e = 3e-3, t_e = 2e-2).  Plus the forced
partial geometric sum sum_{k<e0} 2^k (2/3)^(2k) = 9 (1 - (8/9)^e0),
the 0-indexed form of sum_{e<=e0} 2^(e-1) (2/3)^(2e-2).

Consumer: tower D>=2^42 / thresh43 survivor B-tail classification
(n-722fc747a4), uniform DYADIC LIFT purchase pricing.  The concrete
tower identification (that a survivor's B-side data satisfies these
hypotheses with the stated F) remains paper-side. -/

namespace TowerBSideForcing

/-- Forced partial sum identity: sum_{i<m} 3^(b-2i) 2^(3i) plus the
remainder 2^(3m) 3^(b+2-2m) equals 9 * 3^b, when 2m <= b + 2. -/
theorem partial_id (b : ℕ) : ∀ m : ℕ, 2 * m ≤ b + 2 →
    (∑ i ∈ Finset.range m, 3 ^ (b - 2 * i) * 2 ^ (3 * i))
      + 2 ^ (3 * m) * 3 ^ (b + 2 - 2 * m) = 9 * 3 ^ b := by
  intro m
  induction m with
  | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, mul_zero, pow_zero, one_mul]
      rw [pow_add]; ring
  | succ m ih =>
      intro hm
      have hb : 2 * m ≤ b := by omega
      have hih := ih (by omega)
      rw [Finset.sum_range_succ]
      have e1 : b + 2 - 2 * (m + 1) = b - 2 * m := by omega
      have e2 : b + 2 - 2 * m = (b - 2 * m) + 2 := by omega
      have e3 : 3 * (m + 1) = 3 * m + 3 := by ring
      rw [e1, e3]
      have h9 : 3 ^ (b + 2 - 2 * m) = 9 * 3 ^ (b - 2 * m) := by
        rw [e2, pow_add]; ring
      have h8 : (2 : ℕ) ^ (3 * m + 3) = 8 * 2 ^ (3 * m) := by
        rw [pow_add]; ring
      rw [h8]
      have key : 3 ^ (b - 2 * m) * 2 ^ (3 * m)
          + 8 * 2 ^ (3 * m) * 3 ^ (b - 2 * m)
          = 2 ^ (3 * m) * 3 ^ (b + 2 - 2 * m) := by
        rw [h9]; ring
      linear_combination hih + key

/-- Geometric sum of the forced pattern, rational form. -/
theorem geom_forced (e0 : ℕ) :
    (∑ k ∈ Finset.range e0, (2 : ℚ) ^ k * (2 / 3) ^ (2 * k))
      = 9 * (1 - (8 / 9) ^ e0) := by
  induction e0 with
  | zero => simp
  | succ e0 ih =>
      rw [Finset.sum_range_succ, ih]
      have hterm : (2 : ℚ) ^ e0 * (2 / 3) ^ (2 * e0) = (8 / 9) ^ e0 := by
        have h1 : (2 / 3 : ℚ) ^ (2 * e0) = (4 / 9) ^ e0 := by
          rw [pow_mul]; congr 1; norm_num
        rw [h1, ← mul_pow]; congr 1; norm_num
      rw [hterm]
      have hpow : (8 / 9 : ℚ) ^ (e0 + 1) = (8 / 9) ^ e0 * (8 / 9) := by
        rw [pow_succ]
      rw [hpow]
      ring

/-- Odd multiple of a power of two is not divisible by the next power,
and is nonzero.  Used for both deviation cases. -/
theorem not_dvd_odd_mul {J F : ℕ} {M : ℤ} (hM : Odd M) (hJF : J < F) :
    ¬ ((2 : ℤ) ^ F ∣ (2 : ℤ) ^ J * M) ∧ (2 : ℤ) ^ J * M ≠ 0 := by
  constructor
  · intro hdvd
    have h1 : (2 : ℤ) ^ (J + 1) ∣ (2 : ℤ) ^ J * M := by
      apply dvd_trans _ hdvd
      exact pow_dvd_pow 2 (by omega)
    rw [pow_succ] at h1
    have h2 : (2 : ℤ) ∣ M :=
      (Int.mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ J ≠ 0)).mp h1
    obtain ⟨c, hc⟩ := hM
    obtain ⟨d, hd⟩ := h2
    omega
  · exact mul_ne_zero (by positivity) (by
      obtain ⟨c, hc⟩ := hM; omega)


/-- Factor a common power of two out of a range sum. -/
theorem sum_factor {g : ℕ → ℕ} {A n : ℕ}
    (h : ∀ i < n, ∃ c, g i = 2 ^ A * c) :
    ∃ N, (∑ i ∈ Finset.range n, g i) = 2 ^ A * N := by
  refine ⟨∑ i ∈ Finset.range n,
    if hi : i < n then Classical.choose (h i hi) else 0, ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dif_pos (Finset.mem_range.mp hi)]
  exact Classical.choose_spec (h i (Finset.mem_range.mp hi))

/-- Main forcing theorem, 0-indexed form (see file header). -/
theorem forcing {b beta F : ℕ} {J T : ℕ → ℕ}
    (hJ : ∀ k < beta, J k = T k + k)
    (hTmono : ∀ i j, i ≤ j → j < beta → T i ≤ T j)
    (hTb : ∀ k < beta, T k ≤ b)
    (hdiv : (2 : ℤ) ^ F ∣
        ((∑ k ∈ Finset.range beta, 3 ^ (b - T k) * 2 ^ (J k) : ℕ) : ℤ)
          - 9 * 3 ^ b
      ∨ (∑ k ∈ Finset.range beta, 3 ^ (b - T k) * 2 ^ (J k)) = 9 * 3 ^ b) :
    ∀ m, m < beta → 3 * m < F → J m = 3 * m ∧ T m = 2 * m := by
  intro m
  induction m using Nat.strong_induction_on
  rename_i m ih
  intro hm hF
  -- abbreviations
  set f : ℕ → ℕ := fun k => 3 ^ (b - T k) * 2 ^ (J k) with hf
  have hforced : ∀ i < m, J i = 3 * i ∧ T i = 2 * i := by
    intro i hi
    exact ih i hi (by omega) (by omega)
  have h2mb : 2 * m ≤ b + 2 := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · omega
    · have h1 := (hforced (m - 1) (by omega)).2
      have h2 := hTb (m - 1) (by omega)
      omega
  -- split S = P + tail
  have hsplit : (∑ k ∈ Finset.range beta, f k)
      = (∑ k ∈ Finset.range m, f k)
        + ∑ i ∈ Finset.range (beta - m), f (m + i) := by
    conv_lhs => rw [← Nat.add_sub_cancel' (le_of_lt hm)]
    exact Finset.sum_range_add f m (beta - m)
  have hP : (∑ k ∈ Finset.range m, f k)
      = ∑ k ∈ Finset.range m, 3 ^ (b - 2 * k) * 2 ^ (3 * k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    show 3 ^ (b - T k) * 2 ^ (J k) = 3 ^ (b - 2 * k) * 2 ^ (3 * k)
    rw [(hforced k hk').1, (hforced k hk').2]
  have hPid := partial_id b m h2mb
  -- D = tail - R in Z
  set R : ℕ := 2 ^ (3 * m) * 3 ^ (b + 2 - 2 * m) with hR
  set tail : ℕ := ∑ i ∈ Finset.range (beta - m), f (m + i) with htail
  have hPidZ : ((∑ k ∈ Finset.range m, 3 ^ (b - 2 * k) * 2 ^ (3 * k)
      : ℕ) : ℤ) + (R : ℤ) = 9 * 3 ^ b := by
    exact_mod_cast hPid
  have hD : ((∑ k ∈ Finset.range beta, f k : ℕ) : ℤ) - 9 * 3 ^ b
      = (tail : ℤ) - R := by
    rw [hsplit, hP]
    push_cast
    linarith [hPidZ]
  -- contradiction helper from hdiv
  have contra : ∀ (A : ℕ) (Mz : ℤ), A < F → Odd Mz →
      ((∑ k ∈ Finset.range beta, f k : ℕ) : ℤ) - 9 * 3 ^ b
        = (2 : ℤ) ^ A * Mz → False := by
    intro A Mz hAF hodd heq
    have hdiv' : (2 : ℤ) ^ F ∣
        ((∑ k ∈ Finset.range beta, f k : ℕ) : ℤ) - 9 * 3 ^ b
      ∨ (∑ k ∈ Finset.range beta, f k) = 9 * 3 ^ b := hdiv
    rcases hdiv' with hdvd | heqS
    · rw [heq] at hdvd
      exact (not_dvd_odd_mul hodd hAF).1 hdvd
    · have h0 : ((∑ k ∈ Finset.range beta, f k : ℕ) : ℤ)
          - 9 * 3 ^ b = 0 := by
        rw [heqS]; push_cast; ring
      rw [heq] at h0
      exact (not_dvd_odd_mul hodd hAF).2 h0
  have hJmono : ∀ i j, i ≤ j → j < beta → J i + (j - i) ≤ J j := by
    intro i j hij hj
    rw [hJ i (by omega), hJ j hj]
    have := hTmono i j hij hj
    omega
  have hfac : ∀ k < beta, ∀ A, A ≤ J k → ∃ c, f k = 2 ^ A * c := by
    intro k _ A hA
    refine ⟨3 ^ (b - T k) * 2 ^ (J k - A), ?_⟩
    show 3 ^ (b - T k) * 2 ^ (J k) = 2 ^ A * (3 ^ (b - T k) * 2 ^ (J k - A))
    conv_lhs => rw [show J k = A + (J k - A) by omega]
    rw [pow_add]; ring
  rcases lt_trichotomy (J m) (3 * m) with hlt | heq | hgt
  · -- J m < 3m: tail = 2^(J m) * odd, R = 2^(J m) * even
    have htail_eq : tail = f m
        + ∑ i ∈ Finset.range (beta - m - 1), f (m + 1 + i) := by
      rw [htail]
      conv_lhs => rw [show beta - m = (beta - m - 1) + 1 by omega]
      rw [Finset.sum_range_succ']
      have hcong : (∑ i ∈ Finset.range (beta - m - 1), f (m + (i + 1)))
          = ∑ i ∈ Finset.range (beta - m - 1), f (m + 1 + i) := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1; omega
      rw [hcong, add_comm (∑ i ∈ Finset.range (beta - m - 1), f (m + 1 + i)) (f (m + 0)), Nat.add_zero]
    obtain ⟨N2, hN2⟩ := sum_factor (A := J m + 1)
      (g := fun i => f (m + 1 + i)) (n := beta - m - 1) (by
        intro i hi
        have hk : m + 1 + i < beta := by
          have := Finset.mem_range.mp (Finset.mem_range.mpr hi)
          omega
        apply hfac _ hk
        have := hJmono m (m + 1 + i) (by omega) hk
        omega)
    have hfm : f m = 2 ^ (J m) * 3 ^ (b - T m) := by
      show 3 ^ (b - T m) * 2 ^ (J m) = 2 ^ (J m) * 3 ^ (b - T m)
      ring
    have hReq : R = 2 ^ (J m)
        * (2 * (2 ^ (3 * m - J m - 1) * 3 ^ (b + 2 - 2 * m))) := by
      rw [hR]
      conv_lhs => rw [show 3 * m = J m + 1 + (3 * m - J m - 1) by omega]
      rw [pow_add, pow_add]; ring
    obtain ⟨c, hc⟩ : Odd (3 ^ (b - T m)) := Odd.pow ⟨1, rfl⟩
    have hcZ : ((3 ^ (b - T m) : ℕ) : ℤ) = 2 * c + 1 := by
      exact_mod_cast hc
    have hodd : Odd (((3 ^ (b - T m) : ℕ) : ℤ) + 2 * N2
        - 2 * (2 ^ (3 * m - J m - 1) * 3 ^ (b + 2 - 2 * m) : ℕ)) :=
      ⟨(c : ℤ) + N2 - (2 ^ (3 * m - J m - 1) * 3 ^ (b + 2 - 2 * m) : ℕ), by
        rw [hcZ]; push_cast; ring⟩
    refine False.elim (contra (J m) _ (by omega) hodd ?_)
    rw [hD, htail_eq, hfm, hN2, hReq]
    push_cast
    have hpow : (2 : ℤ) ^ (J m + 1) = (2 : ℤ) ^ (J m) * 2 := by
      rw [pow_succ]
    rw [hpow]; ring
  · -- J m = 3m: forced
    have hTm : T m = 2 * m := by
      have := hJ m hm
      omega
    exact ⟨heq, hTm⟩
  · -- J m > 3m: tail = 2^(3m) * even, R = 2^(3m) * odd
    obtain ⟨N, hN⟩ := sum_factor (A := 3 * m + 1)
      (g := fun i => f (m + i)) (n := beta - m) (by
        intro i hi
        have hk : m + i < beta := by omega
        apply hfac _ hk
        have := hJmono m (m + i) (by omega) hk
        omega)
    obtain ⟨c, hc⟩ : Odd (3 ^ (b + 2 - 2 * m)) := Odd.pow ⟨1, rfl⟩
    have hcZ : ((3 ^ (b + 2 - 2 * m) : ℕ) : ℤ) = 2 * c + 1 := by
      exact_mod_cast hc
    have hodd : Odd (2 * (N : ℤ) - ((3 ^ (b + 2 - 2 * m) : ℕ) : ℤ)) :=
      ⟨(N : ℤ) - c - 1, by rw [hcZ]; push_cast; ring⟩
    refine False.elim (contra (3 * m) _ hF hodd ?_)
    rw [hD, htail, hN, hR]
    push_cast
    have hpow : (2 : ℤ) ^ (3 * m + 1) = (2 : ℤ) ^ (3 * m) * 2 := by
      rw [pow_succ]
    rw [hpow]; ring

end TowerBSideForcing
