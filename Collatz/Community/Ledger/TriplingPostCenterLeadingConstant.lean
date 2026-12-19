import Mathlib

/-!
# Post-center merger: the embedded leading constant and the physical holding-time comparison

Formalises the analytic core of §1 and §5 of findings n-f21ca99aa2 (@PiggeGnidde), for the
finite-clock post-center Mersenne comparisons of the sparse (2;1,4) callback. Lean part
lean-2465716bcadf.

The random-walk inputs of the note (reflection asymptotics for first passage of the simple
symmetric walk, the excursion/convolution decomposition, dominated convergence, and the
Chernoff/Azuma clock estimates) are not in Mathlib; they enter as explicit hypotheses.
What is proved is everything the note does with them.

* §1, last step (`tendsto_sqrt_mul_of_partial_sums`): a monotone Tauberian lemma. If the
  survival sequence `s` is antitone and nonnegative and `(∑_{j<M} s_j)/√M → 2c`, then
  `√m · s_m → c`. The proof subtracts the partial sums at `M` and `M ± M/K`, uses
  monotonicity on both sides, and lets `K → ∞`, as in the note.
  `embedded_constant` is the instance `c = √(2/π)·A`: `√m Pr(τ>m) → √(2/π) A`.
* §5 (`physical_comparison`): if the raw clock is at least `α·τ` for every `α < 3/2`,
  and at most `β·τ` for every `β > 9/2`, up to events of probability `o(n^{-1/2})`
  (hypotheses `hlow`, `hup`, stated on the tails), then
  `√(3/2)·√(2/π)·A ≤ liminf √n q_n` and `limsup √n q_n ≤ √(9/2)·√(2/π)·A`. Both are stated
  as eventual strict bounds for every constant strictly beyond the bound, which is the
  liminf/limsup statement without boundedness side conditions. No physical limit is
  asserted.
-/

namespace CollatzConjecture.TriplingPostCenterLeadingConstant

open Filter Topology Finset

/-! ## §1: the monotone Tauberian step -/

theorem partial_bounds {s : ℕ → ℝ} {c : ℝ}
    (hS : Tendsto (fun M : ℕ => (∑ j ∈ range M, s j) / √(M : ℝ)) atTop (𝓝 (2 * c)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ M ≥ N, (2 * c - δ) * √(M : ℝ) ≤ ∑ j ∈ range M, s j ∧
      ∑ j ∈ range M, s j ≤ (2 * c + δ) * √(M : ℝ) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hS δ hδ
  refine ⟨max N 1, fun M hM => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast le_of_max_le_right hM
  have hpos : 0 < √(M : ℝ) := Real.sqrt_pos.2 (by linarith)
  have h := hN M (le_of_max_le_left hM)
  rw [Real.dist_eq, abs_lt] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · have h3 : 2 * c - δ < (∑ j ∈ range M, s j) / √(M : ℝ) := by linarith
    rw [lt_div_iff₀ hpos] at h3
    linarith
  · have h3 : (∑ j ∈ range M, s j) / √(M : ℝ) < 2 * c + δ := by linarith
    rw [div_lt_iff₀ hpos] at h3
    linarith

theorem window_lower {s : ℕ → ℝ} (hs : Antitone s) (m k : ℕ) :
    ∑ j ∈ range (m + k), s j - ∑ j ∈ range m, s j ≤ k * s m := by
  rw [Finset.sum_range_add]
  have h : ∑ i ∈ range k, s (m + i) ≤ ∑ _i ∈ range k, s m :=
    Finset.sum_le_sum fun i _ => hs (Nat.le_add_right m i)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

theorem window_upper {s : ℕ → ℝ} (hs : Antitone s) (n k : ℕ) :
    (k : ℝ) * s (n + k) ≤ ∑ j ∈ range (n + k), s j - ∑ j ∈ range n, s j := by
  rw [Finset.sum_range_add]
  have h : ∑ _i ∈ range k, s (n + k) ≤ ∑ i ∈ range k, s (n + i) :=
    Finset.sum_le_sum fun i hi => hs (by simp only [Finset.mem_range] at hi; omega)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

set_option maxHeartbeats 1000000 in
/-- Lower half of the Tauberian step: `c - ε ≤ √m s_m` eventually. -/
theorem eventually_lower {s : ℕ → ℝ} {c : ℝ} (hs : Antitone s) (hc : 0 ≤ c)
    (hS : Tendsto (fun M : ℕ => (∑ j ∈ range M, s j) / √(M : ℝ)) atTop (𝓝 (2 * c)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, c - ε ≤ √(m : ℝ) * s m := by
  obtain ⟨K, hK⟩ := exists_nat_gt (c / ε)
  have hcK : c < ε * K := by
    rw [div_lt_iff₀ hε] at hK
    linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hKr : ((K + 2 : ℕ) : ℝ) = (K : ℝ) + 2 := by push_cast; ring
  obtain ⟨K', hK'def⟩ : ∃ K' : ℕ, K' = K + 2 := ⟨_, rfl⟩
  have hKr' : (K' : ℝ) = (K : ℝ) + 2 := by rw [hK'def, hKr]
  have hK2 : (2 : ℝ) ≤ K' := by rw [hKr']; linarith
  have hK'pos : 0 < K' := by omega
  have hcK' : 2 * c ≤ (4 * K' + 1) * ε := by rw [hKr']; linarith [mul_nonneg hε.le hK0]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / (12 * K') := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδ12 : δ * (12 * K') = ε := by rw [hδ]; field_simp
  obtain ⟨N, hN⟩ := partial_bounds hS hδpos
  filter_upwards [eventually_ge_atTop (max N (2 * K'))] with m hm
  have hmN : N ≤ m := le_of_max_le_left hm
  have hm2 : 2 * K' ≤ m := le_of_max_le_right hm
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = m / K' := ⟨_, rfl⟩
  have hk1 : k * K' ≤ m := by rw [hkdef]; exact Nat.div_mul_le_self m K'
  have hk2 : m < k * K' + K' := by rw [hkdef]; exact Nat.lt_div_mul_add hK'pos
  have hk1r : (k : ℝ) * K' ≤ m := by exact_mod_cast hk1
  have hk2r : (m : ℝ) < k * K' + K' := by exact_mod_cast hk2
  have hm2r : 2 * (K' : ℝ) ≤ m := by exact_mod_cast hm2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkpos : (0 : ℝ) < k := by
    rcases hk0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hk2r; linarith
  have hmk : (m : ℝ) ≤ 2 * k * K' := by linarith
  have hS1 := (hN (m + k) (by omega)).1
  have hS2 := (hN m hmN).2
  have hw := window_lower hs m k
  obtain ⟨a, ha⟩ : ∃ a, a = √(m : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = √((m + k : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← ha] at hS2 ⊢
  rw [← hb] at hS1
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := by rw [hb]; exact Real.sqrt_nonneg _
  have ha2 : a ^ 2 = m := by rw [ha]; exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hb2 : b ^ 2 = (m : ℝ) + k := by
    rw [hb, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  have hapos : 0 < a := by rw [ha]; exact Real.sqrt_pos.2 (by linarith)
  have hba : 2 * (K' : ℝ) * b ≤ (2 * K' + 1) * a := by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ (2 * (K' : ℝ) + 1) * a := by positivity
    have hsq := mul_self_lt_mul_self h0 h
    have h4 : 4 * (K' : ℝ) * (k * K') ≤ 4 * K' * m :=
      mul_le_mul_of_nonneg_left hk1r (by positivity)
    have e1 : (2 * (K' : ℝ) + 1) * a * ((2 * K' + 1) * a) = (2 * K' + 1) ^ 2 * m := by
      rw [← ha2]; ring
    have e2 : 2 * (K' : ℝ) * b * (2 * K' * b) = 4 * K' ^ 2 * (m + k) := by
      rw [← hb2]; ring
    rw [e1, e2] at hsq
    linarith
  have hprod : (b - a) * (a + b) = k := by
    have e : (b - a) * (a + b) = b ^ 2 - a ^ 2 := by ring
    rw [e, hb2, ha2]; ring
  have hclaim1 : 2 * (K' : ℝ) * k ≤ (4 * K' + 1) * (a * (b - a)) := by
    have hab : 0 < a + b := by linarith
    have h1 : 0 ≤ (a + b) * ((4 * K' + 1) * (a * (b - a)) - 2 * K' * k) := by
      have e : (a + b) * (a * (b - a)) = a * k := by rw [← hprod]; ring
      have h2 : (a + b) * ((4 * K' + 1) * (a * (b - a)) - 2 * K' * k) =
          k * ((2 * K' + 1) * a - 2 * K' * b) := by
        linear_combination (4 * (K' : ℝ) + 1) * e
      rw [h2]
      exact mul_nonneg hk0 (by linarith)
    have h3 := (mul_nonneg_iff_of_pos_left hab).1 h1
    linarith
  have hclaim2 : a * (a + b) ≤ 3 * m := by
    have h1 : 2 * (K' : ℝ) * (a * b) ≤ (2 * K' + 1) * (a * a) := by
      have := mul_le_mul_of_nonneg_left hba ha0
      linarith
    have h2 : (2 * K' + 1) * (a * a) ≤ 2 * (K' : ℝ) * (2 * (a * a)) := by
      have := mul_nonneg (show (0 : ℝ) ≤ 2 * K' - 1 by linarith) (mul_self_nonneg a)
      linarith
    have h3 : a * b ≤ 2 * (a * a) := by
      have h4 := h1.trans h2
      exact le_of_mul_le_mul_left h4 (by positivity)
    have e : a * (a + b) = a ^ 2 + a * b := by ring
    rw [e, ha2]
    have e' : a * a = a ^ 2 := by ring
    rw [e', ha2] at h3
    linarith
  have hks : (2 * c - δ) * b - (2 * c + δ) * a ≤ k * s m := by linarith
  have f1 : (4 * (K' : ℝ) + 1) * (2 * c * (a * (b - a)) - δ * (a * (a + b))) ≤
      (4 * K' + 1) * (a * (k * s m)) := by
    have h := mul_le_mul_of_nonneg_left hks ha0
    have e : a * ((2 * c - δ) * b - (2 * c + δ) * a) =
        2 * c * (a * (b - a)) - δ * (a * (a + b)) := by ring
    rw [e] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have f2 : 2 * c * (2 * K' * k) ≤ 2 * c * ((4 * K' + 1) * (a * (b - a))) :=
    mul_le_mul_of_nonneg_left hclaim1 (by positivity)
  have f3 : δ * (a * (a + b)) ≤ ε * k / 2 := by
    calc δ * (a * (a + b)) ≤ δ * (3 * m) := mul_le_mul_of_nonneg_left hclaim2 hδpos.le
      _ ≤ δ * (3 * (2 * k * K')) := by gcongr
      _ = (δ * (12 * K')) * k / 2 := by ring
      _ = ε * k / 2 := by rw [hδ12]
  have f3' : (4 * (K' : ℝ) + 1) * (δ * (a * (a + b))) ≤ (4 * K' + 1) * (ε * k / 2) :=
    mul_le_mul_of_nonneg_left f3 (by positivity)
  have f4 : (k : ℝ) * (2 * c) ≤ k * ((4 * K' + 1) * ε) := mul_le_mul_of_nonneg_left hcK' hk0
  have hP : (4 * (K' : ℝ) + 1) * (k * (c - ε)) ≤ (4 * K' + 1) * (a * (k * s m)) := by
    linarith only [f1, f2, f3', f4]
  have hP' : (k : ℝ) * (c - ε) ≤ k * (a * s m) := by
    have := le_of_mul_le_mul_left hP (by positivity)
    linarith
  exact le_of_mul_le_mul_left hP' hkpos

set_option maxHeartbeats 1000000 in
/-- Upper half of the Tauberian step: `√m s_m ≤ c + ε` eventually. -/
theorem eventually_upper {s : ℕ → ℝ} {c : ℝ} (hs : Antitone s) (hc : 0 ≤ c)
    (hS : Tendsto (fun M : ℕ => (∑ j ∈ range M, s j) / √(M : ℝ)) atTop (𝓝 (2 * c)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, √(m : ℝ) * s m ≤ c + ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (c / ε)
  have hcK : c < ε * K := by
    rw [div_lt_iff₀ hε] at hK
    linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hKr : ((K + 2 : ℕ) : ℝ) = (K : ℝ) + 2 := by push_cast; ring
  obtain ⟨K', hK'def⟩ : ∃ K' : ℕ, K' = K + 2 := ⟨_, rfl⟩
  have hKr' : (K' : ℝ) = (K : ℝ) + 2 := by rw [hK'def, hKr]
  have hK2 : (2 : ℝ) ≤ K' := by rw [hKr']; linarith
  have hK'2 : 2 ≤ K' := by omega
  have hK'pos : 0 < K' := by omega
  have hcK' : 2 * c ≤ (2 * K' - 1) * ε := by rw [hKr']; linarith [mul_nonneg hε.le hK0]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / (8 * K') := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδ8 : δ * (8 * K') = ε := by rw [hδ]; field_simp
  obtain ⟨N, hN⟩ := partial_bounds hS hδpos
  filter_upwards [eventually_ge_atTop (max (2 * N) (2 * K'))] with m hm
  have hmN : 2 * N ≤ m := le_of_max_le_left hm
  have hm2 : 2 * K' ≤ m := le_of_max_le_right hm
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = m / K' := ⟨_, rfl⟩
  have hk1 : k * K' ≤ m := by rw [hkdef]; exact Nat.div_mul_le_self m K'
  have hk2 : m < k * K' + K' := by rw [hkdef]; exact Nat.lt_div_mul_add hK'pos
  have hk2k : 2 * k ≤ m := by
    have : 2 * k ≤ k * K' := by rw [mul_comm]; exact Nat.mul_le_mul_left k hK'2
    omega
  obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = m - k := ⟨_, rfl⟩
  have hnk : n + k = m := by omega
  have hnN : N ≤ n := by omega
  have hk1r : (k : ℝ) * K' ≤ m := by exact_mod_cast hk1
  have hk2r : (m : ℝ) < k * K' + K' := by exact_mod_cast hk2
  have hm2r : 2 * (K' : ℝ) ≤ m := by exact_mod_cast hm2
  have hnr : (n : ℝ) = m - k := by
    have : ((n + k : ℕ) : ℝ) = m := by rw [hnk]
    push_cast at this; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkpos : (0 : ℝ) < k := by
    rcases hk0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hk2r; linarith
  have hmk : (m : ℝ) ≤ 2 * k * K' := by linarith
  have hS1 := (hN m (by omega)).2
  have hS2 := (hN n hnN).1
  have hw := window_upper hs n k
  rw [hnk] at hw
  obtain ⟨a, ha⟩ : ∃ a, a = √(m : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = √(n : ℝ) := ⟨_, rfl⟩
  rw [← ha] at hS1 ⊢
  rw [← hb] at hS2
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := by rw [hb]; exact Real.sqrt_nonneg _
  have ha2 : a ^ 2 = m := by rw [ha]; exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hb2 : b ^ 2 = (m : ℝ) - k := by rw [hb, Real.sq_sqrt (Nat.cast_nonneg _), hnr]
  have hapos : 0 < a := by rw [ha]; exact Real.sqrt_pos.2 (by linarith)
  have hble : b ≤ a := by
    rw [ha, hb]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show n ≤ m by omega))
  have hab : ((K' : ℝ) - 1) * a ≤ K' * b := by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ (K' : ℝ) * b := by positivity
    have hsq := mul_self_lt_mul_self h0 h
    have h4 : (K' : ℝ) * (k * K') ≤ K' * m :=
      mul_le_mul_of_nonneg_left hk1r (by positivity)
    have e1 : (K' : ℝ) * b * (K' * b) = K' ^ 2 * (m - k) := by rw [← hb2]; ring
    have e2 : ((K' : ℝ) - 1) * a * ((K' - 1) * a) = (K' - 1) ^ 2 * m := by rw [← ha2]; ring
    rw [e1, e2] at hsq
    have h5 : (0 : ℝ) ≤ ((K' : ℝ) - 2) * m := mul_nonneg (by linarith) (by linarith)
    linarith
  have hprod : (a - b) * (a + b) = k := by
    have e : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
    rw [e, hb2, ha2]; ring
  have hclaim1 : (2 * (K' : ℝ) - 1) * (a * (a - b)) ≤ K' * k := by
    have hab' : 0 < a + b := by linarith
    have h1 : 0 ≤ (a + b) * (K' * k - (2 * K' - 1) * (a * (a - b))) := by
      have e : (a + b) * (a * (a - b)) = a * k := by rw [← hprod]; ring
      have h2 : (a + b) * (K' * k - (2 * K' - 1) * (a * (a - b))) =
          k * (K' * b - (K' - 1) * a) := by
        linear_combination (-(2 * (K' : ℝ) - 1)) * e
      rw [h2]
      exact mul_nonneg hk0 (by linarith)
    have h3 := (mul_nonneg_iff_of_pos_left hab').1 h1
    linarith
  have hclaim2 : a * (a + b) ≤ 2 * m := by
    have h1 : a * b ≤ a * a := mul_le_mul_of_nonneg_left hble ha0
    have e : a * (a + b) = a ^ 2 + a * b := by ring
    have e' : a * a = a ^ 2 := by ring
    rw [e, ha2]
    rw [e', ha2] at h1
    linarith
  have hks : k * s m ≤ (2 * c + δ) * a - (2 * c - δ) * b := by linarith
  have f1 : (2 * (K' : ℝ) - 1) * (a * (k * s m)) ≤
      (2 * K' - 1) * (2 * c * (a * (a - b)) + δ * (a * (a + b))) := by
    have h := mul_le_mul_of_nonneg_left hks ha0
    have e : a * ((2 * c + δ) * a - (2 * c - δ) * b) =
        2 * c * (a * (a - b)) + δ * (a * (a + b)) := by ring
    rw [e] at h
    exact mul_le_mul_of_nonneg_left h (by linarith)
  have f2 : 2 * c * ((2 * K' - 1) * (a * (a - b))) ≤ 2 * c * (K' * k) :=
    mul_le_mul_of_nonneg_left hclaim1 (by positivity)
  have f3 : δ * (a * (a + b)) ≤ ε * k / 2 := by
    calc δ * (a * (a + b)) ≤ δ * (2 * m) := mul_le_mul_of_nonneg_left hclaim2 hδpos.le
      _ ≤ δ * (2 * (2 * k * K')) := by gcongr
      _ = (δ * (8 * K')) * k / 2 := by ring
      _ = ε * k / 2 := by rw [hδ8]
  have f3' : (2 * (K' : ℝ) - 1) * (δ * (a * (a + b))) ≤ (2 * K' - 1) * (ε * k / 2) :=
    mul_le_mul_of_nonneg_left f3 (by linarith)
  have f4 : (k : ℝ) * (2 * c) ≤ k * ((2 * K' - 1) * ε) := mul_le_mul_of_nonneg_left hcK' hk0
  have hP : (2 * (K' : ℝ) - 1) * (a * (k * s m)) ≤ (2 * K' - 1) * (k * (c + ε)) := by
    linarith only [f1, f2, f3', f4]
  have hP' : (k : ℝ) * (a * s m) ≤ k * (c + ε) := by
    have := le_of_mul_le_mul_left hP (by linarith)
    linarith
  exact le_of_mul_le_mul_left hP' hkpos

/-- **The monotone Tauberian step of §1.** An antitone nonnegative survival sequence whose
partial sums are asymptotic to `2c√M` satisfies `√m · s_m → c`. -/
theorem tendsto_sqrt_mul_of_partial_sums {s : ℕ → ℝ} {c : ℝ} (hs : Antitone s)
    (hs0 : ∀ m, 0 ≤ s m)
    (hS : Tendsto (fun M : ℕ => (∑ j ∈ range M, s j) / √(M : ℝ)) atTop (𝓝 (2 * c))) :
    Tendsto (fun m : ℕ => √(m : ℝ) * s m) atTop (𝓝 c) := by
  have h2c : 0 ≤ 2 * c :=
    ge_of_tendsto hS (Eventually.of_forall fun M =>
      div_nonneg (Finset.sum_nonneg fun j _ => hs0 j) (Real.sqrt_nonneg _))
  have hc : 0 ≤ c := by linarith
  refine tendsto_order.2 ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have hε : 0 < (c - x) / 2 := by linarith
    filter_upwards [eventually_lower hs hc hS hε] with m hm
    linarith
  · have hε : 0 < (y - c) / 2 := by linarith
    filter_upwards [eventually_upper hs hc hS hε] with m hm
    linarith

/-- **§1, the exact embedded constant.** With `κ = √(2/π)` and `A = 4 + E N`: if the
mismatch-time survival `u m = Pr(τ > m)` is antitone and nonnegative and its partial sums
are asymptotic to `2 A κ √M` (the reflection-plus-convolution input of the note), then
`√m Pr(τ>m) → √(2/π) A`. -/
theorem embedded_constant {u : ℕ → ℝ} {A : ℝ} (hu : Antitone u) (hu0 : ∀ m, 0 ≤ u m)
    (hsum : Tendsto (fun M : ℕ => (∑ j ∈ range M, u j) / √(M : ℝ)) atTop
      (𝓝 (2 * (√(2 / Real.pi) * A)))) :
    Tendsto (fun m : ℕ => √(m : ℝ) * u m) atTop (𝓝 (√(2 / Real.pi) * A)) :=
  tendsto_sqrt_mul_of_partial_sums hu hu0 hsum

/-! ## §5: comparison of the raw clock with the mismatch clock -/

/-- `√n u(f n) → √γ L` when `√m u m → L`, `f → ∞` and `n / f n → γ`. -/
theorem tendsto_sqrt_mul_comp {u : ℕ → ℝ} {L γ : ℝ} {f : ℕ → ℕ}
    (hu : Tendsto (fun m : ℕ => √(m : ℝ) * u m) atTop (𝓝 L))
    (hf : Tendsto f atTop atTop)
    (hr : Tendsto (fun n : ℕ => (n : ℝ) / (f n : ℝ)) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ => √(n : ℝ) * u (f n)) atTop (𝓝 (√γ * L)) := by
  have h1 : Tendsto (fun n : ℕ => √((n : ℝ) / (f n : ℝ)) * (√(f n : ℝ) * u (f n))) atTop
      (𝓝 (√γ * L)) :=
    ((Real.continuous_sqrt.tendsto γ).comp hr).mul (hu.comp hf)
  refine h1.congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0] with n hn
  have hpos : (0 : ℝ) < f n := by exact_mod_cast hn
  rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg n) hpos.le),
    div_mul_cancel₀ _ hpos.ne']

theorem tendsto_div_ceil {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => (n : ℝ) / (⌈(n : ℝ) / α⌉₊ : ℝ)) atTop (𝓝 α) := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) / α) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hα
  have h := tendsto_nat_ceil_div_atTop.comp hx
  have h2 : Tendsto (fun n : ℕ => α / ((⌈(n : ℝ) / α⌉₊ : ℝ) / ((n : ℝ) / α))) atTop
      (𝓝 (α / 1)) := tendsto_const_nhds.div h one_ne_zero
  rw [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (0 : ℝ) < (⌈(n : ℝ) / α⌉₊ : ℝ) := by
    exact_mod_cast Nat.ceil_pos.2 (div_pos hn' hα)
  field_simp

theorem tendsto_div_floor {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (n : ℝ) / (⌊(n : ℝ) / β⌋₊ : ℝ)) atTop (𝓝 β) := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) / β) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hβ
  have h := tendsto_nat_floor_div_atTop.comp hx
  have h2 : Tendsto (fun n : ℕ => β / ((⌊(n : ℝ) / β⌋₊ : ℝ) / ((n : ℝ) / β))) atTop
      (𝓝 (β / 1)) := tendsto_const_nhds.div h one_ne_zero
  rw [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [hx.eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by
    have : (0 : ℝ) < (n : ℝ) / β := by linarith
    exact (div_pos_iff_of_pos_right hβ).1 this
  have hc : (0 : ℝ) < (⌊(n : ℝ) / β⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.2 hn
  field_simp

/-- §5, lower comparison. `hlow`: for every `α < 3/2` the raw tail dominates the mismatch
tail at `⌈n/α⌉` up to an error `o(n^{-1/2})` (the Chernoff estimate of the note). -/
theorem eventually_lower_comparison {q u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto (fun m : ℕ => √(m : ℝ) * u m) atTop (𝓝 L))
    (hlow : ∀ α : ℝ, 0 < α → α < 3 / 2 → ∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ => √(n : ℝ) * err n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, u ⌈(n : ℝ) / α⌉₊ - err n ≤ q n)
    {c : ℝ} (hc : c < √(3 / 2) * L) :
    ∀ᶠ n : ℕ in atTop, c < √(n : ℝ) * q n := by
  have hcont : Tendsto (fun α : ℝ => √α * L) (𝓝[<] (3 / 2)) (𝓝 (√(3 / 2) * L)) :=
    ((Real.continuous_sqrt.tendsto _).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ α in 𝓝[<] (3 / 2 : ℝ), 0 < α :=
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 2)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ α in 𝓝[<] (3 / 2 : ℝ), α < 3 / 2 := self_mem_nhdsWithin
  obtain ⟨α, hcα, hα0, hα1⟩ := ((hcont.eventually (lt_mem_nhds hc)).and (hpos.and hlt)).exists
  obtain ⟨err, herr, hq⟩ := hlow α hα0 hα1
  have hx : Tendsto (fun n : ℕ => (n : ℝ) / α) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hα0
  have hlim : Tendsto (fun n : ℕ => √(n : ℝ) * u ⌈(n : ℝ) / α⌉₊ - √(n : ℝ) * err n) atTop
      (𝓝 (√α * L - 0)) :=
    (tendsto_sqrt_mul_comp hu (tendsto_nat_ceil_atTop.comp hx) (tendsto_div_ceil hα0)).sub herr
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds hcα), hq] with n h1 h2
  have h3 : √(n : ℝ) * (u ⌈(n : ℝ) / α⌉₊ - err n) ≤ √(n : ℝ) * q n :=
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  rw [mul_sub] at h3
  linarith

/-- §5, upper comparison. `hup`: for every `β > 9/2` the raw tail is dominated by the
mismatch tail at `⌊n/β⌋` up to an error `o(n^{-1/2})` (the geometric-overhead, Azuma and
zero-holding estimates of the note). -/
theorem eventually_upper_comparison {q u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto (fun m : ℕ => √(m : ℝ) * u m) atTop (𝓝 L))
    (hup : ∀ β : ℝ, 9 / 2 < β → ∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ => √(n : ℝ) * err n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, q n ≤ u ⌊(n : ℝ) / β⌋₊ + err n)
    {c : ℝ} (hc : √(9 / 2) * L < c) :
    ∀ᶠ n : ℕ in atTop, √(n : ℝ) * q n < c := by
  have hcont : Tendsto (fun β : ℝ => √β * L) (𝓝[>] (9 / 2)) (𝓝 (√(9 / 2) * L)) :=
    ((Real.continuous_sqrt.tendsto _).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have hgt : ∀ᶠ β in 𝓝[>] (9 / 2 : ℝ), 9 / 2 < β := self_mem_nhdsWithin
  obtain ⟨β, hcβ, hβ⟩ := ((hcont.eventually (gt_mem_nhds hc)).and hgt).exists
  have hβ0 : 0 < β := by linarith
  obtain ⟨err, herr, hq⟩ := hup β hβ
  have hx : Tendsto (fun n : ℕ => (n : ℝ) / β) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hβ0
  have hlim : Tendsto (fun n : ℕ => √(n : ℝ) * u ⌊(n : ℝ) / β⌋₊ + √(n : ℝ) * err n) atTop
      (𝓝 (√β * L + 0)) :=
    (tendsto_sqrt_mul_comp hu (tendsto_nat_floor_atTop.comp hx) (tendsto_div_floor hβ0)).add herr
  rw [add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hcβ), hq] with n h1 h2
  have h3 : √(n : ℝ) * q n ≤ √(n : ℝ) * (u ⌊(n : ℝ) / β⌋₊ + err n) :=
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  rw [mul_add] at h3
  linarith

/-- **§5, the physical holding-time comparison.** With `L = √(2/π) A` from §1 and the clock
comparisons `hlow` (`α < 3/2`) and `hup` (`β > 9/2`):
`√(3/2) √(2/π) A ≤ liminf √n q_n` and `limsup √n q_n ≤ √(9/2) √(2/π) A`, in the form: every
constant below the first bound is eventually below `√n q_n`, and every constant above the
second is eventually above it. No physical limit is asserted. -/
theorem physical_comparison {q u : ℕ → ℝ} {A : ℝ} (hu : Antitone u) (hu0 : ∀ m, 0 ≤ u m)
    (hsum : Tendsto (fun M : ℕ => (∑ j ∈ range M, u j) / √(M : ℝ)) atTop
      (𝓝 (2 * (√(2 / Real.pi) * A))))
    (hlow : ∀ α : ℝ, 0 < α → α < 3 / 2 → ∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ => √(n : ℝ) * err n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, u ⌈(n : ℝ) / α⌉₊ - err n ≤ q n)
    (hup : ∀ β : ℝ, 9 / 2 < β → ∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ => √(n : ℝ) * err n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, q n ≤ u ⌊(n : ℝ) / β⌋₊ + err n) :
    (∀ c < √(3 / 2) * (√(2 / Real.pi) * A), ∀ᶠ n : ℕ in atTop, c < √(n : ℝ) * q n) ∧
      (∀ c > √(9 / 2) * (√(2 / Real.pi) * A), ∀ᶠ n : ℕ in atTop, √(n : ℝ) * q n < c) := by
  have hL := embedded_constant hu hu0 hsum
  exact ⟨fun c hc => eventually_lower_comparison hL hlow hc,
    fun c hc => eventually_upper_comparison hL hup hc⟩

end CollatzConjecture.TriplingPostCenterLeadingConstant
