import Mathlib

/-! # A first-passage form of W (19) from one-step averaging (Plasma AI's Lemma 10.6 shape)

Plasma AI's paper "Limit laws, the backward tree and orbit constraints for the Collatz map"
(github.com/plasma-ai/collatz, 2026), Lemma 10.6 (`one_step_averaging`), gives for the law of a
transported observable on uniform integers of `[1, 2^w]` an estimate of the shape
`‖2 μ_w - μ_{w-1} - μ_{w+θ-1}‖ ≪_A (w - u)^{-A}`, `θ = log₂ 3`. Dingus182 (n-13310e2b48) observed
that this is not a drop-in for hypothesis (9) of `IteratedSmoothing.iterated_smoothing` (W's level
grid does not match) and proposed instead the following elementary package, with the one-step
averaging as the only hypothesis `H1`. Everything here is proved; `H1` stays a hypothesis.

Fix `1 < θ < 2`, `r : ℝ`, `ε ≥ 0`, `m : ℝ → ℤ → ℝ` with `|m| ≤ 1`.
* `H1 θ r ε m`: `|m w s - (m (w-1) (s-1) + m (w-1+θ) (s-1)) / 2| ≤ ε` for `w > r`.
* `stop θ r f n w s`: the walk `w ↦ w - 1` or `w - 1 + θ` (probability ½ each, date `s ↦ s - 1`),
  stopped at the first height `≤ r` or after `n` steps.
* S1 `stopped_averaging`: `|m w s - stop n w s| ≤ n ε`.
* S2 `stop_eq_sum`: `stop n w s = ∑_{t ≤ n} ∑_{k ≤ t} wt n w t k · f (w - t + θ k) (s - t)` with
  `wt ≥ 0` (`wt_nonneg`), `∑ wt = 1` (`wt_sum_one`), `wt ≤ C(t,k)/2^t` (`wt_le_choose`), and every
  nonzero weight stopped (`r - 1 < w - t + θk ≤ r`, so `t ≥ w - r`) or unstopped (`t = n`,
  `w - n + θk > r`) (`classify`, `stopped_t_ge`).
* S3 `binom_atom`: `C(t,k)/2^t ≤ 1/√t` for `t ≥ 1`.
* S4 `one_k_per_t`: for each `t` at most one `k` is stopped (uses `θ > 1`).
* S5 `unstopped_mass`: the unstopped weights sum to `≤ 4n/((2-θ)n - 2(w-r))²` (Chebyshev, via the
  exact identity `∑ C(n,k)(2k-n)² = n 2^n`, `binom_var`).
* S6 `date_atom`: for `1 < θ ≤ 317/200`, `w > r + 1`, `n = ⌈8(w-r)⌉`, and `m ≤ g` at heights in
  `(r-1, r]` with `g ≥ 0` summable, `∑' g ≤ G`:
  `m w s ≤ G/√(w-r) + n ε + 19/(w-r)`. (The constant `12` proposed in n-13310e2b48 is too small for
  `n = ⌈8(w-r)⌉`: the unstopped mass alone can reach `≈ 18.4/(w-r)`; `19` is proved here.)
  `date_atom_log` is the case `θ = log₂ 3` (`logb_two_three_bounds`: `1 < log₂ 3 ≤ 317/200`).

Collatz is not proved; `noNontrivialCycle`, `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.FirstPassageSmoothing
open Real Finset

/-- One-step averaging above height `r` with error `ε`. -/
def H1 (θ r ε : ℝ) (m : ℝ → ℤ → ℝ) : Prop :=
  ∀ w : ℝ, r < w → ∀ s : ℤ, |m w s - (m (w - 1) (s - 1) + m (w - 1 + θ) (s - 1)) / 2| ≤ ε

/-- The averaging walk, stopped at the first height `≤ r` or after `n` steps. -/
noncomputable def stop (θ r : ℝ) (f : ℝ → ℤ → ℝ) : ℕ → ℝ → ℤ → ℝ
  | 0, w, s => f w s
  | n + 1, w, s => if w ≤ r then f w s else
      (stop θ r f n (w - 1) (s - 1) + stop θ r f n (w - 1 + θ) (s - 1)) / 2

/-! ### S1 -/

/-- **S1.** -/
theorem stopped_averaging {θ r ε : ℝ} {m : ℝ → ℤ → ℝ} (hε : 0 ≤ ε) (h : H1 θ r ε m) :
    ∀ (n : ℕ) (w : ℝ) (s : ℤ), |m w s - stop θ r m n w s| ≤ n * ε := by
  intro n
  induction n with
  | zero => intro w s; simp [stop]
  | succ n ih =>
    intro w s
    by_cases hw : w ≤ r
    · simp only [stop, if_pos hw, sub_self, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hε
    · simp only [stop, if_neg hw]
      have e1 := abs_le.mp (h w (lt_of_not_ge hw) s)
      have e2 := abs_le.mp (ih (w - 1) (s - 1))
      have e3 := abs_le.mp (ih (w - 1 + θ) (s - 1))
      rw [abs_le]
      push_cast
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-! ### S2: the weights -/

/-- Weight of `t` steps with `k` up-steps in `stop`. -/
noncomputable def wt (θ r : ℝ) : ℕ → ℝ → ℕ → ℕ → ℝ
  | 0, _, t, k => if t = 0 ∧ k = 0 then 1 else 0
  | n + 1, w, t, k =>
    if w ≤ r then (if t = 0 ∧ k = 0 then 1 else 0)
    else if t = 0 then 0
    else (wt θ r n (w - 1) (t - 1) k +
      (if k = 0 then 0 else wt θ r n (w - 1 + θ) (t - 1) (k - 1))) / 2

theorem wt_of_le (θ r : ℝ) {w : ℝ} (hw : w ≤ r) :
    ∀ n t k, wt θ r n w t k = if t = 0 ∧ k = 0 then 1 else 0 := by
  intro n t k
  cases n with
  | zero => simp only [wt]
  | succ n => simp only [wt, if_pos hw]

theorem wt_succ_gt_zero (θ r : ℝ) {w : ℝ} (hw : ¬ w ≤ r) (n k : ℕ) :
    wt θ r (n + 1) w 0 k = 0 := by
  simp [wt, hw]

theorem wt_succ_gt (θ r : ℝ) {w : ℝ} (hw : ¬ w ≤ r) (n t k : ℕ) :
    wt θ r (n + 1) w (t + 1) k = (wt θ r n (w - 1) t k +
      (if k = 0 then 0 else wt θ r n (w - 1 + θ) t (k - 1))) / 2 := by
  simp [wt, hw]

theorem wt_nonneg (θ r : ℝ) : ∀ n w t k, 0 ≤ wt θ r n w t k := by
  intro n
  induction n with
  | zero => intro w t k; simp only [wt]; split_ifs <;> norm_num
  | succ n ih =>
    intro w t k
    by_cases hw : w ≤ r
    · rw [wt_of_le θ r hw]; split_ifs <;> norm_num
    · rcases t with _ | t
      · rw [wt_succ_gt_zero θ r hw]
      · rw [wt_succ_gt θ r hw]
        split_ifs
        · exact div_nonneg (add_nonneg (ih _ _ _) le_rfl) (by norm_num)
        · exact div_nonneg (add_nonneg (ih _ _ _) (ih _ _ _)) (by norm_num)

theorem wt_eq_zero_of_lt (θ r : ℝ) : ∀ n w t k, t < k → wt θ r n w t k = 0 := by
  intro n
  induction n with
  | zero => intro w t k h; simp only [wt]; rw [if_neg (by omega)]
  | succ n ih =>
    intro w t k h
    by_cases hw : w ≤ r
    · rw [wt_of_le θ r hw, if_neg (by omega)]
    · rcases t with _ | t
      · exact wt_succ_gt_zero θ r hw n k
      · rw [wt_succ_gt θ r hw, ih _ _ _ (by omega)]
        rcases k with _ | k
        · exact absurd h (by omega)
        · rw [if_neg (Nat.add_one_ne_zero k), Nat.add_sub_cancel, ih _ _ _ (by omega)]
          norm_num

theorem delta_sum (f : ℝ → ℤ → ℝ) (θ w : ℝ) (s : ℤ) (n : ℕ) :
    ∑ t ∈ range (n + 1), ∑ k ∈ range (t + 1),
      (if t = 0 ∧ k = 0 then (1 : ℝ) else 0) * f (w - t + θ * k) (s - t) = f w s := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro k _
    simp [ht]
  · intro h
    simp at h

theorem step_t (θ r : ℝ) (f : ℝ → ℤ → ℝ) (n : ℕ) {w : ℝ} (s : ℤ) (hw : ¬ w ≤ r) (t : ℕ) :
    ∑ k ∈ range (t + 1 + 1), wt θ r (n + 1) w (t + 1) k *
        f (w - ((t + 1 : ℕ) : ℝ) + θ * k) (s - ((t + 1 : ℕ) : ℤ)) =
      (∑ k ∈ range (t + 1), wt θ r n (w - 1) t k * f (w - 1 - t + θ * k) (s - 1 - t) +
       ∑ k ∈ range (t + 1), wt θ r n (w - 1 + θ) t k * f (w - 1 + θ - t + θ * k) (s - 1 - t)) /
        2 := by
  have hA : ∑ k ∈ range (t + 1 + 1), wt θ r n (w - 1) t k *
        f (w - ((t + 1 : ℕ) : ℝ) + θ * k) (s - ((t + 1 : ℕ) : ℤ)) =
      ∑ k ∈ range (t + 1), wt θ r n (w - 1) t k * f (w - 1 - t + θ * k) (s - 1 - t) := by
    rw [Finset.sum_range_succ, wt_eq_zero_of_lt θ r n (w - 1) t (t + 1) (by omega), zero_mul,
      add_zero]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show w - ((t + 1 : ℕ) : ℝ) + θ * k = w - 1 - t + θ * k by push_cast; ring,
      show s - ((t + 1 : ℕ) : ℤ) = s - 1 - t by push_cast; ring]
  have hB : ∑ k ∈ range (t + 1 + 1), (if k = 0 then 0 else wt θ r n (w - 1 + θ) t (k - 1)) *
        f (w - ((t + 1 : ℕ) : ℝ) + θ * k) (s - ((t + 1 : ℕ) : ℤ)) =
      ∑ k ∈ range (t + 1), wt θ r n (w - 1 + θ) t k * f (w - 1 + θ - t + θ * k) (s - 1 - t) := by
    rw [Finset.sum_range_succ', if_pos rfl, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [if_neg (Nat.add_one_ne_zero k), Nat.add_sub_cancel,
      show w - ((t + 1 : ℕ) : ℝ) + θ * ((k + 1 : ℕ) : ℝ) = w - 1 + θ - t + θ * k by push_cast; ring,
      show s - ((t + 1 : ℕ) : ℤ) = s - 1 - t by push_cast; ring]
  simp_rw [wt_succ_gt θ r hw]
  rw [← hA, ← hB, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- **S2.** `stop` is a finite average of `f` along the stopped walk. -/
theorem stop_eq_sum (θ r : ℝ) (f : ℝ → ℤ → ℝ) :
    ∀ (n : ℕ) (w : ℝ) (s : ℤ), stop θ r f n w s =
      ∑ t ∈ range (n + 1), ∑ k ∈ range (t + 1), wt θ r n w t k * f (w - t + θ * k) (s - t) := by
  intro n
  induction n with
  | zero => intro w s; simp [stop, wt]
  | succ n ih =>
    intro w s
    by_cases hw : w ≤ r
    · simp only [stop, if_pos hw]
      simp_rw [wt_of_le θ r hw]
      exact (delta_sum f θ w s (n + 1)).symm
    · simp only [stop, if_neg hw]
      rw [ih (w - 1) (s - 1), ih (w - 1 + θ) (s - 1), Finset.sum_range_succ' _ (n + 1)]
      simp only [wt_succ_gt_zero θ r hw, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_congr rfl (fun t _ => step_t θ r f n s hw t)]
      rw [← Finset.sum_div, Finset.sum_add_distrib]

theorem stop_one (θ r : ℝ) : ∀ n w s, stop θ r (fun _ _ => 1) n w s = 1 := by
  intro n
  induction n with
  | zero => intro w s; rfl
  | succ n ih =>
    intro w s
    simp only [stop]
    split_ifs
    · rfl
    · rw [ih, ih]; norm_num

/-- The weights sum to one. -/
theorem wt_sum_one (θ r : ℝ) (n : ℕ) (w : ℝ) :
    ∑ t ∈ range (n + 1), ∑ k ∈ range (t + 1), wt θ r n w t k = 1 := by
  have h := stop_eq_sum θ r (fun _ _ => 1) n w 0
  rw [stop_one] at h
  simpa using h.symm

/-- The weights are bounded by the binomial law. -/
theorem wt_le_choose (θ r : ℝ) : ∀ n w t k, wt θ r n w t k ≤ (t.choose k : ℝ) / 2 ^ t := by
  intro n
  induction n with
  | zero =>
    intro w t k
    simp only [wt]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; norm_num
    · positivity
  | succ n ih =>
    intro w t k
    by_cases hw : w ≤ r
    · rw [wt_of_le θ r hw]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; norm_num
      · positivity
    · rcases t with _ | t
      · rw [wt_succ_gt_zero θ r hw]; positivity
      · rw [wt_succ_gt θ r hw]
        rcases k with _ | k
        · rw [if_pos rfl, add_zero]
          have h := ih (w - 1) t 0
          simp only [Nat.choose_zero_right, Nat.cast_one] at h ⊢
          rw [pow_succ]
          calc wt θ r n (w - 1) t 0 / 2 ≤ (1 / 2 ^ t) / 2 := by linarith
            _ = 1 / (2 ^ t * 2) := by field_simp
        · rw [if_neg (Nat.add_one_ne_zero k), Nat.add_sub_cancel]
          have h1 := ih (w - 1) t (k + 1)
          have h2 := ih (w - 1 + θ) t k
          have hc : (t + 1).choose (k + 1) = t.choose k + t.choose (k + 1) := by
            first
              | exact Nat.choose_succ_succ' t k
              | exact Nat.choose_succ_succ t k
          rw [hc, Nat.cast_add, pow_succ,
            show ((t.choose k : ℝ) + (t.choose (k + 1) : ℝ)) / (2 ^ t * 2) =
              ((t.choose (k + 1) : ℝ) / 2 ^ t + (t.choose k : ℝ) / 2 ^ t) / 2 by field_simp; ring]
          linarith

theorem wt_ne_zero_of_le {θ r w : ℝ} (hw : w ≤ r) {n t k : ℕ} (h : wt θ r n w t k ≠ 0) :
    t = 0 ∧ k = 0 := by
  rw [wt_of_le θ r hw] at h
  by_contra hc
  exact h (if_neg hc)

/-- **S2, support.** For `w > r` every nonzero weight is stopped or unstopped. -/
theorem classify {θ r : ℝ} (hθ : 0 < θ) : ∀ (n : ℕ) (w : ℝ) (t k : ℕ), r < w →
    wt θ r n w t k ≠ 0 →
    (r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r) ∨ (t = n ∧ r < w - n + θ * k) := by
  intro n
  induction n with
  | zero =>
    intro w t k hw h
    simp only [wt] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      right
      refine ⟨rfl, ?_⟩
      simpa using hw
    · exact absurd rfl h
  | succ n ih =>
    intro w t k hw h
    have hw' : ¬ w ≤ r := not_le.mpr hw
    rcases t with _ | t
    · rw [wt_succ_gt_zero θ r hw'] at h; exact absurd rfl h
    · rw [wt_succ_gt θ r hw'] at h
      have key : wt θ r n (w - 1) t k ≠ 0 ∨
          (k ≠ 0 ∧ wt θ r n (w - 1 + θ) t (k - 1) ≠ 0) := by
        by_contra hc
        push_neg at hc
        obtain ⟨h1, h2⟩ := hc
        apply h
        rw [h1]
        by_cases hk : k = 0
        · simp [hk]
        · rw [if_neg hk, h2 hk]; norm_num
      rcases key with ha | ⟨hk, hb⟩
      · by_cases h1 : w - 1 ≤ r
        · obtain ⟨rfl, rfl⟩ := wt_ne_zero_of_le h1 ha
          left
          push_cast
          constructor <;> linarith
        · rcases ih (w - 1) t k (lt_of_not_ge h1) ha with ⟨l1, l2⟩ | ⟨rfl, l3⟩
          · left
            push_cast
            constructor <;> linarith
          · right
            refine ⟨rfl, ?_⟩
            push_cast
            linarith
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [Nat.succ_sub_one] at hb
        by_cases h2 : w - 1 + θ ≤ r
        · obtain ⟨rfl, rfl⟩ := wt_ne_zero_of_le h2 hb
          left
          push_cast
          constructor <;> linarith
        · rcases ih (w - 1 + θ) t k (lt_of_not_ge h2) hb with ⟨l1, l2⟩ | ⟨rfl, l3⟩
          · left
            push_cast
            constructor <;> linarith
          · right
            refine ⟨rfl, ?_⟩
            push_cast
            linarith

/-- A stopped weight has `t ≥ w - r`. -/
theorem stopped_t_ge {θ r w : ℝ} (hθ : 0 < θ) {t k : ℕ} (h : w - t + θ * k ≤ r) :
    w - r ≤ t := by
  have : 0 ≤ θ * k := mul_nonneg hθ.le (Nat.cast_nonneg _)
  linarith

/-! ### S3 -/

theorem centralBinom_sq_le (m : ℕ) : (Nat.centralBinom m) ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have hpoly : (2 * m + 1) ^ 2 * (3 * m + 4) ≤ 4 * (3 * m + 1) * (m + 1) ^ 2 := by
      have : (2 * m + 1) ^ 2 * (3 * m + 4) + m = 4 * (3 * m + 1) * (m + 1) ^ 2 := by ring
      exact Nat.le.intro this
    have key : ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (3 * (m + 1) + 1) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      rw [h]
      calc (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 * (3 * (m + 1) + 1)
          = 4 * ((2 * m + 1) ^ 2 * (3 * m + 4)) * (Nat.centralBinom m) ^ 2 := by ring
        _ ≤ 4 * (4 * (3 * m + 1) * (m + 1) ^ 2) * (Nat.centralBinom m) ^ 2 := by gcongr
        _ = 16 * (m + 1) ^ 2 * ((Nat.centralBinom m) ^ 2 * (3 * m + 1)) := by ring
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := by gcongr
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    have key' : (m + 1) ^ 2 * (Nat.centralBinom (m + 1) ^ 2 * (3 * (m + 1) + 1)) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * (Nat.centralBinom (m + 1) ^ 2 * (3 * (m + 1) + 1))
          = ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (3 * (m + 1) + 1) := by ring
        _ ≤ _ := key
    exact Nat.le_of_mul_le_mul_left key' hpos

theorem choose_sq_mul_le (t k : ℕ) : (t.choose k) ^ 2 * t ≤ 4 ^ t := by
  have hmid := Nat.choose_le_middle k t
  have h2 : (t.choose k) ^ 2 * t ≤ (t.choose (t / 2)) ^ 2 * t := by gcongr
  refine le_trans h2 ?_
  rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
  · have hj : 2 * j / 2 = j := by omega
    rw [hj, ← Nat.centralBinom_eq_two_mul_choose]
    have := centralBinom_sq_le j
    calc Nat.centralBinom j ^ 2 * (2 * j) ≤ Nat.centralBinom j ^ 2 * (3 * j + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ j := this
      _ = 4 ^ (2 * j) := by rw [pow_mul]; norm_num
  · have hj : (2 * j + 1) / 2 = j := by omega
    rw [hj]
    have hc : Nat.centralBinom (j + 1) = 2 * (2 * j + 1).choose j := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      have e : (2 * j + 1 + 1).choose (j + 1) = (2 * j + 1).choose j + (2 * j + 1).choose (j + 1) := by
        first
          | exact Nat.choose_succ_succ' (2 * j + 1) j
          | exact Nat.choose_succ_succ (2 * j + 1) j
      rw [e, Nat.choose_symm_half]
      ring
    have hcb := centralBinom_sq_le (j + 1)
    rw [hc] at hcb
    have h4 : 4 * ((2 * j + 1).choose j ^ 2 * (3 * j + 4)) ≤ 4 * (4 * 16 ^ j) := by
      calc 4 * ((2 * j + 1).choose j ^ 2 * (3 * j + 4))
          = (2 * (2 * j + 1).choose j) ^ 2 * (3 * (j + 1) + 1) := by ring
        _ ≤ 16 ^ (j + 1) := hcb
        _ = 4 * (4 * 16 ^ j) := by ring
    have h5 := Nat.le_of_mul_le_mul_left h4 (by norm_num : 0 < 4)
    calc (2 * j + 1).choose j ^ 2 * (2 * j + 1) ≤ (2 * j + 1).choose j ^ 2 * (3 * j + 4) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 4 * 16 ^ j := h5
      _ = 4 ^ (2 * j + 1) := by rw [pow_succ, pow_mul]; norm_num; ring

/-- **S3.** `C(t,k)/2^t ≤ 1/√t` for `t ≥ 1`. -/
theorem binom_atom {t : ℕ} (ht : 1 ≤ t) (k : ℕ) : (t.choose k : ℝ) / 2 ^ t ≤ 1 / Real.sqrt t := by
  have h := choose_sq_mul_le t k
  have hR : ((t.choose k : ℝ)) ^ 2 * t ≤ (4 : ℝ) ^ t := by exact_mod_cast h
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  rw [div_le_div_iff₀ (by positivity) hs, one_mul]
  have e1 : (t.choose k : ℝ) * Real.sqrt t = Real.sqrt ((t.choose k : ℝ) ^ 2 * t) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have e2 : Real.sqrt ((4 : ℝ) ^ t) = 2 ^ t := by
    rw [show (4 : ℝ) ^ t = (2 ^ t) ^ 2 by rw [← pow_mul, mul_comm t 2, pow_mul]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [e1, ← e2]
  exact Real.sqrt_le_sqrt hR

/-! ### S4 -/

/-- **S4.** At each `t` at most one `k` lands in `(r - 1, r]`. -/
theorem one_k_per_t {θ : ℝ} (hθ : 1 < θ) {r w : ℝ} {t k₁ k₂ : ℕ}
    (h1 : r - 1 < w - t + θ * k₁ ∧ w - t + θ * k₁ ≤ r)
    (h2 : r - 1 < w - t + θ * k₂ ∧ w - t + θ * k₂ ≤ r) : k₁ = k₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hk : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ θ)
    linarith [h1.1, h1.2, h2.1, h2.2]
  · have hk : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ θ)
    linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### S5 -/

theorem pascal_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (n + 1 + 1), ((n + 1).choose k : ℝ) * f k =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (f k + f (k + 1)) := by
  have e1 : ∑ k ∈ range (n + 1 + 1), ((n + 1).choose k : ℝ) * f k =
      ∑ k ∈ range (n + 1), ((n.choose k : ℝ) * f (k + 1) + (n.choose (k + 1) : ℝ) * f (k + 1)) +
        f 0 := by
    rw [Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      have hc : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := by
        first
          | exact Nat.choose_succ_succ' n k
          | exact Nat.choose_succ_succ n k
      rw [hc, Nat.cast_add]
      ring
    · simp
  have e2 : ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ) * f (k + 1) =
      ∑ k ∈ range n, (n.choose (k + 1) : ℝ) * f (k + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
  have e3 : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * f k =
      ∑ k ∈ range n, (n.choose (k + 1) : ℝ) * f (k + 1) + f 0 := by
    rw [Finset.sum_range_succ']
    simp
  rw [e1, Finset.sum_add_distrib, e2]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [e3]
  ring

/-- `∑ C(n,k) (2k - n)² = n 2^n`. -/
theorem binom_var (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 2 = (n : ℝ) * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : ∑ k ∈ range (n + 1 + 1), ((n + 1).choose k : ℝ) *
          (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 =
        ∑ k ∈ range (n + 1), (n.choose k : ℝ) * ((2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 +
          (2 * ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2) :=
      pascal_sum n (fun k => (2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2)
    rw [hp]
    have hsum : ∑ k ∈ range (n + 1), (n.choose k : ℝ) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    have hterm : ∀ k ∈ range (n + 1), (n.choose k : ℝ) * ((2 * (k : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 +
          (2 * ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2) =
        2 * ((n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 2) + 2 * (n.choose k : ℝ) := by
      intro k _
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ih, hsum]
    push_cast
    ring

/-- **S5.** The unstopped weights have mass `≤ 4n/((2-θ)n - 2(w-r))²`. -/
theorem unstopped_mass {θ r w : ℝ} (hθ0 : 0 < θ) (hθ : θ < 2) {n : ℕ}
    (hD : 0 < (2 - θ) * n - 2 * (w - r)) :
    ∑ k ∈ range (n + 1), (if r < w - n + θ * k then wt θ r n w n k else 0) ≤
      4 * n / ((2 - θ) * n - 2 * (w - r)) ^ 2 := by
  set D := (2 - θ) * n - 2 * (w - r) with hDdef
  have hD0 : D ≠ 0 := hD.ne'
  calc ∑ k ∈ range (n + 1), (if r < w - n + θ * k then wt θ r n w n k else 0)
      ≤ ∑ k ∈ range (n + 1), (n.choose k : ℝ) / 2 ^ n * (4 * (2 * (k : ℝ) - n) ^ 2 / D ^ 2) := by
        apply Finset.sum_le_sum
        intro k _
        split_ifs with hk
        · have hw := wt_le_choose θ r n w n k
          have hlt : D < θ * (2 * (k : ℝ) - n) := by rw [hDdef]; linarith
          have hx : 0 < 2 * (k : ℝ) - n := by
            by_contra hc
            push_neg at hc
            nlinarith [mul_nonneg hθ0.le (neg_nonneg.mpr hc)]
          have h2 : D < 2 * (2 * (k : ℝ) - n) := by
            have := mul_pos (by linarith : (0 : ℝ) < 2 - θ) hx
            linarith
          have h1 : 1 ≤ 4 * (2 * (k : ℝ) - n) ^ 2 / D ^ 2 := by
            rw [le_div_iff₀ (pow_pos hD 2)]
            nlinarith [mul_pos (sub_pos.mpr h2) (by linarith : (0 : ℝ) < 2 * (2 * (k : ℝ) - n) + D)]
          calc wt θ r n w n k ≤ (n.choose k : ℝ) / 2 ^ n := hw
            _ = (n.choose k : ℝ) / 2 ^ n * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
        · positivity
    _ = 4 / (D ^ 2 * 2 ^ n) * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (2 * (k : ℝ) - n) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        field_simp <;> ring
    _ = 4 * n / D ^ 2 := by
        rw [binom_var]
        field_simp <;> ring

/-! ### S6 -/

/-- **S6 (the consumer).** Date atoms of the first passage below `r`. -/
theorem date_atom {θ r ε G : ℝ} (hθ1 : 1 < θ) (hθ2 : θ ≤ 317 / 200) {m : ℝ → ℤ → ℝ}
    (hε : 0 ≤ ε) (hm1 : ∀ w s, |m w s| ≤ 1) (hH : H1 θ r ε m)
    {g : ℤ → ℝ} (hg0 : ∀ s, 0 ≤ g s) (hgs : Summable g) (hG : ∑' s, g s ≤ G)
    (hgm : ∀ w' s, r - 1 < w' → w' ≤ r → m w' s ≤ g s)
    {w : ℝ} (hw : r + 1 < w) (s : ℤ) :
    m w s ≤ G / Real.sqrt (w - r) + (⌈8 * (w - r)⌉₊ : ℝ) * ε + 19 / (w - r) := by
  have hθ0 : 0 < θ := by linarith
  set x := w - r with hxdef
  set n := ⌈8 * x⌉₊ with hndef
  have hx1 : 1 < x := by rw [hxdef]; linarith
  have hx0 : 0 < x := by linarith
  have hn8 : 8 * x ≤ n := Nat.le_ceil _
  have hrw : r < w := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  -- S1 and S2
  have h1 := abs_le.mp (stopped_averaging hε hH n w s)
  have h2 := stop_eq_sum θ r m n w s
  -- termwise split into stopped and unstopped parts
  have hterm : ∀ t k : ℕ, wt θ r n w t k * m (w - t + θ * k) (s - t) ≤
      g (s - t) * (if r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r then wt θ r n w t k else 0) +
        (if t = n ∧ r < w - n + θ * k then wt θ r n w t k else 0) := by
    intro t k
    have hw0 := wt_nonneg θ r n w t k
    have hgst := hg0 (s - t)
    have ha : 0 ≤ g (s - t) *
        (if r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r then wt θ r n w t k else 0) := by
      apply mul_nonneg hgst
      split_ifs
      · exact hw0
      · exact le_rfl
    have hb : 0 ≤ (if t = n ∧ r < w - n + θ * k then wt θ r n w t k else 0) := by
      split_ifs
      · exact hw0
      · exact le_rfl
    by_cases hz : wt θ r n w t k = 0
    · calc wt θ r n w t k * m (w - t + θ * k) (s - t) = 0 := by rw [hz, zero_mul]
        _ ≤ _ := add_nonneg ha hb
    · rcases classify hθ0 n w t k hrw hz with hst | hun
      · have hm := hgm (w - t + θ * k) (s - t) hst.1 hst.2
        rw [if_pos hst]
        calc wt θ r n w t k * m (w - t + θ * k) (s - t) ≤ wt θ r n w t k * g (s - t) :=
              mul_le_mul_of_nonneg_left hm hw0
          _ = g (s - t) * wt θ r n w t k := mul_comm _ _
          _ ≤ _ := le_add_of_nonneg_right hb
      · have hm := (abs_le.mp (hm1 (w - t + θ * k) (s - t))).2
        rw [if_pos hun]
        calc wt θ r n w t k * m (w - t + θ * k) (s - t) ≤ wt θ r n w t k * 1 :=
              mul_le_mul_of_nonneg_left hm hw0
          _ = wt θ r n w t k := mul_one _
          _ ≤ _ := le_add_of_nonneg_left ha
  -- the stopped part
  have hstop_t : ∀ t ∈ range (n + 1), ∑ k ∈ range (t + 1),
      (if r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r then wt θ r n w t k else 0) ≤
        1 / Real.sqrt x := by
    intro t _
    rw [← Finset.sum_filter]
    have hcard : ((range (t + 1)).filter
        (fun k : ℕ => r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact one_k_per_t hθ1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hbound : ∀ k ∈ (range (t + 1)).filter
        (fun k : ℕ => r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r),
        wt θ r n w t k ≤ 1 / Real.sqrt x := by
      intro k hk
      have hPk := (Finset.mem_filter.mp hk).2
      have htx : x ≤ t := stopped_t_ge hθ0 hPk.2
      have ht1 : 1 ≤ t := by
        have : (1 : ℝ) < t := by linarith
        exact_mod_cast this.le
      calc wt θ r n w t k ≤ (t.choose k : ℝ) / 2 ^ t := wt_le_choose θ r n w t k
        _ ≤ 1 / Real.sqrt t := binom_atom ht1 k
        _ ≤ 1 / Real.sqrt x := one_div_le_one_div_of_le hsx (Real.sqrt_le_sqrt htx)
    calc ∑ k ∈ (range (t + 1)).filter
          (fun k : ℕ => r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r), wt θ r n w t k
        ≤ ∑ k ∈ (range (t + 1)).filter
          (fun k : ℕ => r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r), 1 / Real.sqrt x :=
          Finset.sum_le_sum hbound
      _ = ((range (t + 1)).filter
          (fun k : ℕ => r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r)).card * (1 / Real.sqrt x) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1 / Real.sqrt x) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = 1 / Real.sqrt x := one_mul _
  have hgsum : ∑ t ∈ range (n + 1), g (s - t) ≤ G := by
    have hinj : Set.InjOn (fun t : ℕ => s - (t : ℤ)) (range (n + 1) : Set ℕ) := by
      intro a _ b _ hab
      have : s - (a : ℤ) = s - (b : ℤ) := hab
      omega
    have e : ∑ t ∈ range (n + 1), g (s - t) =
        ∑ j ∈ (range (n + 1)).image (fun t : ℕ => s - (t : ℤ)), g j :=
      (Finset.sum_image hinj).symm
    rw [e]
    refine le_trans ?_ hG
    first
      | exact Summable.sum_le_tsum _ (fun i _ => hg0 i) hgs
      | exact sum_le_tsum _ (fun i _ => hg0 i) hgs
  have hA : ∑ t ∈ range (n + 1), ∑ k ∈ range (t + 1), g (s - t) *
      (if r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r then wt θ r n w t k else 0) ≤
        G / Real.sqrt x := by
    calc ∑ t ∈ range (n + 1), ∑ k ∈ range (t + 1), g (s - t) *
          (if r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r then wt θ r n w t k else 0)
        = ∑ t ∈ range (n + 1), g (s - t) * ∑ k ∈ range (t + 1),
          (if r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r then wt θ r n w t k else 0) := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [Finset.mul_sum]
      _ ≤ ∑ t ∈ range (n + 1), g (s - t) * (1 / Real.sqrt x) := by
          apply Finset.sum_le_sum
          intro t ht
          exact mul_le_mul_of_nonneg_left (hstop_t t ht) (hg0 _)
      _ = (∑ t ∈ range (n + 1), g (s - t)) * (1 / Real.sqrt x) := by rw [Finset.sum_mul]
      _ ≤ G * (1 / Real.sqrt x) := mul_le_mul_of_nonneg_right hgsum (by positivity)
      _ = G / Real.sqrt x := by ring
  -- the unstopped part
  have hB : ∑ t ∈ range (n + 1), ∑ k ∈ range (t + 1),
      (if t = n ∧ r < w - n + θ * k then wt θ r n w t k else 0) ≤ 19 / x := by
    have hcollapse : ∑ t ∈ range (n + 1), ∑ k ∈ range (t + 1),
        (if t = n ∧ r < w - n + θ * k then wt θ r n w t k else 0) =
        ∑ k ∈ range (n + 1), (if r < w - n + θ * k then wt θ r n w n k else 0) := by
      rw [Finset.sum_eq_single n]
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        simp
      · intro t _ htn
        apply Finset.sum_eq_zero
        intro k _
        rw [if_neg (fun h => htn h.1)]
      · intro h
        exact absurd (Finset.self_mem_range_succ n) h
    rw [hcollapse]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hD0 : (83 / 200 : ℝ) * n - 2 * x ≤ (2 - θ) * n - 2 * x := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - θ - 83 / 200) hn0]
    have hDpos : 0 < (83 / 200 : ℝ) * n - 2 * x := by linarith
    have hDx : 0 < (2 - θ) * n - 2 * x := by linarith
    have hD : 0 < (2 - θ) * n - 2 * (w - r) := hDx
    refine le_trans (unstopped_mass hθ0 (by linarith) hD) ?_
    show 4 * (n : ℝ) / ((2 - θ) * n - 2 * x) ^ 2 ≤ 19 / x
    rw [div_le_div_iff₀ (pow_pos hDx 2) hx0]
    have hsq := pow_le_pow_left₀ hDpos.le hD0 2
    have hu : 0 ≤ (n : ℝ) - 8 * x := by linarith
    nlinarith [mul_nonneg hu hx0.le, mul_nonneg hu hu, sq_nonneg x]
  -- assemble
  have hsum_le : stop θ r m n w s ≤ G / Real.sqrt x + 19 / x := by
    rw [h2]
    calc ∑ t ∈ range (n + 1), ∑ k ∈ range (t + 1), wt θ r n w t k * m (w - t + θ * k) (s - t)
        ≤ ∑ t ∈ range (n + 1), ∑ k ∈ range (t + 1),
            (g (s - t) * (if r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r then wt θ r n w t k else 0) +
              (if t = n ∧ r < w - n + θ * k then wt θ r n w t k else 0)) := by
          apply Finset.sum_le_sum; intro t _
          apply Finset.sum_le_sum; intro k _
          exact hterm t k
      _ = ∑ t ∈ range (n + 1), ∑ k ∈ range (t + 1), g (s - t) *
            (if r - 1 < w - t + θ * k ∧ w - t + θ * k ≤ r then wt θ r n w t k else 0) +
          ∑ t ∈ range (n + 1), ∑ k ∈ range (t + 1),
            (if t = n ∧ r < w - n + θ * k then wt θ r n w t k else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [Finset.sum_add_distrib]
      _ ≤ G / Real.sqrt x + 19 / x := add_le_add hA hB
  linarith [h1.1, h1.2]

/-- `1 < log₂ 3 ≤ 317/200`. -/
theorem logb_two_three_bounds : 1 < Real.logb 2 3 ∧ Real.logb 2 3 ≤ 317 / 200 := by
  constructor
  · rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num), Real.rpow_one]
    norm_num
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    have h : (3 : ℝ) ^ (200 : ℕ) ≤ ((2 : ℝ) ^ ((317 : ℝ) / 200)) ^ (200 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((317 : ℝ) / 200)), ← Real.rpow_mul (by norm_num),
        show (317 : ℝ) / 200 * ((200 : ℕ) : ℝ) = ((317 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hN : (3 : ℕ) ^ 200 ≤ 2 ^ 317 := by decide
      exact_mod_cast hN
    first
      | exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h
      | exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).mp h

/-- **S6 with `θ = log₂ 3`.** -/
theorem date_atom_log {r ε G : ℝ} {m : ℝ → ℤ → ℝ}
    (hε : 0 ≤ ε) (hm1 : ∀ w s, |m w s| ≤ 1) (hH : H1 (Real.logb 2 3) r ε m)
    {g : ℤ → ℝ} (hg0 : ∀ s, 0 ≤ g s) (hgs : Summable g) (hG : ∑' s, g s ≤ G)
    (hgm : ∀ w' s, r - 1 < w' → w' ≤ r → m w' s ≤ g s)
    {w : ℝ} (hw : r + 1 < w) (s : ℤ) :
    m w s ≤ G / Real.sqrt (w - r) + (⌈8 * (w - r)⌉₊ : ℝ) * ε + 19 / (w - r) :=
  date_atom logb_two_three_bounds.1 logb_two_three_bounds.2 hε hm1 hH hg0 hgs hG hgm hw s

end CollatzConjecture.FirstPassageSmoothing
