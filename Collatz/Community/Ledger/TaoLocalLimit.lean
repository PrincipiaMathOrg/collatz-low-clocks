import Mathlib
open Real

namespace CollatzConjecture.TaoLocal

/-- Negative binomial `NB(k+1, 1/2)`: `P(F = f) = C(f+k, k) 2^{-(f+k+1)}` (failures before the
`(k+1)`-st success). The sum of `t` paired gaps `b_1+…+b_t` is `2t + F` with `k = 2t-1`. -/
noncomputable def nb (k f : ℕ) : ℝ := ((f + k).choose k : ℝ) * (1 / 2) ^ (f + k + 1)

lemma nb_nonneg (k f : ℕ) : 0 ≤ nb k f := by unfold nb; positivity

lemma hasSum_nb (k : ℕ) : HasSum (nb k) 1 := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) k
    (r := 1 / 2) (by rw [Real.norm_eq_abs]; norm_num)
  have := h.mul_left ((1 / 2) ^ (k + 1))
  convert this using 1
  · funext f; unfold nb; rw [show f + k + 1 = f + (k + 1) by ring, pow_add]; ring
  · rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num]; field_simp

/-- Ratio of consecutive masses: `2 (f+1) P(f+1) = (f+k+1) P(f)`. -/
lemma nb_succ (k f : ℕ) : 2 * (f + 1) * nb k (f + 1) = (f + k + 1) * nb k f := by
  unfold nb
  have h := Nat.choose_mul_succ_eq (f + k) k
  rw [show f + k + 1 - k = f + 1 by omega] at h
  have h' : ((f + k).choose k : ℝ) * (f + k + 1) = ((f + k + 1).choose k : ℝ) * (f + 1) := by
    exact_mod_cast h
  rw [show f + 1 + k = f + k + 1 by ring, show f + k + 1 + 1 = (f + k + 1) + 1 by ring, pow_succ]
  linear_combination (-(1 / 2 : ℝ) ^ (f + k + 1)) * h'

lemma nb_up (k : ℕ) : ∀ f, f ≤ k → nb k f ≤ nb k k := by
  -- increasing on `[0, k]`
  have step : ∀ f, f + 1 ≤ k → nb k f ≤ nb k (f + 1) := fun f hf => by
    have h := nb_succ k f
    have h0 := nb_nonneg k f
    have : (2 * (f + 1) : ℝ) ≤ f + k + 1 := by
      have : (f + 1 : ℝ) ≤ k := by exact_mod_cast hf
      linarith
    nlinarith [nb_nonneg k (f + 1)]
  have key : ∀ d f, f + d = k → nb k f ≤ nb k k := by
    intro d
    induction d with
    | zero => intro f hf; rw [← hf]; simp
    | succ d ih => intro f hf; exact (step f (by omega)).trans (ih (f + 1) (by omega))
  intro f hf
  exact key (k - f) f (by omega)

lemma nb_down (k : ℕ) : ∀ i, nb k (k + i) ≤ nb k k := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have h := nb_succ k (k + i)
    have h0 := nb_nonneg k (k + i)
    have h1 := nb_nonneg k (k + i + 1)
    have : (k + i + k + 1 : ℝ) ≤ 2 * (k + i + 1) := by
      have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith
    push_cast at h
    have : nb k (k + i + 1) ≤ nb k (k + i) := by nlinarith
    exact this.trans ih

/-- The mode `f = k` carries the largest mass. -/
lemma nb_le_mode (k f : ℕ) : nb k f ≤ nb k k := by
  rcases le_or_gt f k with h | h
  · exact nb_up k f h
  · obtain ⟨i, rfl⟩ : ∃ i, f = k + i := ⟨f - k, by omega⟩
    exact nb_down k i

/-- Slow decay after the mode: `P(k+i) ≥ P(k) (1 - i(i+1)/(4(k+1)))`. -/
lemma nb_window (k : ℕ) : ∀ i : ℕ,
    nb k k * (1 - (i * (i + 1) : ℝ) / (4 * (k + 1))) ≤ nb k (k + i) := by
  have hk : (0:ℝ) < 4 * (k + 1) := by positivity
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have h := nb_succ k (k + i)
    have hM := nb_nonneg k k
    push_cast at h ⊢
    -- ratio r = (2k+i+1)/(2(k+i+1)) ≥ 1 - (i+1)/(2(k+1))
    set S := (i * (i + 1) : ℝ) / (4 * (k + 1)) with hS
    set r := ((i : ℝ) + 1) / (2 * (k + 1)) with hr
    have hS0 : 0 ≤ S := by positivity
    have hr0 : 0 ≤ r := by positivity
    have hnext : (1 - r) * nb k (k + i) ≤ nb k (k + i + 1) := by
      have hpos : (0:ℝ) < 2 * (k + i + 1) := by positivity
      have e : nb k (k + i + 1) = (k + i + k + 1) / (2 * (k + i + 1)) * nb k (k + i) := by
        field_simp; linarith
      rw [e]
      apply mul_le_mul_of_nonneg_right _ (nb_nonneg _ _)
      have e1 : ((k : ℝ) + i + k + 1) / (2 * (k + i + 1)) = 1 - (i + 1) / (2 * (k + i + 1)) := by
        field_simp; ring
      have e2 : ((i : ℝ) + 1) / (2 * (k + i + 1)) ≤ (i + 1) / (2 * (k + 1)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith)
      rw [e1, hr]; linarith
    have target : 1 - ((i + 1 : ℝ) * (i + 1 + 1)) / (4 * (k + 1)) = 1 - S - r := by
      rw [hS, hr]; field_simp; ring
    rw [show k + (i + 1) = k + i + 1 by ring]
    rw [target]
    by_cases hneg : 1 - S - r ≤ 0
    · nlinarith [nb_nonneg k (k + i + 1)]
    · have h1S : 0 ≤ 1 - S := by linarith
      have h1r : 0 ≤ 1 - r := by linarith
      calc nb k k * (1 - S - r) ≤ nb k k * ((1 - S) * (1 - r)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hM
        _ = (1 - r) * (nb k k * (1 - S)) := by ring
        _ ≤ (1 - r) * nb k (k + i) := mul_le_mul_of_nonneg_left ih h1r
        _ ≤ _ := hnext

/-- **Local limit bound (anti-concentration).** Every mass of `NB(k+1, 1/2)` is at most
`2/√(k+1)`. This is the input behind Tao's (7.48) and Lemma 7.10. -/
theorem nb_le (k f : ℕ) : nb k f ≤ 2 / sqrt (k + 1) := by
  set w := Nat.sqrt (k + 1) with hw
  have hw2 : w * w ≤ k + 1 := Nat.sqrt_le (k + 1)
  have hw3 : k + 1 < (w + 1) * (w + 1) := Nat.lt_succ_sqrt (k + 1)
  have hk : (0:ℝ) < 4 * (k + 1) := by positivity
  -- each of the w+1 masses after the mode is ≥ P(k)/2
  have half : ∀ i ≤ w, nb k k / 2 ≤ nb k (k + i) := fun i hi => by
    refine le_trans ?_ (nb_window k i)
    have : (i * (i + 1) : ℝ) ≤ 2 * (k + 1) := by
      have h1 : i * i ≤ w * w := Nat.mul_le_mul hi hi
      have h2 : w ≤ w * w := Nat.le_mul_self w
      have : i * (i + 1) ≤ 2 * (k + 1) := by nlinarith
      exact_mod_cast this
    have : (i * (i + 1) : ℝ) / (4 * (k + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ hk]; linarith
    nlinarith [nb_nonneg k k]
  have hsum : ∑ i ∈ Finset.range (w + 1), nb k (k + i) ≤ 1 := by
    have hs := hasSum_nb k
    have : ∑ i ∈ Finset.range (w + 1), nb k (k + i) =
        ∑ f ∈ (Finset.range (w + 1)).map (addLeftEmbedding k), nb k f := by
      rw [Finset.sum_map]; rfl
    rw [this, ← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun f _ => nb_nonneg k f)
  have hlow : ((w + 1 : ℕ) : ℝ) * (nb k k / 2) ≤ 1 := by
    have := Finset.sum_le_sum (fun i (hi : i ∈ Finset.range (w + 1)) =>
      half i (by rw [Finset.mem_range] at hi; omega))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have hsq : sqrt (k + 1) < (w + 1 : ℝ) := by
    rw [sqrt_lt' (by positivity)]
    have : ((k + 1 : ℕ) : ℝ) < ((w + 1) * (w + 1) : ℕ) := by exact_mod_cast hw3
    push_cast at this; nlinarith
  have hs0 : 0 < sqrt (k + 1) := sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hs0]
  have hM := nb_le_mode k f
  have h0 := nb_nonneg k k
  push_cast at hlow
  nlinarith

end CollatzConjecture.TaoLocal
