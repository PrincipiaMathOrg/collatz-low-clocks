import Collatz.Ledger.RankSign

/-!
# Rank recurrence with separated nonzero forcing

A run with zero forcing gives an integral state a power of three. This lets
a separated nonzero forcing exceed the pointwise bound in the basic sign test.
-/

namespace CollatzConjecture.RankSign

variable {ι : Type*}

/-- The last state of a zero-forcing segment of length `q` is divisible by `3^q`. -/
theorem Recurrence.pow_three_dvd_of_zero_segment {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hc : ∀ i, IsCoprime (scale i) (3 : ℤ))
    {a : ι} {q : ℕ} (hzero : ∀ t < q, H (next^[t] a) = 0) :
    (3 : ℤ) ^ q ∣ J (next^[q] a) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hd := ih (fun t ht => hzero t (Nat.lt_succ_of_lt ht))
    have he := hrec (next^[q] a)
    rw [hzero q (Nat.lt_succ_self q), add_zero] at he
    rw [Function.iterate_succ_apply']
    refine ((hc (next^[q] a)).pow_right.symm).dvd_of_dvd_mul_left ?_
    rw [he, pow_succ, mul_comm ((3 : ℤ) ^ q)]
    exact mul_dvd_mul_left _ hd

/-- A zero-forcing gap before each nonzero entry permits larger forcing in the sign test. -/
theorem Recurrence.pos_of_separated_forcing {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i)
    (hcycle : ∀ i j, ∃ n : ℕ, next^[n] i = j)
    (hc : ∀ i, IsCoprime (scale i) (3 : ℤ)) (q : ℕ)
    (hgap : ∀ i, H i ≠ 0 → ∃ a, next^[q] a = i ∧ ∀ t < q, H (next^[t] a) = 0)
    (hH : ∀ i, -(3 : ℤ) ^ (q + 1) < H i)
    {i₀ : ι} (hseed : 0 < J i₀) : ∀ i, 0 < J i := by
  have hstep (i : ι) (hi : 0 < J i) : 0 < J (next i) := by
    apply (mul_pos_iff_of_pos_left (hscale i)).mp
    rw [hrec i]
    by_cases hz : H i = 0
    · simpa [hz] using mul_pos (by norm_num : (0 : ℤ) < 3) hi
    · obtain ⟨a, ha, hzero⟩ := hgap i hz
      have hd := hrec.pow_three_dvd_of_zero_segment hc hzero
      rw [ha] at hd
      have hle := Int.le_of_dvd hi hd
      have hb := hH i
      rw [pow_succ] at hb
      omega
  have hi (n : ℕ) : 0 < J (next^[n] i₀) := by
    induction n with
    | zero => exact hseed
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  intro i
  obtain ⟨n, rfl⟩ := hcycle i₀ i
  exact hi n

/-- Positive weighted evaluation gives a positive solution of the separated recurrence. -/
theorem Recurrence.pos_of_eval_pos_of_separated_forcing [Fintype ι]
    {next : ι → ι} {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i)
    (hcycle : ∀ i j, ∃ n : ℕ, next^[n] i = j)
    (hc : ∀ i, IsCoprime (scale i) (3 : ℤ)) (q : ℕ)
    (hgap : ∀ i, H i ≠ 0 → ∃ a, next^[q] a = i ∧ ∀ t < q, H (next^[t] a) = 0)
    (hH : ∀ i, -(3 : ℤ) ^ (q + 1) < H i)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (he : 0 < eval w J) : ∀ i, 0 < J i := by
  have hseed : ∃ i, 0 < J i := by
    by_contra! hn
    have hnonpos : eval w J ≤ 0 :=
      Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (by exact_mod_cast hn i))
    exact (not_lt_of_ge hnonpos) he
  obtain ⟨i, hi⟩ := hseed
  exact hrec.pos_of_separated_forcing hscale hcycle hc q hgap hH hi

/-- A separated recurrence bounds the eigenvalue gap using its positive integral solution. -/
theorem Recurrence.eval_gap_of_separated_forcing [Fintype ι] {next : ι ≃ ι}
    {scale J H : ι → ℤ}
    (hrec : Recurrence next scale J H) (hscale : ∀ i, 0 < scale i)
    (hcycle : ∀ i j, ∃ n : ℕ, next^[n] i = j)
    (hc : ∀ i, IsCoprime (scale i) (3 : ℤ)) (q : ℕ)
    (hgap : ∀ i, H i ≠ 0 → ∃ a, next^[q] a = i ∧ ∀ t < q, H (next^[t] a) = 0)
    (hH : ∀ i, -(3 : ℤ) ^ (q + 1) < H i)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (he : 0 < eval w J)
    {eigenvalue : ℝ} (heigenvalue : 3 ≤ eigenvalue)
    (hcal : ∀ i, w i * (scale i : ℝ) = eigenvalue * w (next i)) :
    (eigenvalue - 3) * (∑ i, w i) ≤ eval w H := by
  have hp := hrec.pos_of_eval_pos_of_separated_forcing hscale hcycle hc q hgap hH hw he
  have hsum : (∑ i, w i) ≤ eval w J := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hi : (1 : ℝ) ≤ (J i : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ J i by have := hp i; omega)
    simpa using mul_le_mul_of_nonneg_left hi (hw i)
  rw [hrec.eval_balance hcal]
  exact mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr heigenvalue)

#print axioms Recurrence.pow_three_dvd_of_zero_segment
#print axioms Recurrence.pos_of_separated_forcing
#print axioms Recurrence.pos_of_eval_pos_of_separated_forcing
#print axioms Recurrence.eval_gap_of_separated_forcing

end CollatzConjecture.RankSign
