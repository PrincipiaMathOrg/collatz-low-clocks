import Mathlib

/-!
[lean-b] Q(B) Ba monotonicity + critical-Ba envelope, abstract Rat
form (lean-d2d3e9424f76, from thinking-e note n-38db611d3b).
Trajectories obey `B (j+1) = (3 ^ (q j) * B j + c (j+1)) / 2`.
The affine coefficient is `alpha q L = 3 ^ (sum of q over range L)
- / 2 ^ L > 0`; the intercept is independent of the initial value.
Ba quantisation (Ba in 4Z) is NOT asserted: it is unproved and
remains conditional.  No concrete Q(B)/fibre identification.
-/

namespace CollatzConjecture.QBBaMonotonicityEnvelope

/-- Affine coefficient after `L` steps. -/
def alpha (q : ℕ → ℕ) (L : ℕ) : ℚ :=
  (3 : ℚ) ^ (∑ j ∈ Finset.range L, q j) / 2 ^ L

theorem alpha_pos (q : ℕ → ℕ) (L : ℕ) : 0 < alpha q L := by
  unfold alpha
  positivity

theorem alpha_succ (q : ℕ → ℕ) (L : ℕ) :
    alpha q (L + 1) = (3 : ℚ) ^ (q L) / 2 * alpha q L := by
  unfold alpha
  rw [Finset.sum_range_succ, pow_add, pow_succ]
  field_simp

/-- Difference of two trajectories with the same `q, c` scales by
exactly `alpha`: the intercept cancels, i.e. it is independent of
the initial value. -/
theorem diff_eq {B B' : ℕ → ℚ} {q : ℕ → ℕ} {c : ℕ → ℚ}
    (hB : ∀ j, B (j + 1) = ((3 : ℚ) ^ (q j) * B j + c (j + 1)) / 2)
    (hB' : ∀ j, B' (j + 1) = ((3 : ℚ) ^ (q j) * B' j + c (j + 1)) / 2)
    (L : ℕ) :
    B L - B' L = alpha q L * (B 0 - B' 0) := by
  induction L with
  | zero => simp [alpha]
  | succ L ih =>
    have hstep : B (L + 1) - B' (L + 1)
        = (3 : ℚ) ^ (q L) / 2 * (B L - B' L) := by
      rw [hB L, hB' L]; ring
    rw [hstep, ih, alpha_succ]; ring

/-- Affine form with intercept independent of the initial value:
one `beta` works for every trajectory with the same `q, c`. -/
theorem exists_beta_forall {B : ℕ → ℚ} {q : ℕ → ℕ} {c : ℕ → ℚ}
    (hB : ∀ j, B (j + 1) = ((3 : ℚ) ^ (q j) * B j + c (j + 1)) / 2)
    (L : ℕ) :
    ∃ beta : ℚ, ∀ B' : ℕ → ℚ,
      (∀ j, B' (j + 1) = ((3 : ℚ) ^ (q j) * B' j + c (j + 1)) / 2) →
      B' L = alpha q L * B' 0 + beta := by
  refine ⟨B L - alpha q L * B 0, fun B' hB' => ?_⟩
  have h := diff_eq hB hB' L
  have h2 : B L - B' L = alpha q L * B 0 - alpha q L * B' 0 := by
    rw [h]; ring
  linarith

/-- Monotonicity in the initial value for the same `q, c`. -/
theorem mono_of_le {B B' : ℕ → ℚ} {q : ℕ → ℕ} {c : ℕ → ℚ}
    (hB : ∀ j, B (j + 1) = ((3 : ℚ) ^ (q j) * B j + c (j + 1)) / 2)
    (hB' : ∀ j, B' (j + 1) = ((3 : ℚ) ^ (q j) * B' j + c (j + 1)) / 2)
    (h0 : B 0 ≤ B' 0) (L : ℕ) :
    B L ≤ B' L := by
  have h := diff_eq hB' hB L
  have hnn : 0 ≤ alpha q L * (B' 0 - B 0) :=
    mul_nonneg (le_of_lt (alpha_pos q L)) (by linarith)
  linarith

/-- Strict monotonicity in the initial value. -/
theorem strict_of_lt {B B' : ℕ → ℚ} {q : ℕ → ℕ} {c : ℕ → ℚ}
    (hB : ∀ j, B (j + 1) = ((3 : ℚ) ^ (q j) * B j + c (j + 1)) / 2)
    (hB' : ∀ j, B' (j + 1) = ((3 : ℚ) ^ (q j) * B' j + c (j + 1)) / 2)
    (h0 : B 0 < B' 0) (L : ℕ) :
    B L < B' L := by
  have h := diff_eq hB' hB L
  have hpos : 0 < alpha q L * (B' 0 - B 0) :=
    mul_pos (alpha_pos q L) (by linarith)
  linarith

/-- With `q j ≤ 1`, the coefficient lies in `[(1/2)^L, (3/2)^L]`. -/
theorem alpha_bounds {q : ℕ → ℕ} (hq : ∀ j, q j ≤ 1) (L : ℕ) :
    (1 / 2 : ℚ) ^ L ≤ alpha q L ∧ alpha q L ≤ (3 / 2 : ℚ) ^ L := by
  have hsum : (∑ j ∈ Finset.range L, q j) ≤ L := by
    calc (∑ j ∈ Finset.range L, q j)
        ≤ ∑ _j ∈ Finset.range L, 1 :=
          Finset.sum_le_sum (fun j _ => hq j)
      _ = L := by simp
  have hpow : (3 : ℚ) ^ (∑ j ∈ Finset.range L, q j) ≤ 3 ^ L :=
    pow_le_pow_right₀ (by norm_num) hsum
  have hone : (1 : ℚ) ≤ 3 ^ (∑ j ∈ Finset.range L, q j) :=
    one_le_pow₀ (by norm_num)
  have h2 : (0 : ℚ) < 2 ^ L := by positivity
  constructor
  · rw [div_pow, one_pow]
    unfold alpha
    exact div_le_div_of_nonneg_right hone (le_of_lt h2)
  · rw [div_pow]
    unfold alpha
    exact div_le_div_of_nonneg_right hpow (le_of_lt h2)

/-- Critical initial value: `B L ≤ T` iff `B 0 ≤ (T - beta)/alpha`
for any affine representation with the `alpha` above. -/
theorem crit_iff {q : ℕ → ℕ} {L : ℕ} {b0 bL beta T : ℚ}
    (hrep : bL = alpha q L * b0 + beta) :
    bL ≤ T ↔ b0 ≤ (T - beta) / alpha q L := by
  rw [hrep, le_div_iff₀ (alpha_pos q L)]
  have hcomm : alpha q L * b0 = b0 * alpha q L := mul_comm _ _
  constructor <;> intro h <;> linarith

/-- Finite max over profiles is monotone in the initial values:
if each profile starts no higher, its finite max ends no higher. -/
theorem finset_max_mono {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {B B' : ι → ℕ → ℚ} {q : ι → ℕ → ℕ} {c : ι → ℕ → ℚ}
    (hB : ∀ i, ∀ j,
      B i (j + 1) = ((3 : ℚ) ^ (q i j) * B i j + c i (j + 1)) / 2)
    (hB' : ∀ i, ∀ j,
      B' i (j + 1) = ((3 : ℚ) ^ (q i j) * B' i j + c i (j + 1)) / 2)
    (h0 : ∀ i ∈ s, B i 0 ≤ B' i 0) (L : ℕ) :
    s.sup' hs (fun i => B i L) ≤ s.sup' hs (fun i => B' i L) := by
  apply Finset.sup'_le
  intro i hi
  exact le_trans (mono_of_le (hB i) (hB' i) (h0 i hi) L)
    (Finset.le_sup' (fun i => B' i L) hi)

/-- Finite max over profiles is strictly monotone when every
profile starts strictly lower (the max is attained). -/
theorem finset_max_strict {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {B B' : ι → ℕ → ℚ} {q : ι → ℕ → ℕ} {c : ι → ℕ → ℚ}
    (hB : ∀ i, ∀ j,
      B i (j + 1) = ((3 : ℚ) ^ (q i j) * B i j + c i (j + 1)) / 2)
    (hB' : ∀ i, ∀ j,
      B' i (j + 1) = ((3 : ℚ) ^ (q i j) * B' i j + c i (j + 1)) / 2)
    (h0 : ∀ i ∈ s, B i 0 < B' i 0) (L : ℕ) :
    s.sup' hs (fun i => B i L) < s.sup' hs (fun i => B' i L) := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun i => B i L)
  rw [hmax]
  exact lt_of_lt_of_le (strict_of_lt (hB i) (hB' i) (h0 i hi) L)
    (Finset.le_sup' (fun i => B' i L) hi)

end CollatzConjecture.QBBaMonotonicityEnvelope
