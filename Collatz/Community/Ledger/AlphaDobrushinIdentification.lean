import Collatz.Community.Ledger.DobrushinAlphaBound

/- Part `lean-c80e46eb6f6b`: abstract identification of the alpha
sequence with the Dobrushin vecPow pairing. Concrete `R`, `pi`,
`linf`, primitivity, persistence, gamma and StepOnS identification
are consumer hypotheses, not established here. -/
namespace AlphaDobrushinIdentification

open DobrushinAlphaBound

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Function-side iteration: `powApply R (k+1) f i = ∑ j, R i j * powApply R k f j`. -/
def powApply (R : ι → ι → ℝ) : ℕ → (ι → ℝ) → ι → ℝ
  | 0, f => f
  | k + 1, f => fun i => ∑ j, R i j * powApply R k f j

/-- Alpha sequence: pairing of the iterated row vector with `f`. -/
def alphaSeq (R : ι → ι → ℝ) (linf f : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ j, vecPow R k linf j * f j

theorem powApply_succ_left (R : ι → ι → ℝ) (k : ℕ) (f : ι → ℝ) :
    powApply R (k + 1) f = powApply R k (fun i => ∑ j, R i j * f j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      funext i
      show (∑ j, R i j * powApply R (k + 1) f j)
          = ∑ j, R i j * powApply R k (fun i => ∑ j, R i j * f j) j
      exact Finset.sum_congr rfl fun j _ => by rw [ih]

theorem pairing_duality (R : ι → ι → ℝ) (k : ℕ) (v f : ι → ℝ) :
    ∑ j, vecPow R k v j * f j = ∑ i, v i * powApply R k f i := by
  induction k generalizing v f with
  | zero => rfl
  | succ k ih =>
      have hstep : ∀ j, vecPow R (k + 1) v j
          = ∑ i, vecPow R k v i * R i j := fun j => rfl
      calc ∑ j, vecPow R (k + 1) v j * f j
          = ∑ i, vecPow R k v i * (∑ j, R i j * f j) := by
            rw [Finset.sum_congr rfl fun j _ => by rw [hstep j, Finset.sum_mul]]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i, v i * powApply R k (fun i => ∑ j, R i j * f j) i := ih v _
        _ = ∑ i, v i * powApply R (k + 1) f i := by
            rw [powApply_succ_left]

theorem vecPow_sub (R : ι → ι → ℝ) (k : ℕ) (v w : ι → ℝ) :
    vecPow R k (v - w) = vecPow R k v - vecPow R k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
      funext j
      show (∑ i, vecPow R k (v - w) i * R i j)
          = (∑ i, vecPow R k v i * R i j) - ∑ i, vecPow R k w i * R i j
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        have : vecPow R k (v - w) i = vecPow R k v i - vecPow R k w i := by
          rw [ih]; rfl
        rw [this]; ring

theorem vecPow_stationary (R : ι → ι → ℝ) {pi : ι → ℝ}
    (hpi : ∀ j, ∑ i, pi i * R i j = pi j) (k : ℕ) :
    vecPow R k pi = pi := by
  induction k with
  | zero => rfl
  | succ k ih =>
      funext j
      show (∑ i, vecPow R k pi i * R i j) = pi j
      rw [ih]
      exact hpi j

theorem alpha_sub_pi_pairing (R : ι → ι → ℝ) {pi linf f : ι → ℝ}
    (hpi : ∀ j, ∑ i, pi i * R i j = pi j) (k : ℕ) :
    alphaSeq R linf f k - ∑ i, pi i * f i
      = ∑ j, vecPow R k (linf - pi) j * f j := by
  have h1 : ∑ i, pi i * f i = ∑ j, vecPow R k pi j * f j := by
    rw [vecPow_stationary R hpi k]
  rw [h1]
  show (∑ j, vecPow R k linf j * f j) - ∑ j, vecPow R k pi j * f j
      = ∑ j, vecPow R k (linf - pi) j * f j
  rw [← Finset.sum_sub_distrib, vecPow_sub]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring

theorem alpha_sub_pi_abs_le (R : ι → ι → ℝ) {δ : ℝ} {pi linf f : ι → ℝ} {M : ℝ}
    (hrow : ∀ i, ∑ j, R i j = 1) (hδ : ∀ i j, δ ≤ R i j) (hδ0 : 0 ≤ δ)
    (hpi : ∀ j, ∑ i, pi i * R i j = pi j)
    (hsum : ∑ i, linf i = ∑ i, pi i) (hf : ∀ i, |f i| ≤ M) (k : ℕ) :
    |alphaSeq R linf f k - ∑ i, pi i * f i|
      ≤ M * ((1 - (Fintype.card ι : ℝ) * δ) ^ k * ∑ i, |(linf - pi) i|) := by
  have hzero : ∑ i, (linf - pi) i = 0 := by
    simp only [Pi.sub_apply]
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  rw [alpha_sub_pi_pairing R hpi k]
  exact pairing_abs_le hrow hδ hδ0 hzero hf k

#print axioms pairing_duality
#print axioms alpha_sub_pi_pairing
#print axioms alpha_sub_pi_abs_le

end AlphaDobrushinIdentification
