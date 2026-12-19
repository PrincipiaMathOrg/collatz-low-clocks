import Collatz.Community.Ledger.DobrushinContraction

/- Assembly for part `lean-245741d5d3ee`: iterated Dobrushin
contraction (inline, since DobrushinIteration is not landed) plus
bounded readout, giving a geometric pairing bound and convergence
to zero. Concrete `R`, invariant distribution, persistence, gamma
and StepOnS identification are consumer hypotheses, not proved. -/
namespace DobrushinAlphaBound

open Filter Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι] {R : ι → ι → ℝ} {δ : ℝ}

/-- Row-vector iteration: `vecPow R (k+1) v j = ∑ i, vecPow R k v i * R i j`. -/
def vecPow (R : ι → ι → ℝ) : ℕ → (ι → ℝ) → ι → ℝ
  | 0, v => v
  | k + 1, v => fun j => ∑ i, vecPow R k v i * R i j

@[simp] theorem vecPow_zero (v : ι → ℝ) : vecPow R 0 v = v := rfl

omit [Nonempty ι] in
theorem sum_vecPow (hrow : ∀ i, ∑ j, R i j = 1) (k : ℕ) (v : ι → ℝ) :
    ∑ j, vecPow R k v j = ∑ i, v i := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hstep : ∀ j, vecPow R (k + 1) v j
          = ∑ i, vecPow R k v i * R i j := fun j => rfl
      have : ∑ j, vecPow R (k + 1) v j
          = ∑ i, vecPow R k v i * ∑ j, R i j := by
        rw [Finset.sum_congr rfl fun j _ => hstep j, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
      rw [this]
      simp only [hrow, mul_one]
      exact ih

theorem l1_vecPow_le (hrow : ∀ i, ∑ j, R i j = 1)
    (hδ : ∀ i j, δ ≤ R i j) (hδ0 : 0 ≤ δ)
    {v : ι → ℝ} (hv : ∑ i, v i = 0) (k : ℕ) :
    ∑ j, |vecPow R k v j|
      ≤ (1 - (Fintype.card ι : ℝ) * δ) ^ k * ∑ i, |v i| := by
  have hq : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by
    have h := DobrushinContraction.card_mul_delta_le_one hrow hδ
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
      have hzero : ∑ i, vecPow R k v i = 0 := by
        rw [sum_vecPow hrow k v, hv]
      calc ∑ j, |vecPow R (k + 1) v j|
          ≤ (1 - (Fintype.card ι : ℝ) * δ) * ∑ i, |vecPow R k v i| :=
            DobrushinContraction.l1_contraction hrow hδ hzero
        _ ≤ (1 - (Fintype.card ι : ℝ) * δ)
              * ((1 - (Fintype.card ι : ℝ) * δ) ^ k * ∑ i, |v i|) :=
            mul_le_mul_of_nonneg_left ih hq
        _ = (1 - (Fintype.card ι : ℝ) * δ) ^ (k + 1) * ∑ i, |v i| := by
            rw [pow_succ]; ring

theorem pairing_abs_le (hrow : ∀ i, ∑ j, R i j = 1)
    (hδ : ∀ i j, δ ≤ R i j) (hδ0 : 0 ≤ δ)
    {v f : ι → ℝ} {M : ℝ} (hv : ∑ i, v i = 0) (hf : ∀ i, |f i| ≤ M)
    (k : ℕ) :
    |∑ j, vecPow R k v j * f j|
      ≤ M * ((1 - (Fintype.card ι : ℝ) * δ) ^ k * ∑ i, |v i|) := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf i0)
  calc |∑ j, vecPow R k v j * f j|
      ≤ M * ∑ j, |vecPow R k v j| :=
        DobrushinContraction.abs_sum_mul_le hf
    _ ≤ M * ((1 - (Fintype.card ι : ℝ) * δ) ^ k * ∑ i, |v i|) :=
        mul_le_mul_of_nonneg_left (l1_vecPow_le hrow hδ hδ0 hv k) hM

theorem pairing_tendsto_zero (hrow : ∀ i, ∑ j, R i j = 1)
    (hδ : ∀ i j, δ ≤ R i j) (hδ0 : 0 ≤ δ)
    (hpos : 0 < (Fintype.card ι : ℝ) * δ)
    {v f : ι → ℝ} {M : ℝ} (hv : ∑ i, v i = 0) (hf : ∀ i, |f i| ≤ M) :
    Tendsto (fun k => ∑ j, vecPow R k v j * f j) atTop (𝓝 0) := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf i0)
  have hq0 : 0 ≤ 1 - (Fintype.card ι : ℝ) * δ := by
    have h := DobrushinContraction.card_mul_delta_le_one hrow hδ
    linarith
  have hq1 : 1 - (Fintype.card ι : ℝ) * δ < 1 := by linarith
  have hlim : Tendsto
      (fun k => (M * ∑ i, |v i|) * (1 - (Fintype.card ι : ℝ) * δ) ^ k)
      atTop (𝓝 0) :=
    by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (M * ∑ i, |v i|)
  apply squeeze_zero_norm _ hlim
  intro k
  rw [Real.norm_eq_abs]
  calc |∑ j, vecPow R k v j * f j|
      ≤ M * ((1 - (Fintype.card ι : ℝ) * δ) ^ k * ∑ i, |v i|) :=
        pairing_abs_le hrow hδ hδ0 hv hf k
    _ = (M * ∑ i, |v i|) * (1 - (Fintype.card ι : ℝ) * δ) ^ k := by ring

#print axioms l1_vecPow_le
#print axioms pairing_abs_le
#print axioms pairing_tendsto_zero

end DobrushinAlphaBound
