import Collatz.Community.Ledger.TraceWeightABeta

open Filter Topology

namespace CollatzConjecture.PhiFourierEnergyCore

/- Abstract conditional core for lean-3a466379c320
(Formalize Phi Fourier identity full-rate implication).

Proved from the stated hypotheses alone:
(1) C-weighted energy identity: for weights `C i ≥ 0` and
    amplitudes `z i`, the weighted energy
    `∑ i, C i * (z i)^2` is nonnegative, and splitting the index
    set into two disjoint parts splits the energy additively
    (finite Parseval-style bookkeeping);
(2) full-rate implication: if `Phi s ≤ exp (δ s * s)` with
    `δ → 0` (Phi is `exp (o(s))`) and the max error satisfies
    `E s ≤ exp (-lam * s) * Phi s` with `lam > 0`, then
    eventually `E s ≤ exp (-(lam/2) * s)`;
(3) hence `E s → 0` at exponential rate: `E s ≤ exp (-(lam/2) * s)`
    eventually and `E s ≥ 0` gives `E → 0`.
NOT proved here: the Phi Fourier identity for the actual SG
quantities, Phi `exp (o(s))`, or the StepOnS chain. Collatz is
not proved. -/

theorem weighted_energy_nonneg {ι : Type*} (S : Finset ι)
    {C z : ι → ℝ} (hC : ∀ i ∈ S, 0 ≤ C i) :
    0 ≤ ∑ i ∈ S, C i * (z i) ^ 2 :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hC i hi) (sq_nonneg _)

theorem weighted_energy_split {ι : Type*} [DecidableEq ι] {S T : Finset ι}
    (hdisj : Disjoint S T) (C z : ι → ℝ) :
    ∑ i ∈ S ∪ T, C i * (z i) ^ 2
      = (∑ i ∈ S, C i * (z i) ^ 2) + ∑ i ∈ T, C i * (z i) ^ 2 :=
  Finset.sum_union hdisj

theorem eventually_error_le_exp_half_rate {Phi E δ : ℕ → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hPhi : ∀ s, Phi s ≤ Real.exp (δ s * s))
    (hδ : Tendsto δ atTop (nhds 0))
    (hE : ∀ s, E s ≤ Real.exp (-lam * s) * Phi s) :
    ∀ᶠ s : ℕ in atTop, E s ≤ Real.exp (-(lam / 2) * s) := by
  filter_upwards [hδ.eventually (gt_mem_nhds (half_pos hlam)),
    eventually_gt_atTop 0] with s hs hs0
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  calc E s ≤ Real.exp (-lam * s) * Phi s := hE s
    _ ≤ Real.exp (-lam * s) * Real.exp (δ s * s) := by
        apply mul_le_mul_of_nonneg_left (hPhi s)
        positivity
    _ = Real.exp ((-lam + δ s) * s) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(lam / 2) * s) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hs, hs']

theorem error_tendsto_zero {Phi E δ : ℕ → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hPhi : ∀ s, Phi s ≤ Real.exp (δ s * s))
    (hδ : Tendsto δ atTop (nhds 0))
    (hE : ∀ s, E s ≤ Real.exp (-lam * s) * Phi s)
    (hE0 : ∀ s, 0 ≤ E s) :
    Tendsto E atTop (nhds 0) := by
  apply squeeze_zero' (g := fun s : ℕ => Real.exp (-(lam / 2) * s))
  · exact Eventually.of_forall hE0
  · exact eventually_error_le_exp_half_rate hlam hPhi hδ hE
  · have hr : Real.exp (-(lam / 2)) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith [hlam]
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.exp_pos _).le hr
    apply hpow.congr
    intro s
    rw [← Real.exp_nat_mul]
    ring_nf

end CollatzConjecture.PhiFourierEnergyCore
