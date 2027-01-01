import Mathlib

/-!
[lean-b] [lean-b] stage of lean-647421c29819
inequality and Phi range are hypotheses; this is NOT the
SplitMu510 instantiation (coverage/Phi table not formalized,
see note n-557723f866).  Phi x10000 integers min -168650
max 93600, cap 1049/40.
-/

namespace CollatzConjecture.SplitMu510Telescope

/-- Telescoping: per-return score+(51/100)S <= Phi(m_i)-Phi(land_i)
    with land_i = m_{i+1} gives sum <= Phi(m_0)-Phi(m_k) <= 1049/40
    given Phi range. -/
theorem telescope_le {k : ℕ} (score S phi : ℕ → ℝ)
    (hstep : ∀ i, i < k →
      score i + (51 / 100) * S i ≤ phi i - phi (i + 1))
    (hphi : ∀ i, -168650 / 10000 ≤ phi i ∧ phi i ≤ 93600 / 10000) :
    (∑ i ∈ Finset.range k, (score i + (51 / 100) * S i))
      ≤ 1049 / 40 := by
  have hsum : (∑ i ∈ Finset.range k, (score i + (51 / 100) * S i))
      ≤ ∑ i ∈ Finset.range k, (phi i - phi (i + 1)) :=
    Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)
  have htele : ∀ k : ℕ, (∑ i ∈ Finset.range k, (phi i - phi (i + 1)))
      = phi 0 - phi k := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have htele := htele k
  have h0 := (hphi 0).2
  have hk := (hphi k).1
  linarith

/-- Gamma/route arithmetic (step 5 constants, exact). -/
theorem gamma_route_arith :
    (500000 : ℝ) / 325967 < 153390 / 100000
      ∧ (19732 : ℝ) / 100000 < 325967 / 1651934
      ∧ (3 : ℕ) ^ 200 < 2 ^ 317 := by
  refine ⟨by norm_num, by norm_num, by decide⟩

end CollatzConjecture.SplitMu510Telescope
