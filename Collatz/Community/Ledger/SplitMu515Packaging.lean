import Mathlib

/- SplitMu515 abstract packaging (lean-7ae3b3e47a14, lean-a).
mu = 103/200, NB = 73497, Phi x10000 range [-166250, 95100]
(certificate n-94dc7ca23f, paper+finite-check). The per-return
inequality and Phi range are explicit hypotheses here; the finite
checks (listed 45940/1649028780/0, subclass 396619/12229579284/0)
and Phi table/coverage are NOT formalized in this file, so
Gamma/coverage are NOT Lean-established by this landing.
Abstract-conditional only. -/

namespace SplitMu515Packaging

/-- Telescoping: per-return score + (103/200) * S <= Phi(m_i) -
    Phi(land_i) with land_i = m_{i+1} gives sum <= Phi(m_0) -
    Phi(m_k) <= 5227/200 given the Phi range hypothesis. -/
theorem telescope_le {k : ℕ} (score S phi : ℕ → ℝ)
    (hstep : ∀ i, i < k →
      score i + (103 / 200) * S i ≤ phi i - phi (i + 1))
    (hphi : ∀ i, -166250 / 10000 ≤ phi i ∧ phi i ≤ 95100 / 10000) :
    (∑ i ∈ Finset.range k, (score i + (103 / 200) * S i))
      ≤ 5227 / 200 := by
  have hsum : (∑ i ∈ Finset.range k, (score i + (103 / 200) * S i))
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

/-- Gamma/route arithmetic constants (exact): Gamma bound
    1000000/652251 < 1.53316, route 652251/3304502 > 0.19738,
    and 3^200 < 2^317 (i.e. log2(3) < 317/200 in integer form).
    These are arithmetic facts about the stated constants only;
    they do not establish Gamma/coverage. -/
theorem gamma_route_arith :
    (1000000 : ℝ) / 652251 < 153316 / 100000
      ∧ (19738 : ℝ) / 100000 < 652251 / 3304502
      ∧ (3 : ℕ) ^ 200 < 2 ^ 317 := by
  refine ⟨by norm_num, by norm_num, by decide⟩

end SplitMu515Packaging
