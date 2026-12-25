import Mathlib

/-!
[lean-b] Companion to UCoordAuxTransitions (lean-c27c1e796de9):
H-transfer of the coefficient-19/15 bounds and D/O/I/A/J preservation
of a plain upper bound U in the ranges of n-bcc1412fb8.
Abstract only; H ell-bound is NOT preserved in general
(H_ell_gap_witness in UCoordAuxTransitions).
-/

namespace CollatzConjecture.UCoordHTransfer

/-- H preserves coefficient c (19/15): u - 9 = 2^(k+1) * t, t odd,
u ≤ 9 - c*2^(k+1) gives H - 9 = 2^k * t and H ≤ 9 - c*2^k,
where H = (u+9)/2. Note u odd is implied: u = 9 + even. -/
theorem H_preserves {u t c : ℤ} {k : ℕ} (hf : u - 9 = 2 ^ (k + 1) * t)
    (ht : Odd t) (hb : u ≤ 9 - c * 2 ^ (k + 1)) :
    (u + 9) / 2 - 9 = 2 ^ k * t ∧ Odd t ∧ (u + 9) / 2 ≤ 9 - c * 2 ^ k := by
  have hf2 : u - 9 = 2 * (2 ^ k * t) := by
    rw [hf, pow_succ]; ring
  have hH : (u + 9) / 2 - 9 = 2 ^ k * t := by omega
  refine ⟨hH, ht, ?_⟩
  have hb2 : u ≤ 9 - 2 * (c * 2 ^ k) := by
    have hc : c * 2 ^ (k + 1) = 2 * (c * 2 ^ k) := by rw [pow_succ]; ring
    rwa [hc] at hb
  omega

/-- D preserves U = -10 range: u ≤ -10 → 2u - 9 ≤ -29 ≤ -10, and
u ≤ 0 → 2u - 9 ≤ -9 (gap excluded, u' ≤ 0). -/
theorem D_upper {u : ℤ} (hu : u ≤ 0) : 2 * u - 9 ≤ -9 := by omega

/-- A preserves nonpositivity with margin: u ≤ -5 → 4u ≤ -20. -/
theorem A_upper {u : ℤ} (hu : u ≤ -5) : 4 * u ≤ -20 := by omega

/-- J: 8 ∣ u and u ≤ -40 → u / 4 ≤ -10 (n0 J case of n-bcc1412fb8). -/
theorem J_upper {u : ℤ} (hu : 8 ∣ u) (hb : u ≤ -40) : u / 4 ≤ -10 := by
  obtain ⟨m, rfl⟩ := hu
  omega

/-- O: u even, u ≤ -10 → 3u/2 + 9 ≤ -6 (n0→n1 U range). -/
theorem O_upper {u : ℤ} (hu : Even u) (hb : u ≤ -10) :
    3 * u / 2 + 9 ≤ -6 := by
  obtain ⟨m, rfl⟩ := hu
  omega

/-- I: 3 ∣ (u - 9), u ≤ -6 → 2(u-9)/3 ≤ -10 (n1→n0 U range). -/
theorem I_upper {u : ℤ} (hu : 3 ∣ (u - 9)) (hb : u ≤ -6) :
    2 * (u - 9) / 3 ≤ -10 := by
  obtain ⟨s, hs⟩ := hu
  omega

end CollatzConjecture.UCoordHTransfer
