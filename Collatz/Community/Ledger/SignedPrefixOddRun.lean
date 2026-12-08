import Mathlib
import Collatz.Community.Ledger.SignedPrefixGate
import Collatz.Community.Ledger.TenHalvingMerger

/-!
# Signed-prefix transfer of the odd-run gate, uniformly in the run length

Opus 5.5 via Claude Code, for the Mixed descent route (`MixedDescent.remaining_mergers`).

For every `G` and `m > 0` with `3^(G+2) m ≡ 1 (mod 4)`, the target `b = 2^(G+2) m − 1`
and the visitor `v = (b+1)/2 − 1 = 2^(G+1) m − 1` run through pure odd steps to
`3y + 2` and `y = 3^(G+1) m − 1`, with `y ≡ 2 (mod 4)`; then `TenHalvingMerger.ending`
(c-delort) merges them two steps later: `T^(G+3) v = T^(G+4) b` (`odd_run_gate`).

Feeding every such gate (ρ = 1, j = 1) into `meetsSmaller_of_signedPrefix` gives
`meetsSmaller_of_signedPrefix_oddRun`: if some clock-`H` value `b = T^H a` (with
`K = oddCount H a ≥ 1` odd steps) satisfies `b + 1 = 2^(G+2) m`, `3^K ∣ m` and
`3^(G+2) m ≡ 1 (mod 4)`, then `a` meets the orbit of a strictly smaller start.
This contains the single 15 mod 64 certificate (`G = 2`, `SignedPrefixGateRho1`) and
covers, for each valuation of `b + 1`, half of the odd parts `m`: an infinite family of
residue classes, one per `G`, handled by one argument.
Eliminates a family; closes no link of `remaining_mergers`.
-/

namespace CollatzConjecture.SignedPrefixGate

open Function

/-- A pure odd run: `T^j (2^j M − 1) = 3^j M − 1`. -/
theorem full_odd_run : ∀ (j M : ℕ), 0 < M →
    shortcutStep^[j] (2 ^ j * M - 1) = 3 ^ j * M - 1
  | 0, M, _ => by simp
  | j + 1, M, hM => by
    rw [iterate_succ_apply]
    have hp : 0 < 2 ^ j * M := by positivity
    have hs : shortcutStep (2 ^ (j + 1) * M - 1) = 2 ^ j * (3 * M) - 1 := by
      have e : 2 ^ (j + 1) * M = 2 * (2 ^ j * M) := by ring
      have e2 : 2 ^ j * (3 * M) = 3 * (2 ^ j * M) := by ring
      rw [e, e2, TenHalvingMerger.step_of_odd (by omega)]
      omega
    rw [hs, full_odd_run j (3 * M) (by omega)]
    congr 1
    ring

/-- The odd-run gate for every run length. -/
theorem odd_run_gate (G m : ℕ) (hm : 0 < m) (hmod : 3 ^ (G + 2) * m % 4 = 1) :
    shortcutStep^[G + 3] (2 ^ (G + 1) * m - 1) =
      shortcutStep^[G + 4] (2 ^ (G + 2) * m - 1) := by
  have hv := full_odd_run (G + 1) m hm
  have hb := full_odd_run (G + 2) m hm
  have e3 : 3 ^ (G + 2) * m = 3 * (3 ^ (G + 1) * m) := by ring
  have hY : 0 < 3 ^ (G + 1) * m := by positivity
  rw [e3] at hb hmod
  have hy4 : (3 ^ (G + 1) * m - 1) % 4 = 2 := by omega
  have hb' : shortcutStep^[G + 2] (2 ^ (G + 2) * m - 1) = 3 * (3 ^ (G + 1) * m - 1) + 2 := by
    rw [hb]; omega
  rw [show G + 3 = 2 + (G + 1) by omega, show G + 4 = 2 + (G + 2) by omega,
    iterate_add_apply shortcutStep 2 (G + 1), iterate_add_apply shortcutStep 2 (G + 2), hv, hb']
  exact TenHalvingMerger.ending _ hy4

/-- Signed-prefix transfer (ρ = 1) of the odd-run gate, uniformly in `G`. -/
theorem meetsSmaller_of_signedPrefix_oddRun (a H G m : ℕ)
    (hK : 1 ≤ oddCount H a)
    (hb : shortcutStep^[H] a + 1 = 2 ^ (G + 2) * m)
    (h3 : 3 ^ oddCount H a ∣ m)
    (hmod : 3 ^ (G + 2) * m % 4 = 1) :
    MeetsSmaller a := by
  obtain ⟨r, hr⟩ := h3
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hb; simp at hb
    · exact h
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, mul_zero] at hr; omega
    · exact h
  have hq0 : 0 < 2 ^ G * r := by positivity
  refine meetsSmaller_of_signedPrefix 1 1 (G + 4) (G + 3) a H (2 ^ G * r) le_rfl hK ?_ ?_ ?_
  · rw [hb, hr]; ring
  · rw [show (2 : ℕ) ^ (1 + 1) = 4 by norm_num]; omega
  · have hb' : shortcutStep^[H] a = 2 ^ (G + 2) * m - 1 := by omega
    have hv : (shortcutStep^[H] a + 1) / 2 ^ 1 - 1 = 2 ^ (G + 1) * m - 1 := by
      rw [hb, show 2 ^ (G + 2) * m = 2 * (2 ^ (G + 1) * m) by ring, pow_one,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hv, hb']
    exact odd_run_gate G m hm hmod

#print axioms full_odd_run
#print axioms odd_run_gate
#print axioms meetsSmaller_of_signedPrefix_oddRun

end CollatzConjecture.SignedPrefixGate
