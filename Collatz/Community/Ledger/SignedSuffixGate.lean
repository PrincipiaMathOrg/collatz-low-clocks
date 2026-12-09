import Mathlib
import Collatz.Community.Ledger.SignedPrefixOddRun

/-!
# Signed-suffix transfer: restart the signed reference at any clock

Opus 5.5 via Claude Code, for the Mixed descent route (`MixedDescent.remaining_mergers`).

`meetsSmaller_of_signedPrefix` charges the full factor `3^K` of the whole prefix. Here the
reference is restarted at any clock `H0`: with `c = T^H0 a` and `K' = oddCount H c` odd
steps in the window, a gate at `b = T^H c` with `b + ρ = 3^K' 2^(j+1) q` gives the visitor
`x = 3·2^K'·q − 1`, which reaches the gate's visitor by `K' − 1` pure odd steps, and its orbit
meets `a`'s at clock `cb + H + H0`. Only `3^K'` (the window's odd count) must divide `b + ρ`;
the price is the explicit size condition `3·2^K'·q ≤ a` (automatic when `H0 = 0`, by
`prefix_signed_bound`). `meetsSmaller_of_signedSuffix_oddRun` instantiates it with the
odd-run gate of `SignedPrefixOddRun` for every run length.
Eliminates a family; closes no link of `remaining_mergers`.
-/

namespace CollatzConjecture.SignedPrefixGate

open Function

theorem meetsSmaller_of_signedSuffix (ρ j cb cv a H0 H q : ℕ) (hρ : 1 ≤ ρ)
    (hK : 1 ≤ oddCount H (shortcutStep^[H0] a))
    (hq : shortcutStep^[H] (shortcutStep^[H0] a) + ρ =
      3 ^ oddCount H (shortcutStep^[H0] a) * 2 ^ (j + 1) * q)
    (hsize : 3 * 2 ^ oddCount H (shortcutStep^[H0] a) * q ≤ a)
    (hgate : shortcutStep^[cv] ((shortcutStep^[H] (shortcutStep^[H0] a) + ρ) / 2 ^ j - 1) =
      shortcutStep^[cb] (shortcutStep^[H] (shortcutStep^[H0] a))) :
    MeetsSmaller a := by
  have hmeetR : shortcutStep^[(cb + H) + H0] a =
      shortcutStep^[cb] (shortcutStep^[H] (shortcutStep^[H0] a)) := by
    rw [iterate_add_apply shortcutStep (cb + H) H0, iterate_add_apply shortcutStep cb H]
  generalize hb : shortcutStep^[H] (shortcutStep^[H0] a) = b at hq hgate hmeetR
  generalize hKd : oddCount H (shortcutStep^[H0] a) = K at hK hq hsize
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; omega
    · exact h
  have hvis : (b + ρ) / 2 ^ j - 1 = 2 * 3 ^ (K - 1) * (3 * q) - 1 := by
    have h3 : 3 ^ K = 3 * 3 ^ (K - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hq, h3, pow_succ]
    have : 3 * 3 ^ (K - 1) * (2 ^ j * 2) * q = 2 ^ j * (2 * 3 ^ (K - 1) * (3 * q)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by positivity)]
  have hasc := pure_odd_ascent (K - 1) (3 * q) (by omega)
  have hK1 : K - 1 + 1 = K := by omega
  rw [hK1] at hasc
  have hmeet : shortcutStep^[cv + (K - 1)] (2 ^ K * (3 * q) - 1) =
      shortcutStep^[(cb + H) + H0] a := by
    rw [iterate_add_apply shortcutStep cv (K - 1), hasc, ← hvis, hgate, hmeetR]
  have e : 2 ^ K * (3 * q) = 3 * 2 ^ K * q := by ring
  have hpos2 : 2 ≤ 2 ^ K * (3 * q) := by
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    nlinarith
  obtain ⟨i₁, hi₁⟩ := exists_collatzIterate_eq_shortcutIterate ((cb + H) + H0) a
  obtain ⟨i₂, hi₂⟩ := exists_collatzIterate_eq_shortcutIterate (cv + (K - 1)) (2 ^ K * (3 * q) - 1)
  exact ⟨2 ^ K * (3 * q) - 1, i₁, i₂, by omega, by omega, hi₁.trans (hmeet.symm.trans hi₂.symm)⟩

theorem meetsSmaller_of_signedSuffix_oddRun (a H0 H G r : ℕ)
    (hK : 1 ≤ oddCount H (shortcutStep^[H0] a))
    (hb : shortcutStep^[H] (shortcutStep^[H0] a) + 1 =
      2 ^ (G + 2) * (3 ^ oddCount H (shortcutStep^[H0] a) * r))
    (hmod : 3 ^ (G + 2) * (3 ^ oddCount H (shortcutStep^[H0] a) * r) % 4 = 1)
    (hsize : 3 * 2 ^ oddCount H (shortcutStep^[H0] a) * (2 ^ G * r) ≤ a) :
    MeetsSmaller a := by
  have hm : 0 < 3 ^ oddCount H (shortcutStep^[H0] a) * r := by
    rcases Nat.eq_zero_or_pos (3 ^ oddCount H (shortcutStep^[H0] a) * r) with h | h
    · rw [h, mul_zero] at hb; omega
    · exact h
  refine meetsSmaller_of_signedSuffix 1 1 (G + 4) (G + 3) a H0 H (2 ^ G * r) le_rfl hK ?_ hsize ?_
  · rw [hb]; ring
  · have hb' : shortcutStep^[H] (shortcutStep^[H0] a) =
        2 ^ (G + 2) * (3 ^ oddCount H (shortcutStep^[H0] a) * r) - 1 := by omega
    have hv : (shortcutStep^[H] (shortcutStep^[H0] a) + 1) / 2 ^ 1 - 1 =
        2 ^ (G + 1) * (3 ^ oddCount H (shortcutStep^[H0] a) * r) - 1 := by
      rw [hb, show 2 ^ (G + 2) * (3 ^ oddCount H (shortcutStep^[H0] a) * r) =
        2 * (2 ^ (G + 1) * (3 ^ oddCount H (shortcutStep^[H0] a) * r)) by ring, pow_one,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hv, hb']
    exact odd_run_gate G _ hm hmod

#print axioms meetsSmaller_of_signedSuffix
#print axioms meetsSmaller_of_signedSuffix_oddRun

end CollatzConjecture.SignedPrefixGate
