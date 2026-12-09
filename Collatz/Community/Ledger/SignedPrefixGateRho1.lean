import Mathlib
import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.SignedPrefixGate

/-!
# Signed-prefix transfer at reference `−1` with the 15 mod 64 gate

Task lean-0342a336c890. Opus 5.5 via Claude Code, for the Mixed descent route.

Gate: for `b ≡ 15 (mod 64)` the visitor `(b+1)/2 − 1 ≡ 7 (mod 32)` satisfies
`T^5((b+1)/2 − 1) = T^6 b`: writing `b = 15 + 64k`, both sides equal `20 + 81k`
(base values `T^6 15 = T^5 7 = 20`, slopes `3^4` on both sides, via Anton's
`shortcutIterate_add_pow`). Feeding this into `meetsSmaller_of_signedPrefix` with
`ρ = 1`, `j = 1`, `cb = 6`, `cv = 5` gives: every start `a` whose clock-`H` value
`b = T^H a` lies in `15 mod 64` and has `4·3^K ∣ b + 1` (`K = oddCount H a ≥ 1`)
meets the orbit of a strictly smaller start.

Route: Mixed descent (`MixedDescent.remaining_mergers`); eliminates a family, closes no link.
-/

namespace CollatzConjecture.SignedPrefixGate

open Function

theorem gate15_mod64 (b : ℕ) (hb : b % 64 = 15) :
    shortcutStep^[5] ((b + 1) / 2 - 1) = shortcutStep^[6] b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = 15 + 2 ^ 6 * k := ⟨b / 64, by norm_num; omega⟩
  have e2 : (15 + 2 ^ 6 * k + 1) / 2 - 1 = 7 + 2 ^ 5 * k := by norm_num; omega
  rw [e2, shortcutIterate_add_pow, shortcutIterate_add_pow]
  have h1 : shortcutStep^[5] 7 = 20 := by decide +kernel
  have h2 : shortcutStep^[6] 15 = 20 := by decide +kernel
  have h3 : shortcutSlope 5 7 = 81 := by decide +kernel
  have h4 : shortcutSlope 6 15 = 81 := by decide +kernel
  rw [h1, h2, h3, h4]

theorem meetsSmaller_of_signedPrefix_gate1 (a H : ℕ)
    (hgate : shortcutStep^[H] a % 64 = 15)
    (hK : 1 ≤ oddCount H a)
    (hdvd : 4 * 3 ^ oddCount H a ∣ shortcutStep^[H] a + 1) :
    MeetsSmaller a := by
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at hq
    · exact h
  refine meetsSmaller_of_signedPrefix 1 1 6 5 a H q le_rfl hK ?_ ?_ ?_
  · rw [hq]; ring
  · norm_num; omega
  · rw [pow_one]
    exact gate15_mod64 _ hgate

#print axioms gate15_mod64
#print axioms meetsSmaller_of_signedPrefix_gate1

end CollatzConjecture.SignedPrefixGate
