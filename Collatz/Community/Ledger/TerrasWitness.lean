import Mathlib
import Collatz.Community.Ledger.TerrasRounds

/-!
# A late landing forces a bad visited value no larger than the start

`bad_witness`: if `z < 2^(p r)` and the orbit stays above the floor `2^p 3^(25p)` at the round
dates `25 p i`, `i ≤ r`, then for some `i < r` the visited value `y = T^(25 p i) z` satisfies
`TerrasRounds.Bad p y` and `y ≤ z`.

With `TerrasScale.scale_count` this reduces a late landing of the restart to visiting one of the
per-scale exceptional integers at a scale not above that of the start (n-a9bd8a5d1a §2, the
record-charging step; correction n-668e72a07d). The multiplicity of such visits among the
selected landings is not treated here.
-/

namespace CollatzConjecture.TerrasWitness


open CollatzConjecture.TerrasRounds

theorem bad_witness (p : ℕ) : ∀ r z, z < 2 ^ (p * r) →
    (∀ i ≤ r, 2 ^ p * 3 ^ (25 * p) < shortcutStep^[25 * p * i] z) →
    ∃ i < r, Bad p (shortcutStep^[25 * p * i] z) ∧ shortcutStep^[25 * p * i] z ≤ z
  | 0, z, hz, ha => by
    have := ha 0 le_rfl
    simp at hz this
    omega
  | r + 1, z, hz, ha => by
    by_cases hb : Bad p z
    · exact ⟨0, by omega, by simpa using hb, by simp⟩
    · have h0 := ha 0 (by omega)
      simp only [mul_zero, Function.iterate_zero_apply] at h0
      have hs : 2 ^ p * shortcutStep^[25 * p] z < z := by
        unfold Bad at hb
        push_neg at hb
        exact hb h0
      have hz' : shortcutStep^[25 * p] z < 2 ^ (p * r) := by
        rw [show p * (r + 1) = p * r + p by ring, pow_add] at hz
        by_contra hc
        push_neg at hc
        have := Nat.mul_le_mul_left (2 ^ p) hc
        nlinarith
      have ha' : ∀ i ≤ r, 2 ^ p * 3 ^ (25 * p) <
          shortcutStep^[25 * p * i] (shortcutStep^[25 * p] z) := by
        intro i hi
        have := ha (i + 1) (by omega)
        rwa [show 25 * p * (i + 1) = 25 * p * i + 25 * p by ring,
          Function.iterate_add_apply] at this
      obtain ⟨i, hi, hbad, hle⟩ := bad_witness p r _ hz' ha'
      refine ⟨i + 1, by omega, ?_, ?_⟩
      · rw [show 25 * p * (i + 1) = 25 * p * i + 25 * p by ring, Function.iterate_add_apply]
        exact hbad
      · rw [show 25 * p * (i + 1) = 25 * p * i + 25 * p by ring, Function.iterate_add_apply]
        have : shortcutStep^[25 * p] z ≤ z := by
          have h1 : shortcutStep^[25 * p] z ≤ 2 ^ p * shortcutStep^[25 * p] z :=
            Nat.le_mul_of_pos_left _ (by positivity)
          omega
        omega

end CollatzConjecture.TerrasWitness
