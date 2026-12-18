import Collatz.Community.Ledger.WindowGuardSmallSepMore

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace CollatzConjecture.WindowGuardSepFour

/-- No centre iterate lies in residue `226 (mod 288)`: finite check below
step 300 (the same decide pattern as `MovedCentrePerturbation.centre_mod288`),
trivial-cycle tail above. Exact-arithmetic precomputation over `k ≤ 1200`
also found no occurrence. -/
theorem centre_ne_226 (k : ℕ) (hk : 1 ≤ k) :
    shortcutStep^[k] 7570 % 288 ≠ 226 := by
  rcases lt_or_ge k 300 with hlt | hge
  · have hfin : ∀ i < 300, i = 0 ∨ shortcutStep^[i] 7570 % 288 ≠ 226 := by decide
    rcases hfin k hlt with h0 | hne
    · omega
    · exact hne
  · obtain ⟨m, rfl⟩ : ∃ m, k = 300 + m := ⟨k - 300, by omega⟩
    rcases MovedCentrePerturbation.orbit_tail m with h | h <;> rw [h] <;> decide

/-- Separation four is excluded: at gap `g = 4` the dyadic perturbation
`9 * 3^{o_k} * 2^4 * (2t + 1)` is `144` times an odd number, hence
`≡ 144 (mod 288)`, so the moved centre is `≡ c_k + 144 (mod 288)`; it
would hit the row-314 parent class `82` only if `c_k ≡ 226`, which
`centre_ne_226` rules out. This completes the uniform classification:
separations `1, 2, 3` admit hits (`WindowGuardSmallSep`,
`WindowGuardSmallSepMore`), separation `4` and separations `≥ 5`
(`WindowGuard.moved_centre_not_parent`) are excluded. -/
theorem moved_centre_sep_four (j t k : ℕ) (hj : 14 ≤ j) (hk1 : 1 ≤ k)
    (hjk : j - k = 4) :
    shortcutStep^[k] (7570 + 9 * 2 ^ j * (2 * t + 1)) % 288 ≠ 82 := by
  rw [MovedCentrePerturbation.perturb j t k hj (by omega), hjk]
  have hodd : Odd (3 ^ (shortcutOddCount k 7570) * (2 * t + 1)) :=
    Odd.mul (Odd.pow (by decide)) ⟨t, rfl⟩
  obtain ⟨s, hs⟩ := hodd
  have heq : 9 * 3 ^ (shortcutOddCount k 7570) * 2 ^ 4 * (2 * t + 1)
      = 144 * (2 * s + 1) := by
    calc 9 * 3 ^ (shortcutOddCount k 7570) * 2 ^ 4 * (2 * t + 1)
        = 144 * (3 ^ (shortcutOddCount k 7570) * (2 * t + 1)) := by ring
      _ = 144 * (2 * s + 1) := by rw [hs]
  rw [heq]
  have hc := centre_ne_226 k hk1
  omega

#print axioms centre_ne_226
#print axioms moved_centre_sep_four

end CollatzConjecture.WindowGuardSepFour
