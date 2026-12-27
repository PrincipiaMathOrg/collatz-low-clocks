import Collatz.Community.Ledger.MovedCentrePerturbation

namespace CollatzConjecture.WindowGuard

/-- Window guard at separation at least five: once the level gap `j - k`
is at least five, the dyadic perturbation `9 * 3^{o_k} * 2^{j-k} * (2t+1)`
is a multiple of `288 = 9 * 32`, so the moved centre keeps the residue of
the centre `c_k` modulo `288` and stays outside the row-314 parent class
`82 (mod 288)` for every `k ≥ 1` with `j ≥ 14`. -/
theorem moved_centre_not_parent (j t k : ℕ) (hj : 14 ≤ j) (hk1 : 1 ≤ k)
    (hgap : 5 ≤ j - k) :
    shortcutStep^[k] (7570 + 9 * 2 ^ j * (2 * t + 1)) % 288 ≠ 82 := by
  rw [MovedCentrePerturbation.perturb j t k hj (by omega)]
  have hdvd : 288 ∣ 9 * 3 ^ (shortcutOddCount k 7570) * 2 ^ (j - k) * (2 * t + 1) := by
    obtain ⟨m, hm⟩ : ∃ m, j - k = 5 + m := ⟨j - k - 5, by omega⟩
    rw [hm, pow_add]
    exact ⟨3 ^ (shortcutOddCount k 7570) * 2 ^ m * (2 * t + 1), by ring⟩
  obtain ⟨m, hm⟩ := hdvd
  rw [hm]
  have hc := MovedCentrePerturbation.centre_mod288 k hk1
  omega

#print axioms moved_centre_not_parent

end CollatzConjecture.WindowGuard
