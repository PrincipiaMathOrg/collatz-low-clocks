import Mathlib
import Collatz.Community.Ledger.GivenParentTower

/-! # Counting the tower classes (n-b7b10cd6d8)

The tower condition of `GivenParentTower.tower_class` holds for exactly `K` of the
`K · 3^N` values `s < K · 3^N`: the given-parent tower has density exactly `3^(-N)`. -/

namespace CollatzConjecture.GivenParentTowerCount

/-- A residue class `r` modulo `M` has exactly `K` members in `[0, K M)`. -/
theorem residue_count (M r K : ℕ) (hr : r < M) :
    ((Finset.range (K * M)).filter (fun s => s % M = r)).card = K := by
  have hM : 0 < M := by omega
  have key : (Finset.range (K * M)).filter (fun s => s % M = r) =
      (Finset.range K).image (fun k => k * M + r) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ha, hm⟩
      refine ⟨a / M, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hM).2 ha
      · have := Nat.div_add_mod' a M
        omega
    · rintro ⟨k, hk, rfl⟩
      constructor
      · have : k * M + M ≤ K * M := by
          have := Nat.mul_le_mul_right M (show k + 1 ≤ K by omega)
          rw [add_mul, one_mul] at this
          exact this
        omega
      · rw [Nat.mul_comm, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt hr
  rw [key, Finset.card_image_of_injective _ (fun a b h => by
    have := Nat.eq_of_mul_eq_mul_right hM (show a * M = b * M by omega)
    exact this), Finset.card_range]

/-- **Exact density of the odd tower.** For every `g z N K`, exactly `K` of the
`s < K · 3^N` satisfy `3^N ∣ z + 1 + 2^g s`. -/
theorem tower_count (g z N K : ℕ) :
    ((Finset.range (K * 3 ^ N)).filter (fun s => 3 ^ N ∣ z + 1 + 2 ^ g * s)).card = K := by
  obtain ⟨r, hr, hiff⟩ := GivenParentTower.tower_class g z N
  rw [Finset.filter_congr (fun s _ => hiff s)]
  exact residue_count (3 ^ N) r K hr

end CollatzConjecture.GivenParentTowerCount
