/- Tower x mod 9 Below ineligibility (lean-e5eb5a5ad1c4).
   Source n-e7f539855f, classification n-0b16f3c3b0.
   Standalone, no imports.

   If 4*x+1 = 3^(N-5) * w with N >= 7, then 9 divides 4*x+1,
   so x = 2 mod 9.  Hence x does not have the c = 1 mod 9 shape
   quantified over by Below, regardless of size or rank comparison.
   This prevents a BelowJ shortcut; it does not pay Q(x) and does
   not discharge any callback. -/
namespace TowerMod9BelowIneligible

/-- The residue shape quantified over by Below: `c % 9 = 1`. -/
def BelowEligible (c : Nat) : Prop := c % 9 = 1

theorem mod9_eq_two_of_nine_dvd_four_mul_add_one {x : Nat}
    (h : 9 ∣ 4 * x + 1) : x % 9 = 2 := by
  obtain ⟨k, hk⟩ := h
  omega

theorem tower_mod9_eq_two {x N w : Nat} (hN : 7 ≤ N)
    (h : 4 * x + 1 = 3 ^ (N - 5) * w) : x % 9 = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = 7 + k := ⟨N - 7, by omega⟩
  apply mod9_eq_two_of_nine_dvd_four_mul_add_one
  refine ⟨3 ^ k * w, ?_⟩
  rw [h]
  have hexp : 7 + k - 5 = k + 2 := by omega
  rw [hexp]
  have hpow : 3 ^ (k + 2) = 9 * 3 ^ k := by
    rw [Nat.pow_succ, Nat.pow_succ]
    omega
  rw [hpow, Nat.mul_assoc]

theorem tower_not_below_eligible {x N w : Nat} (hN : 7 ≤ N)
    (h : 4 * x + 1 = 3 ^ (N - 5) * w) : ¬ BelowEligible x := by
  unfold BelowEligible
  rw [tower_mod9_eq_two hN h]
  decide

/-- The Below quantifier cannot be instantiated at the tower point x:
    any statement proved only for eligible `c % 9 = 1` points does
    not apply to x by that quantifier alone. -/
theorem below_quantifier_misses_tower {x N w : Nat} (hN : 7 ≤ N)
    (h : 4 * x + 1 = 3 ^ (N - 5) * w) :
    ¬ (x % 9 = 1) :=
  tower_not_below_eligible hN h

/-- The paired upper value also misses the eligible residue. -/
theorem tower_upper_mod9 {x N w : Nat} (hN : 7 ≤ N)
    (h : 4 * x + 1 = 3 ^ (N - 5) * w) : (9 * x - 1) % 9 = 8 := by
  have hx := tower_mod9_eq_two hN h
  omega

#print axioms mod9_eq_two_of_nine_dvd_four_mul_add_one
#print axioms tower_mod9_eq_two
#print axioms tower_not_below_eligible
#print axioms below_quantifier_misses_tower
#print axioms tower_upper_mod9

end TowerMod9BelowIneligible
