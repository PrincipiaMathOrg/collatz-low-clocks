import Collatz.Community.Ledger.EditBoundaryCeiling

/-! A uniform arithmetic ceiling for actual shortcut inverse fibers.
The residue table is checked by the ordinary Lean kernel. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace CollatzConjecture.ShortcutInverseCeiling

open Function BinaryShortcutAncestors

private def weightTable : List ℕ := [1, 243, 328, 1, 195, 208, 1, 140, 263, 1, 279, 287, 1, 244, 189, 1, 134, 312, 1, 234, 376, 1, 240, 163, 1, 119, 329, 1, 254, 301, 1, 187, 180, 1, 123, 222, 1, 242, 315, 1, 224, 184, 1, 147, 324, 1, 219, 343, 1, 229, 160, 1, 123, 272, 1, 220, 342, 1, 172, 208, 1, 135, 252, 1, 242, 294, 1, 210, 166, 1, 134, 358, 1, 204, 326, 1, 295, 163, 1, 113, 302, 1, 247, 309, 1, 183, 198, 1, 136, 260, 1, 297, 295, 1, 273, 198, 1, 141, 309, 1, 215, 359, 1, 278, 165, 1, 121, 382, 1, 246, 297, 1, 182, 191, 1, 118, 232, 1, 279, 295, 1, 268, 181, 1, 155, 351, 1, 213, 326, 1, 232, 175, 1, 121, 283, 1, 223, 359, 1, 165, 180, 1, 137, 256, 1, 255, 275, 1, 202, 164, 1, 155, 397, 1, 218, 362, 1, 266, 152, 1, 121, 367, 1, 229, 333, 1, 193, 221, 1, 147, 246, 1, 266, 298, 1, 283, 183, 1, 142, 321, 1, 219, 400, 1, 260, 159, 1, 130, 368, 1, 266, 286, 1, 190, 190, 1, 122, 245, 1, 269, 289, 1, 272, 171, 1, 164, 375, 1, 221, 345, 1, 238, 163, 1, 118, 286, 1, 212, 331, 1, 182, 200, 1, 127, 245, 1, 256, 292, 1, 212, 158, 1, 149, 373, 1, 217, 376, 1, 277, 162, 1, 120, 361]

def weight (y : ℕ) : ℕ := (weightTable[y % 243]?).getD 1

private theorem table_bounds : ∀ r : Fin 243,
    1 ≤ weight r.val ∧ weight r.val ≤ 400 ∧
    (r.val % 3 = 0 → weight r.val = 1) ∧
    (r.val % 3 ≠ 0 → 89 ≤ weight r.val) := by
  decide +kernel

private theorem table_step : ∀ r : Fin 729,
    20 * (weight (2 * r.val) +
      if r.val % 3 = 2 then weight ((2 * r.val - 1) / 3) else 0) ≤
        27 * weight r.val := by
  decide +kernel

theorem weight_congr {a b : ℕ} (h : a % 243 = b % 243) : weight a = weight b := by
  simp only [weight, h]

theorem weight_bounds (y : ℕ) :
    1 ≤ weight y ∧ weight y ≤ 400 ∧
      (y % 3 = 0 → weight y = 1) ∧ (y % 3 ≠ 0 → 89 ≤ weight y) := by
  have h := table_bounds ⟨y % 243, Nat.mod_lt _ (by decide)⟩
  have hw : weight (y % 243) = weight y := weight_congr (by omega)
  have hm : y % 243 % 3 = y % 3 := by omega
  simpa only [hw, hm] using h

/-- The finite certificate applies to every natural target. -/
theorem weight_step (y : ℕ) :
    20 * (weight (2 * y) +
      if y % 3 = 2 then weight ((2 * y - 1) / 3) else 0) ≤ 27 * weight y := by
  have h := table_step ⟨y % 729, Nat.mod_lt _ (by decide)⟩
  have h0 : weight (y % 729) = weight y := weight_congr (by omega)
  have h1 : weight (2 * (y % 729)) = weight (2 * y) := weight_congr (by omega)
  by_cases hy : y % 3 = 2
  · have hy' : y % 729 % 3 = 2 := by omega
    have h2 : weight ((2 * (y % 729) - 1) / 3) = weight ((2 * y - 1) / 3) :=
      weight_congr (by omega)
    simpa only [h0, h1, h2, ite_eq_left hy, ite_eq_left hy'] using h
  · have hy' : y % 729 % 3 ≠ 2 := by omega
    simpa only [h0, h1, ite_eq_right hy, ite_eq_right hy'] using h

/-- Exact legal inverse candidates; natural subtraction causes no spurious branch. -/
theorem parents_eq (z : ℕ) :
    parents z = if z % 3 = 2 then {2 * z, (2 * z - 1) / 3} else {2 * z} := by
  ext q
  rw [mem_parents]
  by_cases hz : z % 3 = 2
  · simp only [ite_eq_left hz, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hq
      rcases parent_cases hq with hq | hq
      · exact Or.inl hq
      · exact Or.inr (by omega)
    · rintro (rfl | rfl)
      · simp [shortcutStep]
      · have heq : 3 * ((2 * z - 1) / 3) + 1 = 2 * z := by omega
        have hodd : ¬Even ((2 * z - 1) / 3) := by rw [Nat.even_iff]; omega
        simp only [shortcutStep, ite_eq_right hodd]
        omega
  · simp only [ite_eq_right hz, Finset.mem_singleton]
    constructor
    · intro hq
      rcases parent_cases hq with hq | hq
      · exact hq
      · omega
    · rintro rfl
      simp [shortcutStep]

theorem parent_weight_step (z : ℕ) :
    20 * (∑ p ∈ parents z, weight p) ≤ 27 * weight z := by
  have h := weight_step z
  by_cases hz : z % 3 = 2
  · have hne : 2 * z ≠ (2 * z - 1) / 3 := by omega
    simpa [parents_eq, hz, hne] using h
  · simpa [parents_eq, hz] using h

/-- Split a whole inverse level over its first inverse step. -/
theorem level_succ_from_parents (z s : ℕ) :
    level z (s + 1) = (parents z).biUnion (fun p => level p s) := by
  ext q
  simp only [Finset.mem_biUnion, mem_parents, mem_level]
  rw [iterate_succ_apply']
  constructor
  · intro h
    exact ⟨shortcutStep^[s] q, h, rfl⟩
  · rintro ⟨p, hp, hq⟩
    simpa only [hq] using hp

theorem level_card_parent_le (z s : ℕ) :
    (level z (s + 1)).card ≤ ∑ p ∈ parents z, (level p s).card := by
  rw [level_succ_from_parents]
  exact Finset.card_biUnion_le

/-- Multiples of three have only the repeated-doubling inverse chain. -/
theorem level_card_le_one_of_mod_three (s : ℕ) :
    ∀ z : ℕ, z % 3 = 0 → (level z s).card ≤ 1 := by
  induction s with
  | zero => intro z hz; change ({z} : Finset ℕ).card ≤ 1; simp
  | succ s ih =>
    intro z hz
    have hparents : parents z = {2 * z} := by
      rw [parents_eq, ite_eq_right (by omega : z % 3 ≠ 2)]
    have h := level_card_parent_le z s
    rw [hparents, Finset.sum_singleton] at h
    exact h.trans (ih (2 * z) (by omega))

theorem warm_start (z : ℕ) : (level z 9).card ≤ weight z := by
  by_cases hz : z % 3 = 0
  · rw [(weight_bounds z).2.2.1 hz]
    exact level_card_le_one_of_mod_three 9 z hz
  · have h := level_card_le_fib z 9
    have hf : Nat.fib (9 + 2) = 89 := by decide
    rw [hf] at h
    exact h.trans ((weight_bounds z).2.2.2 hz)

/-- All-clock propagation of the exact finite residue certificate. -/
theorem weighted_level_bound (s z : ℕ) :
    20 ^ s * (level z (s + 9)).card ≤ 27 ^ s * weight z := by
  induction s generalizing z with
  | zero => simpa using warm_start z
  | succ s ih =>
    have hc := level_card_parent_le z (s + 9)
    have hs : ∑ p ∈ parents z, 20 ^ s * (level p (s + 9)).card ≤
        ∑ p ∈ parents z, 27 ^ s * weight p :=
      Finset.sum_le_sum (fun p _ => ih p)
    calc
      20 ^ (s + 1) * (level z (s + 1 + 9)).card =
          20 * (20 ^ s * (level z ((s + 9) + 1)).card) := by
            rw [show s + 1 + 9 = (s + 9) + 1 by omega, pow_succ]; ring
      _ ≤ 20 * (20 ^ s * ∑ p ∈ parents z, (level p (s + 9)).card) :=
        Nat.mul_le_mul_left 20 (Nat.mul_le_mul_left _ hc)
      _ = 20 * (∑ p ∈ parents z, 20 ^ s * (level p (s + 9)).card) := by
        rw [Finset.mul_sum]
      _ ≤ 20 * (∑ p ∈ parents z, 27 ^ s * weight p) := Nat.mul_le_mul_left 20 hs
      _ = 27 ^ s * (20 * ∑ p ∈ parents z, weight p) := by
        rw [← Finset.mul_sum]; ring
      _ ≤ 27 ^ s * (27 * weight z) := Nat.mul_le_mul_left _ (parent_weight_step z)
      _ = 27 ^ (s + 1) * weight z := by rw [pow_succ]; ring

/-- Uniform rate 27/20=1.35 for every actual shortcut inverse fiber. -/
theorem pow_mul_level_card_le (z S : ℕ) :
    20 ^ S * (level z S).card ≤ 27 ^ (S + 1) := by
  by_cases hS : S < 9
  · have hf : ∀ r : Fin 9, 20 ^ r.val * Nat.fib (r.val + 2) ≤ 27 ^ (r.val + 1) := by
      decide +kernel
    exact (Nat.mul_le_mul_left _ (level_card_le_fib z S)).trans (hf ⟨S, hS⟩)
  · have hb := weighted_level_bound (S - 9) z
    have hscale : 400 * (20 : ℕ) ^ 9 ≤ 27 ^ 10 := by decide
    have hp : (20 : ℕ) ^ S = 20 ^ 9 * 20 ^ (S - 9) := by
      calc
        _ = 20 ^ (9 + (S - 9)) := congrArg (fun t : ℕ => (20 : ℕ) ^ t) (by omega)
        _ = _ := pow_add _ _ _
    calc
      20 ^ S * (level z S).card =
          20 ^ 9 * (20 ^ (S - 9) * (level z ((S - 9) + 9)).card) := by
            rw [show (S - 9) + 9 = S by omega, hp]
            ring
      _ ≤ 20 ^ 9 * (27 ^ (S - 9) * weight z) := Nat.mul_le_mul_left _ hb
      _ ≤ 20 ^ 9 * (27 ^ (S - 9) * 400) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (weight_bounds z).2.1)
      _ = (400 * 20 ^ 9) * 27 ^ (S - 9) := by ring
      _ ≤ 27 ^ 10 * 27 ^ (S - 9) := Nat.mul_le_mul_right _ hscale
      _ = 27 ^ (S + 1) := by rw [← pow_add]; congr 1; omega

/-- Use the new exponential ceiling whenever it improves the old exact bound. -/
def ceiling (S : ℕ) : ℕ := min (Nat.fib (S + 2)) (27 ^ (S + 1) / 20 ^ S)

theorem level_card_le_ceiling (z S : ℕ) : (level z S).card ≤ ceiling S := by
  apply le_min (level_card_le_fib z S)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < (20 : ℕ) ^ S)).mpr
  simpa only [Nat.mul_comm] using pow_mul_level_card_le z S

/-- The explicit ceiling holds on every finite source subset, with no height premise. -/
theorem fiber_card_le_ceiling (Q : Finset ℕ) (S y : ℕ) :
    (Q.filter (fun q => shortcutStep^[S] q = y)).card ≤ ceiling S := by
  apply (Finset.card_le_card ?_).trans (level_card_le_ceiling y S)
  intro q hq
  exact mem_level.mpr (Finset.mem_filter.mp hq).2

end CollatzConjecture.ShortcutInverseCeiling

/-! The congruence arguments below reuse BoundaryCount's accepted proofs,
with the unconditional inverse ceiling supplied by this module. -/

namespace CollatzConjecture.BoundaryCount

open Function

theorem core_count_of_inverse_ceiling {S H M R : ℕ} {α β γ : ℤ}
    (hα : Odd α) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, shortcutStep^[S] q ≤ H ∧ ∃ m : ℤ, -(R : ℤ) ≤ m ∧ m ≤ R ∧
      α * (shortcutStep^[S] q : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)]) :
    Q.card ≤ (2 * R + 1) * ((H / 2 ^ M + 1) * ShortcutInverseCeiling.ceiling S) :=
  core_count_of_fiber_bound hα Q hQ
    (fun y _ => ShortcutInverseCeiling.fiber_card_le_ceiling Q S y)

theorem substitution_boundary_count_of_inverse_ceiling
    {N S J a b s₂ H : ℕ} (hab : a < b) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q ≤ N ∧ shortcutOddCount S q = J ∧ shortcutStep^[S] q ≤ H ∧
      ∃ q', q' ≤ N ∧ q' ≠ q ∧ (q : ℤ) ≡ q' [ZMOD ((2 ^ S : ℕ) : ℤ)] ∧
        ∃ u u' : ℕ, 3 * shortcutStep^[S] q + 1 = 2 ^ a * u ∧
          3 * shortcutStep^[S] q' + 1 = 2 ^ b * u' ∧
          (u : ℤ) ≡ u' [ZMOD ((2 ^ s₂ : ℕ) : ℤ)]) :
    Q.card ≤ (2 * (N / 2 ^ S) + 1) *
      ((H / 2 ^ (b + s₂) + 1) * ShortcutInverseCeiling.ceiling S) :=
  substitution_boundary_count_of_ceiling hab Q hQ
    (fun y _ => ShortcutInverseCeiling.fiber_card_le_ceiling Q S y)

/-- **Substitution boundary, `b < a`.** -/
theorem substitution_boundary_count_gt_of_inverse_ceiling {N S J a b s₂ H : ℕ} (hba : b < a) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q ≤ N ∧ shortcutOddCount S q = J ∧ shortcutStep^[S] q ≤ H ∧
      ∃ q', q' ≤ N ∧ q' ≠ q ∧ (q : ℤ) ≡ q' [ZMOD ((2 ^ S : ℕ) : ℤ)] ∧
        ∃ u u' : ℕ, 3 * shortcutStep^[S] q + 1 = 2 ^ a * u ∧
          3 * shortcutStep^[S] q' + 1 = 2 ^ b * u' ∧
          (u : ℤ) ≡ u' [ZMOD ((2 ^ s₂ : ℕ) : ℤ)]) :
    Q.card ≤ (2 * (N / 2 ^ S) + 1) * ((H / 2 ^ (a + s₂) + 1) * ShortcutInverseCeiling.ceiling S) := by
  obtain ⟨e, rfl⟩ : ∃ e, a = b + (e + 1) := ⟨a - b - 1, by omega⟩
  have hα : Odd (3 * ((2 : ℤ) ^ (e + 1) - 1)) := by
    have h2 : Even ((2 : ℤ) ^ (e + 1)) := (even_two).pow_of_ne_zero (by omega)
    exact (by decide : Odd (3 : ℤ)).mul (h2.sub_odd odd_one)
  apply core_count_of_inverse_ceiling (α := 3 * ((2 : ℤ) ^ (e + 1) - 1))
    (β := (2 : ℤ) ^ (e + 1) * (3 : ℤ) ^ (J + 1))
    (γ := -((2 : ℤ) ^ (e + 1) - 1)) hα Q
  intro q hq
  obtain ⟨hqN, hJ, hH, q', hq'N, hne, hmod, u, u', hu, hu', huu⟩ := hQ q hq
  refine ⟨hH, ?_⟩
  obtain ⟨m, hm1, hm2, hdiff⟩ := iterate_diff_of_modEq hqN hq'N hne hmod
  rw [hJ] at hdiff
  refine ⟨m, hm1, hm2, ?_⟩
  obtain ⟨t, ht⟩ := huu.dvd
  have h1 : 3 * (shortcutStep^[S] q : ℤ) + 1 = 2 ^ (b + (e + 1)) * (u : ℤ) := by
    exact_mod_cast hu
  have h2 : 3 * (shortcutStep^[S] q' : ℤ) + 1 = 2 ^ b * (u' : ℤ) := by exact_mod_cast hu'
  have ht' : (u' : ℤ) - u = 2 ^ s₂ * t := by
    rw [ht]
    push_cast
    ring
  apply (Int.modEq_iff_dvd).mpr
  refine Dvd.intro (-t) ?_
  push_cast
  linear_combination -h1 + (2 : ℤ) ^ (e + 1) * h2 + 3 * (2 : ℤ) ^ (e + 1) * hdiff +
    (2 : ℤ) ^ (b + (e + 1)) * ht'

/-- **Extra letter on the partner's path.** The partner takes one more letter
`b ≥ 1` (`3 y' + 1 = 2 ^ b u'`) before the common block: `y ≡ u'` modulo `2 ^ s₂`. -/
theorem insertion_boundary_count_of_inverse_ceiling {N S J b s₂ H : ℕ} (hb : 1 ≤ b) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q ≤ N ∧ shortcutOddCount S q = J ∧ shortcutStep^[S] q ≤ H ∧
      ∃ q', q' ≤ N ∧ q' ≠ q ∧ (q : ℤ) ≡ q' [ZMOD ((2 ^ S : ℕ) : ℤ)] ∧
        ∃ u' : ℕ, 3 * shortcutStep^[S] q' + 1 = 2 ^ b * u' ∧
          ((shortcutStep^[S] q : ℕ) : ℤ) ≡ u' [ZMOD ((2 ^ s₂ : ℕ) : ℤ)]) :
    Q.card ≤ (2 * (N / 2 ^ S) + 1) * ((H / 2 ^ (b + s₂) + 1) * ShortcutInverseCeiling.ceiling S) := by
  have hα : Odd ((2 : ℤ) ^ b - 3) := by
    have h2 : Even ((2 : ℤ) ^ b) := (even_two).pow_of_ne_zero (by omega)
    exact h2.sub_odd (by decide)
  apply core_count_of_inverse_ceiling (α := (2 : ℤ) ^ b - 3) (β := -(3 : ℤ) ^ (J + 1)) (γ := 1) hα Q
  intro q hq
  obtain ⟨hqN, hJ, hH, q', hq'N, hne, hmod, u', hu', hyu⟩ := hQ q hq
  refine ⟨hH, ?_⟩
  obtain ⟨m, hm1, hm2, hdiff⟩ := iterate_diff_of_modEq hqN hq'N hne hmod
  rw [hJ] at hdiff
  refine ⟨m, hm1, hm2, ?_⟩
  obtain ⟨t, ht⟩ := hyu.dvd
  have h2 : 3 * (shortcutStep^[S] q' : ℤ) + 1 = 2 ^ b * (u' : ℤ) := by exact_mod_cast hu'
  have ht' : (u' : ℤ) - (shortcutStep^[S] q : ℤ) = 2 ^ s₂ * t := by
    rw [ht]
    push_cast
    ring
  apply (Int.modEq_iff_dvd).mpr
  refine Dvd.intro t ?_
  push_cast
  linear_combination -h2 - 3 * hdiff - (2 : ℤ) ^ b * ht'

/-- **Extra letter on the start's own path.** The start takes one more letter
`a ≥ 1` (`3 y + 1 = 2 ^ a u`) before the common block: `u ≡ y'` modulo `2 ^ s₂`. -/
theorem deletion_boundary_count_of_inverse_ceiling {N S J a s₂ H : ℕ} (ha : 1 ≤ a) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q ≤ N ∧ shortcutOddCount S q = J ∧ shortcutStep^[S] q ≤ H ∧
      ∃ q', q' ≤ N ∧ q' ≠ q ∧ (q : ℤ) ≡ q' [ZMOD ((2 ^ S : ℕ) : ℤ)] ∧
        ∃ u : ℕ, 3 * shortcutStep^[S] q + 1 = 2 ^ a * u ∧
          (u : ℤ) ≡ ((shortcutStep^[S] q' : ℕ) : ℤ) [ZMOD ((2 ^ s₂ : ℕ) : ℤ)]) :
    Q.card ≤ (2 * (N / 2 ^ S) + 1) * ((H / 2 ^ (a + s₂) + 1) * ShortcutInverseCeiling.ceiling S) := by
  have hα : Odd ((2 : ℤ) ^ a - 3) := by
    have h2 : Even ((2 : ℤ) ^ a) := (even_two).pow_of_ne_zero (by omega)
    exact h2.sub_odd (by decide)
  apply core_count_of_inverse_ceiling (α := (2 : ℤ) ^ a - 3) (β := (2 : ℤ) ^ a * (3 : ℤ) ^ J) (γ := 1) hα Q
  intro q hq
  obtain ⟨hqN, hJ, hH, q', hq'N, hne, hmod, u, hu, huy⟩ := hQ q hq
  refine ⟨hH, ?_⟩
  obtain ⟨m, hm1, hm2, hdiff⟩ := iterate_diff_of_modEq hqN hq'N hne hmod
  rw [hJ] at hdiff
  refine ⟨m, hm1, hm2, ?_⟩
  obtain ⟨t, ht⟩ := huy.dvd
  have h1 : 3 * (shortcutStep^[S] q : ℤ) + 1 = 2 ^ a * (u : ℤ) := by exact_mod_cast hu
  have ht' : (shortcutStep^[S] q' : ℤ) - (u : ℤ) = 2 ^ s₂ * t := by
    rw [ht]
    push_cast
    ring
  apply (Int.modEq_iff_dvd).mpr
  refine Dvd.intro (-t) ?_
  push_cast
  linear_combination -h1 + (2 : ℤ) ^ a * hdiff + (2 : ℤ) ^ a * ht'

end CollatzConjecture.BoundaryCount
