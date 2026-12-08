import Collatz.Community.Ledger.EditBoundaryCountCases

/-! # The edit-boundary count with a predecessor ceiling as hypothesis (HV06)

`BoundaryCount.core_count` bounds the fibre of `q ↦ shortcutStep^[S] q` by the
Fibonacci number `fib (S + 2)`. Here the fibre bound is an explicit hypothesis
`P` on the set `Q` being counted, so that any predecessor ceiling can be
substituted. With the ceiling `P` the substitution boundary count becomes
`(2 (N / 2^S) + 1) (H / 2^(b + s₂) + 1) P`.
-/

namespace CollatzConjecture
namespace BoundaryCount

open Function

private theorem card_residue_class_le' (H M : ℕ) (α c : ℤ) (hα : Odd α) :
    ((Finset.range (H + 1)).filter
      (fun y : ℕ => α * (y : ℤ) ≡ c [ZMOD ((2 ^ M : ℕ) : ℤ)])).card ≤ H / 2 ^ M + 1 := by
  have hcop : IsCoprime ((2 ^ M : ℕ) : ℤ) α := by
    obtain ⟨k, hk⟩ := hα
    have h2 : IsCoprime (2 : ℤ) α := ⟨-k, 1, by rw [hk]; ring⟩
    push_cast
    exact h2.pow_left
  rw [← Finset.card_range (H / 2 ^ M + 1)]
  apply Finset.card_le_card_of_injOn (fun y => y / 2 ^ M)
  · intro y hy
    have hyH := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro y₁ h₁ y₂ h₂ hq
    have e₁ := (Finset.mem_filter.mp h₁).2
    have e₂ := (Finset.mem_filter.mp h₂).2
    have hdvd : ((2 ^ M : ℕ) : ℤ) ∣ α * ((y₂ : ℤ) - y₁) := by
      have hd := (e₁.trans e₂.symm).dvd
      rwa [← mul_sub] at hd
    have hdvd' : ((2 ^ M : ℕ) : ℤ) ∣ (y₂ : ℤ) - y₁ := hcop.dvd_of_dvd_mul_left hdvd
    have hmod : y₁ ≡ y₂ [MOD 2 ^ M] :=
      Int.natCast_modEq_iff.mp ((Int.modEq_iff_dvd).mpr hdvd')
    have hmod' : y₁ % 2 ^ M = y₂ % 2 ^ M := hmod
    have hq' : y₁ / 2 ^ M = y₂ / 2 ^ M := hq
    calc y₁ = 2 ^ M * (y₁ / 2 ^ M) + y₁ % 2 ^ M := (Nat.div_add_mod y₁ _).symm
      _ = 2 ^ M * (y₂ / 2 ^ M) + y₂ % 2 ^ M := by rw [hq', hmod']
      _ = y₂ := Nat.div_add_mod y₂ _

/-- **Core count with a fibre bound.** As `core_count`, with the number of
elements of `Q` over each value `y ≤ H` of the `S`-th iterate bounded by `P`. -/
theorem core_count_of_fiber_bound {S H M R P : ℕ} {α β γ : ℤ} (hα : Odd α) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, shortcutStep^[S] q ≤ H ∧ ∃ m : ℤ, -(R : ℤ) ≤ m ∧ m ≤ R ∧
      α * (shortcutStep^[S] q : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)])
    (hP : ∀ y ≤ H, (Q.filter (fun q => shortcutStep^[S] q = y)).card ≤ P) :
    Q.card ≤ (2 * R + 1) * ((H / 2 ^ M + 1) * P) := by
  classical
  have hsub : Q ⊆ (Finset.Icc (-(R : ℤ)) R).biUnion (fun m =>
      ((Finset.range (H + 1)).filter
        (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)])).biUnion
        (fun y => Q.filter (fun q => shortcutStep^[S] q = y))) := by
    intro q hq
    obtain ⟨hH, m, hm1, hm2, hcong⟩ := hQ q hq
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨shortcutStep^[S] q, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcong⟩
    · exact Finset.mem_filter.mpr ⟨hq, rfl⟩
  have hI : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by
    rw [Int.card_Icc]
    omega
  have hinner : ∀ m : ℤ, (((Finset.range (H + 1)).filter
      (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)])).biUnion
      (fun y => Q.filter (fun q => shortcutStep^[S] q = y))).card ≤
      (H / 2 ^ M + 1) * P := by
    intro m
    have h1 := Finset.card_biUnion_le
      (s := (Finset.range (H + 1)).filter
        (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)]))
      (t := fun y => Q.filter (fun q => shortcutStep^[S] q = y))
    have h2 : ∑ y ∈ (Finset.range (H + 1)).filter
        (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)]),
        (Q.filter (fun q => shortcutStep^[S] q = y)).card ≤
        ∑ _y ∈ (Finset.range (H + 1)).filter
        (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)]), P :=
      Finset.sum_le_sum (fun y hy => hP y (by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        omega))
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 := Nat.mul_le_mul_right P (card_residue_class_le' H M α (γ + β * m) hα)
    omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Finset.Icc (-(R : ℤ)) R)
    (t := fun m => ((Finset.range (H + 1)).filter
      (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)])).biUnion
      (fun y => Q.filter (fun q => shortcutStep^[S] q = y)))
  have h3 : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (((Finset.range (H + 1)).filter
      (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)])).biUnion
      (fun y => Q.filter (fun q => shortcutStep^[S] q = y))).card ≤
      ∑ _m ∈ Finset.Icc (-(R : ℤ)) R, (H / 2 ^ M + 1) * P :=
    Finset.sum_le_sum (fun m _ => hinner m)
  rw [Finset.sum_const, smul_eq_mul, hI] at h3
  omega

/-- **Substitution boundary with a predecessor ceiling.** As
`substitution_boundary_count`, with the fibre bound `P` in place of `fib (S + 2)`. -/
theorem substitution_boundary_count_of_ceiling {N S J a b s₂ H P : ℕ} (hab : a < b)
    (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q ≤ N ∧ shortcutOddCount S q = J ∧ shortcutStep^[S] q ≤ H ∧
      ∃ q', q' ≤ N ∧ q' ≠ q ∧ (q : ℤ) ≡ q' [ZMOD ((2 ^ S : ℕ) : ℤ)] ∧
        ∃ u u' : ℕ, 3 * shortcutStep^[S] q + 1 = 2 ^ a * u ∧
          3 * shortcutStep^[S] q' + 1 = 2 ^ b * u' ∧
          (u : ℤ) ≡ u' [ZMOD ((2 ^ s₂ : ℕ) : ℤ)])
    (hP : ∀ y ≤ H, (Q.filter (fun q => shortcutStep^[S] q = y)).card ≤ P) :
    Q.card ≤ (2 * (N / 2 ^ S) + 1) * ((H / 2 ^ (b + s₂) + 1) * P) := by
  obtain ⟨e, rfl⟩ : ∃ e, b = a + (e + 1) := ⟨b - a - 1, by omega⟩
  have hα : Odd (3 * ((2 : ℤ) ^ (e + 1) - 1)) := by
    have h2 : Even ((2 : ℤ) ^ (e + 1)) := (even_two).pow_of_ne_zero (by omega)
    exact (by decide : Odd (3 : ℤ)).mul (h2.sub_odd odd_one)
  apply core_count_of_fiber_bound (α := 3 * ((2 : ℤ) ^ (e + 1) - 1))
    (β := -(3 : ℤ) ^ (J + 1)) (γ := -((2 : ℤ) ^ (e + 1) - 1)) hα Q _ hP
  intro q hq
  obtain ⟨hqN, hJ, hH, q', hq'N, hne, hmod, u, u', hu, hu', huu⟩ := hQ q hq
  refine ⟨hH, ?_⟩
  obtain ⟨m, hm1, hm2, hdiff⟩ := iterate_diff_of_modEq hqN hq'N hne hmod
  rw [hJ] at hdiff
  refine ⟨m, hm1, hm2, ?_⟩
  obtain ⟨t, ht⟩ := huu.dvd
  have h1 : 3 * (shortcutStep^[S] q : ℤ) + 1 = 2 ^ a * (u : ℤ) := by exact_mod_cast hu
  have h2 : 3 * (shortcutStep^[S] q' : ℤ) + 1 = 2 ^ (a + (e + 1)) * (u' : ℤ) := by
    exact_mod_cast hu'
  have ht' : (u' : ℤ) - u = 2 ^ s₂ * t := by
    rw [ht]
    push_cast
    ring
  apply (Int.modEq_iff_dvd).mpr
  refine Dvd.intro t ?_
  push_cast
  linear_combination (2 : ℤ) ^ (e + 1) * h1 - h2 - 3 * hdiff - (2 : ℤ) ^ (a + (e + 1)) * ht'

end BoundaryCount
end CollatzConjecture
