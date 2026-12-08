import Collatz.Community.Ledger.FibonacciInverseLevels

/-! # A count at one edit boundary (HV06)

If two starts agree modulo `2 ^ S`, their `S`-th shortcut iterates differ by
`3 ^ J * m`, where `J` is the common odd count and `m = (q - q') / 2 ^ S`. A
congruence `α * y ≡ γ + β * m` modulo `2 ^ M` with `α` odd then confines the
iterate `y ≤ H` to one residue class for each `m`, and each `y` has at most
`fib (S + 2)` shortcut preimages at depth `S`.
-/

namespace CollatzConjecture
namespace BoundaryCount

open Function

/-- Shifting a start by a multiple of `2 ^ S` shifts its `S`-th shortcut
iterate by the same multiple of `3 ^ (odd count)` and keeps the odd count. -/
theorem shortcut_shift (S : ℕ) : ∀ q d : ℕ,
    shortcutStep^[S] (q + 2 ^ S * d) =
        shortcutStep^[S] q + 3 ^ (shortcutOddCount S q) * d ∧
      shortcutOddCount S (q + 2 ^ S * d) = shortcutOddCount S q := by
  induction S with
  | zero =>
    intro q d
    simp [shortcutOddCount.eq_1]
  | succ S ih =>
    intro q d
    have hpow : 2 ^ (S + 1) * d = 2 * (2 ^ S * d) := by ring
    rw [iterate_succ_apply, iterate_succ_apply, shortcutOddCount.eq_2, shortcutOddCount.eq_2]
    by_cases he : Even q
    · have he' : Even (q + 2 ^ (S + 1) * d) := by
        rw [Nat.even_iff] at he ⊢
        omega
      have h1 : shortcutStep (q + 2 ^ (S + 1) * d) = shortcutStep q + 2 ^ S * d := by
        unfold shortcutStep
        rw [ite_eq_left he, ite_eq_left he']
        rw [Nat.even_iff] at he
        omega
      rw [h1, (ih _ d).1, (ih _ d).2, ite_eq_left he, ite_eq_left he']
      simp
    · have he' : ¬Even (q + 2 ^ (S + 1) * d) := by
        rw [Nat.even_iff] at he ⊢
        omega
      have h3 : 2 ^ S * (3 * d) = 3 * (2 ^ S * d) := by ring
      have h1 : shortcutStep (q + 2 ^ (S + 1) * d) = shortcutStep q + 2 ^ S * (3 * d) := by
        unfold shortcutStep
        rw [ite_eq_right he, ite_eq_right he']
        rw [Nat.even_iff] at he
        omega
      rw [h1, (ih _ (3 * d)).1, (ih _ (3 * d)).2, ite_eq_right he, ite_eq_right he']
      constructor
      · ring
      · rfl

/-- Two distinct starts at most `N` that agree modulo `2 ^ S`. -/
theorem iterate_diff_of_modEq {N S q q' : ℕ} (hq : q ≤ N) (hq' : q' ≤ N) (hne : q' ≠ q)
    (h : (q : ℤ) ≡ q' [ZMOD ((2 ^ S : ℕ) : ℤ)]) :
    ∃ m : ℤ, -((N / 2 ^ S : ℕ) : ℤ) ≤ m ∧ m ≤ ((N / 2 ^ S : ℕ) : ℤ) ∧
      (shortcutStep^[S] q : ℤ) - shortcutStep^[S] q' = 3 ^ (shortcutOddCount S q) * m := by
  have hmod : q ≡ q' [MOD 2 ^ S] := Int.natCast_modEq_iff.mp h
  have hpos : 0 < 2 ^ S := by positivity
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
    have hqe : q = q' + 2 ^ S * d := by omega
    have hdN : d ≤ N / 2 ^ S :=
      (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm]; omega)
    have e1 := (shortcut_shift S q' d).1
    have e2 := (shortcut_shift S q' d).2
    rw [← hqe] at e1 e2
    refine ⟨d, by omega, by exact_mod_cast hdN, ?_⟩
    rw [e2, e1]
    push_cast
    ring
  · obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hgt.le).mp hmod
    have hqe : q' = q + 2 ^ S * d := by omega
    have hdN : d ≤ N / 2 ^ S :=
      (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm]; omega)
    have e1 := (shortcut_shift S q d).1
    rw [← hqe] at e1
    have hdN' : (d : ℤ) ≤ ((N / 2 ^ S : ℕ) : ℤ) := by exact_mod_cast hdN
    refine ⟨-(d : ℤ), by omega, by omega, ?_⟩
    rw [e1]
    push_cast
    ring

private theorem card_residue_class_le (H M : ℕ) (α c : ℤ) (hα : Odd α) :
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

/-- **Core count.** Starts whose `S`-th shortcut iterate is at most `H` and
satisfies, for some integer `|m| ≤ R`, a congruence `α * y ≡ γ + β * m` modulo
`2 ^ M` with `α` odd. -/
theorem core_count {S H M R : ℕ} {α β γ : ℤ} (hα : Odd α) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, shortcutStep^[S] q ≤ H ∧ ∃ m : ℤ, -(R : ℤ) ≤ m ∧ m ≤ R ∧
      α * (shortcutStep^[S] q : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)]) :
    Q.card ≤ (2 * R + 1) * ((H / 2 ^ M + 1) * Nat.fib (S + 2)) := by
  classical
  have hsub : Q ⊆ (Finset.Icc (-(R : ℤ)) R).biUnion (fun m =>
      ((Finset.range (H + 1)).filter
        (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)])).biUnion
        (fun y => BinaryShortcutAncestors.level y S)) := by
    intro q hq
    obtain ⟨hH, m, hm1, hm2, hcong⟩ := hQ q hq
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨shortcutStep^[S] q, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcong⟩
    · exact BinaryShortcutAncestors.mem_level.mpr rfl
  have hI : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by
    rw [Int.card_Icc]
    omega
  have hinner : ∀ m : ℤ, (((Finset.range (H + 1)).filter
      (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)])).biUnion
      (fun y => BinaryShortcutAncestors.level y S)).card ≤
      (H / 2 ^ M + 1) * Nat.fib (S + 2) := by
    intro m
    have h1 := Finset.card_biUnion_le
      (s := (Finset.range (H + 1)).filter
        (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)]))
      (t := fun y => BinaryShortcutAncestors.level y S)
    have h2 : ∑ y ∈ (Finset.range (H + 1)).filter
        (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)]),
        (BinaryShortcutAncestors.level y S).card ≤
        ∑ _y ∈ (Finset.range (H + 1)).filter
        (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)]),
        Nat.fib (S + 2) :=
      Finset.sum_le_sum (fun y _ => BinaryShortcutAncestors.level_card_le_fib y S)
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 := Nat.mul_le_mul_right (Nat.fib (S + 2))
      (card_residue_class_le H M α (γ + β * m) hα)
    omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Finset.Icc (-(R : ℤ)) R)
    (t := fun m => ((Finset.range (H + 1)).filter
      (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)])).biUnion
      (fun y => BinaryShortcutAncestors.level y S))
  have h3 : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (((Finset.range (H + 1)).filter
      (fun y : ℕ => α * (y : ℤ) ≡ γ + β * m [ZMOD ((2 ^ M : ℕ) : ℤ)])).biUnion
      (fun y => BinaryShortcutAncestors.level y S)).card ≤
      ∑ _m ∈ Finset.Icc (-(R : ℤ)) R, (H / 2 ^ M + 1) * Nat.fib (S + 2) :=
    Finset.sum_le_sum (fun m _ => hinner m)
  rw [Finset.sum_const, smul_eq_mul, hI] at h3
  omega

/-- **Substitution boundary.** Starts `q ≤ N` with odd count `J` over the first
`S` steps and `S`-th iterate `y ≤ H`, for which some other start `q' ≤ N` agrees
modulo `2 ^ S`, while `3 y + 1 = 2 ^ a u`, `3 y' + 1 = 2 ^ b u'` with `a < b`
and `u ≡ u'` modulo `2 ^ s₂`. No condition is imposed on later steps. -/
theorem substitution_boundary_count {N S J a b s₂ H : ℕ} (hab : a < b) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q ≤ N ∧ shortcutOddCount S q = J ∧ shortcutStep^[S] q ≤ H ∧
      ∃ q', q' ≤ N ∧ q' ≠ q ∧ (q : ℤ) ≡ q' [ZMOD ((2 ^ S : ℕ) : ℤ)] ∧
        ∃ u u' : ℕ, 3 * shortcutStep^[S] q + 1 = 2 ^ a * u ∧
          3 * shortcutStep^[S] q' + 1 = 2 ^ b * u' ∧
          (u : ℤ) ≡ u' [ZMOD ((2 ^ s₂ : ℕ) : ℤ)]) :
    Q.card ≤ (2 * (N / 2 ^ S) + 1) * ((H / 2 ^ (b + s₂) + 1) * Nat.fib (S + 2)) := by
  obtain ⟨e, rfl⟩ : ∃ e, b = a + (e + 1) := ⟨b - a - 1, by omega⟩
  have hα : Odd (3 * ((2 : ℤ) ^ (e + 1) - 1)) := by
    have h2 : Even ((2 : ℤ) ^ (e + 1)) := (even_two).pow_of_ne_zero (by omega)
    exact (by decide : Odd (3 : ℤ)).mul (h2.sub_odd odd_one)
  apply core_count (α := 3 * ((2 : ℤ) ^ (e + 1) - 1)) (β := -(3 : ℤ) ^ (J + 1))
    (γ := -((2 : ℤ) ^ (e + 1) - 1)) hα Q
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
