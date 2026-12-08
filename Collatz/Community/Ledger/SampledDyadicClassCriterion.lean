import Collatz.Community.Ledger.SampledClassCriterion
import Collatz.Community.Ledger.AdjacentPairTransport
import Collatz.Ledger.ShortcutOddCountMoment

/-! # Residue classes modulo powers of two as admissible sampled populations

For a predicate invariant under the Collatz step, positive lower density among all
positive integers transfers to positive lower density inside every residue class
`r mod 2^k`. The first `k` shortcut steps map the class affinely onto a residue class
modulo `3^a`, where `a` is the number of odd steps; that class is a unit class when
`a ≥ 1`, and the whole of `ℕ` when `a = 0`. Applied to the starts that do not reach
one, cofinal density-one convergence on any single class `r mod 2^k` is equivalent to
the official statement. No density estimate on any class is proved here.
-/

namespace CollatzConjecture
namespace SampledClass

open Finset Function

attribute [local instance] Classical.propDecidable

/-- Without an odd input, `k` shortcut steps are `k` halvings. -/
theorem two_pow_mul_iterate_of_oddCount_zero (k : ℕ) :
    ∀ x : ℕ, shortcutOddCount k x = 0 → 2 ^ k * shortcutStep^[k] x = x := by
  induction k with
  | zero =>
    intro x _
    simp
  | succ k ih =>
    intro x h
    by_cases hev : Even x
    · have h' : shortcutOddCount k (shortcutStep x) = 0 := by
        simpa [shortcutOddCount, hev] using h
      have hT : 2 * shortcutStep x = x := by
        unfold shortcutStep
        rw [ite_eq_left hev]
        have := Nat.even_iff.mp hev
        omega
      rw [iterate_succ_apply]
      calc 2 ^ (k + 1) * shortcutStep^[k] (shortcutStep x)
          = 2 * (2 ^ k * shortcutStep^[k] (shortcutStep x)) := by ring
        _ = 2 * shortcutStep x := by rw [ih _ h']
        _ = x := hT
    · exfalso
      simp [shortcutOddCount, hev] at h

/-- After at least one odd input, a shortcut iterate is prime to three. -/
theorem not_three_dvd_iterate (k : ℕ) :
    ∀ x : ℕ, 0 < shortcutOddCount k x → ¬3 ∣ shortcutStep^[k] x := by
  induction k with
  | zero =>
    intro x h
    simp [shortcutOddCount] at h
  | succ k ih =>
    intro x h
    rw [iterate_succ_apply]
    by_cases hpos : 0 < shortcutOddCount k (shortcutStep x)
    · exact ih _ hpos
    · have h0 : shortcutOddCount k (shortcutStep x) = 0 := by omega
      have hodd : ¬Even x := by
        intro hev
        simp [shortcutOddCount, hev, h0] at h
      have hT : 2 * shortcutStep x = 3 * x + 1 := by
        unfold shortcutStep
        rw [ite_eq_right hodd]
        have := Nat.even_iff.not.mp hodd
        omega
      have hpure := two_pow_mul_iterate_of_oddCount_zero k _ h0
      intro hdvd
      obtain ⟨c, hc⟩ := hdvd
      rw [hc] at hpure
      have e : 2 * (2 ^ k * (3 * c)) = 3 * (2 * (2 ^ k * c)) := by ring
      omega

theorem invariant_shortcutIterate {P : ℕ → Prop} (hstep : ∀ x, P (collatzStep x) ↔ P x)
    (k n : ℕ) : P (shortcutStep^[k] n) ↔ P n := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k n
  rw [← hi]
  exact AdjacentPairTransport.invariant_iterate hstep i n

theorem double_iff_of_step {P : ℕ → Prop} (hstep : ∀ x, P (collatzStep x) ↔ P x) (n : ℕ) :
    P (2 * n) ↔ P n := by
  have h := hstep (2 * n)
  rw [OddUnitBridge.ordinary_double] at h
  exact h.symm

theorem lift_of_step {P : ℕ → Prop} (hstep : ∀ x, P (collatzStep x) ↔ P x) (u : ℕ)
    (hu : Odd u) (h : P u) : P (4 * u + 1) := by
  have hne : ¬Even u := Nat.not_even_iff_odd.mpr hu
  have h3 := AdjacentPairTransport.invariant_iterate hstep 3 (4 * u + 1)
  rw [OddUnitBridge.ordinary_three_four_mul_add_one u hne] at h3
  exact h3.mp ((hstep u).mpr h)

/-- **Dyadic class transfer.** Positive lower density of a step-invariant predicate
holds inside every residue class modulo `2^k`. -/
theorem dyadic_class_lower_density {P : ℕ → Prop} (hstep : ∀ x, P (collatzStep x) ↔ P x)
    {δ : ℝ} (hδ : 0 < δ) {N₀ : ℕ} (h : ∀ N ≥ N₀, δ ≤ positiveStartsFraction P N)
    (k r : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁, η * N ≤ (classCount P (2 ^ k) r N : ℝ) := by
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = r % 2 ^ k := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = shortcutStep^[k] r0 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = shortcutOddCount k r0 := ⟨_, rfl⟩
  have hA : ∃ ζ : ℝ, 0 < ζ ∧ ∃ M₁ : ℕ, ∀ M ≥ M₁,
      ζ * M ≤ (classCount P (3 ^ a) c0 M : ℝ) := by
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · refine ⟨δ, hδ, max N₀ 1, fun M hM => ?_⟩
      have hMpos : 0 < M := by omega
      have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
      have hf := OddUnitBridge.positiveStartsFraction_eq_icc_count P M
      have h' := h M (by omega)
      rw [hf] at h'
      have h1 := (le_div_iff₀ hMr).mp h'
      have hsub : ((Icc 1 M).filter P).card ≤ classCount P (3 ^ a) c0 M := by
        unfold classCount
        apply Finset.card_le_card
        intro n hn
        rw [mem_filter] at hn ⊢
        refine ⟨hn.1, ?_, hn.2⟩
        rw [ha0, pow_zero, Nat.mod_one, Nat.mod_one]
      calc δ * M ≤ (((Icc 1 M).filter P).card : ℝ) := h1
        _ ≤ (classCount P (3 ^ a) c0 M : ℝ) := by exact_mod_cast hsub
    · obtain ⟨η, hη, N₁, hcl⟩ := class_lower_density (double_iff_of_step hstep)
        (fun u _ hu _ hp => lift_of_step hstep u hu hp) hδ h a hapos
      have hunit : ¬3 ∣ c0 := by
        rw [hc0]
        exact not_three_dvd_iterate k r0 (by omega)
      exact ⟨η, hη, N₁, fun M hM => hcl c0 hunit M hM⟩
  obtain ⟨ζ, hζ, M₁, hcl⟩ := hA
  have hs_pos : 0 < 3 ^ a := by positivity
  have hslope : shortcutSlope k r0 = 3 ^ a := by rw [shortcutSlope_eq_three_pow, ha]
  have hr0lt : r0 < 2 ^ k := by
    rw [hr0]
    exact Nat.mod_lt _ (by positivity)
  have hD : 0 < 2 ^ (k + 1) := by positivity
  have htransport : ∀ M, classCount P (3 ^ a) c0 M - c0 ≤
      classCount P (2 ^ k) r (2 ^ (k + 1) * M) := by
    intro M
    have hsplit : classCount P (3 ^ a) c0 M ≤
        (((Icc 1 M).filter fun m => m % 3 ^ a = c0 % 3 ^ a ∧ P m).filter
          fun m => c0 < m).card + c0 := by
      unfold classCount
      have hsub : ((Icc 1 M).filter fun m => m % 3 ^ a = c0 % 3 ^ a ∧ P m) ⊆
          (((Icc 1 M).filter fun m => m % 3 ^ a = c0 % 3 ^ a ∧ P m).filter
            fun m => c0 < m) ∪ Icc 1 c0 := by
        intro m hm
        rw [mem_union, mem_filter, mem_Icc]
        by_cases hc : c0 < m
        · exact Or.inl ⟨hm, hc⟩
        · exact Or.inr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1, by omega⟩
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      rw [Nat.card_Icc] at h1
      omega
    have hinj : (((Icc 1 M).filter fun m => m % 3 ^ a = c0 % 3 ^ a ∧ P m).filter
        fun m => c0 < m).card ≤ classCount P (2 ^ k) r (2 ^ (k + 1) * M) := by
      unfold classCount
      apply Finset.card_le_card_of_injOn (fun m => r0 + 2 ^ k * ((m - c0) / 3 ^ a))
      · intro m hm
        obtain ⟨hm1, hcm⟩ := mem_filter.mp hm
        obtain ⟨hmI, hmod, hPm⟩ := mem_filter.mp hm1
        obtain ⟨hm_ge, hm_le⟩ := mem_Icc.mp hmI
        have hdvd : 3 ^ a ∣ m - c0 :=
          Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
        obtain ⟨t, ht⟩ := hdvd
        have htdiv : (m - c0) / 3 ^ a = t := by
          rw [ht]
          exact Nat.mul_div_cancel_left t hs_pos
        have htpos : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with h0 | h0
          · rw [h0, mul_zero] at ht
            omega
          · exact h0
        have htle : t ≤ M := by
          have h5 : t ≤ 3 ^ a * t := Nat.le_mul_of_pos_left t hs_pos
          omega
        have hval : shortcutStep^[k] (r0 + 2 ^ k * t) = m := by
          rw [shortcutIterate_add_pow, hslope, ← hc0]
          omega
        have hP : P (r0 + 2 ^ k * t) := by
          rw [← invariant_shortcutIterate hstep k (r0 + 2 ^ k * t), hval]
          exact hPm
        have hmodr : (r0 + 2 ^ k * t) % 2 ^ k = r % 2 ^ k := by
          rw [Nat.add_mul_mod_self_left, hr0, Nat.mod_mod]
        have hkpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hbound : r0 + 2 ^ k * t ≤ 2 ^ (k + 1) * M := by
          have e1 : 2 ^ (k + 1) * M = 2 ^ k * M + 2 ^ k * M := by ring
          have e2 : 2 ^ k * t ≤ 2 ^ k * M := Nat.mul_le_mul_left _ htle
          have e3 : 2 ^ k * 1 ≤ 2 ^ k * M := Nat.mul_le_mul_left _ (by omega)
          omega
        have hge : 1 ≤ r0 + 2 ^ k * t := by
          have h6 : 2 ^ k * 1 ≤ 2 ^ k * t := Nat.mul_le_mul_left _ htpos
          omega
        show r0 + 2 ^ k * ((m - c0) / 3 ^ a) ∈ _
        rw [htdiv]
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hge, hbound⟩, hmodr, hP⟩
      · intro x hx y hy hxy
        obtain ⟨hx1, hcx⟩ := mem_filter.mp hx
        obtain ⟨hy1, hcy⟩ := mem_filter.mp hy
        have hdx : 3 ^ a ∣ x - c0 :=
          Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (mem_filter.mp hx1).2.1)
        have hdy : 3 ^ a ∣ y - c0 :=
          Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (mem_filter.mp hy1).2.1)
        have hxy' : r0 + 2 ^ k * ((x - c0) / 3 ^ a) = r0 + 2 ^ k * ((y - c0) / 3 ^ a) := hxy
        have hq : (x - c0) / 3 ^ a = (y - c0) / 3 ^ a :=
          Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k) (Nat.add_left_cancel hxy')
        have ex := Nat.div_mul_cancel hdx
        have ey := Nat.div_mul_cancel hdy
        rw [hq] at ex
        omega
    omega
  obtain ⟨M₂, hM₂⟩ : ∃ M₂ : ℕ, M₂ = max M₁ ⌈2 * (c0 : ℝ) / ζ⌉₊ := ⟨_, rfl⟩
  have hsource : ∀ M ≥ M₂, ζ / 2 * M ≤ ((classCount P (3 ^ a) c0 M - c0 : ℕ) : ℝ) := by
    intro M hM
    have h1 := hcl M (by omega)
    have h2 : 2 * (c0 : ℝ) / ζ ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * (c0 : ℝ) / ζ⌉₊ ≤ M))
    have h3 : 2 * (c0 : ℝ) ≤ M * ζ := (div_le_iff₀ hζ).mp h2
    have h4 : (classCount P (3 ^ a) c0 M : ℝ) ≤
        ((classCount P (3 ^ a) c0 M - c0 : ℕ) : ℝ) + c0 := by
      have h5 : classCount P (3 ^ a) c0 M ≤ (classCount P (3 ^ a) c0 M - c0) + c0 := by omega
      exact_mod_cast h5
    linarith
  have hfinal := UnitClassDensity.lower_bound_of_dilated_transport
    (fun M => classCount P (3 ^ a) c0 M - c0) (classCount P (2 ^ k) r)
    (2 ^ (k + 1)) M₂ (ζ / 2) hD (half_pos hζ) hsource htransport
    (classCount_mono P (2 ^ k) r)
  have hDr : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hD
  exact ⟨ζ / 2 / (2 * ((2 ^ (k + 1) : ℕ) : ℝ)), div_pos (half_pos hζ) (mul_pos two_pos hDr),
    2 ^ (k + 1) * (M₂ + 1) + 2 ^ (k + 1), hfinal⟩

/-- The basin of one has positive lower density in every residue class modulo `2^k`. -/
theorem basin_dyadic_class_lower_density (k r : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (classCount ReachesOne (2 ^ k) r N : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ := BasinOneMass.basinOne_lower_density
  exact dyadic_class_lower_density (fun x => reachesOne_iff_iterate 1 x) hδ h k r

/-- One start that does not reach one forces positive lower density of such starts in
every residue class modulo `2^k`. -/
theorem bad_dyadic_class_lower_density {n₀ : ℕ} (hn₀ : 0 < n₀) (hbad : ¬ReachesOne n₀)
    (k r : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (classCount (fun n => ¬ReachesOne n) (2 ^ k) r N : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ :=
    badStartFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn₀ hbad
  exact dyadic_class_lower_density (P := fun n => ¬ReachesOne n)
    (fun x => not_congr (reachesOne_iff_iterate 1 x)) hδ h k r

/-- Cofinal density-one convergence on one residue class modulo `2^k` is equivalent to
the official statement. -/
theorem dyadic_class_iff_collatz (k r : ℕ) :
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (classCount (fun n => ¬ReachesOne n) (2 ^ k) r N : ℝ) < ε * N) ↔
    ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 := by
  constructor
  · intro hsmall n hn
    by_contra hbad
    obtain ⟨η, hη, N₁, h⟩ := bad_dyadic_class_lower_density hn hbad k r
    obtain ⟨N, hN, hlt⟩ := hsmall η hη N₁
    exact absurd (h N hN) (not_le.mpr hlt)
  · intro hall ε hε N₀
    refine ⟨N₀ + 1, by omega, ?_⟩
    have h0 : classCount (fun n => ¬ReachesOne n) (2 ^ k) r (N₀ + 1) = 0 :=
      classCount_eq_zero_of_forall_not (P := fun n => ¬ReachesOne n)
        (fun n hn hP => hP (hall n hn))
    rw [h0]
    have hpos : (0 : ℝ) < ε * ((N₀ + 1 : ℕ) : ℝ) := by positivity
    simpa using hpos

end SampledClass
end CollatzConjecture
