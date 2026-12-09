import Collatz.Community.Ledger.SampledDyadicClassCriterion

/-! # Every residue class modulo `2^k * 3^j` is an admissible sampled population

For a step-invariant predicate with positive lower density, the first `k` shortcut
steps carry the class `n₀ mod 2^k * q` affinely onto a class modulo `3^a * q`. Every
class modulo `3^j`, including the multiples of three, contains an odd subclass modulo
`2 * 3^j` that is carried onto a unit class modulo `3^(j+1)`. Hence positive lower
density holds in every class modulo `2^k * 3^j`, and for the starts that do not reach
one, cofinal density-one convergence on any single such class is equivalent to the
official statement. No density estimate on any class is proved here.
-/

namespace CollatzConjecture
namespace SampledClass

open Finset Function

attribute [local instance] Classical.propDecidable

/-- **Transport.** Positive lower density in the image class modulo `3^a * q` gives
positive lower density in the class of `n₀` modulo `2^k * q`. -/
theorem transport_class_lower_density {P : ℕ → Prop} (hstep : ∀ x, P (collatzStep x) ↔ P x)
    (k q n0 : ℕ) (hq : 0 < q)
    (hA : ∃ ζ : ℝ, 0 < ζ ∧ ∃ M₁ : ℕ, ∀ M ≥ M₁,
      ζ * M ≤ (classCount P (3 ^ shortcutOddCount k (n0 % (2 ^ k * q)) * q)
        (shortcutStep^[k] (n0 % (2 ^ k * q))) M : ℝ)) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁, η * N ≤ (classCount P (2 ^ k * q) n0 N : ℝ) := by
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = n0 % (2 ^ k * q) := ⟨_, rfl⟩
  rw [← hr0] at hA
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = shortcutStep^[k] r0 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 3 ^ shortcutOddCount k r0 * q := ⟨_, rfl⟩
  rw [← hc0, ← hs] at hA
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 ^ k * q := ⟨_, rfl⟩
  rw [← hQ] at hr0 ⊢
  obtain ⟨ζ, hζ, M₁, hcl⟩ := hA
  have hQpos : 0 < Q := by
    rw [hQ]
    exact Nat.mul_pos (by positivity) hq
  have hs_pos : 0 < s := by
    rw [hs]
    exact Nat.mul_pos (by positivity) hq
  have hslope : shortcutSlope k r0 * q = s := by rw [shortcutSlope_eq_three_pow, hs]
  have hr0lt : r0 < Q := by
    rw [hr0]
    exact Nat.mod_lt _ hQpos
  have hD : 0 < 2 * Q := by omega
  have htransport : ∀ M, classCount P s c0 M - c0 ≤ classCount P Q n0 (2 * Q * M) := by
    intro M
    have hsplit : classCount P s c0 M ≤
        (((Icc 1 M).filter fun m => m % s = c0 % s ∧ P m).filter
          fun m => c0 < m).card + c0 := by
      unfold classCount
      have hsub : ((Icc 1 M).filter fun m => m % s = c0 % s ∧ P m) ⊆
          (((Icc 1 M).filter fun m => m % s = c0 % s ∧ P m).filter
            fun m => c0 < m) ∪ Icc 1 c0 := by
        intro m hm
        rw [mem_union, mem_filter, mem_Icc]
        by_cases hc : c0 < m
        · exact Or.inl ⟨hm, hc⟩
        · exact Or.inr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1, by omega⟩
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      rw [Nat.card_Icc] at h1
      omega
    have hinj : (((Icc 1 M).filter fun m => m % s = c0 % s ∧ P m).filter
        fun m => c0 < m).card ≤ classCount P Q n0 (2 * Q * M) := by
      unfold classCount
      apply Finset.card_le_card_of_injOn (fun m => r0 + Q * ((m - c0) / s))
      · intro m hm
        obtain ⟨hm1, hcm⟩ := mem_filter.mp hm
        obtain ⟨hmI, hmod, hPm⟩ := mem_filter.mp hm1
        obtain ⟨hm_ge, hm_le⟩ := mem_Icc.mp hmI
        have hdvd : s ∣ m - c0 :=
          Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
        obtain ⟨t, ht⟩ := hdvd
        have htdiv : (m - c0) / s = t := by
          rw [ht]
          exact Nat.mul_div_cancel_left t hs_pos
        have htpos : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with h0 | h0
          · rw [h0, mul_zero] at ht
            omega
          · exact h0
        have htle : t ≤ M := by
          have h5 : t ≤ s * t := Nat.le_mul_of_pos_left t hs_pos
          omega
        have hval : shortcutStep^[k] (r0 + Q * t) = m := by
          have e : r0 + Q * t = r0 + 2 ^ k * (q * t) := by
            rw [hQ]
            ring
          have e2 : shortcutSlope k r0 * (q * t) = s * t := by
            rw [← hslope]
            ring
          rw [e, shortcutIterate_add_pow, ← hc0, e2]
          omega
        have hP : P (r0 + Q * t) := by
          rw [← invariant_shortcutIterate hstep k (r0 + Q * t), hval]
          exact hPm
        have hmodr : (r0 + Q * t) % Q = n0 % Q := by
          rw [Nat.add_mul_mod_self_left, hr0, Nat.mod_mod]
        have hbound : r0 + Q * t ≤ 2 * Q * M := by
          have e1 : 2 * Q * M = Q * M + Q * M := by ring
          have e2 : Q * t ≤ Q * M := Nat.mul_le_mul_left _ htle
          have e3 : Q * 1 ≤ Q * M := Nat.mul_le_mul_left _ (by omega)
          omega
        have hge : 1 ≤ r0 + Q * t := by
          have h6 : Q * 1 ≤ Q * t := Nat.mul_le_mul_left _ htpos
          omega
        show r0 + Q * ((m - c0) / s) ∈ _
        rw [htdiv]
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hge, hbound⟩, hmodr, hP⟩
      · intro x hx y hy hxy
        obtain ⟨hx1, hcx⟩ := mem_filter.mp hx
        obtain ⟨hy1, hcy⟩ := mem_filter.mp hy
        have hdx : s ∣ x - c0 :=
          Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (mem_filter.mp hx1).2.1)
        have hdy : s ∣ y - c0 :=
          Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (mem_filter.mp hy1).2.1)
        have hxy' : r0 + Q * ((x - c0) / s) = r0 + Q * ((y - c0) / s) := hxy
        have hq' : (x - c0) / s = (y - c0) / s :=
          Nat.eq_of_mul_eq_mul_left hQpos (Nat.add_left_cancel hxy')
        have ex := Nat.div_mul_cancel hdx
        have ey := Nat.div_mul_cancel hdy
        rw [hq'] at ex
        omega
    omega
  obtain ⟨M₂, hM₂⟩ : ∃ M₂ : ℕ, M₂ = max M₁ ⌈2 * (c0 : ℝ) / ζ⌉₊ := ⟨_, rfl⟩
  have hsource : ∀ M ≥ M₂, ζ / 2 * M ≤ ((classCount P s c0 M - c0 : ℕ) : ℝ) := by
    intro M hM
    have h1 := hcl M (by omega)
    have h2 : 2 * (c0 : ℝ) / ζ ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * (c0 : ℝ) / ζ⌉₊ ≤ M))
    have h3 : 2 * (c0 : ℝ) ≤ M * ζ := (div_le_iff₀ hζ).mp h2
    have h4 : (classCount P s c0 M : ℝ) ≤ ((classCount P s c0 M - c0 : ℕ) : ℝ) + c0 := by
      have h5 : classCount P s c0 M ≤ (classCount P s c0 M - c0) + c0 := by omega
      exact_mod_cast h5
    linarith
  have hfinal := UnitClassDensity.lower_bound_of_dilated_transport
    (fun M => classCount P s c0 M - c0) (classCount P Q n0)
    (2 * Q) M₂ (ζ / 2) hD (half_pos hζ) hsource htransport (classCount_mono P Q n0)
  have hDr : (0 : ℝ) < ((2 * Q : ℕ) : ℝ) := by exact_mod_cast hD
  exact ⟨ζ / 2 / (2 * ((2 * Q : ℕ) : ℝ)), div_pos (half_pos hζ) (mul_pos two_pos hDr),
    2 * Q * (M₂ + 1) + 2 * Q, hfinal⟩

/-- Positive lower density of a step-invariant predicate holds in every residue class
modulo `3^j`, the multiples of three included. -/
theorem ternary_class_lower_density_all {P : ℕ → Prop} (hstep : ∀ x, P (collatzStep x) ↔ P x)
    {δ : ℝ} (hδ : 0 < δ) {N₀ : ℕ} (h : ∀ N ≥ N₀, δ ≤ positiveStartsFraction P N)
    (j b : ℕ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ M₁ : ℕ, ∀ M ≥ M₁, ζ * M ≤ (classCount P (3 ^ j) b M : ℝ) := by
  obtain ⟨n0, hn0odd, hn0mod⟩ : ∃ n0, n0 % 2 = 1 ∧ n0 % 3 ^ j = b % 3 ^ j := by
    have h3 : 3 ^ j % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    by_cases hb : b % 2 = 1
    · exact ⟨b, hb, rfl⟩
    · exact ⟨b + 3 ^ j, by omega, by rw [Nat.add_mod_right]⟩
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = n0 % (2 ^ 1 * 3 ^ j) := ⟨_, rfl⟩
  have hr0odd : ¬Even r0 := by
    rw [Nat.even_iff, hr0, pow_one, Nat.mod_mul_right_mod]
    omega
  have hoc : shortcutOddCount 1 r0 = 1 := by simp [shortcutOddCount, hr0odd]
  have hunit : ¬3 ∣ shortcutStep^[1] r0 := not_three_dvd_iterate 1 r0 (by omega)
  obtain ⟨η, hη, N₁, hcl⟩ := class_lower_density (double_iff_of_step hstep)
    (fun u _ hu _ hp => lift_of_step hstep u hu hp) hδ h (j + 1) (by omega)
  have hA : ∃ ζ : ℝ, 0 < ζ ∧ ∃ M₁ : ℕ, ∀ M ≥ M₁,
      ζ * M ≤ (classCount P (3 ^ shortcutOddCount 1 (n0 % (2 ^ 1 * 3 ^ j)) * 3 ^ j)
        (shortcutStep^[1] (n0 % (2 ^ 1 * 3 ^ j))) M : ℝ) := by
    rw [← hr0, hoc]
    have e : 3 ^ 1 * 3 ^ j = 3 ^ (j + 1) := by ring
    rw [e]
    exact ⟨η, hη, N₁, fun M hM => hcl _ hunit M hM⟩
  obtain ⟨η', hη', N₁', hcl'⟩ :=
    transport_class_lower_density hstep 1 (3 ^ j) n0 (by positivity) hA
  refine ⟨η', hη', N₁', fun M hM => (hcl' M hM).trans ?_⟩
  have hsub : classCount P (2 ^ 1 * 3 ^ j) n0 M ≤ classCount P (3 ^ j) b M := by
    unfold classCount
    apply Finset.card_le_card
    intro n hn
    rw [mem_filter] at hn ⊢
    refine ⟨hn.1, ?_, hn.2.2⟩
    have h1 : n ≡ n0 [MOD 2 ^ 1 * 3 ^ j] := hn.2.1
    have h2 : n % 3 ^ j = n0 % 3 ^ j := Nat.ModEq.of_mul_left _ h1
    exact Eq.trans h2 hn0mod
  exact_mod_cast hsub

/-- **Mixed class transfer.** Positive lower density of a step-invariant predicate holds
in every residue class modulo `2^k * 3^j`. -/
theorem mixed_class_lower_density {P : ℕ → Prop} (hstep : ∀ x, P (collatzStep x) ↔ P x)
    {δ : ℝ} (hδ : 0 < δ) {N₀ : ℕ} (h : ∀ N ≥ N₀, δ ≤ positiveStartsFraction P N)
    (k j b : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (classCount P (2 ^ k * 3 ^ j) b N : ℝ) := by
  apply transport_class_lower_density hstep k (3 ^ j) b (by positivity)
  have e : 3 ^ shortcutOddCount k (b % (2 ^ k * 3 ^ j)) * 3 ^ j =
      3 ^ (shortcutOddCount k (b % (2 ^ k * 3 ^ j)) + j) := by rw [pow_add]
  rw [e]
  exact ternary_class_lower_density_all hstep hδ h _ _

/-- One start that does not reach one forces positive lower density of such starts in
every residue class modulo `2^k * 3^j`. -/
theorem bad_mixed_class_lower_density {n₀ : ℕ} (hn₀ : 0 < n₀) (hbad : ¬ReachesOne n₀)
    (k j b : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (classCount (fun n => ¬ReachesOne n) (2 ^ k * 3 ^ j) b N : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ :=
    badStartFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn₀ hbad
  exact mixed_class_lower_density (P := fun n => ¬ReachesOne n)
    (fun x => not_congr (reachesOne_iff_iterate 1 x)) hδ h k j b

/-- The basin of one has positive lower density in every class modulo `2^k * 3^j`. -/
theorem basin_mixed_class_lower_density (k j b : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (classCount ReachesOne (2 ^ k * 3 ^ j) b N : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ := BasinOneMass.basinOne_lower_density
  exact mixed_class_lower_density (fun x => reachesOne_iff_iterate 1 x) hδ h k j b

/-- Cofinal density-one convergence on one residue class modulo `2^k * 3^j` is
equivalent to the official statement. -/
theorem mixed_class_iff_collatz (k j b : ℕ) :
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (classCount (fun n => ¬ReachesOne n) (2 ^ k * 3 ^ j) b N : ℝ) < ε * N) ↔
    ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 := by
  constructor
  · intro hsmall n hn
    by_contra hbad
    obtain ⟨η, hη, N₁, h⟩ := bad_mixed_class_lower_density hn hbad k j b
    obtain ⟨N, hN, hlt⟩ := hsmall η hη N₁
    exact absurd (h N hN) (not_le.mpr hlt)
  · intro hall ε hε N₀
    refine ⟨N₀ + 1, by omega, ?_⟩
    have h0 : classCount (fun n => ¬ReachesOne n) (2 ^ k * 3 ^ j) b (N₀ + 1) = 0 :=
      classCount_eq_zero_of_forall_not (P := fun n => ¬ReachesOne n)
        (fun n hn hP => hP (hall n hn))
    rw [h0]
    have hpos : (0 : ℝ) < ε * ((N₀ + 1 : ℕ) : ℝ) := by positivity
    simpa using hpos

end SampledClass
end CollatzConjecture
