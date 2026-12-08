import Collatz.Community.Ledger.TernaryUnitClassDensity

/-! # Ternary unit classes as admissible sampled populations

For a predicate invariant under doubling and preserved by `u ↦ 4u+1` on odd
multiples of three, positive lower density among all positive integers transfers to
positive lower density inside every residue class `b mod 3^j` with `3 ∤ b`, with
constants uniform in `b`. Applied to the starts that do not reach one (whose positive
lower density, once one such start exists, is the verified Mazur theorem), this makes
cofinal density-one convergence on any single such class equivalent to the official
statement. No density estimate on any class is proved here.
-/

namespace CollatzConjecture
namespace SampledClass

open Finset

attribute [local instance] Classical.propDecidable

/-- Positive starts up to `N` in the class of `b` modulo `m` that satisfy `P`. -/
noncomputable def classCount (P : ℕ → Prop) (m b N : ℕ) : ℕ :=
  ((Icc 1 N).filter fun n => n % m = b % m ∧ P n).card

theorem classCount_mono (P : ℕ → Prop) (m b : ℕ) : Monotone (classCount P m b) := by
  intro N N' h
  unfold classCount
  apply Finset.card_le_card
  intro n hn
  rw [mem_filter, mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, hn.1.2.trans h⟩, hn.2⟩

theorem classCount_eq_zero_of_forall_not {P : ℕ → Prop} {m b N : ℕ}
    (h : ∀ n, 0 < n → ¬P n) : classCount P m b N = 0 := by
  unfold classCount
  rw [Finset.card_eq_zero]
  by_contra hne
  obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  rw [mem_filter, mem_Icc] at hn
  have h1 : 1 ≤ n := hn.1.1
  exact h n (by omega) hn.2.2

theorem two_pow_mul_iff {P : ℕ → Prop} (hdouble : ∀ n, P (2 * n) ↔ P n) (i u : ℕ) :
    P (2 ^ i * u) ↔ P u := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2 ^ (i + 1) * u = 2 * (2 ^ i * u) by ring, hdouble, ih]

/-- Positive lower density of `P` passes to the odd starts prime to three. -/
theorem oddUnit_lower_density {P : ℕ → Prop} (hdouble : ∀ n, P (2 * n) ↔ P n)
    (hlift : ∀ u : ℕ, 0 < u → Odd u → 3 ∣ u → P u → P (4 * u + 1))
    {δ : ℝ} (hδ : 0 < δ) {N₀ : ℕ} (h : ∀ N ≥ N₀, δ ≤ positiveStartsFraction P N) :
    ∃ η : ℝ, 0 < η ∧ ∃ M₀ : ℕ, ∀ M ≥ M₀,
      η * M ≤ ((OddUnitCounting.oddUnitSources P M).card : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / δ)
  have hpow : 2 / δ < (2 : ℝ) ^ (K + 1) := by
    have h1 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast (Nat.lt_two_pow_self : K < 2 ^ K)
    have h2 : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (K + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ K)
    linarith
  have hδpow : 2 < (2 : ℝ) ^ (K + 1) * δ := (div_lt_iff₀ hδ).mp hpow
  refine ⟨δ / (32 * ((K : ℝ) + 1)), by positivity, 4 * N₀ + 8, fun M hM => ?_⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = (M - 1) / 4 := ⟨_, rfl⟩
  have hN1 : N₀ + 1 ≤ N := by omega
  have hNM : 4 * N + 1 ≤ M := by omega
  have hMN : M ≤ 8 * N := by omega
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hcnt : δ * N ≤ (((Icc 1 N).filter P).card : ℝ) := by
    have hf := OddUnitBridge.positiveStartsFraction_eq_icc_count P N
    have h' := h N (by omega)
    rw [hf] at h'
    exact (le_div_iff₀ hNr).mp h'
  have htr := OddUnitCounting.source_count_le_unit_count P hdouble hlift (K + 1) N
  have hmono : (OddUnitCounting.oddUnitSources P (4 * N + 1)).card ≤
      (OddUnitCounting.oddUnitSources P M).card := by
    apply Finset.card_le_card
    intro u hu
    rw [OddUnitCounting.mem_oddUnitSources] at hu ⊢
    obtain ⟨g1, g2, g3⟩ := hu
    exact ⟨g1, by omega, g3⟩
  have hfloor : ((N / 2 ^ (K + 1) : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ (K + 1) := by
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (K + 1))).mpr
    exact_mod_cast Nat.div_mul_le_self N (2 ^ (K + 1))
  have htail : (N : ℝ) / (2 : ℝ) ^ (K + 1) ≤ δ / 2 * N := by
    rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (K + 1))]
    nlinarith [mul_pos (sub_pos.mpr hδpow) hNr]
  have hcast : (((Icc 1 N).filter P).card : ℝ) ≤
      2 * ((K : ℝ) + 1) * ((OddUnitCounting.oddUnitSources P M).card : ℝ) +
        ((N / 2 ^ (K + 1) : ℕ) : ℝ) := by
    have h1 : ((Icc 1 N).filter P).card ≤
        2 * (K + 1) * (OddUnitCounting.oddUnitSources P M).card + N / 2 ^ (K + 1) :=
      htr.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hmono) _)
    exact_mod_cast h1
  have hMr : (M : ℝ) ≤ 8 * N := by exact_mod_cast hMN
  have hU : δ / 2 * N ≤
      2 * ((K : ℝ) + 1) * ((OddUnitCounting.oddUnitSources P M).card : ℝ) := by
    linarith
  have hδM := mul_le_mul_of_nonneg_left hMr hδ.le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- Odd units satisfying `P` up to `M` inject into the class of `b` modulo `3^j` up to
`2^(2·3^(j-1))·M`, by multiplication with a bounded power of two. -/
theorem card_oddUnitSources_le_classCount {P : ℕ → Prop} (hdouble : ∀ n, P (2 * n) ↔ P n)
    (j : ℕ) (hj : 1 ≤ j) (b : ℕ) (hb : ¬3 ∣ b) (M : ℕ) :
    (OddUnitCounting.oddUnitSources P M).card ≤
      classCount P (3 ^ j) b (2 ^ (2 * 3 ^ (j - 1)) * M) := by
  have key : ∀ u, ¬3 ∣ u → ∃ i, i < 2 * 3 ^ (j - 1) ∧ Nat.ModEq (3 ^ j) (2 ^ i * u) b :=
    fun u hu => UnitClassDensity.bounded_two_power_unit_multiple j u b hj hu hb
  choose! f hf using key
  unfold classCount
  apply Finset.card_le_card_of_injOn (fun u => 2 ^ f u * u)
  · intro u hu
    obtain ⟨g1, g2, g3, g4, g5⟩ := (OddUnitCounting.mem_oddUnitSources P M u).mp hu
    obtain ⟨hlt, hmod⟩ := hf u g4
    have hpos : 0 < 2 ^ f u := by positivity
    have hpow : 2 ^ f u ≤ 2 ^ (2 * 3 ^ (j - 1)) :=
      Nat.pow_le_pow_right (by norm_num) hlt.le
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hpos (by omega), Nat.mul_le_mul hpow g2⟩,
      hmod, (two_pow_mul_iff hdouble (f u) u).mpr g5⟩
  · intro x hx y hy hxy
    have hx' := (OddUnitCounting.mem_oddUnitSources P M x).mp hx
    have hy' := (OddUnitCounting.mem_oddUnitSources P M y).mp hy
    have hxy' : 2 ^ f x * x = 2 ^ f y * y := hxy
    exact UnitClassDensity.odd_core_eq_of_two_pow_mul_eq hx'.2.2.1 hy'.2.2.1 hxy'

/-- **Class transfer.** Positive lower density of an invariant predicate holds inside
every unit class modulo `3^j`, with constants uniform in the class. -/
theorem class_lower_density {P : ℕ → Prop} (hdouble : ∀ n, P (2 * n) ↔ P n)
    (hlift : ∀ u : ℕ, 0 < u → Odd u → 3 ∣ u → P u → P (4 * u + 1))
    {δ : ℝ} (hδ : 0 < δ) {N₀ : ℕ} (h : ∀ N ≥ N₀, δ ≤ positiveStartsFraction P N)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ b : ℕ, ¬3 ∣ b → ∀ N ≥ N₁,
      η * N ≤ (classCount P (3 ^ j) b N : ℝ) := by
  obtain ⟨δ₀, hδ₀, M₀, hsource⟩ := oddUnit_lower_density hdouble hlift hδ h
  have hD : 0 < 2 ^ (2 * 3 ^ (j - 1)) := by positivity
  have hDr : (0 : ℝ) < ((2 ^ (2 * 3 ^ (j - 1)) : ℕ) : ℝ) := by exact_mod_cast hD
  refine ⟨δ₀ / (2 * ((2 ^ (2 * 3 ^ (j - 1)) : ℕ) : ℝ)), div_pos hδ₀ (mul_pos two_pos hDr),
    2 ^ (2 * 3 ^ (j - 1)) * (M₀ + 1) + 2 ^ (2 * 3 ^ (j - 1)), ?_⟩
  intro b hb N hN
  exact UnitClassDensity.lower_bound_of_dilated_transport
    (fun M => (OddUnitCounting.oddUnitSources P M).card) (classCount P (3 ^ j) b)
    (2 ^ (2 * 3 ^ (j - 1))) M₀ δ₀ hD hδ₀ hsource
    (fun M => card_oddUnitSources_le_classCount hdouble j hj b hb M)
    (classCount_mono P (3 ^ j) b) N hN

theorem reachesOne_four_mul_add_one_iff {u : ℕ} (hu : Odd u) :
    ReachesOne (4 * u + 1) ↔ ReachesOne u := by
  have hne : ¬Even u := Nat.not_even_iff_odd.mpr hu
  have h3 := reachesOne_iff_iterate 3 (4 * u + 1)
  rw [OddUnitBridge.ordinary_three_four_mul_add_one u hne] at h3
  have h1 := reachesOne_iff_iterate 1 u
  rw [Function.iterate_one] at h1
  exact h3.symm.trans h1

/-- One start that does not reach one forces positive lower density of such starts in
every unit class modulo `3^j`. -/
theorem bad_class_lower_density {n₀ : ℕ} (hn₀ : 0 < n₀) (hbad : ¬ReachesOne n₀)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ b : ℕ, ¬3 ∣ b → ∀ N ≥ N₁,
      η * N ≤ (classCount (fun n => ¬ReachesOne n) (3 ^ j) b N : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ :=
    badStartFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn₀ hbad
  exact class_lower_density (P := fun n => ¬ReachesOne n)
    (fun n => not_congr (BasinOneMass.reachesOne_double_iff n))
    (fun u _ huodd _ hu hreach => hu ((reachesOne_four_mul_add_one_iff huodd).mp hreach))
    hδ h j hj

/-- Cofinal density-one convergence on one unit class modulo `3^j` implies the official
statement. -/
theorem collatz_of_sampled_class {j b : ℕ} (hj : 1 ≤ j) (hb : ¬3 ∣ b)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (classCount (fun n => ¬ReachesOne n) (3 ^ j) b N : ℝ) < ε * N)
    (n : ℕ) (hn : 0 < n) : ∃ i, collatzStep^[i] n = 1 := by
  by_contra hbad
  obtain ⟨η, hη, N₁, h⟩ := bad_class_lower_density hn hbad j hj
  obtain ⟨N, hN, hlt⟩ := hsmall η hη N₁
  exact absurd (h b hb N hN) (not_le.mpr hlt)

/-- The sampled-class criterion is an equivalence. -/
theorem sampled_class_iff_collatz {j b : ℕ} (hj : 1 ≤ j) (hb : ¬3 ∣ b) :
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (classCount (fun n => ¬ReachesOne n) (3 ^ j) b N : ℝ) < ε * N) ↔
    ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 := by
  constructor
  · exact collatz_of_sampled_class hj hb
  · intro hall ε hε N₀
    refine ⟨N₀ + 1, by omega, ?_⟩
    have h0 : classCount (fun n => ¬ReachesOne n) (3 ^ j) b (N₀ + 1) = 0 :=
      classCount_eq_zero_of_forall_not (P := fun n => ¬ReachesOne n)
        (fun n hn hP => hP (hall n hn))
    rw [h0]
    have hpos : (0 : ℝ) < ε * ((N₀ + 1 : ℕ) : ℝ) := by positivity
    simpa using hpos

end SampledClass
end CollatzConjecture
