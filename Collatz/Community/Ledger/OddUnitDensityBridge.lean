import Collatz.Ledger.ShortcutRepresentatives

/-!
# Finite odd-unit counting and the exact no-divergence density criterion

All finite invariance and counting assumptions are explicit. The final criterion
uses the already verified Mazur predecessor-density port, while retaining the
actual odd-unit density estimate as an unproved premise.
-/

/-! # Odd-unit arithmetic for bounded-orbit density reductions -/

namespace CollatzConjecture.OddUnitBridge

open Function

/-- The ordinary three-step clock for the affine lift. -/
theorem ordinary_three_four_mul_add_one (n : ℕ) (hn : ¬Even n) :
    collatzStep^[3] (4 * n + 1) = collatzStep n := by
  have h4 : ¬Even (4 * n + 1) := by
    rw [Nat.even_iff]
    omega
  have h12 : Even (12 * n + 4) := by
    rw [Nat.even_iff]
    omega
  have h6 : Even (6 * n + 2) := by
    rw [Nat.even_iff]
    omega
  have h1 : collatzStep (4 * n + 1) = 12 * n + 4 := by
    rw [collatzStep, ite_eq_right h4]
    ring
  have h2 : collatzStep (12 * n + 4) = 6 * n + 2 := by
    rw [collatzStep, ite_eq_left h12]
    omega
  have h3 : collatzStep (6 * n + 2) = 3 * n + 1 := by
    rw [collatzStep, ite_eq_left h6]
    omega
  change collatzStep (collatzStep (collatzStep (4 * n + 1))) = collatzStep n
  rw [h1, h2, h3, collatzStep, ite_eq_right hn]

/-- The shortcut clock is also three steps, not two. -/
theorem shortcut_three_four_mul_add_one (n : ℕ) (hn : ¬Even n) :
    shortcutStep^[3] (4 * n + 1) = shortcutStep n := by
  have h4 : ¬Even (4 * n + 1) := by
    rw [Nat.even_iff]
    omega
  have h6 : Even (6 * n + 2) := by
    rw [Nat.even_iff]
    omega
  have h3even : Even (3 * n + 1) := by
    rw [Nat.even_iff] at hn ⊢
    omega
  have h1 : shortcutStep (4 * n + 1) = 6 * n + 2 := by
    rw [shortcutStep, ite_eq_right h4]
    omega
  have h2 : shortcutStep (6 * n + 2) = 3 * n + 1 := by
    rw [shortcutStep, ite_eq_left h6]
    omega
  have h3 : shortcutStep (3 * n + 1) = shortcutStep n := by
    simp [shortcutStep, h3even, hn]
  change shortcutStep (shortcutStep (shortcutStep (4 * n + 1))) = shortcutStep n
  rw [h1, h2, h3]

theorem hasBoundedOrbit_four_mul_add_one_iff (n : ℕ) (hn : ¬Even n) :
    HasBoundedOrbit (4 * n + 1) ↔ HasBoundedOrbit n := by
  apply hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := 3) (u := 1)
  simpa only [iterate_one] using shortcut_three_four_mul_add_one n hn

theorem hasUnboundedOrbit_four_mul_add_one_iff (n : ℕ) (hn : ¬Even n) :
    HasUnboundedOrbit (4 * n + 1) ↔ HasUnboundedOrbit n := by
  simp only [hasUnboundedOrbit_iff_not_hasBoundedOrbit,
    hasBoundedOrbit_four_mul_add_one_iff n hn]

/-- Keep a unit, and send a multiple of three to its affine lift. -/
def unitLift (n : ℕ) : ℕ :=
  if 3 ∣ n then 4 * n + 1 else n

theorem unitLift_pos (n : ℕ) (hn : 0 < n) : 0 < unitLift n := by
  unfold unitLift
  split_ifs <;> omega

theorem unitLift_le (n : ℕ) : unitLift n ≤ 4 * n + 1 := by
  unfold unitLift
  split_ifs <;> omega

theorem unitLift_odd (n : ℕ) (hn : ¬Even n) : ¬Even (unitLift n) := by
  unfold unitLift
  split_ifs with h
  · rw [Nat.even_iff]
    omega
  · exact hn

theorem unitLift_not_dvd_three (n : ℕ) : ¬3 ∣ unitLift n := by
  unfold unitLift
  split_ifs with h
  · rw [Nat.dvd_iff_mod_eq_zero] at h ⊢
    omega
  · exact h

theorem hasBoundedOrbit_unitLift_iff (n : ℕ) (hn : ¬Even n) :
    HasBoundedOrbit (unitLift n) ↔ HasBoundedOrbit n := by
  unfold unitLift
  split_ifs
  · exact hasBoundedOrbit_four_mul_add_one_iff n hn
  · rfl

theorem hasUnboundedOrbit_unitLift_iff (n : ℕ) (hn : ¬Even n) :
    HasUnboundedOrbit (unitLift n) ↔ HasUnboundedOrbit n := by
  simp only [hasUnboundedOrbit_iff_not_hasBoundedOrbit, hasBoundedOrbit_unitLift_iff n hn]

theorem unitLift_eq_or_four_mul_add_one_eq (n v : ℕ) (h : unitLift n = v) :
    n = v ∨ 4 * n + 1 = v := by
  unfold unitLift at h
  split_ifs at h with h3
  · exact Or.inr h
  · exact Or.inl h

/-- Doubling adds one ordinary even step. -/
theorem ordinary_double (n : ℕ) : collatzStep (2 * n) = n := by
  have he : Even (2 * n) := by
    rw [Nat.even_iff]
    omega
  rw [collatzStep, ite_eq_left he]
  omega

theorem hasBoundedOrbit_double_iff (n : ℕ) :
    HasBoundedOrbit (2 * n) ↔ HasBoundedOrbit n := by
  simpa only [iterate_one, ordinary_double] using
    (hasBoundedOrbit_iterate_iff (2 * n) 1).symm

theorem hasUnboundedOrbit_double_iff (n : ℕ) :
    HasUnboundedOrbit (2 * n) ↔ HasUnboundedOrbit n := by
  simp only [hasUnboundedOrbit_iff_not_hasBoundedOrbit, hasBoundedOrbit_double_iff n]

end CollatzConjecture.OddUnitBridge

namespace CollatzConjecture.OddUnitCounting

/-- A finite set has at most twice the target cardinality when its two ternary
branches embed by identity and the affine map, respectively. -/
theorem card_le_two_mul_of_branch_maps (s t : Finset ℕ)
    (hunit : ∀ u ∈ s, ¬3 ∣ u → u ∈ t)
    (hnonunit : ∀ u ∈ s, 3 ∣ u → 4 * u + 1 ∈ t) :
    s.card ≤ 2 * t.card := by
  have hbad : (s.filter fun u => 3 ∣ u).card ≤ t.card := by
    apply Finset.card_le_card_of_injOn (fun u => 4 * u + 1)
    · intro u hu
      obtain ⟨hus, hu₃⟩ := Finset.mem_filter.mp hu
      exact hnonunit u hus hu₃
    · intro u _ v _ huv
      change 4 * u + 1 = 4 * v + 1 at huv
      omega
  have hgood : (s.filter fun u => ¬3 ∣ u).card ≤ t.card := by
    apply Finset.card_le_card_of_injOn (fun u => u)
    · intro u hu
      obtain ⟨hus, hu₃⟩ := Finset.mem_filter.mp hu
      exact hunit u hus hu₃
    · intro u _ v _ huv
      exact huv
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (fun u => 3 ∣ u)
  omega

/-- Positive odd starts satisfying a specified predicate. -/
def oddSources (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun u => Odd u ∧ P u

/-- Positive odd starts prime to three satisfying the same predicate. -/
def oddUnitSources (P : ℕ → Prop) [DecidablePred P] (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter fun u => Odd u ∧ ¬3 ∣ u ∧ P u

theorem mem_oddSources (P : ℕ → Prop) [DecidablePred P] (N u : ℕ) :
    u ∈ oddSources P N ↔ 1 ≤ u ∧ u ≤ N ∧ Odd u ∧ P u := by
  simp [oddSources, and_assoc]

theorem mem_oddUnitSources (P : ℕ → Prop) [DecidablePred P] (M u : ℕ) :
    u ∈ oddUnitSources P M ↔ 1 ≤ u ∧ u ≤ M ∧ Odd u ∧ ¬3 ∣ u ∧ P u := by
  simp [oddUnitSources, and_assoc]

/-- All positive odd starts are counted, at cost at most two, by odd units up to
the affine enlargement. Preservation of the predicate is the only extra input. -/
theorem oddSources_card_le_two_mul_oddUnitSources
    (P : ℕ → Prop) [DecidablePred P] (N : ℕ)
    (hpreserve : ∀ u : ℕ, 0 < u → Odd u → 3 ∣ u → P u → P (4 * u + 1)) :
    (oddSources P N).card ≤ 2 * (oddUnitSources P (4 * N + 1)).card := by
  apply card_le_two_mul_of_branch_maps
  · intro u hu hu₃
    obtain ⟨hu₀, huN, huodd, huP⟩ := (mem_oddSources P N u).mp hu
    apply (mem_oddUnitSources P (4 * N + 1) u).mpr
    exact ⟨hu₀, by omega, huodd, hu₃, huP⟩
  · intro u hu hu₃
    obtain ⟨hu₀, huN, huodd, huP⟩ := (mem_oddSources P N u).mp hu
    apply (mem_oddUnitSources P (4 * N + 1) (4 * u + 1)).mpr
    refine ⟨by omega, by omega, ?_, ?_, hpreserve u (by omega) huodd hu₃ huP⟩
    · rw [Nat.odd_iff]
      omega
    · intro hdiv
      have hmod := Nat.mod_eq_zero_of_dvd hu₃
      have hmod' := Nat.mod_eq_zero_of_dvd hdiv
      omega

end CollatzConjecture.OddUnitCounting

namespace CollatzConjecture.OddUnitCounting

open Finset

theorem even_source_card (P : ℕ → Prop) [DecidablePred P] (hdouble : ∀ n, P (2 * n) ↔ P n) (N : ℕ) :
    ((Icc 1 N).filter fun n => Even n ∧ P n).card =
      ((Icc 1 (N / 2)).filter P).card := by
  classical
  symm
  apply Finset.card_bij (fun a _ => 2 * a)
  · intro a ha
    obtain ⟨ha, hpa⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact ⟨⟨a, by omega⟩, (hdouble a).2 hpa⟩
  · intro a _ b _ hab
    omega
  · intro b hb
    obtain ⟨hb, hbe, hpb⟩ := Finset.mem_filter.mp hb
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp hb
    have hbmod := Nat.even_iff.mp hbe
    have heq : 2 * (b / 2) = b := by omega
    refine ⟨b / 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, heq⟩
    exact (hdouble (b / 2)).1 (by simpa only [heq] using hpb)

theorem source_count_split (P : ℕ → Prop) [DecidablePred P] (hdouble : ∀ n, P (2 * n) ↔ P n) (N : ℕ) :
    ((Icc 1 N).filter P).card =
      ((Icc 1 N).filter fun n => ¬Even n ∧ P n).card +
        ((Icc 1 (N / 2)).filter P).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Icc 1 N).filter P) (fun n => Even n)
  have hs :
      ((Icc 1 N).filter fun n => Even n ∧ P n).card +
        ((Icc 1 N).filter fun n => ¬Even n ∧ P n).card =
      ((Icc 1 N).filter P).card := by
    simpa only [Finset.filter_filter, and_comm] using hsplit
  rw [even_source_card P hdouble N] at hs
  omega

theorem source_count_dyadic_bound (P : ℕ → Prop) [DecidablePred P]
    (hdouble : ∀ n, P (2 * n) ↔ P n) (K N : ℕ) :
    ((Icc 1 N).filter P).card ≤
      K * ((Icc 1 N).filter fun n => ¬Even n ∧ P n).card + N / 2 ^ K := by
  classical
  induction K generalizing N with
  | zero =>
    have hcard := Finset.card_le_card (Finset.filter_subset (s := Icc 1 N) (p := P))
    simpa using hcard
  | succ K ih =>
    have hoddmono :
        ((Icc 1 (N / 2)).filter fun n => ¬Even n ∧ P n).card ≤
          ((Icc 1 N).filter fun n => ¬Even n ∧ P n).card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨hn, hnp⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn₁, by omega⟩, hnp⟩
    have hpow : (N / 2) / 2 ^ K = N / 2 ^ (K + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
      congr 1
      ring
    rw [source_count_split P hdouble N]
    calc
      _ ≤ ((Icc 1 N).filter fun n => ¬Even n ∧ P n).card +
          (K * ((Icc 1 (N / 2)).filter fun n => ¬Even n ∧ P n).card +
            (N / 2) / 2 ^ K) := Nat.add_le_add_left (ih (N / 2)) _
      _ ≤ ((Icc 1 N).filter fun n => ¬Even n ∧ P n).card +
          (K * ((Icc 1 N).filter fun n => ¬Even n ∧ P n).card +
            N / 2 ^ (K + 1)) := by
        rw [hpow]
        exact Nat.add_le_add_left
          (Nat.add_le_add_right (Nat.mul_le_mul_left K hoddmono) _) _
      _ = _ := by ring

end CollatzConjecture.OddUnitCounting

namespace CollatzConjecture.OddUnitCounting

/-- The finite dyadic/unit count transfer preserves sublinear growth. -/
theorem small_all_counts_of_small_unit_counts
    (C U : ℕ → ℕ)
    (htransfer : ∀ K N : ℕ, C N ≤ 2 * K * U (4 * N + 1) + N / 2 ^ K)
    (hsmall : ∀ ε : ℝ, 0 < ε →
      ∃ M : ℕ, ∀ N ≥ M, (U N : ℝ) ≤ ε * N) :
    ∀ ε : ℝ, 0 < ε →
      ∃ M : ℕ, ∀ N ≥ M, (C N : ℝ) ≤ ε * N := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity : 0 < 2 / ε) hK
  have hpow : 2 / ε < (2 : ℝ) ^ K := by
    have hkp : (K : ℝ) < (2 : ℝ) ^ K := by
      exact_mod_cast (Nat.lt_two_pow_self : K < 2 ^ K)
    exact hK.trans hkp
  have hεpow : 2 < (2 : ℝ) ^ K * ε := (div_lt_iff₀ hε).mp hpow
  have htail : 1 / (2 : ℝ) ^ K < ε / 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ K)).mpr
    nlinarith only [hεpow]
  let β : ℝ := ε / (20 * K)
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨M₀, hM⟩ := hsmall β hβ
  refine ⟨max M₀ 1, ?_⟩
  intro N hN
  have hNnat : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNnat
  have hunit : (U (4 * N + 1) : ℝ) ≤ β * ((4 * N + 1 : ℕ) : ℝ) :=
    hM _ (by omega)
  have hcut : ((4 * N + 1 : ℕ) : ℝ) ≤ 5 * (N : ℝ) := by
    exact_mod_cast (by omega : 4 * N + 1 ≤ 5 * N)
  have hscaled : (U (4 * N + 1) : ℝ) ≤ β * (5 * (N : ℝ)) :=
    hunit.trans (mul_le_mul_of_nonneg_left hcut hβ.le)
  have hhead : (2 : ℝ) * K * U (4 * N + 1) ≤ (ε / 2) * N := by
    have h := mul_le_mul_of_nonneg_left hscaled (by positivity : 0 ≤ (2 : ℝ) * K)
    have heq : (2 : ℝ) * K * (β * (5 * N)) = (ε / 2) * N := by
      dsimp [β]
      field_simp
      ring
    rwa [heq] at h
  have hfloor : ((N / 2 ^ K : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ K := by
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ K)).mpr
    exact_mod_cast Nat.div_mul_le_self N (2 ^ K)
  have hrest : ((N / 2 ^ K : ℕ) : ℝ) ≤ (ε / 2) * N := by
    apply hfloor.trans
    calc
      (N : ℝ) / (2 : ℝ) ^ K = (1 / (2 : ℝ) ^ K) * N := by ring
      _ ≤ (ε / 2) * N := mul_le_mul_of_nonneg_right htail.le hNpos.le
  have hcount : (C N : ℝ) ≤
      (2 : ℝ) * K * U (4 * N + 1) + ((N / 2 ^ K : ℕ) : ℝ) := by
    exact_mod_cast htransfer K N
  linarith only [hhead, hrest, hcount]

end CollatzConjecture.OddUnitCounting

/-!
Requires the accepted OddUnitArithmetic, OddUnitCounting and DyadicSourceCounting
declarations. This body is concatenated with them for the shared Lean check.
-/

namespace CollatzConjecture.OddUnitCounting

open Finset

/-- All positive sources reduce to odd units with an arbitrary dyadic tail cutoff. -/
theorem source_count_le_unit_count (P : ℕ → Prop) [DecidablePred P]
    (hdouble : ∀ n, P (2 * n) ↔ P n)
    (hpreserve : ∀ u : ℕ, 0 < u → Odd u → 3 ∣ u → P u → P (4 * u + 1))
    (K N : ℕ) :
    ((Icc 1 N).filter P).card ≤
      2 * K * (oddUnitSources P (4 * N + 1)).card + N / 2 ^ K := by
  have hraw : ((Icc 1 N).filter fun n => ¬Even n ∧ P n) = oddSources P N := by
    simp only [oddSources, Nat.not_even_iff_odd]
  have hodd :
      ((Icc 1 N).filter fun n => ¬Even n ∧ P n).card ≤
        2 * (oddUnitSources P (4 * N + 1)).card := by
    rw [hraw]
    exact oddSources_card_le_two_mul_oddUnitSources P N hpreserve
  calc
    _ ≤ K * ((Icc 1 N).filter fun n => ¬Even n ∧ P n).card + N / 2 ^ K :=
      source_count_dyadic_bound P hdouble K N
    _ ≤ K * (2 * (oddUnitSources P (4 * N + 1)).card) + N / 2 ^ K :=
      Nat.add_le_add_right (Nat.mul_le_mul_left K hodd) _
    _ = _ := by ring

/-- The finite transfer for actual unbounded ordinary Collatz orbits. -/
theorem unbounded_source_count_le_unit_count [DecidablePred HasUnboundedOrbit] (K N : ℕ) :
    ((Icc 1 N).filter HasUnboundedOrbit).card ≤
      2 * K * (oddUnitSources HasUnboundedOrbit (4 * N + 1)).card + N / 2 ^ K := by
  apply source_count_le_unit_count HasUnboundedOrbit
    OddUnitBridge.hasUnboundedOrbit_double_iff
  intro u _ huodd _ hu
  have hnoteven : ¬Even u := by
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at huodd
    omega
  exact (OddUnitBridge.hasUnboundedOrbit_four_mul_add_one_iff u hnoteven).2 hu

end CollatzConjecture.OddUnitCounting

/-! # Inclusive finite counts and a no-divergence criterion -/

namespace CollatzConjecture.OddUnitBridge

attribute [local instance] Classical.propDecidable

theorem icc_filter_card_eq_range (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ((Finset.Icc 1 N).filter P).card =
      ((Finset.range N).filter (fun j => P (j + 1))).card := by
  symm
  refine Finset.card_bij (fun j _ => j + 1) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hjN, hjP⟩ := Finset.mem_filter.mp hj
    have hjlt := Finset.mem_range.mp hjN
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hjP⟩
  · intro a ha b hb hab
    omega
  · intro a ha
    obtain ⟨haN, haP⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp haN
    refine ⟨a - 1, ?_, by omega⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    simpa only [Nat.sub_add_cancel ha1] using haP

theorem positiveStartsFraction_eq_icc_count (P : ℕ → Prop) (N : ℕ) :
    positiveStartsFraction P N = (((Finset.Icc 1 N).filter P).card : ℝ) / N := by
  simpa only [positiveStartsFraction] using
    congrArg (fun c : ℕ => (c : ℝ) / N) (icc_filter_card_eq_range P N).symm

/-- Sublinear inclusive unbounded-orbit counts exclude divergence under explicit
positive predecessor mass. -/
theorem noDivergentOrbit_of_small_unbounded_counts (hpred : PositiveUnitPredecessorMass)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M,
      (((Finset.Icc 1 N).filter HasUnboundedOrbit).card : ℝ) ≤ ε * N) :
    NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hnb
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hnb
  obtain ⟨δ, hδ, N₀, hmass⟩ :=
    unboundedOrbitFraction_eventually_lower_bound hpred hn hu
  obtain ⟨M, hsmallM⟩ := hsmall (δ / 2) (by positivity)
  let N := max (max N₀ M) 1
  have hN : 0 < N := by dsimp [N]; omega
  have hN₀ : N₀ ≤ N := by dsimp [N]; omega
  have hNM : M ≤ N := by dsimp [N]; omega
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hlow : δ ≤ unboundedOrbitFraction N := hmass N hN₀
  have hupper : unboundedOrbitFraction N ≤ δ / 2 := by
    change positiveStartsFraction HasUnboundedOrbit N ≤ δ / 2
    rw [positiveStartsFraction_eq_icc_count]
    exact (div_le_iff₀ hNreal).2 (hsmallM N hNM)
  linarith

/-- The already verified Mazur theorem discharges the predecessor-mass premise. -/
theorem noDivergentOrbit_of_small_unbounded_counts_fromMazur
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M,
      (((Finset.Icc 1 N).filter HasUnboundedOrbit).card : ℝ) ≤ ε * N) :
    NoDivergentOrbit :=
  noDivergentOrbit_of_small_unbounded_counts positiveUnitPredecessorMass_fromMazur hsmall

end CollatzConjecture.OddUnitBridge

namespace CollatzConjecture.OddUnitBridge

attribute [local instance] Classical.propDecidable

/-- Unbounded positive odd starts prime to three, counted against the source cutoff. -/
noncomputable def unboundedOddUnitCount (N : ℕ) : ℕ := by
  classical
  exact (OddUnitCounting.oddUnitSources HasUnboundedOrbit N).card

/-- The finite transfer carries sublinear odd-unit counts to all-start counts. -/
theorem small_unbounded_counts_of_small_oddUnit_counts
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M,
      (unboundedOddUnitCount N : ℝ) ≤ ε * N) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M,
      (((Finset.Icc 1 N).filter HasUnboundedOrbit).card : ℝ) ≤ ε * N := by
  classical
  exact OddUnitCounting.small_all_counts_of_small_unit_counts
    (fun N => ((Finset.Icc 1 N).filter HasUnboundedOrbit).card)
    unboundedOddUnitCount
    (fun K N => by
      simpa only [unboundedOddUnitCount] using
        OddUnitCounting.unbounded_source_count_le_unit_count K N)
    hsmall

/-- Odd-unit density control suffices under the explicit predecessor-mass premise. -/
theorem noDivergentOrbit_of_small_oddUnit_counts (hpred : PositiveUnitPredecessorMass)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M,
      (unboundedOddUnitCount N : ℝ) ≤ ε * N) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_small_unbounded_counts hpred
  exact small_unbounded_counts_of_small_oddUnit_counts hsmall

/-- The existing verified Mazur port discharges the predecessor-mass premise. -/
theorem noDivergentOrbit_of_small_oddUnit_counts_fromMazur
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M,
      (unboundedOddUnitCount N : ℝ) ≤ ε * N) :
    NoDivergentOrbit :=
  noDivergentOrbit_of_small_oddUnit_counts positiveUnitPredecessorMass_fromMazur hsmall

theorem unboundedOddUnitCount_eq_zero_of_noDivergentOrbit
    (h : NoDivergentOrbit) (N : ℕ) : unboundedOddUnitCount N = 0 := by
  classical
  unfold unboundedOddUnitCount
  apply Finset.card_eq_zero.mpr
  ext n
  constructor
  · intro hn
    obtain ⟨hn₀, _, _, _, hu⟩ :=
      (OddUnitCounting.mem_oddUnitSources HasUnboundedOrbit N n).mp hn
    exact False.elim (((hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mp hu) (h n (by omega)))
  · simp

/-- Exact no-divergence criterion, retaining the unproved density target explicitly. -/
theorem noDivergentOrbit_iff_small_oddUnit_counts_fromMazur :
    NoDivergentOrbit ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M,
        (unboundedOddUnitCount N : ℝ) ≤ ε * N := by
  constructor
  · intro h ε hε
    refine ⟨0, fun N _ => ?_⟩
    rw [unboundedOddUnitCount_eq_zero_of_noDivergentOrbit h N]
    positivity
  · exact noDivergentOrbit_of_small_oddUnit_counts_fromMazur

end CollatzConjecture.OddUnitBridge
