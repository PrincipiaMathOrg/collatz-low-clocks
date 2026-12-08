import Collatz.Ledger.MazurPredecessorDensity
import Collatz.Community.Ledger.OddUnitDensityBridge

/-! # Unconditional lower bounds for the basin of one

Consequences of the verified Mazur predecessor-density theorem at the target `1`:
the starts reaching `1` have positive lower density among all positive integers, in
annuli `(N, L·N]` for a fixed ratio `L`, and among odd integers prime to three.
No numerical value of the density is asserted, and nothing here bounds the
complement from above.
-/

namespace CollatzConjecture
namespace BasinOneMass

open Finset

attribute [local instance] Classical.propDecidable

/-- The starts reaching one have positive lower density. -/
theorem basinOne_lower_density :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, δ ≤ basinOneFraction N :=
  positiveUnitPredecessorMass_fromMazur 1 Nat.one_pos (by norm_num)

theorem reachesOne_double_iff (n : ℕ) : ReachesOne (2 * n) ↔ ReachesOne n := by
  have h := reachesOne_iff_iterate 1 (2 * n)
  rw [Function.iterate_one, OddUnitBridge.ordinary_double] at h
  exact h.symm

theorem reachesOne_four_mul_add_one {u : ℕ} (hu : Odd u) (h : ReachesOne u) :
    ReachesOne (4 * u + 1) := by
  have hne : ¬Even u := Nat.not_even_iff_odd.mpr hu
  have h3 := reachesOne_iff_iterate 3 (4 * u + 1)
  rw [OddUnitBridge.ordinary_three_four_mul_add_one u hne] at h3
  have h1 := reachesOne_iff_iterate 1 u
  rw [Function.iterate_one] at h1
  exact h3.mp (h1.mpr h)

theorem card_basin_ge {δ : ℝ} {N : ℕ} (hN : 0 < N) (h : δ ≤ basinOneFraction N) :
    δ * N ≤ (((Icc 1 N).filter ReachesOne).card : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : basinOneFraction N = (((Icc 1 N).filter ReachesOne).card : ℝ) / N :=
    OddUnitBridge.positiveStartsFraction_eq_icc_count ReachesOne N
  rw [hf] at h
  exact (le_div_iff₀ hNr).mp h

/-- A fixed ratio `L` such that every annulus `(N, L·N]` with `N` large contains at
least `N` starts reaching one. -/
theorem basinOne_annulus_count :
    ∃ L : ℕ, 2 ≤ L ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      N ≤ ((Icc (N + 1) (L * N)).filter ReachesOne).card := by
  obtain ⟨δ, hδ, N₀, h⟩ := basinOne_lower_density
  refine ⟨⌈2 / δ⌉₊ + 2, by omega, max N₀ 1, fun N hN => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ⌈2 / δ⌉₊ + 2 := ⟨_, rfl⟩
  rw [← hL]
  have hNpos : 0 < N := by omega
  have hL2 : 2 ≤ L := by omega
  have hLN : N₀ ≤ L * N :=
    le_trans (by omega : N₀ ≤ N) (Nat.le_mul_of_pos_left N (by omega : 0 < L))
  have hLpos : 0 < L * N := Nat.mul_pos (by omega) hNpos
  have hcnt := card_basin_ge hLpos (h (L * N) hLN)
  have hLδ : 2 ≤ δ * L := by
    have h1 : 2 / δ ≤ ⌈2 / δ⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 / δ⌉₊ : ℕ) : ℝ) ≤ L := by
      rw [hL]
      push_cast
      linarith
    have h3 : 2 / δ ≤ L := h1.trans h2
    have h4 := (div_le_iff₀ hδ).mp h3
    linarith
  have h2N : (2 * N : ℝ) ≤ (((Icc 1 (L * N)).filter ReachesOne).card : ℝ) := by
    have e : δ * ((L * N : ℕ) : ℝ) = (δ * L) * N := by
      push_cast
      ring
    rw [e] at hcnt
    have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_right hLδ hNr]
  have h2N' : 2 * N ≤ ((Icc 1 (L * N)).filter ReachesOne).card := by exact_mod_cast h2N
  have hsub : (Icc 1 (L * N)).filter ReachesOne ⊆
      (Icc 1 N).filter ReachesOne ∪ (Icc (N + 1) (L * N)).filter ReachesOne := by
    intro n hn
    rw [mem_filter, mem_Icc] at hn
    rw [mem_union, mem_filter, mem_filter, mem_Icc, mem_Icc]
    by_cases hc : n ≤ N
    · exact Or.inl ⟨⟨hn.1.1, hc⟩, hn.2⟩
    · exact Or.inr ⟨⟨by omega, hn.1.2⟩, hn.2⟩
  have hc1 : ((Icc 1 N).filter ReachesOne).card ≤ N := by
    have h5 := Finset.card_filter_le (Icc 1 N) ReachesOne
    simpa using h5
  have h6 := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- The odd starts prime to three that reach one have positive lower density. -/
theorem oddUnit_basin_lower_density :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M₀ : ℕ, ∀ M ≥ M₀,
      δ * M ≤ ((OddUnitCounting.oddUnitSources ReachesOne M).card : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ := basinOne_lower_density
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
  have hcnt := card_basin_ge hNpos (h N (by omega))
  have htr := OddUnitCounting.source_count_le_unit_count ReachesOne reachesOne_double_iff
    (fun u _ huodd _ hu => reachesOne_four_mul_add_one huodd hu) (K + 1) N
  have hmono : (OddUnitCounting.oddUnitSources ReachesOne (4 * N + 1)).card ≤
      (OddUnitCounting.oddUnitSources ReachesOne M).card := by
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
  have hcast : (((Icc 1 N).filter ReachesOne).card : ℝ) ≤
      2 * ((K : ℝ) + 1) * ((OddUnitCounting.oddUnitSources ReachesOne M).card : ℝ) +
        ((N / 2 ^ (K + 1) : ℕ) : ℝ) := by
    have h1 : ((Icc 1 N).filter ReachesOne).card ≤
        2 * (K + 1) * (OddUnitCounting.oddUnitSources ReachesOne M).card +
          N / 2 ^ (K + 1) :=
      htr.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hmono) _)
    exact_mod_cast h1
  have hMr : (M : ℝ) ≤ 8 * N := by exact_mod_cast hMN
  have hU : δ / 2 * N ≤
      2 * ((K : ℝ) + 1) * ((OddUnitCounting.oddUnitSources ReachesOne M).card : ℝ) := by
    linarith
  have hδM := mul_le_mul_of_nonneg_left hMr hδ.le
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end BasinOneMass
end CollatzConjecture
