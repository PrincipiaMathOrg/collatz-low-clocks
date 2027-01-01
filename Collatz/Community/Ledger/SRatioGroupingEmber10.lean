import Mathlib

open scoped Classical

namespace CollatzConjecture.SRatioGroupingEmber10

/-- Sum of the first `k` gaps of a word `g`. -/
def partialSum (g : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, g i

theorem partialSum_zero (g : ℕ → ℕ) : partialSum g 0 = 0 := by
  simp [partialSum]

theorem partialSum_succ (g : ℕ → ℕ) (k : ℕ) :
    partialSum g (k + 1) = partialSum g k + g k := by
  simp only [partialSum, Finset.sum_range_succ]

theorem le_partialSum_of_mem {g : ℕ → ℕ} {L i : ℕ} (hi : i < L) :
    g i ≤ partialSum g L :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (g j)) (Finset.mem_range.mpr hi)

/-- Add `u` to the first gap. -/
def addFirst (u : ℕ) (g : ℕ → ℕ) : ℕ → ℕ := Function.update g 0 (g 0 + u)

/-- Subtract `u` from the first gap. -/
def subFirst (u : ℕ) (g : ℕ → ℕ) : ℕ → ℕ := Function.update g 0 (g 0 - u)

theorem partialSum_addFirst_succ (u : ℕ) (g : ℕ → ℕ) (k : ℕ) :
    partialSum (addFirst u g) (k + 1) = partialSum g (k + 1) + u := by
  induction k with
  | zero =>
    rw [partialSum_succ, partialSum_zero, partialSum_succ, partialSum_zero,
      zero_add, zero_add]
    simp [addFirst, Function.update_self]
  | succ k ih =>
    rw [partialSum_succ (addFirst u g) (k + 1), partialSum_succ g (k + 1), ih]
    have hne : (k + 1) ≠ 0 := by omega
    have h1 : addFirst u g (k + 1) = g (k + 1) := by
      show Function.update g 0 (g 0 + u) (k + 1) = g (k + 1)
      rw [Function.update_apply, if_neg hne]
    rw [h1]
    omega

theorem partialSum_addFirst_of_pos {u : ℕ} {g : ℕ → ℕ} {k : ℕ} (hk : 0 < k) :
    partialSum (addFirst u g) k = partialSum g k + u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [partialSum_addFirst_succ]

theorem partialSum_subFirst_succ_add (u : ℕ) (g : ℕ → ℕ) (k : ℕ) (hu : u ≤ g 0) :
    partialSum (subFirst u g) (k + 1) + u = partialSum g (k + 1) := by
  induction k with
  | zero =>
    rw [partialSum_succ, partialSum_zero, partialSum_succ, partialSum_zero,
      zero_add, zero_add]
    simp only [subFirst, Function.update_self]
    omega
  | succ k ih =>
    rw [partialSum_succ (subFirst u g) (k + 1), partialSum_succ g (k + 1)]
    have hne : (k + 1) ≠ 0 := by omega
    have h1 : subFirst u g (k + 1) = g (k + 1) := by
      show Function.update g 0 (g 0 - u) (k + 1) = g (k + 1)
      rw [Function.update_apply, if_neg hne]
    rw [h1]
    omega

theorem partialSum_subFirst_add_of_pos {u : ℕ} {g : ℕ → ℕ} {k : ℕ}
    (hk : 0 < k) (hu : u ≤ g 0) :
    partialSum (subFirst u g) k + u = partialSum g k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact partialSum_subFirst_succ_add u g k hu

theorem addFirst_injective (u : ℕ) : Function.Injective (addFirst u) := by
  intro g1 g2 h
  funext i
  by_cases hi : i = 0
  · subst hi
    have h0 : addFirst u g1 0 = addFirst u g2 0 := by rw [h]
    simp [addFirst, Function.update_self] at h0
    omega
  · have h1 : addFirst u g1 i = addFirst u g2 i := by rw [h]
    simp [addFirst, Function.update_apply, hi] at h1
    exact h1

theorem addFirst_subFirst {u : ℕ} {g : ℕ → ℕ} (hu : u ≤ g 0) :
    addFirst u (subFirst u g) = g := by
  funext i
  by_cases hi : i = 0
  · subst hi
    simp only [addFirst, subFirst, Function.update_self]
    omega
  · simp [addFirst, subFirst, Function.update_apply, hi]

/-- Barrier condition on suffix partial sums, with thresholds `B k`. -/
abbrev barrierOK (B : ℕ → ℕ) (g : ℕ → ℕ) (L T : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 1 (L - 1), B k < T + partialSum g k

/-- Extend a finite word on `Fin L` by zero outside `range L`. -/
def wordOf (L : ℕ) (g : Fin L → ℕ) : ℕ → ℕ :=
  fun n => if h : n < L then g ⟨n, h⟩ else 0

/-- Suffixes of length `L` over gaps bounded by `j`: total `j - T` and barrier. -/
noncomputable def suffixes (B : ℕ → ℕ) (L T j : ℕ) : Finset (ℕ → ℕ) :=
  ((Fintype.piFinset (fun _ : Fin L => Finset.range (j + 1))).image (wordOf L)).filter
    (fun g => partialSum g L = j - T
      ∧ ∀ k ∈ Finset.Icc 1 (L - 1), B k < T + partialSum g k)

theorem mem_suffixes {B : ℕ → ℕ} {L T j : ℕ} {g : ℕ → ℕ} :
    g ∈ suffixes B L T j ↔
      (∀ i < L, g i ≤ j) ∧ (∀ n, L ≤ n → g n = 0)
        ∧ partialSum g L = j - T ∧ barrierOK B g L T := by
  constructor
  · intro hg
    simp only [suffixes, Finset.mem_filter] at hg
    obtain ⟨hgimg, htot, hbar⟩ := hg
    rw [Finset.mem_image] at hgimg
    obtain ⟨g₀, hg₀, rfl⟩ := hgimg
    refine ⟨?_, ?_, htot, hbar⟩
    · intro i hi
      have hmem := (Fintype.mem_piFinset.mp hg₀) ⟨i, hi⟩
      rw [Finset.mem_range] at hmem
      have hwi : wordOf L g₀ i = g₀ ⟨i, hi⟩ := dif_pos hi
      rw [hwi]
      omega
    · intro n hn
      have hnL : ¬ n < L := by omega
      exact dif_neg hnL
  · rintro ⟨hbd, hvan, htot, hbar⟩
    simp only [suffixes, Finset.mem_filter]
    refine ⟨?_, htot, hbar⟩
    rw [Finset.mem_image]
    refine ⟨fun i : Fin L => g i.val, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have hi2 := hbd i.val i.2
      omega
    · funext n
      by_cases hn : n < L
      · show (if h : n < L then g n else 0) = g n
        rw [dif_pos hn]
      · have hnL : L ≤ n := by omega
        show (if h : n < L then g n else 0) = g n
        rw [dif_neg hn]
        exact (hvan n hnL).symm

/-- First-gap bijection: `S(T+u)` counts suffixes in `S(T)` with first gap `≥ u`. -/
theorem suffixes_shift_card {B : ℕ → ℕ} {L T u j : ℕ}
    (hL : 1 ≤ L) (hTu : T + u ≤ j) :
    (suffixes B L (T + u) j).card =
      ((suffixes B L T j).filter (fun g => u ≤ g 0)).card := by
  apply Finset.card_bij (fun g _ => addFirst u g)
  · -- maps
    intro g hg
    rw [mem_suffixes] at hg
    obtain ⟨hbd, hvan, htot, hbar⟩ := hg
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [mem_suffixes]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          simp only [addFirst, Function.update_self]
          have h0le : g 0 ≤ partialSum g L :=
            le_partialSum_of_mem (show 0 < L by omega)
          omega
        · have h1 : addFirst u g i = g i := by
            show Function.update g 0 (g 0 + u) i = g i
            rw [Function.update_apply, if_neg hi0]
          rw [h1]
          exact hbd i hi
      · intro n hn
        have hn0 : n ≠ 0 := by omega
        have hv := hvan n hn
        show Function.update g 0 (g 0 + u) n = 0
        rw [Function.update_apply, if_neg hn0]
        exact hv
      · rw [partialSum_addFirst_of_pos (show 0 < L by omega), htot]
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hkpos : 0 < k := by omega
        have hbk := hbar k (by rw [Finset.mem_Icc]; omega)
        rw [partialSum_addFirst_of_pos hkpos]
        omega
    · simp only [addFirst, Function.update_self]
      omega
  · -- inj
    intro g1 _ g2 _ h
    exact addFirst_injective u h
  · -- surj
    intro g' hg'
    rw [Finset.mem_filter] at hg'
    obtain ⟨hg'mem, hu⟩ := hg'
    rw [mem_suffixes] at hg'mem
    obtain ⟨hbd, hvan, htot, hbar⟩ := hg'mem
    refine ⟨subFirst u g', ?_, addFirst_subFirst hu⟩
    rw [mem_suffixes]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        simp only [subFirst, Function.update_self]
        have h0 := hbd 0 hi
        omega
      · have h1 : subFirst u g' i = g' i := by
          show Function.update g' 0 (g' 0 - u) i = g' i
          rw [Function.update_apply, if_neg hi0]
        rw [h1]
        exact hbd i hi
    · intro n hn
      have hn0 : n ≠ 0 := by omega
      have hv := hvan n hn
      show Function.update g' 0 (g' 0 - u) n = 0
      rw [Function.update_apply, if_neg hn0]
      exact hv
    · have hsum := partialSum_subFirst_add_of_pos (show 0 < L by omega) hu
      rw [htot] at hsum
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hkpos : 0 < k := by omega
      have hbk := hbar k (by rw [Finset.mem_Icc]; omega)
      have hsum := partialSum_subFirst_add_of_pos hkpos hu
      omega

/-- Corrected grouping start: `1` iff `2β + δ - g* ≥ 0`, else `0`. -/
def u0Of (a : ℤ) : ℕ := if 0 ≤ a then 1 else 0

theorem u0Of_eq_one_iff (b δ g : ℤ) :
    u0Of (2 * b + δ - g) = 1 ↔ 0 ≤ 2 * b + δ - g := by
  by_cases h : 0 ≤ 2 * b + δ - g <;> simp [u0Of, h]

/-- Corrected `N` grouping: shift the `T`-sum down by `gstar`. -/
theorem grouping_corrected_N (S : ℕ → ℕ) (gstar u0 M : ℕ) :
    ∑ T ∈ Finset.Icc (gstar + u0) (gstar + M), (T - gstar + 1) * S T
      = ∑ u ∈ Finset.Icc u0 M, (u + 1) * S (gstar + u) := by
  refine Finset.sum_bij (fun T _ => T - gstar) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_Icc] at hT
    show T - gstar ∈ Finset.Icc u0 M
    rw [Finset.mem_Icc]
    omega
  · intro T1 hT1 T2 hT2 h
    have h' : T1 - gstar = T2 - gstar := h
    rw [Finset.mem_Icc] at hT1 hT2
    omega
  · intro u hu
    rw [Finset.mem_Icc] at hu
    refine ⟨gstar + u, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      omega
    · show gstar + u - gstar = u
      omega
  · intro T hT
    rw [Finset.mem_Icc] at hT
    have hTg : gstar + (T - gstar) = T := by omega
    show (T - gstar + 1) * S T = (T - gstar + 1) * S (gstar + (T - gstar))
    rw [hTg]

/-- Corrected `U` grouping over even offsets. -/
theorem grouping_corrected_U (S : ℕ → ℕ) (gstar u0 M : ℕ) :
    ∑ T ∈ (Finset.Icc (gstar + u0) (gstar + M)).filter (fun T => Even (T - gstar)), S T
      = ∑ u ∈ (Finset.Icc u0 M).filter Even, S (gstar + u) := by
  refine Finset.sum_bij (fun T _ => T - gstar) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_Icc] at hT
    obtain ⟨⟨hlo, hhi⟩, hev⟩ := hT
    show T - gstar ∈ (Finset.Icc u0 M).filter Even
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hev⟩
  · intro T1 hT1 T2 hT2 h
    have h' : T1 - gstar = T2 - gstar := h
    rw [Finset.mem_filter, Finset.mem_Icc] at hT1 hT2
    obtain ⟨⟨hlo1, _⟩, _⟩ := hT1
    obtain ⟨⟨hlo2, _⟩, _⟩ := hT2
    omega
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    obtain ⟨⟨hlo, hhi⟩, hev⟩ := hu
    refine ⟨gstar + u, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show gstar + u - gstar = u by omega]
      exact hev
    · show gstar + u - gstar = u
      omega
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_Icc] at hT
    obtain ⟨⟨hlo, _⟩, _⟩ := hT
    have hTg : gstar + (T - gstar) = T := by omega
    show S T = S (gstar + (T - gstar))
    rw [hTg]

theorem grouping_ratio_N (S : ℕ → ℕ) (gstar u0 M : ℕ) :
    ((∑ T ∈ Finset.Icc (gstar + u0) (gstar + M), (T - gstar + 1) * S T : ℕ) : ℚ)
        / (S gstar : ℚ)
      = ((∑ u ∈ Finset.Icc u0 M, (u + 1) * S (gstar + u) : ℕ) : ℚ) / (S gstar : ℚ) := by
  rw [grouping_corrected_N]

theorem grouping_ratio_U (S : ℕ → ℕ) (gstar u0 M : ℕ) :
    ((∑ T ∈ (Finset.Icc (gstar + u0) (gstar + M)).filter (fun T => Even (T - gstar)), S T : ℕ) : ℚ)
        / (S gstar : ℚ)
      = ((∑ u ∈ (Finset.Icc u0 M).filter Even, S (gstar + u) : ℕ) : ℚ) / (S gstar : ℚ) := by
  rw [grouping_corrected_U]

/-- Abstract countermodel sequence: `r₁ = 1`, `r_{2k} = r_{2k+1} = (4/3)(k+1)4^{-k}`. -/
def counterSeq (n : ℕ) : ℚ :=
  if n ≤ 1 then 1
  else (4 / 3) * (((n / 2 + 1 : ℕ)) : ℚ) / (4 : ℚ) ^ (n / 2)

theorem counterSeq_one : counterSeq 1 = 1 := by norm_num [counterSeq]

theorem counterSeq_two : counterSeq 2 = 2 / 3 := by norm_num [counterSeq]

theorem counterSeq_even (k : ℕ) :
    counterSeq (2 * (k + 1)) = (4 / 3) * (((k + 2 : ℕ)) : ℚ) / (4 : ℚ) ^ (k + 1) := by
  have h1 : ¬ (2 * (k + 1) ≤ 1) := by omega
  have h2 : (2 * (k + 1)) / 2 = k + 1 := by omega
  unfold counterSeq
  rw [if_neg h1, h2, show k + 1 + 1 = k + 2 by omega]

theorem counterSeq_odd (k : ℕ) :
    counterSeq (2 * (k + 1) + 1) = (4 / 3) * (((k + 2 : ℕ)) : ℚ) / (4 : ℚ) ^ (k + 1) := by
  have h1 : ¬ (2 * (k + 1) + 1 ≤ 1) := by omega
  have h2 : (2 * (k + 1) + 1) / 2 = k + 1 := by omega
  unfold counterSeq
  rw [if_neg h1, h2, show k + 1 + 1 = k + 2 by omega]

theorem counterSeq_cap (u : ℕ) (hu : 1 ≤ u) :
    counterSeq u ≤ (4 / 3) * (((u + 1 : ℕ)) : ℚ) / (2 : ℚ) ^ u := by
  rcases (by omega : u = 1 ∨ 2 ≤ u) with rfl | hu2
  · rw [counterSeq_one]
    norm_num
  · have h24 : ∀ k : ℕ, (4 : ℚ) ^ (k + 1) = (2 : ℚ) ^ (2 * (k + 1)) := by
      intro k
      rw [pow_mul]
      norm_num
    rcases Nat.even_or_odd u with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- even: u = m + m, m ≥ 1
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show (k + 1) + (k + 1) = 2 * (k + 1) by omega, counterSeq_even, h24]
      have hCpos : (0 : ℚ) < (2 : ℚ) ^ (2 * (k + 1)) := by positivity
      have hc : (2 : ℚ) ^ (2 * (k + 1)) ≠ 0 := ne_of_gt hCpos
      rw [div_le_iff₀ hCpos, div_mul_cancel₀ _ hc]
      have hcast : (((k + 2 : ℕ)) : ℚ) ≤ (((2 * (k + 1) + 1 : ℕ)) : ℚ) := by
        exact_mod_cast (by omega : k + 2 ≤ 2 * (k + 1) + 1)
      exact mul_le_mul_of_nonneg_left hcast (by norm_num)
    · -- odd: u = 2 * m + 1, m ≥ 1
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [counterSeq_odd, h24, pow_succ]
      have hnum : (((2 * (k + 1) + 1 + 1 : ℕ)) : ℚ) = 2 * (((k + 2 : ℕ)) : ℚ) := by
        push_cast
        ring
      have hc : (2 : ℚ) ^ (2 * (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hc' : (2 : ℚ) ^ (2 * (k + 1)) * 2 ≠ 0 := mul_ne_zero hc (by norm_num)
      have heq : (4 / 3 : ℚ) * (((2 * (k + 1) + 1 + 1 : ℕ)) : ℚ)
            / ((2 : ℚ) ^ (2 * (k + 1)) * 2)
          = (4 / 3 : ℚ) * (((k + 2 : ℕ)) : ℚ) / (2 : ℚ) ^ (2 * (k + 1)) := by
        rw [div_eq_div_iff hc' hc, hnum]
        ring
      rw [heq]

theorem counterSeq_succ_le (u : ℕ) (hu : 1 ≤ u) :
    counterSeq (u + 1) ≤ counterSeq u := by
  rcases (by omega : u = 1 ∨ 2 ≤ u) with rfl | hu2
  · rw [counterSeq_two, counterSeq_one]
    norm_num
  · rcases Nat.even_or_odd u with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- even: u = m + m = 2 * (k + 1); succ is odd partner, equal values
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show (k + 1) + (k + 1) = 2 * (k + 1) by omega, counterSeq_odd, counterSeq_even]
    · -- odd: u = 2 * (k + 1) + 1; succ drops
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show 2 * (k + 1) + 1 + 1 = 2 * (k + 1 + 1) by omega,
        counterSeq_even (k + 1), counterSeq_odd k]
      have hCpos : (0 : ℚ) < (4 : ℚ) ^ (k + 1 + 1) := by positivity
      rw [div_le_iff₀ hCpos]
      rw [show ((4 / 3 : ℚ) * (((k + 2 : ℕ)) : ℚ) / (4 : ℚ) ^ (k + 1)) * (4 : ℚ) ^ (k + 1 + 1)
            = (4 / 3 : ℚ) * (((k + 2 : ℕ)) : ℚ) * (4 * (4 : ℚ) ^ (k + 1)) / (4 : ℚ) ^ (k + 1) from by
        rw [pow_succ, div_mul_eq_mul_div]
        congr 1
        ring]
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < (4 : ℚ) ^ (k + 1))]
      have hC : (0 : ℚ) ≤ (4 : ℚ) ^ (k + 1) := by positivity
      have hkC : (0 : ℚ) ≤ ((k : ℕ) : ℚ) * (4 : ℚ) ^ (k + 1) :=
        mul_nonneg (Nat.cast_nonneg k) hC
      push_cast
      nlinarith

theorem counterSeq_even_partial (K : ℕ) :
    ∑ k ∈ Finset.range K, counterSeq (2 * (k + 1))
      = 28 / 27 - ((4 / 9) * (K : ℚ) + 28 / 27) / (4 : ℚ) ^ K := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero]
    norm_num
  | succ K ih =>
    have h4K : (4 : ℚ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [Finset.sum_range_succ, ih, counterSeq_even, pow_succ]
    push_cast
    field_simp
    ring

theorem counterSeq_N_partial (K : ℕ) :
    2 + ∑ k ∈ Finset.range K,
        ((((2 * (k + 1) + 1 : ℕ)) : ℚ) * counterSeq (2 * (k + 1))
          + (((2 * (k + 1) + 2 : ℕ)) : ℚ) * counterSeq (2 * (k + 1) + 1))
      = 926 / 81
        - (4 / 3) * ((4 / 3) * (K : ℚ) ^ 2 + (53 / 9) * (K : ℚ) + 191 / 27) / (4 : ℚ) ^ K := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero, add_zero]
    norm_num
  | succ K ih =>
    have h4K : (4 : ℚ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [Finset.sum_range_succ, ← add_assoc, ih, counterSeq_even, counterSeq_odd, pow_succ]
    push_cast
    field_simp
    ring

theorem tendsto_quad_div_four_pow (a b c : ℚ) :
    Filter.Tendsto (fun K : ℕ => (a * (K : ℚ) ^ 2 + b * (K : ℚ) + c) / (4 : ℚ) ^ K)
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun K : ℕ => (1 / 4 : ℚ) ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hconst0 : Filter.Tendsto (fun _ : ℕ => (0 : ℚ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds
  have h2 : Filter.Tendsto (fun K : ℕ => (K : ℚ) * (1 / 4 : ℚ) ^ K)
      Filter.atTop (nhds 0) := by
    have hhalf : Filter.Tendsto (fun K : ℕ => (1 / 2 : ℚ) ^ K) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconst0 hhalf ?_ ?_
    · filter_upwards with K
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
    · filter_upwards with K
      have h22 : (1 / 2 : ℚ) ^ K = (2 : ℚ) ^ K * (1 / 4 : ℚ) ^ K := by
        rw [← mul_pow]; norm_num
      rw [h22]
      have hK2 : (K : ℚ) ≤ (2 : ℚ) ^ K := by
        exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
      exact mul_le_mul_of_nonneg_right hK2 (pow_nonneg (by norm_num) _)
  have hsq : Filter.Tendsto (fun K : ℕ => ((K : ℚ) * (1 / 2 : ℚ) ^ K) ^ 2)
      Filter.atTop (nhds 0) := by
    have h32 : ∀ K : ℕ, (K : ℚ) ≤ 2 * (3 / 2 : ℚ) ^ K := by
      intro K
      induction K with
      | zero => norm_num
      | succ K ih =>
        rw [pow_succ]
        push_cast
        have h1K : (1 : ℚ) ≤ (3 / 2 : ℚ) ^ K :=
          one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 3 / 2)
        linarith
    have hbound : ∀ K : ℕ, (K : ℚ) * (1 / 2 : ℚ) ^ K ≤ 2 * (3 / 4 : ℚ) ^ K := by
      intro K
      calc (K : ℚ) * (1 / 2 : ℚ) ^ K
          ≤ (2 * (3 / 2 : ℚ) ^ K) * (1 / 2 : ℚ) ^ K :=
            mul_le_mul_of_nonneg_right (h32 K) (pow_nonneg (by norm_num) _)
        _ = 2 * (3 / 4 : ℚ) ^ K := by rw [mul_assoc, ← mul_pow]; norm_num
    have h34 : Filter.Tendsto (fun K : ℕ => 2 * (3 / 4 : ℚ) ^ K) Filter.atTop (nhds 0) := by
      have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℚ))
        (by norm_num) (by norm_num)).const_mul 2
      simpa using hh
    have hlin : Filter.Tendsto (fun K : ℕ => (K : ℚ) * (1 / 2 : ℚ) ^ K)
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconst0 h34 ?_ ?_
      · filter_upwards with K
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
      · filter_upwards with K
        exact hbound K
    have hpow := hlin.pow 2
    simpa using hpow
  have hsqeq : ∀ K : ℕ, ((K : ℚ) * (1 / 2 : ℚ) ^ K) ^ 2 = (K : ℚ) ^ 2 * (1 / 4 : ℚ) ^ K := by
    intro K
    rw [mul_pow, ← pow_mul, pow_mul']
    norm_num
  have hsum := ((hsq.const_mul a).add (h2.const_mul b)).add (h1.const_mul c)
  simp only [mul_zero, add_zero] at hsum
  refine Filter.Tendsto.congr (fun K => ?_) hsum
  rw [hsqeq K]
  simp only [one_div]
  rw [div_eq_mul_inv, inv_pow]
  ring

theorem counterSeq_even_tendsto :
    Filter.Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, counterSeq (2 * (k + 1)))
      Filter.atTop (nhds (28 / 27)) := by
  have heq : (fun K : ℕ => ∑ k ∈ Finset.range K, counterSeq (2 * (k + 1)))
      = fun K : ℕ => 28 / 27 - ((4 / 9) * (K : ℚ) + 28 / 27) / (4 : ℚ) ^ K :=
    funext counterSeq_even_partial
  rw [heq]
  have hlim := tendsto_quad_div_four_pow 0 (4 / 9) (28 / 27)
  simp only [zero_mul, zero_add] at hlim
  have hconst : Filter.Tendsto (fun _ : ℕ => (28 / 27 : ℚ)) Filter.atTop (nhds (28 / 27)) :=
    tendsto_const_nhds
  have hsub := hconst.sub hlim
  simpa using hsub

theorem counterSeq_N_tendsto :
    Filter.Tendsto (fun K : ℕ => 2 + ∑ k ∈ Finset.range K,
        ((((2 * (k + 1) + 1 : ℕ)) : ℚ) * counterSeq (2 * (k + 1))
          + (((2 * (k + 1) + 2 : ℕ)) : ℚ) * counterSeq (2 * (k + 1) + 1)))
      Filter.atTop (nhds (926 / 81)) := by
  have heq : (fun K : ℕ => 2 + ∑ k ∈ Finset.range K,
        ((((2 * (k + 1) + 1 : ℕ)) : ℚ) * counterSeq (2 * (k + 1))
          + (((2 * (k + 1) + 2 : ℕ)) : ℚ) * counterSeq (2 * (k + 1) + 1)))
      = fun K : ℕ => 926 / 81
          - (4 / 3) * ((4 / 3) * (K : ℚ) ^ 2 + (53 / 9) * (K : ℚ) + 191 / 27) / (4 : ℚ) ^ K :=
    funext counterSeq_N_partial
  rw [heq]
  have hlim := tendsto_quad_div_four_pow (16 / 9) (212 / 27) (764 / 81)
  have hlim' : Filter.Tendsto
      (fun K : ℕ => (4 / 3) * ((4 / 3) * (K : ℚ) ^ 2 + (53 / 9) * (K : ℚ) + 191 / 27) / (4 : ℚ) ^ K)
      Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr (fun K => ?_) hlim
    congr 1
    ring
  have hconst : Filter.Tendsto (fun _ : ℕ => (926 / 81 : ℚ)) Filter.atTop (nhds (926 / 81)) :=
    tendsto_const_nhds
  have hsub := hconst.sub hlim'
  simpa using hsub

theorem counterSeq_ratio_value :
    (28 / 27 : ℚ) / (926 / 81) = 42 / 463 ∧ (42 / 463 : ℚ) < 12 / 100 := by
  norm_num

theorem counterSeq_ratio_tendsto :
    Filter.Tendsto (fun K : ℕ =>
        (∑ k ∈ Finset.range K, counterSeq (2 * (k + 1)))
          / (2 + ∑ k ∈ Finset.range K,
              ((((2 * (k + 1) + 1 : ℕ)) : ℚ) * counterSeq (2 * (k + 1))
                + (((2 * (k + 1) + 2 : ℕ)) : ℚ) * counterSeq (2 * (k + 1) + 1))))
      Filter.atTop (nhds (42 / 463)) := by
  have h := counterSeq_even_tendsto.div counterSeq_N_tendsto (by norm_num : (926 / 81 : ℚ) ≠ 0)
  have hval : (28 / 27 : ℚ) / (926 / 81) = 42 / 463 := by norm_num
  rw [hval] at h
  exact h

end CollatzConjecture.SRatioGroupingEmber10
