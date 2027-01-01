import Mathlib

open Finset Filter
open scoped Topology

set_option maxHeartbeats 3200000

namespace CollatzConjecture.DefectMonotonicity

/-- The sharp decay cap `cap_u = (4/3)(u+1)2^{-u}` of note n-b08ea712ed. -/
noncomputable def capq (u : ℕ) : ℚ := (4 / 3) * (u + 1) * (1 / 2) ^ u

/-- Tail differences of the cap. -/
noncomputable def ptail (u : ℕ) : ℚ := capq u - capq (u + 1)

theorem ptail_eq (u : ℕ) : ptail u = (4 / 3) * u * (1 / 2) ^ (u + 1) := by
  rw [ptail, capq, capq, pow_succ]
  push_cast
  ring

theorem capq_pos (u : ℕ) : 0 < capq u := by
  rw [capq]
  positivity

theorem capq_nonneg (u : ℕ) : 0 ≤ capq u := (capq_pos u).le

/-- Squeeze to zero for a rational sequence bounded by `C * q^n`, `q < 1`. -/
theorem tendsto_zero_of_bound {T : ℕ → ℚ} {q C : ℚ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hnn : ∀ n, 0 ≤ T n)
    (hbound : ∀ n, T n ≤ C * q ^ n) :
    Tendsto T atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => C * q ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
    simpa using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Filter.Eventually.of_forall hnn
  · exact Filter.Eventually.of_forall hbound

/-- If `T n = f n + T (n+1)` and `T → 0`, then the tail sum of `f` from
`m` on equals `T m`. Proved by the finite telescoping formula. -/
theorem hasSum_tail_of_tendsto {f T : ℕ → ℚ}
    (hf : ∀ n, 0 ≤ f n) (hrec : ∀ n, T n = f n + T (n + 1))
    (hlim : Tendsto T atTop (𝓝 0)) (m : ℕ) :
    HasSum (fun u => f (u + m)) (T m) := by
  have hpart : ∀ s : ℕ, (∑ u ∈ Finset.range s, f (u + m)) = T m - T (m + s) := by
    intro s
    induction s with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h := hrec (k + m)
      have h2 : m + (k + 1) = k + m + 1 := by ring
      rw [h2, show m + k = k + m by ring]
      linarith
  have htend : ∀ n, Tendsto (fun s => T (n + s)) atTop (𝓝 0) := by
    intro n
    have hcomp := hlim.comp (tendsto_add_atTop_nat n)
    have heq : (fun s => T (n + s)) = (fun s => T (s + n)) := by
      funext s
      rw [Nat.add_comm]
    rw [heq]
    exact hcomp
  have hTnn : ∀ n, 0 ≤ T n := by
    intro n
    have hmono : ∀ k, T (n + k) ≤ T n := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h2 : T (n + (k + 1)) ≤ T (n + k) := by
          have h := hrec (n + k)
          have he : n + (k + 1) = (n + k) + 1 := by ring
          rw [he]
          have hfnn := hf (n + k)
          linarith
        linarith
    exact le_of_tendsto_of_tendsto (htend n) tendsto_const_nhds
      (Filter.Eventually.of_forall hmono)
  show Tendsto (fun s : Finset ℕ => ∑ u ∈ s, f (u + m)) atTop (𝓝 (T m))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (htend m)) ε hε
  refine ⟨Finset.range N, fun s hs => ?_⟩
  have hsub : Finset.range N ⊆ s := hs
  have hdn := hN N le_rfl
  have hTN : T (m + N) < ε := by
    have h1 : ‖T (m + N)‖ < ε := by rwa [dist_zero_right] at hdn
    have h1' : ((|T (m + N)| : ℚ) : ℝ) < ε := h1
    rwa [abs_of_nonneg (hTnn (m + N))] at h1'
  have hle1 : T m - T (m + N) ≤ ∑ u ∈ s, f (u + m) := by
    rw [← hpart N]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf (i + m))
  have hex : ∃ M, s ⊆ Finset.range M := by
    refine ⟨∑ i ∈ s, (i + 1), fun i hi => ?_⟩
    rw [Finset.mem_range]
    have hle : i + 1 ≤ ∑ j ∈ s, (j + 1) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) hi
    omega
  obtain ⟨M, hM⟩ := hex
  have hle2 : ∑ u ∈ s, f (u + m) ≤ T m := by
    have h2 : ∑ u ∈ s, f (u + m) ≤ ∑ u ∈ Finset.range M, f (u + m) :=
      Finset.sum_le_sum_of_subset_of_nonneg hM (fun i _ _ => hf (i + m))
    rw [hpart M] at h2
    have hnnM := hTnn (m + M)
    linarith
  have hle1R : ((T m : ℚ) : ℝ) - ((T (m + N) : ℚ) : ℝ)
      ≤ ((∑ u ∈ s, f (u + m) : ℚ) : ℝ) := by exact_mod_cast hle1
  have hle2R : ((∑ u ∈ s, f (u + m) : ℚ) : ℝ) ≤ ((T m : ℚ) : ℝ) := by
    exact_mod_cast hle2
  rw [dist_eq_norm]
  have hfin : ((T m - ∑ u ∈ s, f (u + m) : ℚ) : ℝ) < ε := by
    push_cast at hle1R ⊢
    linarith [hle1R, hTN]
  have hnorm : ‖∑ u ∈ s, f (u + m) - T m‖ =
      ((|∑ u ∈ s, f (u + m) - T m| : ℚ) : ℝ) := rfl
  rw [hnorm, abs_of_nonpos (sub_nonpos.mpr hle2)]
  push_cast at hfin ⊢
  linarith [hfin]

/-- Tail sum of the cap from `m` on. -/
theorem hasSum_capq_tail (m : ℕ) :
    HasSum (fun u => capq (u + m)) ((8 / 3) * (m + 2) * (1 / 2) ^ m) := by
  apply hasSum_tail_of_tendsto (T := fun n => (8 / 3) * (n + 2) * (1 / 2) ^ n)
  · intro n
    exact capq_nonneg _
  · intro n
    simp only [capq, pow_succ]
    push_cast
    ring
  · apply tendsto_zero_of_bound (q := 3 / 4) (C := 6) (by norm_num) (by norm_num)
    · intro n
      show (0 : ℚ) ≤ (8 / 3) * ((n : ℚ) + 2) * (1 / 2) ^ n
      positivity
    · intro n
      induction n with
      | zero => norm_num
      | succ k ih =>
        have hstep : (8 / 3 : ℚ) * (k + 1 + 2) * (1 / 2) ^ (k + 1)
            ≤ (3 / 4) * ((8 / 3) * (k + 2) * (1 / 2) ^ k) := by
          rw [pow_succ]
          have hpos : (0 : ℚ) < (1 / 2) ^ k := by positivity
          have hle : ((k : ℚ) + 3) * (1 / 2) ≤ (3 / 4) * ((k : ℚ) + 2) := by
            push_cast
            linarith
          calc (8 / 3 : ℚ) * (k + 1 + 2) * ((1 / 2) ^ k * (1 / 2))
              = ((8 / 3) * (1 / 2) ^ k) * (((k : ℚ) + 3) * (1 / 2)) := by
                push_cast
                ring
            _ ≤ ((8 / 3) * (1 / 2) ^ k) * ((3 / 4) * ((k : ℚ) + 2)) := by
                apply mul_le_mul_of_nonneg_left hle
                positivity
            _ = (3 / 4) * ((8 / 3) * (k + 2) * (1 / 2) ^ k) := by
                push_cast
                ring
        push_cast
        push_cast at ih
        calc (8 / 3 : ℚ) * (k + 1 + 2) * (1 / 2) ^ (k + 1)
            ≤ (3 / 4) * ((8 / 3) * (k + 2) * (1 / 2) ^ k) := hstep
          _ ≤ (3 / 4) * (6 * (3 / 4) ^ k) := by
              apply mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 6 * (3 / 4) ^ (k + 1) := by rw [pow_succ]; ring

/-- Tail sum of `(u+1) * capq u` from `m` on. -/
theorem hasSum_ucapq_tail (m : ℕ) :
    HasSum (fun u => ((u + m) + 1 : ℕ) * capq (u + m))
      ((4 / 3) * (2 * m ^ 2 + 8 * m + 12) * (1 / 2) ^ m) := by
  apply hasSum_tail_of_tendsto (f := fun n => ((n + 1 : ℕ) : ℚ) * capq n)
    (T := fun n => (4 / 3) * (2 * n ^ 2 + 8 * n + 12) * (1 / 2) ^ n)
  · intro n
    show (0 : ℚ) ≤ (((n + 1 : ℕ) : ℚ)) * capq n
    rw [show ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 by push_cast; ring]
    have h1 : (0 : ℚ) ≤ ((n : ℚ) + 1) := by positivity
    exact mul_nonneg h1 (capq_nonneg n)
  · intro n
    simp only [capq, pow_succ]
    push_cast
    ring
  · apply tendsto_zero_of_bound (q := 15 / 16) (C := 16) (by norm_num) (by norm_num)
    · intro n
      show (0 : ℚ) ≤ (4 / 3) * (2 * (n : ℚ) ^ 2 + 8 * (n : ℚ) + 12) * (1 / 2) ^ n
      positivity
    · intro n
      induction n with
      | zero => norm_num
      | succ k ih =>
        have hstep : (4 / 3 : ℚ) * (2 * (k + 1) ^ 2 + 8 * (k + 1) + 12) * (1 / 2) ^ (k + 1)
            ≤ (15 / 16) * ((4 / 3) * (2 * k ^ 2 + 8 * k + 12) * (1 / 2) ^ k) := by
          rw [pow_succ ((1 / 2) : ℚ) k]
          have hpos : (0 : ℚ) ≤ (4 / 3) * (1 / 2) ^ k := by positivity
          have hle : (2 * ((k : ℚ) + 1) ^ 2 + 8 * ((k : ℚ) + 1) + 12) * (1 / 2)
              ≤ (15 / 16) * (2 * (k : ℚ) ^ 2 + 8 * (k : ℚ) + 12) := by
            nlinarith [sq_nonneg ((k : ℚ)), Nat.cast_nonneg (α := ℚ) k]
          calc (4 / 3 : ℚ) * (2 * (k + 1) ^ 2 + 8 * (k + 1) + 12) * ((1 / 2) ^ k * (1 / 2))
              = ((4 / 3) * (1 / 2) ^ k)
                * ((2 * ((k : ℚ) + 1) ^ 2 + 8 * ((k : ℚ) + 1) + 12) * (1 / 2)) := by
                push_cast
                ring
            _ ≤ ((4 / 3) * (1 / 2) ^ k)
                * ((15 / 16) * (2 * (k : ℚ) ^ 2 + 8 * (k : ℚ) + 12)) := by
                apply mul_le_mul_of_nonneg_left hle hpos
            _ = (15 / 16) * ((4 / 3) * (2 * k ^ 2 + 8 * k + 12) * (1 / 2) ^ k) := by
                push_cast
                ring
        push_cast
        push_cast at ih
        calc (4 / 3 : ℚ) * (2 * (k + 1) ^ 2 + 8 * (k + 1) + 12) * (1 / 2) ^ (k + 1)
            ≤ (15 / 16) * ((4 / 3) * (2 * k ^ 2 + 8 * k + 12) * (1 / 2) ^ k) := hstep
          _ ≤ (15 / 16) * (16 * (15 / 16) ^ k) := by
              apply mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 16 * (15 / 16) ^ (k + 1) := by rw [pow_succ]; ring

theorem capq_two_mul (n : ℕ) : capq (2 * n) = (4 / 3) * (2 * n + 1) * (1 / 4) ^ n := by
  have h2 : (1 / 2 : ℚ) ^ (2 * n) = (1 / 4) ^ n := by
    rw [pow_mul]
    norm_num
  rw [capq, h2]
  push_cast
  ring

/-- Even tail sum of the cap from index `2K` on. -/
theorem hasSum_capq_even_tail (K : ℕ) :
    HasSum (fun u => capq (2 * (u + K)))
      ((4 / 3) * (8 * K / 3 + 20 / 9) * (1 / 4) ^ K) := by
  apply hasSum_tail_of_tendsto (f := fun n => capq (2 * n))
    (T := fun n => (4 / 3) * (8 * n / 3 + 20 / 9) * (1 / 4) ^ n)
  · intro n
    exact capq_nonneg _
  · intro n
    simp only [capq_two_mul, pow_succ]
    push_cast
    ring
  · apply tendsto_zero_of_bound (q := 3 / 4) (C := 3) (by norm_num) (by norm_num)
    · intro n
      show (0 : ℚ) ≤ (4 / 3) * (8 * (n : ℚ) / 3 + 20 / 9) * (1 / 4) ^ n
      positivity
    · intro n
      induction n with
      | zero => norm_num
      | succ k ih =>
        have hstep : (4 / 3 : ℚ) * (8 * (k + 1) / 3 + 20 / 9) * (1 / 4) ^ (k + 1)
            ≤ (3 / 4) * ((4 / 3) * (8 * k / 3 + 20 / 9) * (1 / 4) ^ k) := by
          rw [pow_succ]
          have hpos : (0 : ℚ) ≤ (4 / 3) * (1 / 4) ^ k := by positivity
          have hle : (8 * ((k : ℚ) + 1) / 3 + 20 / 9) * (1 / 4)
              ≤ (3 / 4) * (8 * (k : ℚ) / 3 + 20 / 9) := by
            have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
            linarith
          calc (4 / 3 : ℚ) * (8 * (k + 1) / 3 + 20 / 9) * ((1 / 4) ^ k * (1 / 4))
              = ((4 / 3) * (1 / 4) ^ k)
                * ((8 * ((k : ℚ) + 1) / 3 + 20 / 9) * (1 / 4)) := by
                push_cast
                ring
            _ ≤ ((4 / 3) * (1 / 4) ^ k)
                * ((3 / 4) * (8 * (k : ℚ) / 3 + 20 / 9)) := by
                apply mul_le_mul_of_nonneg_left hle hpos
            _ = (3 / 4) * ((4 / 3) * (8 * k / 3 + 20 / 9) * (1 / 4) ^ k) := by
                push_cast
                ring
        push_cast
        push_cast at ih
        calc (4 / 3 : ℚ) * (8 * (k + 1) / 3 + 20 / 9) * (1 / 4) ^ (k + 1)
            ≤ (3 / 4) * ((4 / 3) * (8 * k / 3 + 20 / 9) * (1 / 4) ^ k) := hstep
          _ ≤ (3 / 4) * (3 * (3 / 4) ^ k) := by
              apply mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 3 * (3 / 4) ^ (k + 1) := by rw [pow_succ]; ring

/-- Split of the level-`u` words by whether the next gap `g4` vanishes. -/
theorem card_filter_split {α : Type*} [DecidableEq α] (W : Finset α)
    (g3 g4 : α → ℕ) (u : ℕ) :
    (W.filter fun w => g3 w = u).card =
      (W.filter fun w => g3 w = u ∧ g4 w = 0).card +
      (W.filter fun w => g3 w = u ∧ 1 ≤ g4 w).card := by
  have hunion : (W.filter fun w => g3 w = u) =
      (W.filter fun w => g3 w = u ∧ g4 w = 0) ∪
      (W.filter fun w => g3 w = u ∧ 1 ≤ g4 w) := by
    ext w
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hw, hg⟩
      by_cases h0 : g4 w = 0
      · exact Or.inl ⟨hw, hg, h0⟩
      · exact Or.inr ⟨hw, hg, by omega⟩
    · rintro (⟨hw, hg, -⟩ | ⟨hw, hg, -⟩) <;> exact ⟨hw, hg⟩
  have hdisj : Disjoint (W.filter fun w => g3 w = u ∧ g4 w = 0)
      (W.filter fun w => g3 w = u ∧ 1 ≤ g4 w) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    simp only [mem_filter] at ha hb
    obtain ⟨-, -, h0⟩ := ha
    obtain ⟨-, -, h1⟩ := hb
    omega
  rw [hunion, card_union_of_disjoint hdisj]

/-- Defect identity, cardinality form. The hypothesis `hcard` is the
transfer bijection `{g3 = u+1} → {g3 = u, g4 ≥ 1}` of n-b08ea712ed §1,
recorded as a card equality; the bijection itself (which needs the
stopped-word admissibility `u ≥ L`) is not formalized here. -/
theorem defect_card_eq {α : Type*} [DecidableEq α] (W : Finset α)
    (g3 g4 : α → ℕ) (u : ℕ)
    (hcard : (W.filter fun w => g3 w = u + 1).card =
      (W.filter fun w => g3 w = u ∧ 1 ≤ g4 w).card) :
    (W.filter fun w => g3 w = u).card =
      (W.filter fun w => g3 w = u ∧ g4 w = 0).card +
      (W.filter fun w => g3 w = u + 1).card := by
  rw [card_filter_split W g3 g4 u, ← hcard]

/-- Defect identity, probability form: `p_u - p_{u+1} = P(g3 = u, g4 = 0)`.
In particular `p` is nonincreasing at level `u`. -/
theorem defect_prob_eq {α : Type*} [DecidableEq α] (W : Finset α)
    (g3 g4 : α → ℕ) (u : ℕ) (hW : W.Nonempty)
    (hcard : (W.filter fun w => g3 w = u + 1).card =
      (W.filter fun w => g3 w = u ∧ 1 ≤ g4 w).card) :
    (W.filter fun w => g3 w = u).card / (W.card : ℚ)
      - (W.filter fun w => g3 w = u + 1).card / (W.card : ℚ)
    = (W.filter fun w => g3 w = u ∧ g4 w = 0).card / (W.card : ℚ) := by
  have h := defect_card_eq W g3 g4 u hcard
  have hq : ((W.filter fun w => g3 w = u).card : ℚ)
      = (W.filter fun w => g3 w = u ∧ g4 w = 0).card
        + (W.filter fun w => g3 w = u + 1).card := by exact_mod_cast h
  rw [← sub_div]
  congr 1
  rw [hq]
  push_cast
  ring



/-- Suffix tail `r_u = P(g3 ≥ u)` for regime 1 (`L = 1`) of n-b08ea712ed §2:
head values from `p₁=p₂=p₃=155/576`, `p₄=…=p₇=7/192`, then `r_u = cap_u`. -/
noncomputable def R1 (u : ℕ) : ℚ :=
  if 8 ≤ u then capq u
  else if u = 2 then 421 / 576
  else if u = 3 then 133 / 288
  else if u = 4 then 37 / 192
  else if u = 5 then 5 / 32
  else if u = 6 then 23 / 192
  else if u = 7 then 1 / 12
  else 1

noncomputable def P1 (u : ℕ) : ℚ := R1 u - R1 (u + 1)

theorem R1_eq_capq_of_ge {u : ℕ} (hu : 8 ≤ u) : R1 u = capq u := if_pos hu

theorem R1_eq_capq_of_ge_seven {u : ℕ} (hu : 7 ≤ u) : R1 u = capq u := by
  by_cases h7 : u = 7
  · subst h7
    norm_num [R1, capq]
  · exact R1_eq_capq_of_ge (by omega)

theorem R1_le_capq (u : ℕ) : R1 u ≤ capq u := by
  by_cases hu : 8 ≤ u
  · rw [R1_eq_capq_of_ge hu]
  · have hlt : u < 8 := by omega
    interval_cases u <;> norm_num [R1, capq]

theorem ptail_succ_le {u : ℕ} (hu : 1 ≤ u) : ptail (u + 1) ≤ ptail u := by
  rw [ptail_eq, ptail_eq, pow_succ]
  rw [show ((u + 1 : ℕ) : ℚ) = (u : ℚ) + 1 by push_cast; ring]
  have hpos : (0 : ℚ) ≤ (4 / 3) * (1 / 2) ^ (u + 1) := by positivity
  have hle : ((u : ℚ) + 1) * (1 / 2) ≤ (u : ℚ) := by
    have huq : (1 : ℚ) ≤ u := by exact_mod_cast hu
    linarith
  calc (4 / 3 : ℚ) * (u + 1) * ((1 / 2) ^ (u + 1) * (1 / 2))
      = ((4 / 3) * (1 / 2) ^ (u + 1)) * (((u : ℚ) + 1) * (1 / 2)) := by
        push_cast
        ring
    _ ≤ ((4 / 3) * (1 / 2) ^ (u + 1)) * (u : ℚ) := by
        apply mul_le_mul_of_nonneg_left hle hpos
    _ = (4 / 3 : ℚ) * u * (1 / 2) ^ (u + 1) := by push_cast; ring

theorem P1_tail {u : ℕ} (hu : 8 ≤ u) : P1 u = ptail u := by
  rw [P1, R1_eq_capq_of_ge hu, R1_eq_capq_of_ge (by omega : 8 ≤ u + 1), ptail]

theorem P1_mono {u : ℕ} (hu : 1 ≤ u) : P1 (u + 1) ≤ P1 u := by
  by_cases h7 : u ≤ 7
  · interval_cases u <;> norm_num [P1, R1, capq]
  · have hu8 : 8 ≤ u := by omega
    rw [P1_tail (by omega : 8 ≤ u + 1), P1_tail hu8]
    exact ptail_succ_le (by omega)

theorem P1_one_eq_two : P1 1 = P1 2 := by norm_num [P1, R1]

theorem P1_sum_eq_one : (∑ u ∈ Finset.range 7, P1 (u + 1)) + capq 8 = 1 := by
  norm_num [Finset.sum_range_succ, P1, R1, capq]

/-- Suffix tail for regime 2 (`L = 2`) of n-b08ea712ed §3:
`p₂=p₃=1/3`, `p₄=p₅=3/32`, then `r_u = cap_u`. -/
noncomputable def R2 (u : ℕ) : ℚ :=
  if 6 ≤ u then capq u
  else if u = 2 then 1
  else if u = 3 then 2 / 3
  else if u = 4 then 1 / 3
  else if u = 5 then 23 / 96
  else 1

noncomputable def P2 (u : ℕ) : ℚ := R2 u - R2 (u + 1)

theorem R2_eq_capq_of_ge {u : ℕ} (hu : 6 ≤ u) : R2 u = capq u := if_pos hu

theorem R2_le_capq (u : ℕ) : R2 u ≤ capq u := by
  by_cases hu : 6 ≤ u
  · rw [R2_eq_capq_of_ge hu]
  · have hlt : u < 6 := by omega
    interval_cases u <;> norm_num [R2, capq]

theorem P2_tail {u : ℕ} (hu : 6 ≤ u) : P2 u = ptail u := by
  rw [P2, R2_eq_capq_of_ge hu, R2_eq_capq_of_ge (by omega : 6 ≤ u + 1), ptail]

theorem P2_mono {u : ℕ} (hu : 2 ≤ u) : P2 (u + 1) ≤ P2 u := by
  by_cases h5 : u ≤ 5
  · interval_cases u <;> norm_num [P2, R2, capq]
  · have hu6 : 6 ≤ u := by omega
    rw [P2_tail (by omega : 6 ≤ u + 1), P2_tail hu6]
    exact ptail_succ_le (by omega)

theorem P2_sum_eq_one : (∑ u ∈ Finset.range 4, P2 (u + 2)) + capq 6 = 1 := by
  norm_num [Finset.sum_range_succ, P2, R2, capq]

/-- Regime 1 numerator: `U₁ = ∑_{even u ≥ 2} r_u = 1919/1728`. -/
theorem tsum_R1_even : (∑' k : ℕ, R1 (2 * k + 2)) = 1919 / 1728 := by
  have htail : HasSum (fun u => R1 (2 * (u + 3) + 2))
      ((4 / 3) * (8 * 4 / 3 + 20 / 9) * (1 / 4) ^ 4) := by
    have hfun : (fun u => R1 (2 * (u + 3) + 2)) = (fun u => capq (2 * (u + 4))) := by
      funext u
      rw [show 2 * (u + 3) + 2 = 2 * (u + 4) by ring]
      exact R1_eq_capq_of_ge (by omega)
    rw [hfun]
    exact hasSum_capq_even_tail 4
  have hfull : HasSum (fun k : ℕ => R1 (2 * k + 2))
      (((4 / 3) * (8 * 4 / 3 + 20 / 9) * (1 / 4) ^ 4)
        + ∑ i ∈ Finset.range 3, R1 (2 * i + 2)) :=
    (hasSum_nat_add_iff (f := fun k : ℕ => R1 (2 * k + 2)) 3).mp htail
  rw [hfull.tsum_eq]
  simp only [Finset.sum_range_succ]
  norm_num [R1, capq]

/-- Regime 1 denominator: `N₁ = ∑_{u ≥ 1} (u+1) r_u = 6053/576`. -/
theorem tsum_R1_weighted :
    (∑' k : ℕ, ((k + 2 : ℕ) : ℚ) * R1 (k + 1)) = 6053 / 576 := by
  have htail : HasSum (fun u => (((u + 6) + 2 : ℕ) : ℚ) * R1 (u + 6 + 1))
      ((4 / 3) * (2 * 7 ^ 2 + 8 * 7 + 12) * (1 / 2) ^ 7) := by
    have hfun : (fun u => (((u + 6) + 2 : ℕ) : ℚ) * R1 (u + 6 + 1))
        = (fun u => (((u + 7) + 1 : ℕ) : ℚ) * capq (u + 7)) := by
      funext u
      have h1 : u + 6 + 1 = u + 7 := by ring
      rw [h1, R1_eq_capq_of_ge_seven (by omega)]
    rw [hfun]
    exact hasSum_ucapq_tail 7
  have hfull : HasSum (fun k : ℕ => ((k + 2 : ℕ) : ℚ) * R1 (k + 1))
      (((4 / 3) * (2 * 7 ^ 2 + 8 * 7 + 12) * (1 / 2) ^ 7)
        + ∑ i ∈ Finset.range 6, ((i + 2 : ℕ) : ℚ) * R1 (i + 1)) :=
    (hasSum_nat_add_iff (f := fun k : ℕ => ((k + 2 : ℕ) : ℚ) * R1 (k + 1)) 6).mp htail
  rw [hfull.tsum_eq]
  simp only [Finset.sum_range_succ]
  norm_num [R1, capq]

/-- Regime 2 numerator: `U₂ = ∑_{even u ≥ 2} r_u = 167/108`. -/
theorem tsum_R2_even : (∑' k : ℕ, R2 (2 * k + 2)) = 167 / 108 := by
  have htail : HasSum (fun u => R2 (2 * (u + 2) + 2))
      ((4 / 3) * (8 * 3 / 3 + 20 / 9) * (1 / 4) ^ 3) := by
    have hfun : (fun u => R2 (2 * (u + 2) + 2)) = (fun u => capq (2 * (u + 3))) := by
      funext u
      rw [show 2 * (u + 2) + 2 = 2 * (u + 3) by ring]
      exact R2_eq_capq_of_ge (by omega)
    rw [hfun]
    exact hasSum_capq_even_tail 3
  have hfull : HasSum (fun k : ℕ => R2 (2 * k + 2))
      (((4 / 3) * (8 * 3 / 3 + 20 / 9) * (1 / 4) ^ 3)
        + ∑ i ∈ Finset.range 2, R2 (2 * i + 2)) :=
    (hasSum_nat_add_iff (f := fun k : ℕ => R2 (2 * k + 2)) 2).mp htail
  rw [hfull.tsum_eq]
  simp only [Finset.sum_range_succ]
  norm_num [R2, capq]

/-- Regime 2 denominator: `N₂ = ∑_{u ≥ 1} (u+1) r_u = 649/48`. -/
theorem tsum_R2_weighted :
    (∑' k : ℕ, ((k + 2 : ℕ) : ℚ) * R2 (k + 1)) = 649 / 48 := by
  have htail : HasSum (fun u => (((u + 5) + 2 : ℕ) : ℚ) * R2 (u + 5 + 1))
      ((4 / 3) * (2 * 6 ^ 2 + 8 * 6 + 12) * (1 / 2) ^ 6) := by
    have hfun : (fun u => (((u + 5) + 2 : ℕ) : ℚ) * R2 (u + 5 + 1))
        = (fun u => (((u + 6) + 1 : ℕ) : ℚ) * capq (u + 6)) := by
      funext u
      have h1 : u + 5 + 1 = u + 6 := by ring
      rw [h1, R2_eq_capq_of_ge (by omega)]
    rw [hfun]
    exact hasSum_ucapq_tail 6
  have hfull : HasSum (fun k : ℕ => ((k + 2 : ℕ) : ℚ) * R2 (k + 1))
      (((4 / 3) * (2 * 6 ^ 2 + 8 * 6 + 12) * (1 / 2) ^ 6)
        + ∑ i ∈ Finset.range 5, ((i + 2 : ℕ) : ℚ) * R2 (i + 1)) :=
    (hasSum_nat_add_iff (f := fun k : ℕ => ((k + 2 : ℕ) : ℚ) * R2 (k + 1)) 5).mp htail
  rw [hfull.tsum_eq]
  simp only [Finset.sum_range_succ]
  norm_num [R2, capq]

/-- Regime 1 (`L = 1`): sharp decay plus `p`-monotonicity plus `p₁ = p₂`
do not imply bias `≥ 0.12`; the exact bias ratio is `1919/1728 / (6053/576) < 3/25`. -/
theorem regime1_counterexample :
    (∑ u ∈ Finset.range 7, P1 (u + 1)) + capq 8 = 1
    ∧ P1 1 = P1 2
    ∧ (∀ u : ℕ, R1 u ≤ capq u)
    ∧ (∀ u : ℕ, 1 ≤ u → P1 (u + 1) ≤ P1 u)
    ∧ (∑' k : ℕ, R1 (2 * k + 2)) / (∑' k : ℕ, ((k + 2 : ℕ) : ℚ) * R1 (k + 1)) < 3 / 25 := by
  refine ⟨P1_sum_eq_one, P1_one_eq_two, R1_le_capq, fun u hu => P1_mono hu, ?_⟩
  rw [tsum_R1_even, tsum_R1_weighted]
  norm_num

/-- Regime 2 (`L = 2`): sharp decay plus `p`-monotonicity do not imply
bias `≥ 0.12`; the exact bias ratio is `(167/108) / (649/48) < 3/25`. -/
theorem regime2_counterexample :
    (∑ u ∈ Finset.range 4, P2 (u + 2)) + capq 6 = 1
    ∧ (∀ u : ℕ, R2 u ≤ capq u)
    ∧ (∀ u : ℕ, 2 ≤ u → P2 (u + 1) ≤ P2 u)
    ∧ (∑' k : ℕ, R2 (2 * k + 2)) / (∑' k : ℕ, ((k + 2 : ℕ) : ℚ) * R2 (k + 1)) < 3 / 25 := by
  refine ⟨P2_sum_eq_one, R2_le_capq, fun u hu => P2_mono hu, ?_⟩
  rw [tsum_R2_even, tsum_R2_weighted]
  norm_num

end CollatzConjecture.DefectMonotonicity
