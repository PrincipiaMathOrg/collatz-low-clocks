import Collatz.Community.Ledger.RowZeroResidualShare
import Collatz.Community.Ledger.RowZeroBallotTailW

/-! # Row-zero overshoot tail

Band `b` (project indexing): `B ∈ RegistryRowZeroWordCount.rowZeroBand b`, `n = 4B-1`
has bit length `L = b+3`. Let `k = shortcutOddCount (b+3) n` be the number of odd steps
among the first `L` steps. The ballot height is `height (b+3) k = k·log₂3 - (b+3)`.
The overshoot of the upper arm is `l₀ = log₂(196609·T^L(n)/B)`. Then
`l₀ > log₂(786436) + λ` holds exactly when `T^L(n) > 2^λ·4B`, and `log₂ 786436 < 19.585`.

For `b > 3000` and every real `λ ≥ 0`:
* `height_tail`: `#{B : λ < height} ≤ 790000·(1+λ)·e^{-decay·λ}·#rowZeroBand b`;
* `overshoot_tail`: `#{B : 2^λ·4B < T^L(4B-1)} ≤ 1010000·(1+λ)·e^{-decay·λ}·#rowZeroBand b`;
* `overshoot_tail_residual4`: the same event inside the literal `Residual4`. It is
  bounded by `4040000·(1+λ)·e^{-decay·λ}·survivors b`, where
  `survivors b = #(rowZeroBand b ∩ Residual4)`. This uses kelvinleung's
  `RowZeroResidualShare.analytic`: `#rowZeroBand ≤ 4·survivors`.

Here `decay = RowZeroBallotTilt.decay`, and `decay / ln 2 = log₃(1/(log₂3-1)) ≈ 0.48808`.
`exp_decay_le` gives the weaker rational rate `2^{-(12/25)λ}`.

Proof. Live sources satisfy `RowZeroShortRoutes.prefix_growth`, so their parity words pass
the weak gate of `RowZeroBallotTailW`. The shell map `n ↦ n + 2^L` injects the event into
weak-gate cells of height `> λ-1`. The cells are bounded by the landed endpoint kernel
(`cell_le`, `cell_mass`) and summed along the lattice with `geom`. The denominator is
`RowZeroBallotLeBand.M_le_rowZero` with `RowZeroRotationLower.lowerM`. Size bound only:
it proves no Step instance.
-/

namespace CollatzConjecture.RowZeroOvershootTail

open Finset Real
open CollatzConjecture.RowZeroBallotTilt CollatzConjecture.RowZeroBallotEndpoint
open CollatzConjecture.RowZeroBallotTailW CollatzConjecture.RegistryRowZeroWordCount

/-! ## Parity words of the shifted shell representative -/

theorem odd_count_shift (m n i : ℕ) (hi : i ≤ m) :
    shortcutOddCount i (n + 2^m) = shortcutOddCount i n := by
  have hc : ParityCylinder.parityCode m (n + 2^m) = ParityCylinder.parityCode m n := by
    rw [← ParityCylinder.parityCode_mod_pow m (n + 2^m), Nat.add_mod_right,
      ParityCylinder.parityCode_mod_pow]
  have hb := RegistryPhysicalWords.bits_of_code hc
  rw [← RegistryPhysicalWords.prefix_count (k := m) (n := n + 2^m) hi,
    ← RegistryPhysicalWords.prefix_count (k := m) (n := n) hi, hb]

/-! ## Facts about one row-zero source -/

theorem band_facts {b B : ℕ} (hb : 4 ≤ b) (hB : B ∈ rowZeroBand b) :
    2^(b+2) ≤ 4*B-1 ∧ 4*B-1+1 = 4*B ∧ 4*B-1 < 2^(b+3) ∧ 154 ≤ B ∧
      FullHorizonOccupancy.Live (4*B-1) := by
  classical
  obtain ⟨hIco, h154, hmod, hpos, hlive⟩ := Finset.mem_filter.mp hB
  obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hIco
  have h16 : 2^b = 16 * 2^(b-4) := by
    rw [show (16:ℕ) = 2^4 by norm_num, ← pow_add, show 4 + (b-4) = b by omega]
  have e1 : 2^(b+1) = 2*2^b := by ring
  have e2 : 2^(b+2) = 4*2^b := by ring
  have e3 : 2^(b+3) = 8*2^b := by ring
  refine ⟨by omega, by omega, by omega, h154, ⟨hpos, hlive⟩⟩

theorem lt_two_pow' : ∀ n : ℕ, n < 2^n
  | 0 => by norm_num
  | n+1 => by
    have := lt_two_pow' n
    rw [pow_succ]
    omega

theorem big_pow {b : ℕ} (hb : 20 ≤ b) : 2000*(b+4) ≤ 2^(b+2) := by
  have h := lt_two_pow' (b-11)
  have e : 2^(b+2) = 8192 * 2^(b-11) := by
    rw [show (8192:ℕ) = 2^13 by norm_num, ← pow_add, show 13 + (b-11) = b+2 by omega]
  omega

/-- Live sources: the landed prefix growth bound up to the full horizon. -/
theorem live_growth {b B : ℕ} (hb : 4 ≤ b) (hbig : 2000*(b+4) ≤ 2^(b+2))
    (hB : B ∈ rowZeroBand b) (i : ℕ) (hi : i ≤ b+3) :
    1999 * 2^i * shortcutStep^[i] (4*B-1) ≤
        2000 * 3^(shortcutOddCount i (4*B-1)) * (4*B-1) ∧
      4*B-1 ≤ shortcutStep^[i] (4*B-1) := by
  obtain ⟨hlo, -, -, -, hpos, hlive⟩ := band_facts hb hB
  have hlog : b+3 ≤ (4*B-1).log2 + 1 := by
    by_contra hc
    have h1 : (4*B-1).log2 < b+2 := by omega
    have h2 := (Nat.log2_lt (by omega)).mp h1
    omega
  constructor
  · apply RowZeroShortRoutes.prefix_growth (b+3) i (4*B-1) (by omega)
    intro j hj
    exact le_trans (by omega) (hlive j (by omega))
  · exact hlive i (by omega)

/-- Live row-zero sources pass the weak gate `3996·2^i ≤ 9000·3^k` at every prefix. -/
theorem gate_of_band {b B : ℕ} (hb : 20 ≤ b) (hB : B ∈ rowZeroBand b)
    (i : ℕ) (hi0 : 0 < i) (hi : i ≤ b+3) :
    weakGate i (shortcutOddCount i (4*B-1)) = true := by
  obtain ⟨hg, hl⟩ := live_growth (by omega) (big_pow hb) hB i hi
  obtain ⟨hlo, -⟩ := band_facts (by omega) hB
  have hpos : 0 < 4*B-1 := lt_of_lt_of_le (by positivity) hlo
  have h1 : 1999 * 2^i * (4*B-1) ≤ 2000 * 3^(shortcutOddCount i (4*B-1)) * (4*B-1) :=
    le_trans (Nat.mul_le_mul_left _ hl) hg
  have h2 : 1999 * 2^i ≤ 2000 * 3^(shortcutOddCount i (4*B-1)) :=
    Nat.le_of_mul_le_mul_right h1 hpos
  unfold weakGate
  exact decide_eq_true (by omega)

/-- From `2^m·2^s < 2·3^k` to the ballot height. -/
theorem height_of_bound {m k : ℕ} {s : ℝ} (h : (2:ℝ)^m * (2:ℝ)^s < 2 * 3^k) :
    s - 1 < height m k := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_rpow (by norm_num)] at hl
  have hr2 : r * Real.log 2 = Real.log 3 := by unfold r; field_simp
  have hk : r * k * Real.log 2 = k * Real.log 3 := by rw [← hr2]; ring
  by_contra hc
  push_neg at hc
  unfold height at hc
  have := mul_le_mul_of_nonneg_right hc h2.le
  nlinarith

/-- The overshoot event forces ballot height above `λ-1`. -/
theorem overshoot_height {b B : ℕ} (hb : 20 ≤ b) (hB : B ∈ rowZeroBand b) {s : ℝ}
    (hev : (2:ℝ)^s * (4*B : ℝ) < (shortcutStep^[b+3] (4*B-1) : ℝ)) :
    s - 1 < height (b+3) (shortcutOddCount (b+3) (4*B-1)) := by
  obtain ⟨hg, -⟩ := live_growth (by omega) (big_pow hb) hB (b+3) le_rfl
  obtain ⟨hlo, heq, -⟩ := band_facts (by omega) hB
  have hpos : 0 < 4*B-1 := lt_of_lt_of_le (by positivity) hlo
  have hnpos : (0:ℝ) < ((4*B-1 : ℕ) : ℝ) := by exact_mod_cast hpos
  have hn4 : ((4*B-1 : ℕ) : ℝ) + 1 = 4*(B:ℝ) := by exact_mod_cast heq
  have hgR : (1999:ℝ) * 2^(b+3) * (shortcutStep^[b+3] (4*B-1) : ℝ) ≤
      2000 * 3^(shortcutOddCount (b+3) (4*B-1)) * ((4*B-1 : ℕ) : ℝ) := by
    exact_mod_cast hg
  have h2s : (0:ℝ) < (2:ℝ)^s := Real.rpow_pos_of_pos (by norm_num) s
  have hev' : (2:ℝ)^s * ((4*B-1 : ℕ) : ℝ) < (shortcutStep^[b+3] (4*B-1) : ℝ) := by
    have : (2:ℝ)^s * ((4*B-1 : ℕ) : ℝ) ≤ (2:ℝ)^s * (4*B) :=
      mul_le_mul_of_nonneg_left (by linarith) h2s.le
    linarith
  have h2m : (0:ℝ) < 1999 * 2^(b+3) := by positivity
  have key : (1999 * 2^(b+3) * (2:ℝ)^s) * ((4*B-1 : ℕ) : ℝ) <
      (2000 * 3^(shortcutOddCount (b+3) (4*B-1))) * ((4*B-1 : ℕ) : ℝ) := by
    calc (1999 * 2^(b+3) * (2:ℝ)^s) * ((4*B-1 : ℕ) : ℝ)
        = (1999 * 2^(b+3)) * ((2:ℝ)^s * ((4*B-1 : ℕ) : ℝ)) := by ring
      _ < (1999 * 2^(b+3)) * (shortcutStep^[b+3] (4*B-1) : ℝ) :=
          mul_lt_mul_of_pos_left hev' h2m
      _ ≤ _ := hgR
  have key2 := lt_of_mul_lt_mul_right key hnpos.le
  have h3 : (0:ℝ) < 3^(shortcutOddCount (b+3) (4*B-1)) := by positivity
  apply height_of_bound
  linarith

/-! ## Counting row-zero sources by weak-gate cells -/

theorem band_card_le (b : ℕ) (hb : 20 ≤ b) (P : ℕ → Prop) [DecidablePred P] (μ : ℝ)
    (hP : ∀ B ∈ rowZeroBand b, P B → μ < height (b+3) (shortcutOddCount (b+3) (4*B-1))) :
    (((rowZeroBand b).filter P).card : ℝ) ≤
      ∑ k ∈ (range (b+3+1)).filter (fun k => μ < height (b+3) k),
        (FullHorizonOccupancy.ballotCount weakGate (b+3) k : ℝ) := by
  let S := (Ico (2^(b+3)) (2^(b+3+1))).filter (fun x =>
    FullHorizonOccupancy.prefixPass weakGate (b+3) x = true ∧
      μ < height (b+3) (shortcutOddCount (b+3) x))
  let f : ℕ → ℕ := fun B => 4*B-1 + 2^(b+3)
  have hmaps : ∀ B ∈ (rowZeroBand b).filter P, f B ∈ S := by
    intro B hBP
    obtain ⟨hB, hPB⟩ := mem_filter.mp hBP
    obtain ⟨hlo, -, hhi, -⟩ := band_facts (by omega) hB
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [f]; omega
    · simp only [f]
      have e : 2^(b+3+1) = 2*2^(b+3) := by ring
      omega
    · apply FullHorizonOccupancy.prefixPass_of_all
      intro i hi0 hi
      simp only [f]
      rw [odd_count_shift (b+3) (4*B-1) i hi]
      exact gate_of_band hb hB i hi0 hi
    · simp only [f]
      rw [odd_count_shift (b+3) (4*B-1) (b+3) le_rfl]
      exact hP B hB hPB
  have hinj : Set.InjOn f ((rowZeroBand b).filter P) := by
    intro B hB B' hB' e
    have h1 := (band_facts (b := b) (by omega) (mem_filter.mp (Finset.mem_coe.mp hB)).1).2.2.2.1
    have h2 := (band_facts (b := b) (by omega) (mem_filter.mp (Finset.mem_coe.mp hB')).1).2.2.2.1
    simp only [f] at e
    omega
  have hcard : ((rowZeroBand b).filter P).card ≤ S.card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  have hS : S.card = ∑ k ∈ (range (b+3+1)).filter (fun k => μ < height (b+3) k),
      FullHorizonOccupancy.ballotCount weakGate (b+3) k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := shortcutOddCount (b+3))
      (t := (range (b+3+1)).filter (fun k => μ < height (b+3) k))]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [← FullHorizonOccupancy.dyadic_ballot_cell weakGate (b+3) k]
      congr 1
      ext x
      simp only [S, mem_filter]
      constructor
      · rintro ⟨⟨hx, hp, -⟩, he⟩
        exact ⟨hx, hp, he⟩
      · rintro ⟨hx, hp, he⟩
        refine ⟨⟨hx, hp, ?_⟩, he⟩
        rw [he]
        exact (mem_filter.mp hk).2
    · intro x hx
      obtain ⟨-, -, hμ⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le (b+3) x)), hμ⟩
  calc (((rowZeroBand b).filter P).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    _ = _ := by rw [hS, Nat.cast_sum]

/-! ## The tilted tail of the weak-gate cells -/

/-- Sum of weak-gate cells above height `μ`, by the endpoint kernel and the lattice sum. -/
theorem cell_tail (m : ℕ) (hm : 1493 ≤ m) (μ : ℝ) (hμ : -1 ≤ μ) :
    (∑ k ∈ (range (m+1)).filter (fun k => μ < height m k),
        (FullHorizonOccupancy.ballotCount weakGate m k : ℝ)) ≤
      ρ^m * (33*(x0+1)/(m*√(m:ℝ)) * Real.exp (-decay*μ) *
        ((μ + r + x0 + α)/(1-α) + r*α/(1-α)^2)) := by
  have hα := α_pos
  have hr := r_pos
  have hρ := pow_pos ρ_pos m
  have hmR : (1493:ℝ) ≤ m := by exact_mod_cast hm
  have hnpos : 0 < (m:ℝ)*√(m:ℝ) := by
    have : (0:ℝ) < m := by linarith
    positivity
  have hx0 : x0 = 293/250 := rfl
  have hdec : 0 ≤ decay := le_trans (by norm_num) decay_lower
  have h1a : 0 < 1 - α := by linarith [α_bounds.2]
  set K1 : ℝ := 33*(x0+1)/(m*√(m:ℝ)) with hK1
  have hK1n : 0 ≤ K1 := by rw [hK1, hx0]; positivity
  let G : ℕ → ℝ := fun k => if μ < height m k then
    K1 * (x0 + height m k + α) * Real.exp (-decay * height m k) else 0
  have hG : ∀ k, 0 ≤ G k := by
    intro k
    simp only [G]
    split_ifs with h
    · have : 0 ≤ x0 + height m k + α := by rw [hx0]; linarith
      exact mul_nonneg (mul_nonneg hK1n this) (Real.exp_pos _).le
    · exact le_rfl
  have term : ∀ k ∈ range (m+1),
      (if μ < height m k then (FullHorizonOccupancy.ballotCount weakGate m k : ℝ) / ρ^m
        else 0) ≤ G k := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [G]
    split_ifs with h
    · rw [cell_mass m k hkm]
      have hz : 0 ≤ x0 + height m k := by rw [hx0]; linarith
      have c := mul_le_mul_of_nonneg_right (cell_le m k hm)
        (Real.exp_pos (-decay * height m k)).le
      rw [if_pos hz] at c
      refine c.trans (le_of_eq ?_)
      rw [hK1]
      ring
    · exact le_rfl
  have hmass : (∑ k ∈ (range (m+1)).filter (fun k => μ < height m k),
      (FullHorizonOccupancy.ballotCount weakGate m k : ℝ)) / ρ^m ≤ ∑ k ∈ range (m+1), G k := by
    rw [Finset.sum_div, Finset.sum_filter]
    exact Finset.sum_le_sum term
  set k0 : ℕ := ⌈((m:ℝ) + μ)/r⌉₊ with hk0
  have below : ∀ k < k0, G k = 0 := by
    intro k hk
    have h := Nat.lt_ceil.mp hk
    rw [lt_div_iff₀ hr] at h
    have : ¬ (μ < height m k) := by unfold height; intro h'; linarith
    simp only [G, this, ite_false]
  have ht0 : μ ≤ height m k0 := by
    have h := Nat.le_ceil (((m:ℝ) + μ)/r)
    rw [← hk0, div_le_iff₀ hr] at h
    unfold height
    linarith
  have ht1 : height m k0 < μ + r := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ ((m:ℝ) + μ)/r from div_nonneg (by linarith) hr.le)
    rw [← hk0] at h
    have h2 : (k0:ℝ) * r < (((m:ℝ) + μ)/r + 1) * r := mul_lt_mul_of_pos_right h hr
    rw [add_mul, div_mul_cancel₀ _ hr.ne'] at h2
    unfold height
    linarith
  set E0 : ℝ := Real.exp (-decay * height m k0) with hE0
  have hE0n : 0 ≤ E0 := by rw [hE0]; exact (Real.exp_pos _).le
  have ha0 : 0 ≤ height m k0 + x0 + α := by rw [hx0]; linarith
  have shift : ∀ j : ℕ, G (k0+j) ≤ K1 * E0 * ((height m k0 + x0 + α + j*r) * α^j) := by
    intro j
    have hh : height m (k0+j) = height m k0 + j*r := by unfold height; push_cast; ring
    have hexp : Real.exp (-decay * height m (k0+j)) = E0 * α^j := by
      rw [hh, hE0, ← exp_decayr, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    simp only [G]
    split_ifs with h
    · rw [hexp, hh]
      apply le_of_eq
      ring
    · have : 0 ≤ height m k0 + x0 + α + j*r := by
        have : (0:ℝ) ≤ j*r := by positivity
        linarith
      exact mul_nonneg (mul_nonneg hK1n hE0n) (mul_nonneg this (pow_nonneg hα.le j))
  have hsum : ∑ k ∈ range (m+1), G k ≤
      K1 * E0 * ((height m k0 + x0 + α)/(1-α) + r*α/(1-α)^2) := by
    calc
      _ ≤ ∑ k ∈ range (k0 + (m+1)), G k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun k _ _ => hG k)
      _ = ∑ j ∈ range (m+1), G (k0+j) := by
        rw [Finset.sum_range_add, Finset.sum_eq_zero (fun k hk => below k (mem_range.mp hk)),
          zero_add]
      _ ≤ ∑ j ∈ range (m+1), K1 * E0 * ((height m k0 + x0 + α + j*r) * α^j) :=
        Finset.sum_le_sum (fun j _ => shift j)
      _ = K1 * E0 * ∑ j ∈ range (m+1), (height m k0 + x0 + α + j*r) * α^j := by
        rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (geom _ ha0 (m+1)) (mul_nonneg hK1n hE0n)
  have hE : E0 ≤ Real.exp (-decay*μ) := by
    rw [hE0]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left ht0 hdec
    linarith
  have hB : (height m k0 + x0 + α)/(1-α) + r*α/(1-α)^2 ≤
      (μ + r + x0 + α)/(1-α) + r*α/(1-α)^2 := by
    have := div_le_div_of_nonneg_right (show height m k0 + x0 + α ≤ μ + r + x0 + α by linarith)
      h1a.le
    linarith
  have hBpos : 0 ≤ (height m k0 + x0 + α)/(1-α) + r*α/(1-α)^2 := by
    have : 0 ≤ r*α/(1-α)^2 := by positivity
    have : 0 ≤ (height m k0 + x0 + α)/(1-α) := div_nonneg ha0 h1a.le
    linarith
  have key : K1 * E0 * ((height m k0 + x0 + α)/(1-α) + r*α/(1-α)^2) ≤
      K1 * Real.exp (-decay*μ) * ((μ + r + x0 + α)/(1-α) + r*α/(1-α)^2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hE hK1n) hB hBpos
      (mul_nonneg hK1n (Real.exp_pos _).le)
  have total := (hmass.trans hsum).trans key
  rw [div_le_iff₀ hρ] at total
  calc _ ≤ K1 * Real.exp (-decay*μ) * ((μ + r + x0 + α)/(1-α) + r*α/(1-α)^2) * ρ^m := total
    _ = _ := by ring

/-- Rational form of the lattice bracket. -/
theorem bracket_le (μ : ℝ) (hμ : -1 ≤ μ) :
    (μ + r + x0 + α)/(1-α) + r*α/(1-α)^2 ≤ 24097/10000*(μ + 3342/1000) + 5385/1000 := by
  have ha := α_bounds
  have hr := r_bounds
  have hx0 : x0 = 293/250 := rfl
  have h1 : 0 < 1 - α := by linarith
  have hA0 : 0 ≤ 1/(1-α) := div_nonneg zero_le_one h1.le
  have hA : 1/(1-α) ≤ 24097/10000 := by
    rw [div_le_iff₀ h1]
    linarith
  have e1 : (μ + r + x0 + α)/(1-α) = (μ + r + x0 + α)*(1/(1-α)) := by ring
  have e2 : r*α/(1-α)^2 = r*α*(1/(1-α))^2 := by rw [one_div, inv_pow, div_eq_mul_inv]
  have m1 : (μ + r + x0 + α)*(1/(1-α)) ≤ (μ + 3342/1000)*(24097/10000) :=
    mul_le_mul (by rw [hx0]; linarith) hA hA0 (by linarith)
  have m2 : r*α*(1/(1-α))^2 ≤ (1585/1000*(585/1000))*(24097/10000)^2 := by
    apply mul_le_mul _ (pow_le_pow_left₀ hA0 hA 2) (by positivity) (by norm_num)
    exact mul_le_mul hr.2.le ha.2.le (by linarith) (by norm_num)
  have m3 : (1585/1000*(585/1000))*(24097/10000:ℝ)^2 ≤ 5385/1000 := by norm_num
  rw [e1, e2]
  linarith

/-- An explicit rational upper bound for the entropy scale, from `tilt_weight 1 0`. -/
theorem ρ_le : ρ ≤ 203/100 := by
  have h := tilt_weight 1 0 (by norm_num)
  have hh : height 1 0 = -1 := by simp [height]
  rw [hh] at h
  simp only [pow_zero, one_mul, Nat.sub_zero, pow_one] at h
  have he : (111/83:ℝ) ≤ Real.exp (-decay * -1) := by
    rw [show -decay * (-1:ℝ) = decay by ring]
    have := Real.add_one_le_exp decay
    linarith [decay_lower]
  have hq : (369/1000:ℝ) ≤ 1 - p := by linarith [p_bounds.2]
  have hqe : (369/1000:ℝ) * (111/83) ≤ (1-p) * Real.exp (-decay * -1) :=
    mul_le_mul hq he (by norm_num) (by linarith [p_bounds.2])
  have := mul_le_mul_of_nonneg_right hqe ρ_pos.le
  linarith

theorem rate_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    RowZeroBallotConvolution.rate y ≤ RowZeroBallotConvolution.rate x := by
  unfold RowZeroBallotConvolution.rate
  apply one_div_le_one_div_of_le (mul_pos hx (Real.sqrt_pos.2 hx))
  exact mul_le_mul hxy (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg _) (hx.le.trans hxy)

/-- Comparison with the landed denominator `#rowZeroBand b ≥ M b ≥ 3.1·ρ^(b-8)·rate(b-8)`. -/
theorem final_compare (b : ℕ) (hb : 3000 < b) (c : ℝ) (hc : 0 ≤ c) (X : ℝ)
    (hX : X ≤ ρ^(b+3) * (c * RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ))) :
    X ≤ c * ((10/31) * (203/100)^11) * ((rowZeroBand b).card : ℝ) := by
  have hρ := ρ_pos
  have hlow := RowZeroRotationLower.lowerM b hb
  rw [← ρ_eq_ballotRho] at hlow
  have hM : (RowZeroBallotConvolution.M b : ℝ) ≤ (rowZeroBand b).card := by
    exact_mod_cast RowZeroBallotLeBand.M_le_rowZero b (by omega)
  have hpos : (0:ℝ) < ((b-8 : ℕ) : ℝ) := by
    have : 0 < b - 8 := by omega
    exact_mod_cast this
  have hrate : RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ) ≤
      RowZeroBallotConvolution.rate ((b-8 : ℕ) : ℝ) :=
    rate_le hpos (by exact_mod_cast (by omega : b-8 ≤ b+3))
  have hsplit : ρ^(b+3) = ρ^11 * ρ^(b-8) := by
    rw [← pow_add]
    congr 1
    omega
  have h11 : ρ^11 ≤ (203/100:ℝ)^11 := pow_le_pow_left₀ hρ.le ρ_le 11
  have hr0 : 0 ≤ RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ) := by
    unfold RowZeroBallotConvolution.rate; positivity
  calc X ≤ ρ^(b+3) * (c * RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ)) := hX
    _ ≤ ((203/100:ℝ)^11 * ρ^(b-8)) * (c * RowZeroBallotConvolution.rate ((b-8 : ℕ) : ℝ)) := by
      rw [hsplit]
      exact mul_le_mul (mul_le_mul_of_nonneg_right h11 (pow_pos hρ _).le)
        (mul_le_mul_of_nonneg_left hrate hc) (mul_nonneg hc hr0)
        (mul_nonneg (by norm_num) (pow_pos hρ _).le)
    _ = c * ((10/31) * (203/100)^11) *
          ((31/10) * ρ^(b-8) * RowZeroBallotConvolution.rate ((b-8 : ℕ) : ℝ)) := by ring
    _ ≤ c * ((10/31) * (203/100)^11) * ((rowZeroBand b).card : ℝ) :=
      mul_le_mul_of_nonneg_left (hlow.trans hM) (mul_nonneg hc (by norm_num))

/-! ## The tail theorems -/

theorem kernel_eq (b : ℕ) :
    33*(x0+1)/(((b+3:ℕ):ℝ)*√((b+3:ℕ):ℝ)) =
      71676/1000 * RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ) := by
  unfold RowZeroBallotConvolution.rate x0
  ring

/-- **Height tail.** For `b > 3000` and `λ ≥ 0`, at most
`790000·(1+λ)·e^{-decay·λ}` of the row-zero sources in band `b` have ballot height
`k·log₂3 - (b+3) > λ` at the full horizon. -/
theorem height_tail (b : ℕ) (hb : 3000 < b) (s : ℝ) (hs : 0 ≤ s) :
    (((rowZeroBand b).filter
        (fun B : ℕ => s < height (b+3) (shortcutOddCount (b+3) (4*B-1)))).card : ℝ) ≤
      790000 * (1+s) * Real.exp (-decay*s) * ((rowZeroBand b).card : ℝ) := by
  have hcount := band_card_le b (by omega)
    (fun B : ℕ => s < height (b+3) (shortcutOddCount (b+3) (4*B-1))) s (fun B _ h => h)
  have htail := cell_tail (b+3) (by omega) s (by linarith)
  have hbr := bracket_le s (by linarith)
  have hes := Real.exp_pos (-decay*s)
  have hR0 : 0 ≤ RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ) := by
    unfold RowZeroBallotConvolution.rate; positivity
  have hstep : 33*(x0+1)/(((b+3:ℕ):ℝ)*√((b+3:ℕ):ℝ)) * Real.exp (-decay*s) *
      ((s + r + x0 + α)/(1-α) + r*α/(1-α)^2) ≤
      (1004*(1+s)*Real.exp (-decay*s)) * RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ) := by
    rw [kernel_eq]
    have hb14 : (s + r + x0 + α)/(1-α) + r*α/(1-α)^2 ≤ 14*(1+s) := by linarith
    have hP : 0 ≤ 71676/1000 * RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ) *
        Real.exp (-decay*s) := mul_nonneg (mul_nonneg (by norm_num) hR0) hes.le
    calc _ ≤ 71676/1000 * RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ) *
          Real.exp (-decay*s) * (14*(1+s)) := mul_le_mul_of_nonneg_left hb14 hP
      _ = (71676/1000*14) * ((1+s) * Real.exp (-decay*s) *
          RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ)) := by ring
      _ ≤ 1004 * ((1+s) * Real.exp (-decay*s) *
          RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num)
          (mul_nonneg (mul_nonneg (by linarith) hes.le) hR0)
      _ = _ := by ring
  have hX := hcount.trans (htail.trans (mul_le_mul_of_nonneg_left hstep (pow_pos ρ_pos _).le))
  have hc : 0 ≤ 1004*(1+s)*Real.exp (-decay*s) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hes.le
  have hf := final_compare b hb _ hc _ hX
  have hconst : (1004:ℝ) * ((10/31) * (203/100)^11) ≤ 790000 := by norm_num
  have hcard : (0:ℝ) ≤ (rowZeroBand b).card := Nat.cast_nonneg _
  have hQ : 0 ≤ (1+s) * Real.exp (-decay*s) * ((rowZeroBand b).card : ℝ) :=
    mul_nonneg (mul_nonneg (by linarith) hes.le) hcard
  calc _ ≤ _ := hf
    _ = ((1004:ℝ) * ((10/31) * (203/100)^11)) *
          ((1+s) * Real.exp (-decay*s) * ((rowZeroBand b).card : ℝ)) := by ring
    _ ≤ 790000 * ((1+s) * Real.exp (-decay*s) * ((rowZeroBand b).card : ℝ)) :=
      mul_le_mul_of_nonneg_right hconst hQ
    _ = _ := by ring

/-- **Overshoot tail on row-zero sources.** For `b > 3000` and `λ ≥ 0`,
`#{B ∈ rowZeroBand b : 2^λ·4B < T^{b+3}(4B-1)} ≤ 1010000·(1+λ)·e^{-decay·λ}·#rowZeroBand b`.
The event is `l₀ > log₂(786436) + λ` for `l₀ = log₂(196609·T^L(n)/B)`, and it contains
`l₀ > 19.585 + λ`. -/
theorem overshoot_tail (b : ℕ) (hb : 3000 < b) (s : ℝ) (hs : 0 ≤ s) :
    (((rowZeroBand b).filter (fun B : ℕ =>
        (2:ℝ)^s * (4*B : ℝ) < (shortcutStep^[b+3] (4*B-1) : ℝ))).card : ℝ) ≤
      1010000 * (1+s) * Real.exp (-decay*s) * ((rowZeroBand b).card : ℝ) := by
  have hcount := band_card_le b (by omega)
    (fun B : ℕ => (2:ℝ)^s * (4*B : ℝ) < (shortcutStep^[b+3] (4*B-1) : ℝ)) (s-1)
    (fun B hB hev => overshoot_height (by omega) hB hev)
  have htail := cell_tail (b+3) (by omega) (s-1) (by linarith)
  have hbr := bracket_le (s-1) (by linarith)
  have hes := Real.exp_pos (-decay*s)
  have hdec0 : 0 ≤ decay := le_trans (by norm_num) decay_lower
  have hexp : Real.exp (-decay*(s-1)) ≤ 14897/10000 * Real.exp (-decay*s) := by
    rw [show -decay*(s-1) = decay + (-decay*s) by ring, Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ hes.le
    refine le_trans (Real.exp_le_exp.mpr ?_) exp_start
    have hx0 : x0 = 293/250 := rfl
    rw [hx0]
    linarith
  have hR0 : 0 ≤ RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ) := by
    unfold RowZeroBallotConvolution.rate; positivity
  have hstep : 33*(x0+1)/(((b+3:ℕ):ℝ)*√((b+3:ℕ):ℝ)) * Real.exp (-decay*(s-1)) *
      ((s - 1 + r + x0 + α)/(1-α) + r*α/(1-α)^2) ≤
      (1288*(1+s)*Real.exp (-decay*s)) * RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ) := by
    rw [kernel_eq]
    have hb12 : (s - 1 + r + x0 + α)/(1-α) + r*α/(1-α)^2 ≤ 12*(1+s) := by linarith
    have hP : 0 ≤ 71676/1000 * RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ) *
        Real.exp (-decay*(s-1)) := mul_nonneg (mul_nonneg (by norm_num) hR0) (Real.exp_pos _).le
    have hP2 : 0 ≤ 71676/1000 * RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ) :=
      mul_nonneg (by norm_num) hR0
    calc _ ≤ 71676/1000 * RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ) *
          Real.exp (-decay*(s-1)) * (12*(1+s)) := mul_le_mul_of_nonneg_left hb12 hP
      _ ≤ 71676/1000 * RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ) *
          (14897/10000 * Real.exp (-decay*s)) * (12*(1+s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hP2) (by linarith)
      _ = (71676/1000*(14897/10000)*12) * ((1+s) * Real.exp (-decay*s) *
          RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ)) := by ring
      _ ≤ 1288 * ((1+s) * Real.exp (-decay*s) *
          RowZeroBallotConvolution.rate ((b+3 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num)
          (mul_nonneg (mul_nonneg (by linarith) hes.le) hR0)
      _ = _ := by ring
  have hX := hcount.trans (htail.trans (mul_le_mul_of_nonneg_left hstep (pow_pos ρ_pos _).le))
  have hc : 0 ≤ 1288*(1+s)*Real.exp (-decay*s) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hes.le
  have hf := final_compare b hb _ hc _ hX
  have hconst : (1288:ℝ) * ((10/31) * (203/100)^11) ≤ 1010000 := by norm_num
  have hcard : (0:ℝ) ≤ (rowZeroBand b).card := Nat.cast_nonneg _
  have hQ : 0 ≤ (1+s) * Real.exp (-decay*s) * ((rowZeroBand b).card : ℝ) :=
    mul_nonneg (mul_nonneg (by linarith) hes.le) hcard
  calc _ ≤ _ := hf
    _ = ((1288:ℝ) * ((10/31) * (203/100)^11)) *
          ((1+s) * Real.exp (-decay*s) * ((rowZeroBand b).card : ℝ)) := by ring
    _ ≤ 1010000 * ((1+s) * Real.exp (-decay*s) * ((rowZeroBand b).card : ℝ)) :=
      mul_le_mul_of_nonneg_right hconst hQ
    _ = _ := by ring

open Classical in
/-- **Overshoot tail on S⁰ ∩ Residual4.** The same event inside the literal `Residual4` is
at most `4040000·(1+λ)·e^{-decay·λ}·survivors b`, where
`RowZeroResidualShare.survivors b = #((rowZeroBand b).filter Residual4)`. -/
theorem overshoot_tail_residual4 (b : ℕ) (hb : 3000 < b) (s : ℝ) (hs : 0 ≤ s) :
    (((rowZeroBand b).filter (fun B : ℕ => TriplingFullHorizonResidual.Residual4 B ∧
        (2:ℝ)^s * (4*B : ℝ) < (shortcutStep^[b+3] (4*B-1) : ℝ))).card : ℝ) ≤
      4040000 * (1+s) * Real.exp (-decay*s) * (RowZeroResidualShare.survivors b : ℝ) := by
  have h1 := overshoot_tail b hb s hs
  have hsub : ((rowZeroBand b).filter (fun B : ℕ => TriplingFullHorizonResidual.Residual4 B ∧
        (2:ℝ)^s * (4*B : ℝ) < (shortcutStep^[b+3] (4*B-1) : ℝ))).card ≤
      ((rowZeroBand b).filter (fun B : ℕ =>
        (2:ℝ)^s * (4*B : ℝ) < (shortcutStep^[b+3] (4*B-1) : ℝ))).card := by
    apply Finset.card_le_card
    intro B hB
    rw [Finset.mem_filter] at hB ⊢
    exact ⟨hB.1, hB.2.2⟩
  have h4 : ((rowZeroBand b).card : ℝ) ≤ 4 * (RowZeroResidualShare.survivors b : ℝ) := by
    exact_mod_cast (RowZeroResidualShare.analytic hb).2
  have hes := Real.exp_pos (-decay*s)
  have hc : 0 ≤ 1010000 * (1+s) * Real.exp (-decay*s) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hes.le
  calc _ ≤ (((rowZeroBand b).filter (fun B : ℕ =>
        (2:ℝ)^s * (4*B : ℝ) < (shortcutStep^[b+3] (4*B-1) : ℝ))).card : ℝ) := by
          exact_mod_cast hsub
    _ ≤ _ := h1
    _ ≤ 1010000 * (1+s) * Real.exp (-decay*s) * (4 * (RowZeroResidualShare.survivors b : ℝ)) :=
      mul_le_mul_of_nonneg_left h4 hc
    _ = _ := by ring

/-- The exact rate `decay/ln 2 ≈ 0.48808` dominates the rational rate `12/25`. -/
theorem exp_decay_le (s : ℝ) (hs : 0 ≤ s) :
    Real.exp (-decay*s) ≤ (2:ℝ)^(-(12/25)*s) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  have h2 := Real.log_two_lt_d9
  norm_num at h2
  have hd := decay_lower
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hd), mul_nonneg hs (sub_nonneg.mpr h2.le)]

end CollatzConjecture.RowZeroOvershootTail

#print axioms CollatzConjecture.RowZeroOvershootTail.height_tail
#print axioms CollatzConjecture.RowZeroOvershootTail.overshoot_tail
#print axioms CollatzConjecture.RowZeroOvershootTail.overshoot_tail_residual4
#print axioms CollatzConjecture.RowZeroOvershootTail.exp_decay_le
