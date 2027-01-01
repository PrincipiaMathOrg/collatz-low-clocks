import Collatz.Community.Ledger.OriginalSparseRow18717Normalization
import Collatz.Community.Ledger.AdjacentMergeRow18717
import Collatz.Community.Ledger.TriplingFullHorizonProgression

/-! # Row 18717 after the positive normalizations: the exact remaining classes and phase zero

Part lean-dd7e31311a50, second module. Uses the row data of `OriginalSparseRow18717Normalization`
(`src`, `par`, `g0`, `nrm`, `Exit`, `Deleted`) and the adjacent replay of part lean-eba176e3ecbd
(`AdjacentMergeRow18717.adjacent_values`, `three_pow_mod_four`, `upper_merge`, `step_even`,
`step_odd`); it re-proves neither.

* `remaining_iff`: for every cofactor `t`, the parent `par t` is outside `Deleted` exactly when
  `g₀ ≡ 3 mod 4` (phase zero with `k ≥ 2`, either orientation; `t ≡ 2 mod 4`) or some stage of
  the normalization is divisible by four (`ZeroStage`). That such a source is not live is the
  four-exit classification n-aee4b74f01 (part lean-91e25c059461); it is not used or proved here.
  `stages_end`: the normalization always ends, odd or divisible by four.
* Phase zero, merged orientation (`MergedZero t k q`: `g₀ + 1 = 2^k q`, `k ≥ 2`,
  `q ≡ 3^k mod 4`, equivalently `3^(k-1) q ≡ 3 mod 4`), from findings n-1206a73cfb and
  n-7c61cc7252 (@kelvinleung):
  - `segment_values`, `segment_tail`: the upper arm from `g₀ - 1` (clock 30) to the merge point
    (clock `32+k`): `T^(30+j) = 3^(j-1) 2^(k-j) q - 1` for `1 ≤ j ≤ k`, then `(Y-1)/2` and
    `(3Y-1)/4`, `Y = 3^(k-1) q`.
  - `premerge_min`: the exact minimum of the segment (clocks 30 to `32+k`) is
    `min (2^(k-1) q - 1) ((Y-1)/2)`, attained; it is `(3q-1)/2` at clock 33 for `k = 2`
    (`premerge_min_two`) and `(g₀-1)/2` at clock 31 for `k ≥ 3` (`premerge_min_three`); in all
    cases it is at least `n + 2`.
  - `early_bound`: for clocks `0..30` the upper arm is at least `n + 2` (every cofactor).
  - `merge_gap`: after the merge the upper arm equals the source shifted by the constant 16 clocks,
    `T^j (9B-1) = T^(j-16) n` for every `j ≥ 32+k`.
  - `no_forward_payment`: if the source `n` is live (`FullHorizonOccupancy.Live`), then for every
    clock `j ≤ Nat.size n + 16`, `n ≤ T^j (9B-1)` and `B < 196609 T^j (9B-1)`: no pure forward
    receipt of the upper arm fits the literal original fee through that horizon.

Nothing here pays the merged phase-zero comparison; it records why the ordinary forward upper arm
cannot pay it at the original fee within the source horizon. -/

namespace CollatzConjecture.OriginalSparseRow18717PhaseZero

open Function
open OriginalSparseRow18717Normalization (src par g0 nrm Exit Deleted upper30 nrm_facts)
open FullHorizonOccupancy (Live)

/-! ## 1. The exact remaining classes of the row -/

/-- A stage divisible by four before any odd exit. -/
def ZeroStage (g : ℕ) : Prop := ∃ i, (∀ h < i, nrm^[h] g % 4 = 2) ∧ nrm^[i] g % 4 = 0

/-- The normalization of any `g > 2` ends at an odd stage or at a stage divisible by four. -/
theorem stages_end : ∀ g, 2 < g → ∃ i, (∀ h < i, nrm^[h] g % 4 = 2) ∧
    (nrm^[i] g % 2 = 1 ∨ nrm^[i] g % 4 = 0) := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg
    by_cases h2 : g % 4 = 2
    · have f := nrm_facts h2
      obtain ⟨i, pre, fin⟩ := ih (nrm g) (by omega) (by omega)
      refine ⟨i+1, fun h hh => ?_, ?_⟩
      · rcases h with _ | h
        · simpa using h2
        · rw [iterate_succ_apply]
          exact pre h (by omega)
      · rw [iterate_succ_apply]
        exact fin
    · exact ⟨0, fun h hh => absurd hh (by omega), by simp only [iterate_zero, id]; omega⟩

theorem par_inj {t t' : ℕ} (h : par t = par t') : t = t' := by
  unfold par src at h
  omega

theorem deleted_iff (t : ℕ) :
    Deleted (par t) ↔ (∃ i, 1 ≤ i ∧ Exit (g0 t) i) ∨ g0 t % 4 = 1 := by
  constructor
  · rintro (⟨t', i, hi, ex, e⟩ | ⟨t', h, e⟩)
    · rw [par_inj e]
      exact Or.inl ⟨i, hi, ex⟩
    · rw [par_inj e]
      exact Or.inr h
  · rintro (⟨i, hi, ex⟩ | h)
    · exact Or.inl ⟨t, i, hi, ex, rfl⟩
    · exact Or.inr ⟨t, h, rfl⟩

/-- **The exact remaining classes of row 18717** after `Deleted`: phase zero with `k ≥ 2`
(`g₀ ≡ 3 mod 4`, both orientations) or a stage divisible by four. -/
theorem remaining_iff (t : ℕ) : ¬ Deleted (par t) ↔ g0 t % 4 = 3 ∨ ZeroStage (g0 t) := by
  rw [deleted_iff]
  have g2 : 2 < g0 t := by unfold g0; omega
  constructor
  · intro nd
    have n1 : ¬ g0 t % 4 = 1 := fun h => nd (Or.inr h)
    obtain ⟨i, pre, fin⟩ := stages_end (g0 t) g2
    rcases fin with odd | zero
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · left
        simp only [iterate_zero, id] at odd
        omega
      · exact absurd (Or.inl ⟨i, hi, pre, odd⟩) nd
    · exact Or.inr ⟨i, pre, zero⟩
  · rintro (h3 | ⟨j, prej, zj⟩) (⟨i', hi', pre', odd'⟩ | h1)
    · have h0 := pre' 0 (by omega)
      simp only [iterate_zero, id] at h0
      omega
    · omega
    · rcases lt_trichotomy j i' with hlt | heq | hgt
      · have := pre' j hlt
        omega
      · subst heq
        omega
      · have := prej i' hgt
        omega
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [iterate_zero, id] at zj
        omega
      · have h0 := prej 0 hj
        simp only [iterate_zero, id] at h0
        omega

/-! ## 2. Phase zero, merged orientation: the premerge segment -/

/-- Phase zero with `k ≥ 2` in the merged orientation (`q ≡ 3^k mod 4`, i.e. `3^(k-1) q ≡ 3`). -/
def MergedZero (t k q : ℕ) : Prop := 2 ≤ k ∧ g0 t + 1 = 2^k * q ∧ q % 4 = 3^k % 4

theorem merged_Y {k q : ℕ} (hk : 1 ≤ k) (hq : q % 4 = 3^k % 4) : (3^(k-1) * q) % 4 = 3 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [show j+1-1 = j by omega]
  rw [pow_succ, Nat.mul_mod] at hq
  rw [Nat.mul_mod]
  rcases AdjacentMergeRow18717.three_pow_mod_four j with h | h <;> rw [h] at hq ⊢ <;> omega

theorem merged_Y_iff {k q : ℕ} (hk : 1 ≤ k) : q % 4 = 3^k % 4 ↔ (3^(k-1) * q) % 4 = 3 := by
  refine ⟨merged_Y hk, fun hY => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [show j+1-1 = j by omega, Nat.mul_mod] at hY
  rw [pow_succ, Nat.mul_mod (3^j) 3]
  rcases AdjacentMergeRow18717.three_pow_mod_four j with h | h <;> rw [h] at hY ⊢ <;> omega

private theorem split_q_pos {t k q : ℕ} (hs : g0 t + 1 = 2^k * q) : 0 < q := by
  rcases Nat.eq_zero_or_pos q with rfl | h
  · rw [Nat.mul_zero] at hs
    omega
  · exact h

/-- The segment values `T^(30+j) (9B-1) = 3^(j-1) 2^(k-j) q - 1`, `1 ≤ j ≤ k`. -/
theorem segment_values {t k q j : ℕ} (hs : g0 t + 1 = 2^k * q) (hj : 1 ≤ j) (hjk : j ≤ k) :
    shortcutStep^[30+j] (9*par t - 1) = 3^(j-1) * 2^(k-j) * q - 1 := by
  rw [show 30+j = j+30 by ring, iterate_add_apply, upper30,
    show g0 t - 1 = 2^k*q - 2 by omega]
  exact (AdjacentMergeRow18717.adjacent_values k q j (split_q_pos hs) hj hjk).1

/-- The last two premerge states: `(Y-1)/2` at clock `31+k` and `(3Y-1)/4` at clock `32+k`. -/
theorem segment_tail {t k q : ℕ} (hk : 1 ≤ k) (hs : g0 t + 1 = 2^k * q)
    (hY : (3^(k-1) * q) % 4 = 3) :
    shortcutStep^[31+k] (9*par t - 1) = (3^(k-1) * q - 1)/2 ∧
      shortcutStep^[32+k] (9*par t - 1) = (3 * (3^(k-1) * q) - 1)/4 := by
  have hk' := segment_values (j := k) hs hk le_rfl
  rw [Nat.sub_self, pow_zero, Nat.mul_one] at hk'
  obtain ⟨a, ha⟩ : ∃ a, 3^(k-1) * q = 4*a+3 := ⟨(3^(k-1) * q)/4, by omega⟩
  rw [ha] at hk' ⊢
  have e1 : shortcutStep^[31+k] (9*par t - 1) = 2*a+1 := by
    rw [show 31+k = 1+(30+k) by ring, iterate_add_apply, hk',
      show 4*a+3-1 = 2*(2*a+1) by omega, iterate_one, AdjacentMergeRow18717.step_even]
  have e2 : shortcutStep^[32+k] (9*par t - 1) = 3*a+2 := by
    rw [show 32+k = 1+(31+k) by ring, iterate_add_apply, e1, iterate_one,
      AdjacentMergeRow18717.step_odd]
  rw [e1, e2]
  constructor <;> omega

private theorem two_le_three_pow (j : ℕ) : 2^j ≤ 3^j :=
  Nat.pow_le_pow_left (by norm_num) j

private theorem pow_two_le_three {k : ℕ} (hk : 3 ≤ k) : 2^k ≤ 3^(k-1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+3 := ⟨k-3, by omega⟩
  have h := two_le_three_pow m
  calc 2^(m+3) = 8 * 2^m := by ring
    _ ≤ 9 * 3^m := by omega
    _ = 3^(m+3-1) := by rw [show m+3-1 = m+2 by omega]; ring

private theorem two_split {k q : ℕ} (hk : 1 ≤ k) : 2^k * q = 2 * (2^(k-1) * q) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
  rw [show m+1-1 = m by omega, pow_succ]
  ring

private theorem three_split {k q : ℕ} (hk : 2 ≤ k) : 3 * (2^k * q) ≤ 4 * (3^(k-1) * q) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+2 := ⟨k-2, by omega⟩
  rw [show m+2-1 = m+1 by omega]
  have h := Nat.mul_le_mul_left 12 (Nat.mul_le_mul_right q (two_le_three_pow m))
  calc 3 * (2^(m+2) * q) = 12 * (2^m * q) := by ring
    _ ≤ 12 * (3^m * q) := h
    _ = 4 * (3^(m+1) * q) := by ring

private theorem value_ge {k q j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    2^(k-1) * q ≤ 3^(j-1) * 2^(k-j) * q := by
  have e : 2^(k-1) = 2^(j-1) * 2^(k-j) := by
    rw [← pow_add, show j-1+(k-j) = k-1 by omega]
  rw [e]
  exact Nat.mul_le_mul_right q (Nat.mul_le_mul_right _ (two_le_three_pow _))

/-- The premerge minimum `min (2^(k-1) q - 1) ((3^(k-1) q - 1)/2)`. -/
def pmin (k q : ℕ) : ℕ := min (2^(k-1)*q - 1) ((3^(k-1)*q - 1)/2)

/-- Every state of the merged phase-zero segment (upper clocks 30 to `32+k`) is at least `pmin`. -/
theorem premerge_le {t k q : ℕ} (h : MergedZero t k q) {j : ℕ} (hj : j ≤ k+2) :
    pmin k q ≤ shortcutStep^[30+j] (9*par t - 1) := by
  obtain ⟨hk, hs, hq⟩ := h
  have two := two_split (q := q) (show 1 ≤ k by omega)
  unfold pmin
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [Nat.add_zero, upper30]
    exact (min_le_left _ _).trans (by omega)
  · by_cases hjk : j ≤ k
    · rw [segment_values hs hj0 hjk]
      have le := value_ge (q := q) hj0 hjk
      exact (min_le_left _ _).trans (by omega)
    · have hY := merged_Y (show 1 ≤ k by omega) hq
      obtain ⟨tail1, tail2⟩ := segment_tail (show 1 ≤ k by omega) hs hY
      rcases (show j = k+1 ∨ j = k+2 by omega) with rfl | rfl
      · rw [show 30+(k+1) = 31+k by ring, tail1]
        exact min_le_right _ _
      · rw [show 30+(k+2) = 32+k by ring, tail2]
        exact (min_le_right _ _).trans (by omega)

/-- `k = 2`: the minimum is `(3q-1)/2`, at upper clock 33. -/
theorem premerge_min_two {t q : ℕ} (h : MergedZero t 2 q) :
    pmin 2 q = (3*q - 1)/2 ∧ shortcutStep^[33] (9*par t - 1) = (3*q - 1)/2 := by
  obtain ⟨_, hs, hq⟩ := h
  have hY := merged_Y (show 1 ≤ 2 by omega) hq
  have tail := (segment_tail (show 1 ≤ 2 by omega) hs hY).1
  have qp := split_q_pos hs
  have e3 : (3:ℕ)^(2-1) = 3 := by norm_num
  have e2 : (2:ℕ)^(2-1) = 2 := by norm_num
  rw [e3] at tail
  unfold pmin
  rw [e3, e2, min_eq_right (by omega)]
  exact ⟨rfl, tail⟩

/-- `k ≥ 3`: the minimum is `2^(k-1) q - 1 = (g₀-1)/2`, at upper clock 31. -/
theorem premerge_min_three {t k q : ℕ} (h : MergedZero t k q) (hk : 3 ≤ k) :
    pmin k q = (g0 t - 1)/2 ∧ shortcutStep^[31] (9*par t - 1) = (g0 t - 1)/2 := by
  obtain ⟨_, hs, _⟩ := h
  have v := segment_values (j := 1) hs le_rfl (by omega)
  rw [show 1-1 = 0 by rfl, pow_zero, Nat.one_mul] at v
  have two := two_split (q := q) (show 1 ≤ k by omega)
  have le' : 2^k * q ≤ 3^(k-1) * q := Nat.mul_le_mul_right q (pow_two_le_three hk)
  unfold pmin
  rw [min_eq_left (by omega)]
  refine ⟨by omega, ?_⟩
  rw [show 31 = 30+1 by rfl, v]
  omega

/-- The minimum is attained on the segment. -/
theorem premerge_attained {t k q : ℕ} (h : MergedZero t k q) :
    ∃ j ≤ k+2, shortcutStep^[30+j] (9*par t - 1) = pmin k q := by
  by_cases k2 : k = 2
  · subst k2
    obtain ⟨e, v⟩ := premerge_min_two h
    exact ⟨3, by omega, by rw [e]; exact v⟩
  · obtain ⟨e, v⟩ := premerge_min_three h (by have := h.1; omega)
    exact ⟨1, by omega, by rw [e]; exact v⟩

/-- The premerge minimum is at least `n + 2`. -/
theorem premerge_floor {t k q : ℕ} (h : MergedZero t k q) : src t + 2 ≤ pmin k q := by
  obtain ⟨hk, hs, _⟩ := h
  have two := two_split (q := q) (show 1 ≤ k by omega)
  have three := three_split (q := q) hk
  have e : g0 t + 1 = 2 * (2^(k-1) * q) := hs.trans two
  -- keep `g0 t` atomic here: `omega` is slow on `410843670 + 3^18 t = 2 X` (a parity split)
  have h2 : 2 * (src t + 3) ≤ 2 * (2^(k-1) * q) := by
    rw [← e]
    unfold g0 src
    omega
  have A : src t + 3 ≤ 2^(k-1) * q := Nat.le_of_mul_le_mul_left h2 (by norm_num)
  have h4 : 4 * (2 * (src t + 2) + 1) ≤ 4 * (3^(k-1) * q) := by
    refine le_trans ?_ three
    rw [← hs]
    unfold g0 src
    omega
  have Bv : 2 * (src t + 2) + 1 ≤ 3^(k-1) * q := Nat.le_of_mul_le_mul_left h4 (by norm_num)
  unfold pmin
  refine le_min ?_ ?_
  · exact Nat.le_sub_one_of_lt A
  · exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)

/-- **The exact finite premerge minimum** of the merged phase-zero segment. -/
theorem premerge_min {t k q : ℕ} (h : MergedZero t k q) :
    (∀ j ≤ k+2, pmin k q ≤ shortcutStep^[30+j] (9*par t - 1)) ∧
      (∃ j ≤ k+2, shortcutStep^[30+j] (9*par t - 1) = pmin k q) ∧ src t + 2 ≤ pmin k q :=
  ⟨fun _ hj => premerge_le h hj, premerge_attained h, premerge_floor h⟩

/-! ## 3. The upper arm before clock 30 -/

private def U0 : ℕ := 201710118513113

set_option maxRecDepth 16384 in
private theorem early_checked : ∀ j : Fin 31, 113994525 ≤ shortcutStep^[j.val] U0 ∧
    107495424 ≤ shortcutSlope j.val U0 * 2^(30-j.val) * 177147 := by
  decide +kernel

/-- For clocks `0..30` the upper arm of every row parent is at least `n + 2`. -/
theorem early_bound (t : ℕ) {j : ℕ} (hj : j ≤ 30) :
    src t + 2 ≤ shortcutStep^[j] (9*par t - 1) := by
  have e : 9*par t - 1 = U0 + 2^j*(2^(30-j)*177147*t) := by
    have hc : 2^j * 2^(30-j) = 1073741824 := by
      rw [← pow_add, show j + (30-j) = 30 by omega]
      norm_num
    rw [show 2^j*(2^(30-j)*177147*t) = (2^j*2^(30-j))*177147*t by ring, hc]
    unfold par src U0
    omega
  rw [e, shortcutIterate_add_pow]
  obtain ⟨b, s⟩ : 113994525 ≤ shortcutStep^[j] U0 ∧
      107495424 ≤ shortcutSlope j U0 * 2^(30-j) * 177147 := early_checked ⟨j, by omega⟩
  have hs : 107495424 * t ≤ shortcutSlope j U0 * (2^(30-j) * 177147 * t) := by
    rw [show shortcutSlope j U0 * (2^(30-j) * 177147 * t) =
      (shortcutSlope j U0 * 2^(30-j) * 177147) * t by ring]
    exact Nat.mul_le_mul_right t s
  unfold src
  omega

/-! ## 4. After the merge: the constant gap of 16 clocks -/

/-- After the merge the upper arm is the source shifted by 16 clocks. -/
theorem merge_gap {t k q : ℕ} (h : MergedZero t k q) {j : ℕ} (hj : 32+k ≤ j) :
    shortcutStep^[j] (9*par t - 1) = shortcutStep^[j-16] (src t) := by
  obtain ⟨hk, hs, hq⟩ := h
  have hy : 410843670 + 3^18*t = 2^k*q := by
    rw [show (3:ℕ)^18 = 387420489 by norm_num]
    unfold g0 at hs
    omega
  have m : shortcutStep^[32+k] (9*par t - 1) = shortcutStep^[16+k] (src t) :=
    AdjacentMergeRow18717.upper_merge t k q (by omega) hy hq
  obtain ⟨d, rfl⟩ : ∃ d, j = d + (32+k) := ⟨j-(32+k), by omega⟩
  rw [show d+(32+k)-16 = d+(16+k) by omega, iterate_add_apply shortcutStep d (32+k),
    iterate_add_apply shortcutStep d (16+k), m]

private theorem size_eq {m : ℕ} (hm : 0 < m) : Nat.size m = m.log2+1 := by
  apply Nat.le_antisymm
  · exact Nat.size_le.mpr ((Nat.log2_lt hm.ne').mp (Nat.lt_succ_self _))
  · apply Nat.succ_le_of_lt
    apply Nat.lt_size.mpr
    by_contra! h
    exact (Nat.lt_irrefl _) ((Nat.log2_lt hm.ne').mpr h)

/-- **No pure forward payment through `Nat.size n + 16`** on the merged phase-zero exits of a
live source: every upper state at clocks `0..Nat.size n + 16` is at least `n`, hence costs more
than `B` at the literal original fee. -/
theorem no_forward_payment {t k q : ℕ} (h : MergedZero t k q) (live : Live (src t)) :
    ∀ j ≤ Nat.size (src t) + 16, src t ≤ shortcutStep^[j] (9*par t - 1) ∧
      par t < 196609 * shortcutStep^[j] (9*par t - 1) := by
  intro j hj
  have ge : src t ≤ shortcutStep^[j] (9*par t - 1) := by
    by_cases h30 : j ≤ 30
    · exact (Nat.le_add_right _ 2).trans (early_bound t h30)
    · by_cases hm : j ≤ 32 + k
      · obtain ⟨low, -, bound⟩ := premerge_min h
        have := low (j-30) (by omega)
        rw [show 30+(j-30) = j by omega] at this
        exact (Nat.le_add_right _ 2).trans (bound.trans this)
      · rw [merge_gap h (by omega)]
        have hsz := size_eq live.1
        exact live.2 (j-16) (by omega)
  refine ⟨ge, ?_⟩
  have pe : par t = 196608 * src t + 212362 := rfl
  have nb : 113994523 ≤ src t := by unfold src; omega
  omega

#print axioms stages_end
#print axioms remaining_iff
#print axioms merged_Y_iff
#print axioms segment_values
#print axioms segment_tail
#print axioms premerge_min
#print axioms premerge_min_two
#print axioms premerge_min_three
#print axioms early_bound
#print axioms merge_gap
#print axioms no_forward_payment

end CollatzConjecture.OriginalSparseRow18717PhaseZero
