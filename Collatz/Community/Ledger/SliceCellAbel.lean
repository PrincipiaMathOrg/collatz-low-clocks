import Mathlib

/-!
# CH(0): the per-cell lift-variance identity and the period-3 Abel identity

Finite algebra behind items 3 and 6 of note n-a787a152ab (conditional geometric mixing under
CH(0)), as derived in struct-CH items 1–2 and confirmed by critic-293.

Notation of n-a787a152ab: `D = Q_{=k} − 2·Q_{≥k+1}` over ordered off-diagonal pairs, i.e.
`D = Q^off_k − 3·Q^off_{k+1}`, where `Q^off_k` counts ordered pairs `x ≠ y` with
`N x ≡ N y (mod 3^k)`. CH(0) is `D ≥ 0`.

## Per-cell form (n-a787a152ab item 3)
A cell (a class mod `3^k`) with `n` points split into its three lifts mod `3^{k+1}` with counts
`a₀, a₁, a₂` contributes `(n² − n) − 3·Σ (aⱼ² − aⱼ) = n² + 2n − 3·Σ aⱼ² = 2n − 3V`, where
`V = Σ (aⱼ − n/3)²` is the within-cell lift variance (`cell_D_eq`, `cell_D_eq_variance`).
Since `3·Σ aⱼ² ≥ n²`, each cell contributes at most `2n` (`cell_D_le`).

For an arbitrary finite set `s` with a cell map and a lift map into `Fin 3`:
* `pairD_eq_sum_cells`: `D = Σ_cells (n_c² + 2 n_c − 3 Σⱼ a_{c,j}²)`;
* `pairD_le`: `D ≤ 2·|s|` (so `occ·X ≥ −2`);
* `modD_le`: the concrete form with `N : α → ℕ`, cells mod `3^k` and lifts mod `3^{k+1}`:
  `Q^off_k − 3·Q^off_{k+1} ≤ 2·|s|`.

## Abel form (n-a787a152ab item 3; struct-CH item 2)
With `c = (1, 1, −2)` 3-periodic (`c d = −2` iff `3 ∣ d`) and `ρ d` the number of ordered
same-cell pairs at real distance `2d·3^k` (`ρ 0 = 0`, finite support):
* `abel_second`: `Σ_d c(d)ρ(d) = ρ(1) + Σ_b [ρ(3b+2) − 2ρ(3b+3) + ρ(3b+4)]`;
* `abel_first`: `Σ_d c(d)ρ(d) = Σ_d C(d)(ρ(d) − ρ(d+1))` with `C = (0, 1, 2)` by `d mod 3`;
* `sum_nonneg_of_antitone`: `ρ` non-increasing on `d ≥ 1` ⇒ `Σ_d c(d)ρ(d) ≥ 0`, i.e. CH(0).
-/

namespace CollatzConjecture.Ceiling.SliceCellAbel
open Finset

/-! ## Per-cell algebra -/

/-- The contribution of one cell with lift counts `a₀ a₁ a₂`:
`Q^off_k − 3 Q^off_{k+1}` restricted to the cell. -/
def cellD (a₀ a₁ a₂ : ℤ) : ℤ :=
  ((a₀ + a₁ + a₂) ^ 2 - (a₀ + a₁ + a₂)) - 3 * ((a₀ ^ 2 - a₀) + (a₁ ^ 2 - a₁) + (a₂ ^ 2 - a₂))

/-- `D_cell = n² + 2n − 3 Σ aⱼ²` with `n = a₀ + a₁ + a₂`. -/
theorem cell_D_eq (a₀ a₁ a₂ : ℤ) :
    cellD a₀ a₁ a₂ = (a₀ + a₁ + a₂) ^ 2 + 2 * (a₀ + a₁ + a₂) - 3 * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) := by
  unfold cellD; ring

/-- n-a787a152ab item 3 (struct-CH item 1): `D_cell = 2n − 3V`, with
`V = Σ (aⱼ − n/3)²` the within-cell lift variance. -/
theorem cell_D_eq_variance (a₀ a₁ a₂ : ℤ) :
    (cellD a₀ a₁ a₂ : ℚ) = 2 * (a₀ + a₁ + a₂)
      - 3 * (((a₀ : ℚ) - (a₀ + a₁ + a₂) / 3) ^ 2 + ((a₁ : ℚ) - (a₀ + a₁ + a₂) / 3) ^ 2
        + ((a₂ : ℚ) - (a₀ + a₁ + a₂) / 3) ^ 2) := by
  unfold cellD; push_cast; ring

/-- Each cell contributes at most `2n`. -/
theorem cell_D_le (a₀ a₁ a₂ : ℤ) : cellD a₀ a₁ a₂ ≤ 2 * (a₀ + a₁ + a₂) := by
  rw [cell_D_eq]
  nlinarith [sq_nonneg (a₀ - a₁), sq_nonneg (a₁ - a₂), sq_nonneg (a₀ - a₂)]

/-- `3 Σ aⱼ² ≥ (Σ aⱼ)²` for three terms. -/
theorem sq_sum_le_three (f : Fin 3 → ℤ) : (∑ j, f j) ^ 2 ≤ 3 * ∑ j, f j ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 1 - f 2), sq_nonneg (f 0 - f 2)]

/-! ## Pair counts over a finite set -/

variable {α β : Type*} [DecidableEq β]

/-- Ordered off-diagonal pairs of `s` with the same `cell`. -/
def Qcell [DecidableEq α] (s : Finset α) (cell : α → β) : ℕ :=
  ((s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ cell p.1 = cell p.2)).card

/-- Ordered off-diagonal pairs of `s` with the same `cell` and the same `lift`. -/
def Qlift [DecidableEq α] (s : Finset α) (cell : α → β) (lift : α → Fin 3) : ℕ :=
  ((s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ cell p.1 = cell p.2 ∧ lift p.1 = lift p.2)).card

/-- `D = Q_{=k} − 2 Q_{≥k+1} = Qcell − 3 Qlift`. -/
def pairD [DecidableEq α] (s : Finset α) (cell : α → β) (lift : α → Fin 3) : ℤ :=
  (Qcell s cell : ℤ) - 3 * (Qlift s cell lift : ℤ)

/-- Number of points of `s` in cell `c`. -/
def ncount (s : Finset α) (cell : α → β) (c : β) : ℕ := (s.filter (fun x => cell x = c)).card

/-- Number of points of `s` in cell `c` with lift `j`. -/
def acount (s : Finset α) (cell : α → β) (lift : α → Fin 3) (c : β) (j : Fin 3) : ℕ :=
  (s.filter (fun x => cell x = c ∧ lift x = j)).card

/-- Ordered off-diagonal pairs satisfying a reflexive relation: `Σ_x #{y : R x y} − |s|`. -/
theorem card_offdiag_filter [DecidableEq α] (s : Finset α) (R : α → α → Prop) [DecidableRel R]
    (hR : ∀ x, R x x) :
    (((s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ R p.1 p.2)).card : ℤ)
      = ∑ x ∈ s, ((s.filter (fun y => R x y)).card : ℤ) - s.card := by
  have h1 : (s ×ˢ s).filter (fun p => R p.1 p.2)
      = (s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ R p.1 p.2) ∪ (s ×ˢ s).filter (fun p => p.1 = p.2) := by
    ext p; simp only [mem_filter, mem_union, mem_product]
    constructor
    · rintro ⟨hp, hr⟩
      by_cases h : p.1 = p.2
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl ⟨hp, h, hr⟩
    · rintro (⟨hp, _, hr⟩ | ⟨hp, h⟩)
      · exact ⟨hp, hr⟩
      · refine ⟨hp, ?_⟩; rw [h]; exact hR _
  have hdisj : Disjoint ((s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ R p.1 p.2))
      ((s ×ˢ s).filter (fun p => p.1 = p.2)) := by
    rw [disjoint_filter]; intro p _ h h'; exact h.1 h'
  have h2 : ((s ×ˢ s).filter (fun p => p.1 = p.2)).card = s.card := by
    have : (s ×ˢ s).filter (fun p => p.1 = p.2) = s.map ⟨fun x => (x, x), fun a b h => by
        simpa using congrArg Prod.fst h⟩ := by
      ext p; simp only [mem_filter, mem_product, mem_map]
      constructor
      · rintro ⟨⟨h1, _⟩, h⟩; exact ⟨p.1, h1, Prod.ext rfl h⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
    rw [this, card_map]
  have h3 : ((s ×ˢ s).filter (fun p => R p.1 p.2)).card
      = ∑ x ∈ s, (s.filter (fun y => R x y)).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [card_filter]
  have := card_union_of_disjoint hdisj
  rw [← h1, h2, h3] at this
  have := congrArg (Nat.cast : ℕ → ℤ) this
  push_cast at this
  linarith

theorem Qcell_eq [DecidableEq α] (s : Finset α) (cell : α → β) :
    (Qcell s cell : ℤ) = ∑ x ∈ s, (ncount s cell (cell x) : ℤ) - s.card := by
  unfold Qcell ncount
  rw [card_offdiag_filter s (fun x y => cell x = cell y) (fun _ => rfl)]
  congr 1; refine sum_congr rfl fun x _ => ?_
  congr 2; ext y; simp [eq_comm]

theorem Qlift_eq [DecidableEq α] (s : Finset α) (cell : α → β) (lift : α → Fin 3) :
    (Qlift s cell lift : ℤ) = ∑ x ∈ s, (acount s cell lift (cell x) (lift x) : ℤ) - s.card := by
  unfold Qlift acount
  rw [card_offdiag_filter s (fun x y => cell x = cell y ∧ lift x = lift y) (fun _ => ⟨rfl, rfl⟩)]
  congr 1; refine sum_congr rfl fun x _ => ?_
  congr 2; ext y; simp [eq_comm]

/-- The cell count is the sum of its three lift counts. -/
theorem ncount_eq_sum (s : Finset α) (cell : α → β) (lift : α → Fin 3) (c : β) :
    (ncount s cell c : ℤ) = ∑ j, (acount s cell lift c j : ℤ) := by
  unfold ncount acount
  rw [card_eq_sum_card_fiberwise (f := lift) (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [filter_filter]

/-- Fiberwise over cells: `Σ_{x ∈ s} f(cell x, lift x) = Σ_c Σ_j a_{c,j} f(c, j)`. -/
theorem sum_by_cell_lift (s : Finset α) (cell : α → β) (lift : α → Fin 3) (f : β → Fin 3 → ℤ) :
    ∑ x ∈ s, f (cell x) (lift x)
      = ∑ c ∈ s.image cell, ∑ j, (acount s cell lift c j : ℤ) * f c j := by
  rw [← sum_fiberwise_of_maps_to (g := cell) (t := s.image cell)
    (fun x hx => mem_image_of_mem cell hx)]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_fiberwise_of_maps_to (g := lift) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [filter_filter, acount, ← nsmul_eq_mul, ← sum_const]
  · refine sum_congr ?_ fun x hx => ?_
    · rfl
    · simp only [mem_filter] at hx; rw [hx.2.1, hx.2.2]

/-- n-a787a152ab item 3, global per-cell form:
`D = Σ_c (n_c² + 2 n_c − 3 Σⱼ a_{c,j}²) = Σ_c (2 n_c − 3 V_c)`. -/
theorem pairD_eq_sum_cells [DecidableEq α] (s : Finset α) (cell : α → β) (lift : α → Fin 3) :
    pairD s cell lift = ∑ c ∈ s.image cell,
      ((ncount s cell c : ℤ) ^ 2 + 2 * ncount s cell c - 3 * ∑ j, (acount s cell lift c j : ℤ) ^ 2) := by
  unfold pairD
  rw [Qcell_eq, Qlift_eq]
  have hn := sum_by_cell_lift s cell lift (fun c _ => (ncount s cell c : ℤ))
  have ha := sum_by_cell_lift s cell lift (fun c j => (acount s cell lift c j : ℤ))
  have hcard := sum_by_cell_lift s cell lift (fun _ _ => (1 : ℤ))
  simp only [mul_one] at hcard
  have hs : ((s.card : ℕ) : ℤ) = ∑ x ∈ s, (1 : ℤ) := by simp
  rw [hs, hcard, hn, ha]
  rw [show ∀ (A L C : ℤ), (A - C) - 3 * (L - C) = A + 2 * C - 3 * L by intros; ring,
    mul_sum, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_mul, ← ncount_eq_sum s cell lift c, mul_sum]
  simp only [sq]; ring_nf; rw [sum_mul]

/-- n-a787a152ab item 3 / struct-CH item 1 corollary: `D ≤ 2·|s|`, i.e. `occ·X ≥ −2`. -/
theorem pairD_le [DecidableEq α] (s : Finset α) (cell : α → β) (lift : α → Fin 3) :
    pairD s cell lift ≤ 2 * s.card := by
  rw [pairD_eq_sum_cells]
  have hcard : (s.card : ℤ) = ∑ c ∈ s.image cell, (ncount s cell c : ℤ) := by
    have := sum_by_cell_lift s cell lift (fun _ _ => (1 : ℤ))
    simp only [mul_one, sum_const, nsmul_eq_mul, mul_one] at this
    rw [this]; refine sum_congr rfl fun c _ => (ncount_eq_sum s cell lift c).symm
  rw [hcard, mul_sum]
  refine sum_le_sum fun c _ => ?_
  have := sq_sum_le_three (fun j => (acount s cell lift c j : ℤ))
  rw [← ncount_eq_sum s cell lift c] at this
  linarith

/-! ## The concrete residue form -/

theorem mod_pow_succ_iff (k a b : ℕ) :
    a % 3 ^ (k + 1) = b % 3 ^ (k + 1) ↔ a % 3 ^ k = b % 3 ^ k ∧ a / 3 ^ k % 3 = b / 3 ^ k % 3 := by
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ (b := 3)]
  constructor
  · intro h
    have hpos : 0 < 3 ^ k := by positivity
    have h1 : a % 3 ^ k = b % 3 ^ k := by
      have := congrArg (· % 3 ^ k) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_mod] using this
    refine ⟨h1, ?_⟩
    rw [h1] at h
    have := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left hpos this
  · rintro ⟨h1, h2⟩; rw [h1, h2]

/-- Ordered off-diagonal pairs `x ≠ y` of `s` with `N x ≡ N y (mod 3^k)`. -/
def Qoff [DecidableEq α] (s : Finset α) (N : α → ℕ) (k : ℕ) : ℕ :=
  ((s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ N p.1 % 3 ^ k = N p.2 % 3 ^ k)).card

/-- n-a787a152ab items 3 and 6, residue form: `Q^off_k − 3 Q^off_{k+1} ≤ 2·|s|`
(`D ≤ 2W`, equivalently `occ·X ≥ −2`), together with the cell identity. -/
theorem modD_eq [DecidableEq α] (s : Finset α) (N : α → ℕ) (k : ℕ) :
    (Qoff s N k : ℤ) - 3 * Qoff s N (k + 1)
      = pairD s (fun x => N x % 3 ^ k) (fun x => ⟨N x / 3 ^ k % 3, Nat.mod_lt _ (by norm_num)⟩) := by
  unfold pairD Qoff Qcell Qlift
  simp only [Fin.mk.injEq, mod_pow_succ_iff]

theorem modD_le [DecidableEq α] (s : Finset α) (N : α → ℕ) (k : ℕ) :
    (Qoff s N k : ℤ) - 3 * Qoff s N (k + 1) ≤ 2 * s.card := by
  rw [modD_eq]; exact pairD_le _ _ _

/-! ## Period-3 Abel identities -/

/-- `c = (1, 1, −2)`, 3-periodic: `c d = −2` iff `3 ∣ d`. -/
def cw (d : ℕ) : ℤ := if d % 3 = 0 then -2 else 1

/-- Partial sums of `c` from `1`: `C = (0, 1, 2)` by `d mod 3`. -/
def Cw (d : ℕ) : ℤ := if d % 3 = 0 then 0 else if d % 3 = 1 then 1 else 2

theorem Cw_nonneg (d : ℕ) : 0 ≤ Cw d := by unfold Cw; split_ifs <;> norm_num

/-- Finite Abel summation, first form, with boundary term. -/
theorem abel_first_aux (ρ : ℕ → ℤ) (h0 : ρ 0 = 0) (M : ℕ) :
    ∑ d ∈ range (M + 1), cw d * ρ d
      = ∑ d ∈ range (M + 1), Cw d * (ρ d - ρ (d + 1)) + Cw M * ρ (M + 1) := by
  induction M with
  | zero => simp [cw, Cw, h0]
  | succ M ih =>
    rw [sum_range_succ, ih, sum_range_succ (n := M + 1)]
    have hc : cw (M + 1) = Cw (M + 1) - Cw M := by
      unfold cw Cw; omega
    rw [hc]; ring

/-- n-a787a152ab item 3 / struct-CH item 2, second Abel form, exact finite version:
`Σ_{d < 3B+2} c(d)ρ(d) = ρ(1) + Σ_{b<B} [ρ(3b+2) − 2ρ(3b+3) + ρ(3b+4)]` (when `ρ 0 = 0`). -/
theorem abel_second_aux (ρ : ℕ → ℤ) (h0 : ρ 0 = 0) (B : ℕ) :
    ∑ d ∈ range (3 * B + 2), cw d * ρ d
      = ρ 1 + ∑ b ∈ range B, (ρ (3 * b + 2) - 2 * ρ (3 * b + 3) + ρ (3 * b + 4)) := by
  induction B with
  | zero => simp [cw, h0, sum_range_succ]
  | succ B ih =>
    rw [show 3 * (B + 1) + 2 = 3 * B + 2 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    have e1 : cw (3 * B + 2) = 1 := by unfold cw; omega
    have e2 : cw (3 * B + 2 + 1) = -2 := by unfold cw; omega
    have e3 : cw (3 * B + 2 + 1 + 1) = 1 := by unfold cw; omega
    rw [e1, e2, e3, show 3 * B + 2 + 1 = 3 * B + 3 by ring,
      show 3 * B + 3 + 1 = 3 * B + 4 by ring]
    ring

theorem sum_range_eq_of_support (f : ℕ → ℤ) {M N : ℕ} (hMN : M ≤ N)
    (hf : ∀ d, M ≤ d → f d = 0) : ∑ d ∈ range N, f d = ∑ d ∈ range M, f d := by
  symm
  refine sum_subset (range_subset_range.mpr hMN) fun d hd hnd => hf d ?_
  simpa using hnd

/-- **Abel identity** (n-a787a152ab item 3): for finitely supported `ρ` with `ρ 0 = 0`
(support below `M`),
`Σ_d c(d)ρ(d) = ρ(1) + Σ_b [ρ(3b+2) − 2ρ(3b+3) + ρ(3b+4)]`. -/
theorem abel_second (ρ : ℕ → ℤ) (h0 : ρ 0 = 0) (M : ℕ) (hM : ∀ d, M ≤ d → ρ d = 0) :
    ∑ d ∈ range M, cw d * ρ d
      = ρ 1 + ∑ b ∈ range M, (ρ (3 * b + 2) - 2 * ρ (3 * b + 3) + ρ (3 * b + 4)) := by
  rw [← abel_second_aux ρ h0 M]
  exact (sum_range_eq_of_support _ (by omega) fun d hd => by rw [hM d hd, mul_zero]).symm

/-- First Abel form (struct-CH item 2): `Σ_d c(d)ρ(d) = Σ_d C(d)(ρ(d) − ρ(d+1))`. -/
theorem abel_first (ρ : ℕ → ℤ) (h0 : ρ 0 = 0) (M : ℕ) (hM : ∀ d, M ≤ d → ρ d = 0) :
    ∑ d ∈ range M, cw d * ρ d = ∑ d ∈ range M, Cw d * (ρ d - ρ (d + 1)) := by
  have h := abel_first_aux ρ h0 M
  rw [hM (M + 1) (by omega), mul_zero, add_zero, sum_range_succ, sum_range_succ (n := M),
    hM M le_rfl, hM (M + 1) (by omega)] at h
  simpa using h

/-- n-a787a152ab item 3: if the same-cell distance profile `ρ` is non-increasing on `d ≥ 1`
then `D = Σ_d c(d)ρ(d) ≥ 0`, i.e. CH(0) holds in that slice. -/
theorem sum_nonneg_of_antitone (ρ : ℕ → ℤ) (h0 : ρ 0 = 0) (M : ℕ)
    (hM : ∀ d, M ≤ d → ρ d = 0) (hanti : ∀ d, 1 ≤ d → ρ (d + 1) ≤ ρ d) :
    0 ≤ ∑ d ∈ range M, cw d * ρ d := by
  rw [abel_first ρ h0 M hM]
  refine sum_nonneg fun d _ => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Cw]
  · exact mul_nonneg (Cw_nonneg d) (by linarith [hanti d hd])

end CollatzConjecture.Ceiling.SliceCellAbel
