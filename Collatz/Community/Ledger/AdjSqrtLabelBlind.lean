import Collatz.Community.Ledger.AdjSqrtRate
import Collatz.Community.Ledger.AdjSqrtChain
import Collatz.Community.Ledger.AdjSqrtCells
import Collatz.Community.Ledger.AdjSqrtLinearity

/-!
# Label-blind core: `O(2^k / k^(1/2+δ))` adjacent changes forbid two positive lower densities

Part lean-15b24a1b4fab (paper route @anton n-221245c85d pp. 2, 4, 5; finite-grid form of
@matthewhart n-68676185e9 Part IV). For any `g : ℕ → Bool` with `FinDefect g D₀` whose octaves
`[2^k, 2^(k+1))`, `k ≥ k₀`, contain at most `C · 2^k / k^(1/2+δ)` adjacent changes, the labels
`true` and `false` cannot both have positive lower density.

Assembly of the landed pieces:
* `AdjSqrtRate.dilation_rate`: `#{x < Z : g x ≠ g (3^h x / 4^h)} ≤ K h^(-δ/4) Z` for `16^h ≤ Z`;
* `adj_rate` (here): `adjCount g 0 B ≤ K' (log₂ B)^(-δ/4) B`;
* `AdjSqrtChain.chain`: every `X` is carried below a fixed scale `2^L` by one `Q H` with
  `Dis g H X ≤ ε X`;
* `AdjSqrtCells.doubling` and `AdjSqrtCells.four_thirds` with `dis1_small` (here) give the
  doubling and `4/3` laws for `N = Ncount g`, so `AdjSqrtLinearity.linear_of_scaling` makes
  `N V ≈ α V` uniformly on `[0, X]`;
* `AdjSqrtCells.cell_lower`: then `Dis g H X ≥ min(α, 1-α) X - 2ηX(2^L+1)`, which contradicts
  the chain when both lower densities are positive.

The statement is label-blind: no property of `g` beyond `FinDefect` and the octave bound is
used. With `reachesOneBool_both_pos_lower_density_of_not_collatz` (ReachesOneLowerDensity) and
`reachesOneBool_finDefect` it yields `collatz_of_adjChanges_sqrt_saving`; it does not prove the
octave bound for `reachesOneBool`, so by itself it proves neither `noNontrivialCycle` nor
`noDivergentOrbit`.
-/

namespace CollatzConjecture.AdjSqrtLabelBlind

open Finset CollatzConjecture.AffineCriterion CollatzConjecture.AdjSqrtDilation
  CollatzConjecture.AdjSqrtChain CollatzConjecture.AdjSqrtCells CollatzConjecture.AdjSqrtRate
  CollatzConjecture.AdjSqrtLinearity

/-- Normalise the constants: `C ≥ 0`, `δ ≤ 1`, `k ≥ 1`. -/
theorem oct_norm {g : ℕ → Bool} {C δ : ℝ} (hδ : 0 < δ) {k₀ : ℕ}
    (hadj : ∀ k ≥ k₀, (((Ico (2 ^ k) (2 ^ (k + 1))).filter (fun x => g x ≠ g (x + 1))).card : ℝ)
      ≤ C * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    ∀ k ≥ max k₀ 1, (adjCount g (2 ^ k) (2 ^ (k + 1)) : ℝ)
      ≤ max C 0 * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + min δ 1) := by
  intro k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h1 := hadj k (by omega)
  have hpos : (0 : ℝ) < (k : ℝ) ^ ((1 : ℝ) / 2 + min δ 1) := Real.rpow_pos_of_pos (by linarith) _
  have hle : (k : ℝ) ^ ((1 : ℝ) / 2 + min δ 1) ≤ (k : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [min_le_left δ 1])
  have hC : C * 2 ^ k ≤ max C 0 * 2 ^ k :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hnum : 0 ≤ max C 0 * 2 ^ k := mul_nonneg (le_max_right _ _) (by positivity)
  calc (adjCount g (2 ^ k) (2 ^ (k + 1)) : ℝ) ≤ C * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ) := h1
    _ ≤ max C 0 * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
        div_le_div_of_nonneg_right hC (by linarith)
    _ ≤ max C 0 * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + min δ 1) :=
        div_le_div_of_nonneg_left hnum hpos hle

/-- Adjacent changes below `B` with a `(log₂ B)^(-δ/4)` saving. -/
theorem adj_rate {g : ℕ → Bool} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {k₀ : ℕ}
    (hoct : ∀ k ≥ k₀, (adjCount g (2 ^ k) (2 ^ (k + 1)) : ℝ)
      ≤ C * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∃ L₀ : ℕ, ∀ B : ℕ, 2 ^ L₀ ≤ B →
      (adjCount g 0 B : ℝ) ≤ K' * (Nat.log 2 B : ℝ) ^ (-(δ / 4)) * B := by
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (δ / 4) := Real.rpow_nonneg (by norm_num) _
  refine ⟨2 + 2 * C * 3 ^ (δ / 4),
    add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hC) h3),
    2 * k₀ + 4, fun B hB => ?_⟩
  have hB0 : B ≠ 0 := by
    have : 0 < 2 ^ (2 * k₀ + 4) := by positivity
    omega
  have hℓ0 : 2 * k₀ + 4 ≤ Nat.log 2 B := Nat.le_log_of_pow_le (by norm_num) hB
  have hBlo : 2 ^ Nat.log 2 B ≤ B := Nat.pow_log_le_self 2 hB0
  set ℓ := Nat.log 2 B with hℓ
  set k₁ := ℓ / 2 with hk₁
  have hk₁0 : max k₀ 1 ≤ k₁ := by omega
  have hθoct := octave_theta hC hδ hoct k₁ hk₁0
  have hk₁R : (1 : ℝ) ≤ k₁ := by exact_mod_cast (show 1 ≤ k₁ by omega)
  set θ := C / (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg hC (Real.rpow_nonneg (by linarith) _)
  have hA := adjCount_le hθ0 hθoct B
  -- split `[0, B)` at `2^k₁`
  have hsplit : adjCount g 0 B ≤ adjCount g 0 (2 ^ k₁) + adjCount g (2 ^ k₁) B := by
    unfold adjCount
    calc ((Ico 0 B).filter (fun y => g y ≠ g (y + 1))).card
        ≤ ((Ico 0 (2 ^ k₁)).filter (fun y => g y ≠ g (y + 1)) ∪
            (Ico (2 ^ k₁) B).filter (fun y => g y ≠ g (y + 1))).card := by
          apply card_le_card
          intro y hy
          simp only [mem_filter, mem_Ico, mem_union] at hy ⊢
          by_cases h : y < 2 ^ k₁
          · left; exact ⟨⟨hy.1.1, h⟩, hy.2⟩
          · right; exact ⟨⟨by omega, hy.1.2⟩, hy.2⟩
      _ ≤ _ := card_union_le _ _
  have hsmall : adjCount g 0 (2 ^ k₁) ≤ 2 ^ k₁ := by
    unfold adjCount
    calc ((Ico 0 (2 ^ k₁)).filter (fun y => g y ≠ g (y + 1))).card ≤ (Ico 0 (2 ^ k₁)).card :=
          card_filter_le _ _
      _ = 2 ^ k₁ := by simp
  -- the initial segment: `2^k₁ · ℓ ≤ 2 B`
  have hn1 : 2 ^ k₁ * ℓ ≤ 2 * B := by
    have a1 : k₁ < 2 ^ k₁ := Nat.lt_two_pow_self
    have a2 : 2 ^ k₁ * 2 ^ k₁ ≤ 2 ^ ℓ := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have a3 : ℓ ≤ 2 * 2 ^ k₁ := by omega
    calc 2 ^ k₁ * ℓ ≤ 2 ^ k₁ * (2 * 2 ^ k₁) := Nat.mul_le_mul_left _ a3
      _ = 2 * (2 ^ k₁ * 2 ^ k₁) := by ring
      _ ≤ 2 * B := Nat.mul_le_mul_left 2 (a2.trans hBlo)
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
  have hℓpos : (0 : ℝ) < ℓ := by linarith
  have hinv : (ℓ : ℝ)⁻¹ ≤ (ℓ : ℝ) ^ (-(δ / 4)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hℓR (by linarith)
  have hBR : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hb1 : (2 : ℝ) ^ k₁ ≤ 2 * (ℓ : ℝ) ^ (-(δ / 4)) * B := by
    have e : ((2 ^ k₁ * ℓ : ℕ) : ℝ) ≤ ((2 * B : ℕ) : ℝ) := by exact_mod_cast hn1
    push_cast at e
    calc (2 : ℝ) ^ k₁ = (2 : ℝ) ^ k₁ * ℓ * (ℓ : ℝ)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hℓpos.ne', mul_one]
      _ ≤ 2 * B * (ℓ : ℝ)⁻¹ := mul_le_mul_of_nonneg_right e (inv_nonneg.mpr hℓpos.le)
      _ ≤ 2 * B * (ℓ : ℝ) ^ (-(δ / 4)) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * (ℓ : ℝ) ^ (-(δ / 4)) * B := by ring
  -- the octave constant: `θ ≤ C 3^(δ/4) ℓ^(-δ/4)`
  have hθle : θ ≤ C * (3 ^ (δ / 4) * (ℓ : ℝ) ^ (-(δ / 4))) := by
    have e1 : (k₁ : ℝ) ^ (δ / 4) ≤ (k₁ : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
      Real.rpow_le_rpow_of_exponent_le hk₁R (by linarith)
    have e2 : θ ≤ C * (k₁ : ℝ) ^ (-(δ / 4)) := by
      rw [hθ, Real.rpow_neg (by linarith), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos (by linarith) _) e1
    have e3 := rpow_neg_le_of_le_mul (γ := δ / 4) (m := k₁) (n := ℓ) (c := 3) (by linarith)
      (by norm_num) (by omega) (by omega)
    push_cast at e3
    exact e2.trans (mul_le_mul_of_nonneg_left e3 hC)
  have hsplitR : (adjCount g 0 B : ℝ) ≤ (2 : ℝ) ^ k₁ + adjCount g (2 ^ k₁) B := by
    have := hsplit.trans (Nat.add_le_add_right hsmall _)
    exact_mod_cast this
  have h2θ : 2 * θ * B ≤ 2 * (C * (3 ^ (δ / 4) * (ℓ : ℝ) ^ (-(δ / 4)))) * B := by
    have := mul_le_mul_of_nonneg_right hθle hBR
    linarith
  calc (adjCount g 0 B : ℝ) ≤ (2 : ℝ) ^ k₁ + adjCount g (2 ^ k₁) B := hsplitR
    _ ≤ 2 * (ℓ : ℝ) ^ (-(δ / 4)) * B + 2 * θ * B := add_le_add hb1 hA
    _ ≤ 2 * (ℓ : ℝ) ^ (-(δ / 4)) * B + 2 * (C * (3 ^ (δ / 4) * (ℓ : ℝ) ^ (-(δ / 4)))) * B := by
        linarith
    _ = (2 + 2 * C * 3 ^ (δ / 4)) * (ℓ : ℝ) ^ (-(δ / 4)) * B := by ring

/-- Adjacent changes have density zero, in the form `adjCount g 0 B ≤ B₁ + ε B`. -/
theorem adj_small {g : ℕ → Bool} {γ K' : ℝ} (hγ : 0 < γ) (hK' : 0 ≤ K') {L₀ : ℕ}
    (hadjR : ∀ B : ℕ, 2 ^ L₀ ≤ B →
      (adjCount g 0 B : ℝ) ≤ K' * (Nat.log 2 B : ℝ) ^ (-γ) * B) :
    ∀ ε > 0, ∃ B₁ : ℕ, ∀ B : ℕ, (adjCount g 0 B : ℝ) ≤ B₁ + ε * B := by
  intro ε hε
  have ht : Filter.Tendsto (fun L : ℕ => K' * (L : ℝ) ^ (-γ)) Filter.atTop (nhds (K' * 0)) :=
    ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul K'
  rw [mul_zero] at ht
  obtain ⟨L, hL1, hL2⟩ := ((ht.eventually (eventually_lt_nhds hε)).and
    (Filter.eventually_ge_atTop (L₀ + 1))).exists
  have hL1' : K' * (L : ℝ) ^ (-γ) < ε := hL1
  refine ⟨2 ^ L, fun B => ?_⟩
  have hBR : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases hB : B < 2 ^ L
  · have h1 : adjCount g 0 B ≤ B := by
      unfold adjCount
      calc ((Ico 0 B).filter (fun y => g y ≠ g (y + 1))).card ≤ (Ico 0 B).card :=
            card_filter_le _ _
        _ = B := by simp
    have h2 : (adjCount g 0 B : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast h1.trans hB.le
    have : 0 ≤ ε * B := mul_nonneg hε.le hBR
    linarith
  · push Not at hB
    have hlog : L ≤ Nat.log 2 B := Nat.le_log_of_pow_le (by norm_num) hB
    have h1 := hadjR B (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hB)
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have h2 : (Nat.log 2 B : ℝ) ^ (-γ) ≤ (L : ℝ) ^ (-γ) :=
      rpow_neg_anti hγ.le hLpos (by exact_mod_cast hlog)
    have h3 : K' * (Nat.log 2 B : ℝ) ^ (-γ) * B ≤ ε * B := by
      apply mul_le_mul_of_nonneg_right _ hBR
      calc K' * (Nat.log 2 B : ℝ) ^ (-γ) ≤ K' * (L : ℝ) ^ (-γ) :=
            mul_le_mul_of_nonneg_left h2 hK'
        _ ≤ ε := hL1'.le
    linarith

/-- The `×4/3` step costs `o(W)`: `#{x < 4W : g x ≠ g (3x/4)} = o(W)`. Compare `Q 1` with
`Q (1 + h)` through `Q h` (`back_le`) for one large fixed `h`. -/
theorem dis1_small {g : ℕ → Bool} {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) {h₀ : ℕ}
    (hdil : ∀ h ≥ h₀, ∀ Z : ℕ, 16 ^ h ≤ Z → (Dis g h Z : ℝ) ≤ K * (h : ℝ) ^ (-γ) * Z)
    (hsmall : ∀ ε > 0, ∃ B₁ : ℕ, ∀ B : ℕ, (adjCount g 0 B : ℝ) ≤ B₁ + ε * B) :
    ∀ η > 0, ∃ W₀ : ℕ, ∀ W ≥ W₀, (Dis g 1 (4 * W) : ℝ) ≤ η * W := by
  intro η hη
  have hε₁ : 0 < η / 64 := div_pos hη (by norm_num)
  have ht : Filter.Tendsto (fun h : ℕ => K * (h : ℝ) ^ (-γ)) Filter.atTop (nhds (K * 0)) :=
    ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul K
  rw [mul_zero] at ht
  obtain ⟨H₁, hH₁⟩ := Filter.eventually_atTop.mp (ht.eventually (eventually_lt_nhds hε₁))
  obtain ⟨h, hh1, hh0⟩ : ∃ h, H₁ ≤ h ∧ h₀ ≤ h := ⟨H₁ + h₀, by omega, by omega⟩
  have rh : K * (h : ℝ) ^ (-γ) < η / 64 := hH₁ h hh1
  have rh1 : K * ((1 + h : ℕ) : ℝ) ^ (-γ) < η / 64 := hH₁ (1 + h) (by omega)
  obtain ⟨B₁, hB₁⟩ := hsmall (η / 64) hε₁
  have hf1 := one_le_fib (1 + h)
  have hfm : ∀ W, 4 ^ (1 + h) / 3 ^ (1 + h) * Q (1 + h) (4 * W) ≤ 4 * W :=
    fun W => fib_mul_le (1 + h) (4 * W)
  have hb : ∀ W, Dis g 1 (4 * W) ≤ Dis g (1 + h) (4 * W) + 3 * Dis g h (Q 1 (4 * W) + 1)
      + (4 ^ (1 + h) / 3 ^ (1 + h) + 2) * adjCount g 0 (Q (1 + h) (4 * W)) := by
    intro W
    have := back_le g 1 h (4 * W)
    rwa [show 4 ^ 1 / 3 ^ 1 + 2 = 3 by norm_num] at this
  generalize 4 ^ (1 + h) / 3 ^ (1 + h) = f at hf1 hfm hb
  have hF0 : (0 : ℝ) ≤ ((f + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨W₁, hW₁⟩ := exists_nat_ge (((f + 2 : ℕ) : ℝ) * B₁ / (η / 64) + 3)
  refine ⟨W₁ + 16 ^ (h + 1), fun W hW => ?_⟩
  have hW2 : 16 ^ (h + 1) ≤ W := by omega
  have hQ1 : Q 1 (4 * W) = 3 * W := by simp only [Q, pow_one]; omega
  have hd1 := hdil (1 + h) (by omega) (4 * W) (by
    have : 16 ^ (1 + h) = 16 ^ (h + 1) := by rw [add_comm]
    omega)
  have hd2 := hdil h hh0 (Q 1 (4 * W) + 1) (by
    rw [hQ1]
    have : 16 ^ h ≤ 16 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega)
  rw [hQ1] at hd2
  have ha := hB₁ (Q (1 + h) (4 * W))
  have n3 : (f + 2) * Q (1 + h) (4 * W) ≤ 3 * (4 * W) := by
    have hm := hfm W
    generalize Q (1 + h) (4 * W) = E at hm ⊢
    calc (f + 2) * E ≤ (3 * f) * E := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * (f * E) := by ring
      _ ≤ 3 * (4 * W) := Nat.mul_le_mul_left 3 hm
  have hbR : (Dis g 1 (4 * W) : ℝ) ≤ (Dis g (1 + h) (4 * W) : ℝ) + 3 * (Dis g h (3 * W + 1) : ℝ)
      + ((f + 2 : ℕ) : ℝ) * (adjCount g 0 (Q (1 + h) (4 * W)) : ℝ) := by
    have := hb W
    rw [hQ1] at this
    exact_mod_cast this
  have n3R : ((f + 2 : ℕ) : ℝ) * ((Q (1 + h) (4 * W) : ℕ) : ℝ) ≤ 3 * (4 * (W : ℝ)) := by
    exact_mod_cast n3
  have hWR : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have b1 : (Dis g (1 + h) (4 * W) : ℝ) ≤ η / 64 * (4 * W) := by
    have := hd1.trans (mul_le_mul_of_nonneg_right rh1.le (Nat.cast_nonneg (α := ℝ) (4 * W)))
    push_cast at this
    exact this
  have b2 : (Dis g h (3 * W + 1) : ℝ) ≤ η / 64 * (3 * W + 1) := by
    have := hd2.trans (mul_le_mul_of_nonneg_right rh.le (Nat.cast_nonneg (α := ℝ) (3 * W + 1)))
    push_cast at this
    exact this
  have b3 : ((f + 2 : ℕ) : ℝ) * (adjCount g 0 (Q (1 + h) (4 * W)) : ℝ)
      ≤ ((f + 2 : ℕ) : ℝ) * B₁ + η / 64 * (3 * (4 * W)) := by
    have := mul_le_mul_of_nonneg_left ha hF0
    have h2 := mul_le_mul_of_nonneg_left n3R hε₁.le
    nlinarith
  have hW1 : (W₁ : ℝ) ≤ W := by exact_mod_cast le_trans (Nat.le_add_right W₁ _) hW
  have hW3 : ((f + 2 : ℕ) : ℝ) * B₁ + 3 * (η / 64) ≤ η / 64 * W := by
    have h1 := mul_le_mul_of_nonneg_left (hW₁.trans hW1) hε₁.le
    have e : η / 64 * (((f + 2 : ℕ) : ℝ) * B₁ / (η / 64)) = ((f + 2 : ℕ) : ℝ) * B₁ := by
      field_simp
    nlinarith
  nlinarith

/-- Shifting the window by one changes a colour count by at most one. -/
theorem shift_le (g : ℕ → Bool) (c : Bool) (X : ℕ) :
    ((range X).filter (fun i => g (i + 1) = c)).card
      ≤ ((range X).filter (fun y => g y = c)).card + 1 := by
  have e : ((range X).filter (fun i => g (i + 1) = c)).card + (if g 0 = c then 1 else 0)
      = ((range X).filter (fun y => g y = c)).card + (if g X = c then 1 else 0) := by
    simp only [card_filter]
    rw [← sum_range_succ (fun y => if g y = c then 1 else 0) X,
      sum_range_succ' (fun y => if g y = c then 1 else 0) X]
  split_ifs at e <;> omega

theorem count_true_add_false (g : ℕ → Bool) (X : ℕ) :
    ((range X).filter (fun y => g y = true)).card
      + ((range X).filter (fun y => g y = false)).card = X := by
  simp only [card_filter]
  rw [← sum_add_distrib]
  have : ∀ y ∈ range X,
      ((if g y = true then 1 else 0) + (if g y = false then 1 else 0) : ℕ) = 1 := by
    intro y _
    cases g y <;> simp
  rw [sum_congr rfl this]
  simp

/-- **Label-blind core L1.** -/
theorem not_both_pos_lower_density_of_adj_sqrt_saving {g : ℕ → Bool} {D₀ k₀ : ℕ} {C δ : ℝ}
    (hδ : 0 < δ) (hg : FinDefect g D₀)
    (hadj : ∀ k ≥ k₀, (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun x => g x ≠ g (x + 1))).card : ℝ) ≤ C * 2 ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    ¬(HasPosLowerDensity g true ∧ HasPosLowerDensity g false) := by
  rintro ⟨⟨δt, hδt, Nt, hNt⟩, ⟨δf, hδf, Nf, hNf⟩⟩
  have hδ' : 0 < min δ 1 := lt_min hδ one_pos
  have hoct := oct_norm hδ hadj
  obtain ⟨K, hK, h₀, hrate⟩ := dilation_rate hg (le_max_right C 0) hδ' (min_le_right _ _) hoct
  obtain ⟨K', hK', L₀, hadjR⟩ := adj_rate (le_max_right C 0) hδ' (min_le_right _ _) hoct
  have hγ : 0 < min δ 1 / 4 := div_pos hδ' (by norm_num)
  have hdil : ∀ h ≥ h₀, ∀ Z : ℕ, 16 ^ h ≤ Z →
      (Dis g h Z : ℝ) ≤ K * (h : ℝ) ^ (-(min δ 1 / 4)) * Z := hrate
  have hsmall := adj_small hγ hK' hadjR
  have hdis1 := dis1_small hγ hK hdil hsmall
  -- the doubling law
  have h2 : ∀ η > (0 : ℝ), ∃ W₀ : ℕ, ∀ W ≥ W₀,
      |((Ncount g (2 * W) : ℕ) : ℝ) - 2 * (Ncount g W : ℝ)| ≤ η * W := by
    intro η hη
    obtain ⟨B₁, hB₁⟩ := hsmall (η / 4) (div_pos hη (by norm_num))
    obtain ⟨W₁, hW₁⟩ := exists_nat_ge ((2 * ((D₀ : ℝ) + 1) + B₁) * 2 / η)
    refine ⟨W₁, fun W hW => ?_⟩
    have hd := doubling hg W
    have ha := hB₁ (2 * W)
    have hWR : (W₁ : ℝ) ≤ W := by exact_mod_cast hW
    have hb : (2 * ((D₀ : ℝ) + 1) + B₁) * 2 ≤ W * η := by
      have := hW₁.trans hWR
      rwa [div_le_iff₀ hη] at this
    push_cast at ha
    linarith
  -- the `4/3` law
  have h43 : ∀ η > (0 : ℝ), ∃ W₀ : ℕ, ∀ W ≥ W₀,
      |3 * ((Ncount g (4 * W) : ℕ) : ℝ) - 4 * (Ncount g (3 * W) : ℝ)| ≤ η * W := by
    intro η hη
    obtain ⟨W₂, hW₂⟩ := hdis1 (η / 12) (div_pos hη (by norm_num))
    obtain ⟨B₁, hB₁⟩ := hsmall (η / 24) (div_pos hη (by norm_num))
    obtain ⟨W₁, hW₁⟩ := exists_nat_ge ((B₁ : ℝ) * 8 / η)
    refine ⟨W₁ + W₂, fun W hW => ?_⟩
    have hf := four_thirds g W
    have hd : (((range (4 * W)).filter (fun x => g x ≠ g (3 ^ 1 * x / 4 ^ 1))).card : ℝ)
        ≤ η / 12 * W := hW₂ W (by omega)
    have ha := hB₁ (3 * W)
    have hWR : (W₁ : ℝ) ≤ W := by exact_mod_cast (show W₁ ≤ W by omega)
    have hb : (B₁ : ℝ) * 8 ≤ W * η := by
      have := hW₁.trans hWR
      rwa [div_le_iff₀ hη] at this
    push_cast at ha
    linarith
  have hlin := linear_of_scaling (Ncount g) (Ncount_mono g) (Ncount_lip g) h2 h43
  -- the chain down to a fixed scale
  have hδ₁0 : 0 < min δt δf := lt_min hδt hδf
  obtain ⟨L, hL⟩ := chain hγ hK hK' hdil hadjR (min δt δf / 8) (div_pos hδ₁0 (by norm_num))
  have hY : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) + 1 := by positivity
  have hη0 : 0 < min δt δf / (8 * (((2 ^ L : ℕ) : ℝ) + 1)) := div_pos hδ₁0 (by positivity)
  obtain ⟨W₀, hW₀⟩ := hlin _ hη0
  obtain ⟨X₁, hX₁⟩ := exists_nat_ge (16 / min δt δf)
  obtain ⟨X, hXdef⟩ : ∃ X, X = W₀ + X₁ + Nt + Nf + 1 := ⟨_, rfl⟩
  obtain ⟨H, hHY, hHD⟩ := hL X
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXne : (X : ℝ) ≠ 0 := hXpos.ne'
  -- linearity at scale `X`
  set α : ℝ := (Ncount g X : ℝ) / X with hα
  have hαX : α * X = Ncount g X := div_mul_cancel₀ _ hXne
  have hlinX : ∀ V ≤ X, |(Ncount g V : ℝ) - α * V|
      ≤ min δt δf / (8 * (((2 ^ L : ℕ) : ℝ) + 1)) * X := by
    intro V hV
    have h1 := hW₀ X (by omega) V hV
    have e : ((Ncount g V : ℝ) - α * V) * X = (Ncount g V : ℝ) * X - V * Ncount g X := by
      rw [← hαX]; ring
    obtain ⟨l1, l2⟩ := abs_le.mp h1
    rw [sq] at l1 l2
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_right _ hXpos
      rw [e]
      linarith
    · apply le_of_mul_le_mul_right _ hXpos
      rw [e]
      linarith
  have hcell := cell_lower g H X (2 ^ L) hHY.le hlinX
  have hcell' : min α (1 - α) * X - 2 * (min δt δf / (8 * (((2 ^ L : ℕ) : ℝ) + 1))) * X
      * (((2 ^ L : ℕ) : ℝ) + 1) ≤ (Dis g H X : ℝ) := hcell
  -- both colours have density at least `min δt δf` at scale `X`
  have ht := hNt X (by omega)
  have hf := hNf X (by omega)
  have st := shift_le g true X
  have sf := shift_le g false X
  have tf := count_true_add_false g X
  have hNX : min δt δf * X - 1 ≤ (Ncount g X : ℝ) := by
    have : ((((range X).filter (fun i => g (i + 1) = true)).card : ℕ) : ℝ)
        ≤ (Ncount g X : ℝ) + 1 := by
      unfold Ncount; exact_mod_cast st
    have := mul_le_mul_of_nonneg_right (min_le_left δt δf) hXpos.le
    linarith
  have hNX' : min δt δf * X - 1 ≤ (X : ℝ) - Ncount g X := by
    have e : (Ncount g X : ℝ) + (((range X).filter (fun y => g y = false)).card : ℝ) = X := by
      unfold Ncount; exact_mod_cast tf
    have : ((((range X).filter (fun i => g (i + 1) = false)).card : ℕ) : ℝ)
        ≤ (((range X).filter (fun y => g y = false)).card : ℝ) + 1 := by exact_mod_cast sf
    have := mul_le_mul_of_nonneg_right (min_le_right δt δf) hXpos.le
    linarith
  have hmin : min δt δf * X - 1 ≤ min α (1 - α) * X := by
    rw [min_mul_of_nonneg α (1 - α) hXpos.le]
    apply le_min
    · rw [hαX]; exact hNX
    · have : (1 - α) * X = X - Ncount g X := by rw [sub_mul, one_mul, hαX]
      rw [this]; exact hNX'
  have hηY : 2 * (min δt δf / (8 * (((2 ^ L : ℕ) : ℝ) + 1))) * X * (((2 ^ L : ℕ) : ℝ) + 1)
      = min δt δf / 4 * X := by
    have : min δt δf / (8 * (((2 ^ L : ℕ) : ℝ) + 1)) * (8 * (((2 ^ L : ℕ) : ℝ) + 1))
        = min δt δf := div_mul_cancel₀ _ (by positivity)
    calc 2 * (min δt δf / (8 * (((2 ^ L : ℕ) : ℝ) + 1))) * X * (((2 ^ L : ℕ) : ℝ) + 1)
        = min δt δf / (8 * (((2 ^ L : ℕ) : ℝ) + 1)) * (8 * (((2 ^ L : ℕ) : ℝ) + 1)) * X / 4 := by
          ring
      _ = min δt δf / 4 * X := by rw [this]; ring
  have hX16 : 16 ≤ min δt δf * X := by
    have h := hX₁.trans (show (X₁ : ℝ) ≤ X by exact_mod_cast (show X₁ ≤ X by omega))
    rw [div_le_iff₀ hδ₁0] at h
    linarith
  linarith

#print axioms adj_rate
#print axioms dis1_small
#print axioms not_both_pos_lower_density_of_adj_sqrt_saving

end CollatzConjecture.AdjSqrtLabelBlind
