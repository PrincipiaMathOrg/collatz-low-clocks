import Mathlib
import Collatz.Community.Ledger.PairWalkDWTransitions

/-!
# Scaled-coordinate drift and return tightness for the (D,W) chain

Exact arithmetic of n-3eeee05336 on the landed transition `PairWalkDW.upd`.

With `e = D - 2` and `u = W / 3^|e|` (`uq`), every step is
`u' = (u + δ)/2` (`Contract`) or `u' = (3u + δ)/2` (`Expand`), `|δ| ≤ 1` (`step_shape`).
At least one coin contracts (`contracting_coin`): `p = false` for `W` even;
for `W` odd, `p = true` if `e ≥ 1` and `p = false` if `e ≤ 0`.

For the potential `V = |u|^(4/5)` the one-step average satisfies
`(V(p=0) + V(p=1))/2 ≤ ρ V + C` (`drift`), with
`C = (1/2)^(4/5) = 2^(-4/5)` and `ρ = (C + (3/2)^(4/5))/2`.
The rational bounds `1.74^5 < 16` and `1.384^5 > (3/2)^4` give
`C < 0.5748`, `ρ < 0.9794`, `M = C/(1-ρ) < 28` (`Cdrift_lt`, `rho_lt`, `M_lt`).

Excursion and tightness arithmetic:
* `iterate_bound` and `iterate_le_max`: `e_{t+1} ≤ ρ e_t + C` gives
  `e_t ≤ M + ρ^t (e_0 - M) ≤ max e_0 M`. This is the deterministic content of
  `E[V_next] ≤ max(V, M)`; the conditional-expectation/stopping-time version is an
  explicit hypothesis.
* `potential_gt_of_big_return`: at `D = 1`, `|W| > 1000` forces `V > 100`, so Markov with
  `E V ≤ 28` gives `P(|W_return| ≤ 1000) ≥ 0.72` (`tight_of_markov`).
* `block_entry_rate`: with the finite BFS fact (path of length ≤ 15 to entry) as an
  explicit hypothesis, the block entry rate is at least `0.72/(8·2^15) > 2.7·10^-6`.
-/

namespace PairWalkScaledDrift
open PairWalkDW

/-! ### Scaled coordinate and the step table (exact, over ℚ) -/

/-- `u = W / 3^|D-2|`. -/
def uq (D W : ℤ) : ℚ := (W : ℚ) / (3 : ℚ) ^ (D - 2).natAbs

/-- Scaled coordinate of a state. -/
def uqs (s : ℤ × ℤ) : ℚ := uq s.1 s.2

/-- Contraction step `u' = (u + δ)/2`, `|δ| ≤ 1`. -/
def Contract (u u' : ℚ) : Prop := ∃ δ : ℚ, |δ| ≤ 1 ∧ u' = (u + δ) / 2

/-- Expansion step `u' = (3u + δ)/2`, `|δ| ≤ 1`. -/
def Expand (u u' : ℚ) : Prop := ∃ δ : ℚ, |δ| ≤ 1 ∧ u' = (3 * u + δ) / 2

theorem half_cast (N : ℤ) (h : N % 2 = 0) : ((N / 2 : ℤ) : ℚ) = (N : ℚ) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = 2 * k := ⟨N / 2, by omega⟩
  rw [show 2 * k / 2 = k by omega]
  push_cast
  ring

theorem cast_pow3 (n : ℕ) : ((pow3 n : ℤ) : ℚ) = (3 : ℚ) ^ n := by
  first
  | simp [pow3]
  | norm_num [pow3]

theorem inv_bounds (a : ℕ) : 0 ≤ 1 / (3 : ℚ) ^ a ∧ 1 / (3 : ℚ) ^ a ≤ 1 := by
  have hpos : (0 : ℚ) < 3 ^ a := by positivity
  have h1 : (1 : ℚ) ≤ 3 ^ a := by
    first
    | exact one_le_pow₀ (by norm_num)
    | exact one_le_pow_of_one_le' (by norm_num) a
    | exact one_le_pow_of_one_le (by norm_num) a
  refine ⟨by positivity, ?_⟩
  first
  | (rw [div_le_one hpos]; exact h1)
  | (rw [div_le_one₀ hpos]; exact h1)

/-- `W` even, `p = false`: `u' = u/2`. -/
theorem b1 (D W : ℤ) (hW : W % 2 = 0) : Contract (uq D W) (uqs (upd D W false)) := by
  refine ⟨0, by simp, ?_⟩
  unfold uqs upd
  rw [if_pos hW, if_pos rfl]
  dsimp only
  unfold uq
  rw [half_cast W hW]
  ring

/-- `W` even, `p = true`, `e ≥ 0`: `u' = (3u + 1 - 3^-a)/2`. -/
theorem b2 (D W : ℤ) (hW : W % 2 = 0) (he : 0 ≤ D - 2) :
    Expand (uq D W) (uqs (upd D W true)) := by
  have hodd := pow3_odd (D - 2).natAbs
  have hN : (3 * W + pow3 (D - 2).natAbs - 1) % 2 = 0 := by omega
  obtain ⟨h0, h1⟩ := inv_bounds (D - 2).natAbs
  refine ⟨1 - 1 / (3 : ℚ) ^ (D - 2).natAbs, by rw [abs_le]; constructor <;> linarith, ?_⟩
  unfold uqs upd
  rw [if_pos hW, if_neg (show ¬ (true = false) by decide), if_pos he]
  dsimp only
  unfold uq
  rw [half_cast _ hN]
  push_cast [cast_pow3]
  have hp : (3 : ℚ) ^ (D - 2).natAbs ≠ 0 := by positivity
  first
  | (field_simp; ring)
  | field_simp

/-- `W` even, `p = true`, `e < 0`: `u' = (3u + 3^-a - 1)/2`. -/
theorem b3 (D W : ℤ) (hW : W % 2 = 0) (he : ¬ 0 ≤ D - 2) :
    Expand (uq D W) (uqs (upd D W true)) := by
  have hodd := pow3_odd (2 - D).natAbs
  have hN : (3 * W + 1 - pow3 (2 - D).natAbs) % 2 = 0 := by omega
  have ea : (2 - D).natAbs = (D - 2).natAbs := by omega
  obtain ⟨h0, h1⟩ := inv_bounds (D - 2).natAbs
  refine ⟨1 / (3 : ℚ) ^ (D - 2).natAbs - 1, by rw [abs_le]; constructor <;> linarith, ?_⟩
  unfold uqs upd
  rw [if_pos hW, if_neg (show ¬ (true = false) by decide), if_neg he]
  dsimp only
  unfold uq
  rw [half_cast _ hN, ea]
  push_cast [cast_pow3]
  have hp : (3 : ℚ) ^ (D - 2).natAbs ≠ 0 := by positivity
  first
  | (field_simp; ring)
  | field_simp

/-- `W` odd, `p = false`, `e ≥ 1`: `u' = (3u + 1)/2`. -/
theorem b4 (D W : ℤ) (hW : ¬ W % 2 = 0) (he : 1 ≤ D - 2) :
    Expand (uq D W) (uqs (upd D W false)) := by
  have hodd := pow3_odd (D - 3).natAbs
  have hN : (W + pow3 (D - 3).natAbs) % 2 = 0 := by omega
  refine ⟨1, by norm_num, ?_⟩
  unfold uqs upd
  rw [if_neg hW, if_pos rfl, if_pos he]
  dsimp only
  unfold uq
  have e1 : (D - 1 - 2).natAbs = (D - 3).natAbs := by omega
  have e2 : (D - 2).natAbs = (D - 3).natAbs + 1 := by omega
  rw [half_cast _ hN, e1, e2, pow_succ]
  push_cast [cast_pow3]
  have hp : (3 : ℚ) ^ (D - 3).natAbs ≠ 0 := by positivity
  first
  | (field_simp; ring)
  | field_simp

/-- `W` odd, `p = false`, `e ≤ 0`: `u' = (u + 3^-(a+1))/2`. -/
theorem b5 (D W : ℤ) (hW : ¬ W % 2 = 0) (he : ¬ 1 ≤ D - 2) :
    Contract (uq D W) (uqs (upd D W false)) := by
  have hN : (3 * W + 1) % 2 = 0 := by omega
  obtain ⟨h0, h1⟩ := inv_bounds ((D - 2).natAbs + 1)
  refine ⟨1 / (3 : ℚ) ^ ((D - 2).natAbs + 1), by rw [abs_le]; constructor <;> linarith, ?_⟩
  unfold uqs upd
  rw [if_neg hW, if_pos rfl, if_neg he]
  dsimp only
  unfold uq
  have e1 : (D - 1 - 2).natAbs = (D - 2).natAbs + 1 := by omega
  rw [half_cast _ hN, e1, pow_succ]
  push_cast
  have hp : (3 : ℚ) ^ (D - 2).natAbs ≠ 0 := by positivity
  first
  | (field_simp; ring)
  | field_simp

/-- `W` odd, `p = true`, `e ≥ 0`: `u' = (u - 3^-(a+1))/2`. -/
theorem b6 (D W : ℤ) (hW : ¬ W % 2 = 0) (he : 0 ≤ D - 2) :
    Contract (uq D W) (uqs (upd D W true)) := by
  have hN : (3 * W - 1) % 2 = 0 := by omega
  obtain ⟨h0, h1⟩ := inv_bounds ((D - 2).natAbs + 1)
  refine ⟨-(1 / (3 : ℚ) ^ ((D - 2).natAbs + 1)), by rw [abs_le]; constructor <;> linarith, ?_⟩
  unfold uqs upd
  rw [if_neg hW, if_neg (show ¬ (true = false) by decide), if_pos he]
  dsimp only
  unfold uq
  have e1 : (D + 1 - 2).natAbs = (D - 2).natAbs + 1 := by omega
  rw [half_cast _ hN, e1, pow_succ]
  push_cast
  have hp : (3 : ℚ) ^ (D - 2).natAbs ≠ 0 := by positivity
  first
  | (field_simp; ring)
  | field_simp

/-- `W` odd, `p = true`, `e = -1`: `u' = (3u - 1)/2`. -/
theorem b7 (D W : ℤ) (hW : ¬ W % 2 = 0) (he : ¬ 0 ≤ D - 2) (he1 : D - 2 = -1) :
    Expand (uq D W) (uqs (upd D W true)) := by
  have hN : (W - 1) % 2 = 0 := by omega
  refine ⟨-1, by norm_num, ?_⟩
  unfold uqs upd
  rw [if_neg hW, if_neg (show ¬ (true = false) by decide), if_neg he, if_pos he1]
  dsimp only
  unfold uq
  have e1 : (D + 1 - 2).natAbs = 0 := by omega
  have e2 : (D - 2).natAbs = 1 := by omega
  rw [half_cast _ hN, e1, e2, pow_zero, pow_one]
  first
  | (push_cast; ring)
  | push_cast
  | (field_simp; ring)

/-- `W` odd, `p = true`, `e ≤ -2`: `u' = (3u - 1)/2`. -/
theorem b8 (D W : ℤ) (hW : ¬ W % 2 = 0) (he : ¬ 0 ≤ D - 2) (he1 : ¬ D - 2 = -1) :
    Expand (uq D W) (uqs (upd D W true)) := by
  have hodd := pow3_odd (1 - D).natAbs
  have hN : (W - pow3 (1 - D).natAbs) % 2 = 0 := by omega
  refine ⟨-1, by norm_num, ?_⟩
  unfold uqs upd
  rw [if_neg hW, if_neg (show ¬ (true = false) by decide), if_neg he, if_neg he1]
  dsimp only
  unfold uq
  have e1 : (D + 1 - 2).natAbs = (1 - D).natAbs := by omega
  have e2 : (D - 2).natAbs = (1 - D).natAbs + 1 := by omega
  rw [half_cast _ hN, e1, e2, pow_succ]
  push_cast [cast_pow3]
  have hp : (3 : ℚ) ^ (1 - D).natAbs ≠ 0 := by positivity
  first
  | (field_simp; ring)
  | field_simp

/-- Every step of the chain is a contraction or an expansion in `u`. -/
theorem step_shape (D W : ℤ) (p : Bool) :
    Contract (uq D W) (uqs (upd D W p)) ∨ Expand (uq D W) (uqs (upd D W p)) := by
  by_cases hW : W % 2 = 0
  · cases p
    · exact Or.inl (b1 D W hW)
    · by_cases he : 0 ≤ D - 2
      · exact Or.inr (b2 D W hW he)
      · exact Or.inr (b3 D W hW he)
  · cases p
    · by_cases he : 1 ≤ D - 2
      · exact Or.inr (b4 D W hW he)
      · exact Or.inl (b5 D W hW he)
    · by_cases he : 0 ≤ D - 2
      · exact Or.inl (b6 D W hW he)
      · by_cases he1 : D - 2 = -1
        · exact Or.inr (b7 D W hW he he1)
        · exact Or.inr (b8 D W hW he he1)

/-- At least one coin contracts. -/
theorem contracting_coin (D W : ℤ) :
    Contract (uq D W) (uqs (upd D W false)) ∨ Contract (uq D W) (uqs (upd D W true)) := by
  by_cases hW : W % 2 = 0
  · exact Or.inl (b1 D W hW)
  · by_cases he : 1 ≤ D - 2
    · exact Or.inr (b6 D W hW (by omega))
    · exact Or.inl (b5 D W hW he)

/-! ### Drift of `V = |u|^(4/5)` -/

/-- `C = (1/2)^(4/5) = 2^(-4/5)`. -/
noncomputable def Cdrift : ℝ := (1 / 2 : ℝ) ^ (4 / 5 : ℝ)

/-- `(3/2)^(4/5)`. -/
noncomputable def Kexp : ℝ := (3 / 2 : ℝ) ^ (4 / 5 : ℝ)

/-- `ρ = (2^(-4/5) + (3/2)^(4/5))/2`. -/
noncomputable def rhoDrift : ℝ := (Cdrift + Kexp) / 2

/-- Potential `V = |u|^(4/5)` of a state. -/
noncomputable def Vpot (s : ℤ × ℤ) : ℝ := |((uqs s : ℚ) : ℝ)| ^ (4 / 5 : ℝ)

theorem rpow_subadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (4 / 5 : ℝ) ≤ a ^ (4 / 5 : ℝ) + b ^ (4 / 5 : ℝ) := by
  first
  | exact Real.rpow_add_le_add_rpow ha hb (by norm_num) (by norm_num)
  | exact Real.rpow_add_le_add_rpow a b ha hb (by norm_num) (by norm_num)

theorem abs_add_le' (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  first
  | exact abs_add_le a b
  | exact abs_add a b

theorem Cdrift_nonneg : 0 ≤ Cdrift := by unfold Cdrift; positivity

theorem Cdrift_le_Kexp : Cdrift ≤ Kexp := by
  unfold Cdrift Kexp
  exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)

theorem contract_bound {u u' : ℚ} (h : Contract u u') :
    |(u' : ℝ)| ^ (4 / 5 : ℝ) ≤ Cdrift * |(u : ℝ)| ^ (4 / 5 : ℝ) + Cdrift := by
  obtain ⟨δ, hδ, hu⟩ := h
  have hδR : |(δ : ℝ)| ≤ 1 := by exact_mod_cast hδ
  have huR : (u' : ℝ) = ((u : ℝ) + (δ : ℝ)) / 2 := by
    first
    | (rw [hu]; push_cast; ring)
    | (rw [hu]; push_cast)
    | (rw [hu]; norm_num)
  have h1 : |(u' : ℝ)| ≤ (1 / 2) * (|(u : ℝ)| + 1) := by
    rw [huR, abs_div, abs_two]
    have hab := abs_add_le' (u : ℝ) (δ : ℝ)
    linarith
  have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 4 / 5)
  have hmul : ((1 / 2 : ℝ) * (|(u : ℝ)| + 1)) ^ (4 / 5 : ℝ)
      = (1 / 2 : ℝ) ^ (4 / 5 : ℝ) * (|(u : ℝ)| + 1) ^ (4 / 5 : ℝ) :=
    Real.mul_rpow (by norm_num) (by positivity)
  rw [hmul] at h2
  have h3 := rpow_subadd (abs_nonneg (u : ℝ)) zero_le_one
  rw [Real.one_rpow] at h3
  calc |(u' : ℝ)| ^ (4 / 5 : ℝ)
      ≤ (1 / 2 : ℝ) ^ (4 / 5 : ℝ) * (|(u : ℝ)| + 1) ^ (4 / 5 : ℝ) := h2
    _ ≤ (1 / 2 : ℝ) ^ (4 / 5 : ℝ) * (|(u : ℝ)| ^ (4 / 5 : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = Cdrift * |(u : ℝ)| ^ (4 / 5 : ℝ) + Cdrift := by unfold Cdrift; ring

theorem expand_bound {u u' : ℚ} (h : Expand u u') :
    |(u' : ℝ)| ^ (4 / 5 : ℝ) ≤ Kexp * |(u : ℝ)| ^ (4 / 5 : ℝ) + Cdrift := by
  obtain ⟨δ, hδ, hu⟩ := h
  have hδR : |(δ : ℝ)| ≤ 1 := by exact_mod_cast hδ
  have huR : (u' : ℝ) = (3 * (u : ℝ) + (δ : ℝ)) / 2 := by
    first
    | (rw [hu]; push_cast; ring)
    | (rw [hu]; push_cast)
    | (rw [hu]; norm_num)
  have h1 : |(u' : ℝ)| ≤ (3 / 2) * (|(u : ℝ)| + 1 / 3) := by
    rw [huR, abs_div, abs_two]
    have hab := abs_add_le' (3 * (u : ℝ)) (δ : ℝ)
    have h3u : |3 * (u : ℝ)| = 3 * |(u : ℝ)| := by
      rw [abs_mul]; norm_num
    linarith
  have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 4 / 5)
  have hmul : ((3 / 2 : ℝ) * (|(u : ℝ)| + 1 / 3)) ^ (4 / 5 : ℝ)
      = (3 / 2 : ℝ) ^ (4 / 5 : ℝ) * (|(u : ℝ)| + 1 / 3) ^ (4 / 5 : ℝ) :=
    Real.mul_rpow (by norm_num) (by positivity)
  rw [hmul] at h2
  have h3 := rpow_subadd (abs_nonneg (u : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hK : (3 / 2 : ℝ) ^ (4 / 5 : ℝ) * (1 / 3 : ℝ) ^ (4 / 5 : ℝ)
      = (1 / 2 : ℝ) ^ (4 / 5 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num
  calc |(u' : ℝ)| ^ (4 / 5 : ℝ)
      ≤ (3 / 2 : ℝ) ^ (4 / 5 : ℝ) * (|(u : ℝ)| + 1 / 3) ^ (4 / 5 : ℝ) := h2
    _ ≤ (3 / 2 : ℝ) ^ (4 / 5 : ℝ) * (|(u : ℝ)| ^ (4 / 5 : ℝ) + (1 / 3 : ℝ) ^ (4 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = Kexp * |(u : ℝ)| ^ (4 / 5 : ℝ) + Cdrift := by
        unfold Kexp Cdrift
        rw [mul_add, hK]

/-- Either coin: `V' ≤ (3/2)^(4/5) V + C`. -/
theorem coin_bound (D W : ℤ) (p : Bool) :
    Vpot (upd D W p) ≤ Kexp * |((uq D W : ℚ) : ℝ)| ^ (4 / 5 : ℝ) + Cdrift := by
  have hV : 0 ≤ |((uq D W : ℚ) : ℝ)| ^ (4 / 5 : ℝ) := by positivity
  have hCK := mul_le_mul_of_nonneg_right Cdrift_le_Kexp hV
  unfold Vpot
  rcases step_shape D W p with h | h
  · have := contract_bound h
    linarith
  · exact expand_bound h

/-- **Drift.** `(V(p=0) + V(p=1))/2 ≤ ρ V + C` for every state. -/
theorem drift (D W : ℤ) :
    (Vpot (upd D W false) + Vpot (upd D W true)) / 2
      ≤ rhoDrift * |((uq D W : ℚ) : ℝ)| ^ (4 / 5 : ℝ) + Cdrift := by
  have hf := coin_bound D W false
  have ht := coin_bound D W true
  unfold rhoDrift
  rcases contracting_coin D W with h | h
  · have hc := contract_bound h
    unfold Vpot at hf ht ⊢
    linarith
  · have hc := contract_bound h
    unfold Vpot at hf ht ⊢
    linarith

/-! ### Numerical constants -/

/-- `(x^(4/5))^5 = x^4` for `x ≥ 0`. -/
theorem rpow45_pow5 {x : ℝ} (hx : 0 ≤ x) : (x ^ (4 / 5 : ℝ)) ^ (5 : ℕ) = x ^ (4 : ℕ) := by
  rw [← Real.rpow_natCast (x ^ (4 / 5 : ℝ)) 5, ← Real.rpow_mul hx]
  rw [show (4 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem two_rpow_pow5 : ((2 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) = 16 := by
  rw [rpow45_pow5 (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem three_halves_rpow_pow5 : ((3 / 2 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) = 81 / 16 := by
  rw [rpow45_pow5 (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  norm_num

/-- `2^(4/5) > 1.74`, from `1.74^5 < 16`. -/
theorem two_rpow_gt : (1.74 : ℝ) < (2 : ℝ) ^ (4 / 5 : ℝ) := by
  by_contra hle
  push_neg at hle
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (4 / 5 : ℝ) := by positivity
  have h5 : ((2 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) ≤ (1.74 : ℝ) ^ (5 : ℕ) := by
    first
    | exact pow_le_pow_left₀ h0 hle 5
    | exact pow_le_pow_left h0 hle 5
  rw [two_rpow_pow5] at h5
  norm_num at h5

/-- `(3/2)^(4/5) < 1.384`, from `1.384^5 > (3/2)^4`. -/
theorem Kexp_lt : Kexp < 1.384 := by
  unfold Kexp
  by_contra hle
  push_neg at hle
  have h5 : (1.384 : ℝ) ^ (5 : ℕ) ≤ ((3 / 2 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) := by
    first
    | exact pow_le_pow_left₀ (by norm_num) hle 5
    | exact pow_le_pow_left (by norm_num) hle 5
  rw [three_halves_rpow_pow5] at h5
  norm_num at h5

theorem Cdrift_mul : Cdrift * (2 : ℝ) ^ (4 / 5 : ℝ) = 1 := by
  unfold Cdrift
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `C = 2^(-4/5) < 0.5748`. -/
theorem Cdrift_lt : Cdrift < 0.5748 := by
  have h1 := Cdrift_mul
  have h2 := two_rpow_gt
  have h0 := Cdrift_nonneg
  nlinarith

/-- `ρ < 0.9794`. -/
theorem rho_lt : rhoDrift < 0.9794 := by
  have hC := Cdrift_lt
  have hK := Kexp_lt
  unfold rhoDrift
  linarith

theorem rho_nonneg : 0 ≤ rhoDrift := by
  have hC := Cdrift_nonneg
  have hK : 0 ≤ Kexp := by unfold Kexp; positivity
  unfold rhoDrift
  linarith

/-- `M = C/(1-ρ) < 28`. -/
theorem M_lt : Cdrift / (1 - rhoDrift) < 28 := by
  have hC := Cdrift_lt
  have hK := Kexp_lt
  have hpos : 0 < 1 - rhoDrift := by have := rho_lt; linarith
  first
  | rw [div_lt_iff₀ hpos]
  | rw [div_lt_iff hpos]
  unfold rhoDrift
  linarith

/-! ### Excursion (iterate) bound -/

/-- `e_{t+1} ≤ ρ e_t + C` gives `e_t ≤ M + ρ^t (e_0 - M)`, `M = C/(1-ρ)`. -/
theorem iterate_bound (e : ℕ → ℝ) (ρ C : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ t, e (t + 1) ≤ ρ * e t + C) :
    ∀ t, e t ≤ C / (1 - ρ) + ρ ^ t * (e 0 - C / (1 - ρ)) := by
  have hne : (1 - ρ) ≠ 0 := by
    have : (0 : ℝ) < 1 - ρ := by linarith
    exact this.ne'
  have hMdef : C / (1 - ρ) * (1 - ρ) = C := by
    first
    | exact div_mul_cancel₀ C hne
    | field_simp
  intro t
  induction t with
  | zero =>
    first
    | (rw [pow_zero, one_mul]; linarith)
    | simp
  | succ t ih =>
    have hm := mul_le_mul_of_nonneg_left ih hρ0
    calc e (t + 1) ≤ ρ * e t + C := h t
      _ ≤ ρ * (C / (1 - ρ) + ρ ^ t * (e 0 - C / (1 - ρ))) + C := by linarith
      _ = C / (1 - ρ) + ρ ^ (t + 1) * (e 0 - C / (1 - ρ)) := by
          rw [pow_succ]
          linear_combination (-1 : ℝ) * hMdef

/-- Consequently `e_t ≤ max e_0 M` at every time (in particular at a stopping time `τ ≥ 2`
in the conditional form, supplied as a hypothesis by the caller). -/
theorem iterate_le_max (e : ℕ → ℝ) (ρ C : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ t, e (t + 1) ≤ ρ * e t + C) (t : ℕ) :
    e t ≤ max (e 0) (C / (1 - ρ)) := by
  have hb := iterate_bound e ρ C hρ0 hρ1 h t
  have hp0 : 0 ≤ ρ ^ t := pow_nonneg hρ0 t
  have hp1 : ρ ^ t ≤ 1 := by
    first
    | exact pow_le_one₀ hρ0 hρ1.le
    | exact pow_le_one _ hρ0 hρ1.le
  rcases le_total (e 0) (C / (1 - ρ)) with hle | hle
  · have : ρ ^ t * (e 0 - C / (1 - ρ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp0 (by linarith)
    exact le_trans (by linarith) (le_max_right _ _)
  · have : ρ ^ t * (e 0 - C / (1 - ρ)) ≤ e 0 - C / (1 - ρ) :=
      mul_le_of_le_one_left (by linarith) hp1
    exact le_trans (by linarith) (le_max_left _ _)

/-- The drift constants of this file satisfy the hypotheses of `iterate_le_max`. -/
theorem drift_iterate_le_max (e : ℕ → ℝ)
    (h : ∀ t, e (t + 1) ≤ rhoDrift * e t + Cdrift) (t : ℕ) :
    e t ≤ max (e 0) 28 := by
  have hρ1 : rhoDrift < 1 := by have := rho_lt; linarith
  have := iterate_le_max e rhoDrift Cdrift rho_nonneg hρ1 h t
  have hM := M_lt
  exact le_trans this (max_le_max le_rfl hM.le)

/-! ### Return tightness and minorization arithmetic -/

theorem uq_one (W : ℤ) : ((uq 1 W : ℚ) : ℝ) = (W : ℝ) / 3 := by
  unfold uq
  rw [show ((1 : ℤ) - 2).natAbs = 1 by decide, pow_one]
  first
  | (push_cast; ring)
  | push_cast
  | norm_num

/-- At `D = 1`, `|W| > 1000` forces `V > 100` (since `(1000/3)^4 > 100^5`). -/
theorem potential_gt_of_big_return (W : ℤ) (hW : 1000 < |W|) : 100 < Vpot (1, W) := by
  have hWR : (1000 : ℝ) < |(W : ℝ)| := by exact_mod_cast hW
  have hx : (1000 / 3 : ℝ) < |((uq 1 W : ℚ) : ℝ)| := by
    rw [uq_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hx0 : (0 : ℝ) ≤ |((uq 1 W : ℚ) : ℝ)| := abs_nonneg _
  show 100 < |((uq 1 W : ℚ) : ℝ)| ^ (4 / 5 : ℝ)
  by_contra hle
  push_neg at hle
  have h0 : (0 : ℝ) ≤ |((uq 1 W : ℚ) : ℝ)| ^ (4 / 5 : ℝ) := by positivity
  have h5 : (|((uq 1 W : ℚ) : ℝ)| ^ (4 / 5 : ℝ)) ^ (5 : ℕ) ≤ (100 : ℝ) ^ (5 : ℕ) := by
    first
    | exact pow_le_pow_left₀ h0 hle 5
    | exact pow_le_pow_left h0 hle 5
  rw [rpow45_pow5 hx0] at h5
  have h4 : (1000 / 3 : ℝ) ^ (4 : ℕ) ≤ |((uq 1 W : ℚ) : ℝ)| ^ (4 : ℕ) := by
    first
    | exact pow_le_pow_left₀ (by norm_num) hx.le 4
    | exact pow_le_pow_left (by norm_num) hx.le 4
  norm_num at h4 h5
  linarith

/-- Markov arithmetic: `100·P(V > 100) ≤ E V ≤ 28` gives `P(|W_return| ≤ 1000) ≥ 0.72`. -/
theorem tight_of_markov (pBad EV : ℝ) (hM : 100 * pBad ≤ EV) (hE : EV ≤ 28) :
    (0.72 : ℝ) ≤ 1 - pBad := by
  linarith

/-- Block entry rate: if a good return (probability `≥ 0.72`) reaches the entry set along a
coin path of length `≤ 15` (probability `≥ 2^-15`; the finite BFS enumeration is the explicit
hypothesis `hq`), then the per-return averaged entry rate over blocks of 8 returns is at
least `0.72/(8·2^15)`. -/
theorem block_entry_rate (good q : ℝ) (hg : 0.72 ≤ good) (hq : (1 / 2 : ℝ) ^ 15 ≤ q) :
    (0.72 : ℝ) / (8 * 2 ^ 15) ≤ good * q / 8 := by
  have hm : (0.72 : ℝ) * (1 / 2) ^ 15 ≤ good * q :=
    mul_le_mul hg hq (by positivity) (by linarith)
  have e : (0.72 : ℝ) / (8 * 2 ^ 15) = 0.72 * (1 / 2) ^ 15 / 8 := by norm_num
  rw [e]
  linarith

theorem block_entry_rate_value : (2.7e-6 : ℝ) < 0.72 / (8 * 2 ^ 15) := by norm_num

/-- Catalogue packaging: the probabilistic/StepOnS link enters only as an explicit
hypothesis. -/
theorem stepOnS_of_catalogue {StepOnS : Prop}
    (hcat : (∀ D W : ℤ, (Vpot (upd D W false) + Vpot (upd D W true)) / 2
        ≤ rhoDrift * |((uq D W : ℚ) : ℝ)| ^ (4 / 5 : ℝ) + Cdrift) →
      Cdrift / (1 - rhoDrift) < 28 → StepOnS) :
    StepOnS :=
  hcat drift M_lt

end PairWalkScaledDrift

#print axioms PairWalkScaledDrift.step_shape
#print axioms PairWalkScaledDrift.contracting_coin
#print axioms PairWalkScaledDrift.drift
#print axioms PairWalkScaledDrift.M_lt
#print axioms PairWalkScaledDrift.rho_lt
#print axioms PairWalkScaledDrift.drift_iterate_le_max
#print axioms PairWalkScaledDrift.potential_gt_of_big_return
#print axioms PairWalkScaledDrift.block_entry_rate
