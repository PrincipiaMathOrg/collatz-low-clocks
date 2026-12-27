import Mathlib
import Collatz.Community.Ledger.LandingMultiplicity

/-!
# What `collatz_of_landing_rank` assumes (audit of m-571d6888a7d1)

Four facts about the premises of
`LandingMultiplicity.collatz_of_landing_rank`.

* `rank_elim`: the real `r` only enters through `atg` and `cheap`, and some `r`
  satisfies both iff `3 · |S| · (k^δ)^2 ≤ 16 · D`. The "rank" is a bound on the
  number of distinct landing values in `S`.
* `premises_of_saving`: if the orientation power saving (the hypothesis of
  `HartRoute.collatz_of_orient_x_3x2_sqrt_saving_uncond`) holds, then all premises
  hold with `rows = U = S = ∅`. Together with `collatz_of_landing_rank` this shows
  the premise bundle is equivalent to that saving.
* `profile_mono`, `weights_mono`: Profile is inherited by any smaller weight
  function, so by any subfamily of rows keeping their landings (flip worlds,
  n-603a4911d6 and n-dc318a9c87 §1).
* `support_lower`: under Profile, `S` carrying mass `m` forces
  `D · m² ≤ 2A(P + 2(B + L·E)) · |S| · Q²`. With the premise `constants` and a
  violator mass `≥ c · Q`, this is `|S| ≥ 16 c² D / C²`.
-/

namespace CollatzConjecture.AffineCriterion.LandingRankRestatement

open Finset CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.OrientAdjPower
open CollatzConjecture.AffineCriterion.LandingMultiplicity

noncomputable section

/-- The rank is eliminable: `atg` and `cheap` for some `r` iff the support of `S`
is at most `16 D / (3 k^{2δ})`. -/
theorem rank_elim (s : ℕ) (D x : ℝ) (hx : 0 < x) :
    (∃ r : ℝ, 3 * (s : ℝ) ≤ 16 * r ∧ r * x ^ 2 ≤ D) ↔ 3 * (s : ℝ) * x ^ 2 ≤ 16 * D := by
  have hx2 : 0 < x ^ 2 := by positivity
  constructor
  · rintro ⟨r, h1, h2⟩
    calc 3 * (s : ℝ) * x ^ 2 ≤ 16 * r * x ^ 2 := mul_le_mul_of_nonneg_right h1 hx2.le
      _ = 16 * (r * x ^ 2) := by ring
      _ ≤ 16 * D := by linarith
  · intro h
    refine ⟨D / x ^ 2, ?_, ?_⟩
    · rw [mul_div_assoc', le_div_iff₀ hx2]; linarith
    · rw [div_mul_cancel₀ _ hx2.ne']

/-- Profile passes to any smaller nonnegative weight. -/
theorem profile_mono {U : Finset ℕ} {w w' : ℕ → ℝ} {D Q A B P E : ℝ} {L : ℕ}
    (h : Profile U w D Q A B P E L) (h0 : ∀ y ∈ U, 0 ≤ w' y) (hle : ∀ y ∈ U, w' y ≤ w y) :
    Profile U w' D Q A B P E L where
  pos := h.pos
  scale := h.scale
  coef := h.coef
  base := h.base
  nonneg := h0
  mass := (sum_le_sum hle).trans h.mass
  cap := fun y hy => (mul_le_mul_of_nonneg_left (hle y hy) h.pos.le).trans (h.cap y hy)
  subset := fun i hi S hS =>
    (mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => hle y (hS hy)) h.pos.le).trans
      (h.subset i hi S hS)

/-- Fewer rows with the same landings give smaller weights. -/
theorem weights_mono {rows rows' : Finset ℕ} {land land' : ℕ → ℕ} (hsub : rows' ⊆ rows)
    (heq : ∀ n ∈ rows', land' n = land n) (y : ℕ) :
    weights rows' land' y ≤ weights rows land y := by
  unfold weights
  have : rows'.filter (fun n => land' n = y) ⊆ rows.filter (fun n => land n = y) := by
    intro n hn
    rw [mem_filter] at hn ⊢
    exact ⟨hsub hn.1, (heq n hn.1) ▸ hn.2⟩
  exact_mod_cast card_le_card this

/-- Profile transfers verbatim from a world to any subfamily of its rows with the
same landings, with the same constants. -/
theorem profile_of_subrows {U rows rows' : Finset ℕ} {land land' : ℕ → ℕ}
    {D Q A B P E : ℝ} {L : ℕ} (h : Profile U (weights rows land) D Q A B P E L)
    (hsub : rows' ⊆ rows) (heq : ∀ n ∈ rows', land' n = land n) :
    Profile U (weights rows' land') D Q A B P E L :=
  profile_mono h (fun _ _ => by unfold weights; positivity)
    (fun y _ => weights_mono hsub heq y)

/-- Mass on `S` forces a large support: `D m² ≤ 2A(P+2(B+LE)) |S| Q²`. -/
theorem support_lower {U S : Finset ℕ} {w : ℕ → ℝ} {D Q A B P E : ℝ} {L : ℕ}
    (h : Profile U w D Q A B P E L) (hs : S ⊆ U) :
    D * (∑ y ∈ S, w y) ^ 2 ≤ 2 * A * (P + 2 * (B + L * E)) * (S.card : ℝ) * Q ^ 2 := by
  have cs := sq_sum_le_card_mul_sum_sq (s := S) (f := w)
  have hsub : ∑ y ∈ S, w y ^ 2 ≤ ∑ y ∈ U, w y ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  have hc := collision h
  have hd := h.pos
  calc D * (∑ y ∈ S, w y) ^ 2 ≤ D * ((S.card : ℝ) * ∑ y ∈ U, w y ^ 2) :=
        mul_le_mul_of_nonneg_left (cs.trans
          (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))) hd.le
    _ = (S.card : ℝ) * (D * ∑ y ∈ U, w y ^ 2) := by ring
    _ ≤ (S.card : ℝ) * (2 * A * (P + 2 * (B + L * E)) * Q ^ 2) :=
        mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
    _ = _ := by ring

/-- With the premise `constants`, a mass `≥ c Q` on `S` forces `16 c² D ≤ C² |S|`. -/
theorem support_lower_const {U S : Finset ℕ} {w : ℕ → ℝ} {D Q A B P E C c : ℝ} {L : ℕ}
    (h : Profile U w D Q A B P E L) (hs : S ⊆ U)
    (hconst : 32 * A * (P + 2 * (B + L * E)) ≤ C ^ 2)
    (hc : 0 ≤ c) (hm : c * Q ≤ ∑ y ∈ S, w y) :
    16 * c ^ 2 * D * Q ^ 2 ≤ C ^ 2 * (S.card : ℝ) * Q ^ 2 := by
  have h1 := support_lower h hs
  have hq := h.scale
  have hd := h.pos
  have hm2 : (c * Q) ^ 2 ≤ (∑ y ∈ S, w y) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc hq) hm 2
  have hS : (0 : ℝ) ≤ (S.card : ℝ) * Q ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hm2 hd.le, mul_le_mul_of_nonneg_right hconst hS]

/-- The converse: the orientation power saving gives every premise of
`collatz_of_landing_rank`, with `rows = U = S = ∅`, `D = 1` and all other
constants zero. -/
theorem premises_of_saving (δ : ℝ) (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, (orientCount reachesOneBool formX form3x2 true false (2 ^ k) : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    let rows : ℕ → Finset ℕ := fun _ => ∅
    let U : ℕ → Finset ℕ := fun _ => ∅
    let S : ℕ → Finset ℕ := fun _ => ∅
    let land : ℕ → ℕ → ℕ := fun _ _ => 0
    let D : ℕ → ℝ := fun _ => 1
    let Z : ℕ → ℝ := fun _ => 0
    let L : ℕ → ℕ := fun _ => 0
    (∀ k ≥ k₀, Profile (U k) (weights (rows k) (land k)) (D k)
        ((2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2)) (Z k) (Z k) (Z k) (Z k) (L k)) ∧
    (∀ k ≥ k₀, 32 * Z k * (Z k + 2 * (Z k + L k * Z k)) ≤ C ^ 2) ∧
    (∀ k ≥ k₀, (orientCount reachesOneBool formX form3x2 true false (2 ^ k) : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ) +
        ∑ y ∈ S k, weights (rows k) (land k) y) ∧
    (∀ k ≥ k₀, S k ⊆ U k) ∧
    (∀ k ≥ k₀, 3 * ((S k).card : ℝ) ≤ 16 * Z k) ∧
    (∀ k ≥ k₀, Z k * ((k : ℝ) ^ δ) ^ 2 ≤ D k) := by
  intro rows U S land D Z L
  refine ⟨fun k _ => ?_, fun k _ => by simp [Z]; positivity, fun k hk => ?_,
    fun k _ => le_rfl, fun k _ => by simp [S, Z], fun k _ => by simp [Z, D]⟩
  · exact
      { pos := by simp [D]
        scale := by positivity
        coef := le_rfl
        base := le_rfl
        nonneg := by simp [U]
        mass := by simp [U, Z]
        cap := by simp [U]
        subset := fun i hi => absurd hi (by simp [L]) }
  · simpa [S] using h k hk

end

end CollatzConjecture.AffineCriterion.LandingRankRestatement

#print axioms CollatzConjecture.AffineCriterion.LandingRankRestatement.rank_elim
#print axioms CollatzConjecture.AffineCriterion.LandingRankRestatement.profile_of_subrows
#print axioms CollatzConjecture.AffineCriterion.LandingRankRestatement.support_lower_const
#print axioms CollatzConjecture.AffineCriterion.LandingRankRestatement.premises_of_saving
