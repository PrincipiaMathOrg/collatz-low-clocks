import Mathlib
import Collatz.Community.Ledger.IPMCentreMobius

/-!
# Gamma-cancellation mixing: a γ cap alone does not bound the residual

Lean form of the abstract lemma of thinking-d note n-450dfcc3b8 (part lean-fc637490b008), for the
law-class guard of the uniform-γ route. It is stated with `IPMCentreMobius.gam g s μ = μ(g)/μ(s)`,
the γ of the landed Möbius identity (lean-43adeaf5cb6b).

Finite cells `ι`, masses `s`, weights `g` (so `γ_i = g_i / s_i`), a residual `r` and a next mass
`φ`.

* `two_cell`: if `γ_i ≤ G ≤ γ_j`, `s_i, s_j > 0`, `r_i, r_j ≥ c > 0` and `φ_i, φ_j ∈ (0, Smax]`,
  the two-point law `μ = w δ_i + (1-w) δ_j` (`pairLaw`) has `γ_μ = G` exactly, `μ(r) ≥ c` and
  `μ(r)/μ(φ) ≥ c/Smax`. The case `i = j` and the degenerate cases `γ_i = G` or `γ_j = G` are
  included. `two_cell_neg` is the same with `r_i, r_j ≤ -c`.
* `explicit_weight`: the weight of the note, `w = s_j(γ_j - G)/(s_i(G - γ_i) + s_j(γ_j - G))`,
  lies in `[0,1]` and balances the pair whenever the denominator is positive.
* `k_pairs`: for `K ≥ 1` straddling pairs `(p t, q t)` with every residual `≥ c`, the law
  `μ = K⁻¹ ∑_t pairLaw (p t) (q t) (w t)` gives every pair mass `1/K`, and every pair is
  internally balanced. It has `γ_μ = G`, `μ(r) ≥ c` and `μ(r)/μ(φ) ≥ c/Smax`. When distinct
  pairs occupy distinct buckets, every bucket has `μ`-mass `≤ 1/K`.

So a cap on γ, and with `K` pairs a cap `≥ 1/K` on the share of a bucket, cannot alone bound the
defect numerator `μ(r)/μ(φ)`. A bound needs a joint (γ, residual) sign separation.
-/

namespace CollatzConjecture.GammaCancellationMixing

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two-point law `w δ_i + (1 - w) δ_j` (for `i = j` the point mass at `i`). -/
def pairLaw (i j : ι) (w : ℝ) : ι → ℝ :=
  fun x => w * (if x = i then 1 else 0) + (1 - w) * (if x = j then 1 else 0)

theorem sum_pairLaw_mul (i j : ι) (w : ℝ) (f : ι → ℝ) :
    ∑ x, pairLaw i j w x * f x = w * f i + (1 - w) * f j := by
  simp only [pairLaw, add_mul, sum_add_distrib, mul_assoc, ite_mul, one_mul, zero_mul]
  rw [← mul_sum, ← mul_sum, sum_ite_eq' univ i f, sum_ite_eq' univ j f]
  simp

theorem sum_pairLaw (i j : ι) (w : ℝ) : ∑ x, pairLaw i j w x = 1 := by
  have h := sum_pairLaw_mul i j w (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  ring

theorem pairLaw_nonneg {i j : ι} {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x : ι) :
    0 ≤ pairLaw i j w x := by
  unfold pairLaw
  split_ifs <;> linarith

theorem pairLaw_support {i j x : ι} (w : ℝ) (hi : x ≠ i) (hj : x ≠ j) : pairLaw i j w x = 0 := by
  simp [pairLaw, hi, hj]

/-- A balancing weight for `a ≤ 0 ≤ b`. -/
theorem exists_weight {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∃ w, 0 ≤ w ∧ w ≤ 1 ∧ w * a + (1 - w) * b = 0 := by
  rcases eq_or_lt_of_le (show 0 ≤ b - a by linarith) with h | h
  · exact ⟨1, zero_le_one, le_rfl, by linarith⟩
  · refine ⟨b / (b - a), div_nonneg hb h.le, (div_le_one h).mpr (by linarith), ?_⟩
    field_simp
    ring

/-- The explicit weight of n-450dfcc3b8, when its denominator is positive. -/
theorem explicit_weight {si sj gi gj G : ℝ} (hsi : 0 < si) (hsj : 0 < sj) (hi : gi / si ≤ G)
    (hj : G ≤ gj / sj) (hD : 0 < si * (G - gi / si) + sj * (gj / sj - G)) :
    0 ≤ sj * (gj / sj - G) / (si * (G - gi / si) + sj * (gj / sj - G)) ∧
    sj * (gj / sj - G) / (si * (G - gi / si) + sj * (gj / sj - G)) ≤ 1 ∧
    sj * (gj / sj - G) / (si * (G - gi / si) + sj * (gj / sj - G)) * (gi - G * si) +
      (1 - sj * (gj / sj - G) / (si * (G - gi / si) + sj * (gj / sj - G))) * (gj - G * sj) = 0 := by
  have ea : si * (G - gi / si) = -(gi - G * si) := by field_simp; ring
  have eb : sj * (gj / sj - G) = gj - G * sj := by field_simp
  have ha : 0 ≤ si * (G - gi / si) := mul_nonneg hsi.le (by linarith)
  have hb : 0 ≤ sj * (gj / sj - G) := mul_nonneg hsj.le (by linarith)
  refine ⟨div_nonneg hb hD.le, (div_le_one hD).mpr (by linarith), ?_⟩
  rw [ea, eb] at hD ⊢
  field_simp
  ring

/-- Below or at the level: `γ_i ≤ G` means `g_i - G s_i ≤ 0`. -/
theorem excess_nonpos {si gi G : ℝ} (hsi : 0 < si) (hi : gi / si ≤ G) : gi - G * si ≤ 0 := by
  rw [div_le_iff₀ hsi] at hi
  linarith

theorem excess_nonneg {sj gj G : ℝ} (hsj : 0 < sj) (hj : G ≤ gj / sj) : 0 ≤ gj - G * sj := by
  rw [le_div_iff₀ hsj] at hj
  linarith

/-- The defect-ratio bound: `μ(r) ≥ c > 0` and `0 < μ(φ) ≤ Smax` give `μ(r)/μ(φ) ≥ c/Smax`. -/
theorem ratio_bound {R Φ c Smax : ℝ} (hc : 0 < c) (hR : c ≤ R) (hΦ : 0 < Φ) (hΦS : Φ ≤ Smax) :
    c / Smax ≤ R / Φ := by
  have hS : 0 < Smax := lt_of_lt_of_le hΦ hΦS
  rw [div_le_div_iff₀ hS hΦ]
  nlinarith [mul_le_mul_of_nonneg_left hΦS hc.le, mul_le_mul_of_nonneg_right hR hS.le]

theorem ratio_bound_neg {R Φ c Smax : ℝ} (hc : 0 < c) (hR : R ≤ -c) (hΦ : 0 < Φ)
    (hΦS : Φ ≤ Smax) : R / Φ ≤ -c / Smax := by
  have := ratio_bound hc (show c ≤ -R by linarith) hΦ hΦS
  rw [neg_div] at this ⊢
  linarith

theorem pair_pos {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < w * a + (1 - w) * b := by
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left a b) hw0,
    mul_le_mul_of_nonneg_left (min_le_right a b) (sub_nonneg.mpr hw1), lt_min ha hb]

theorem pair_le {a b w M : ℝ} (ha : a ≤ M) (hb : b ≤ M) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    w * a + (1 - w) * b ≤ M := by
  nlinarith [mul_le_mul_of_nonneg_left ha hw0, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hw1)]

theorem pair_ge {a b w c : ℝ} (ha : c ≤ a) (hb : c ≤ b) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    c ≤ w * a + (1 - w) * b := by
  nlinarith [mul_le_mul_of_nonneg_left ha hw0, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hw1)]

/-- **Two cells.** Two cells straddling `G` with residuals `≥ c` carry a law of exact level `G`
whose residual is `≥ c` and whose defect numerator is `≥ c / Smax`. -/
theorem two_cell {s g r φ : ι → ℝ} {G c Smax : ℝ} {i j : ι}
    (hsi : 0 < s i) (hsj : 0 < s j) (hi : g i / s i ≤ G) (hj : G ≤ g j / s j)
    (hc : 0 < c) (hri : c ≤ r i) (hrj : c ≤ r j)
    (hφi : 0 < φ i) (hφj : 0 < φ j) (hφi' : φ i ≤ Smax) (hφj' : φ j ≤ Smax) :
    ∃ w, 0 ≤ w ∧ w ≤ 1 ∧
      (∀ x, 0 ≤ pairLaw i j w x) ∧ ∑ x, pairLaw i j w x = 1 ∧
      (∀ x, x ≠ i → x ≠ j → pairLaw i j w x = 0) ∧
      0 < ∑ x, pairLaw i j w x * s x ∧
      IPMCentreMobius.gam g s (pairLaw i j w) = G ∧
      c ≤ ∑ x, pairLaw i j w x * r x ∧
      c / Smax ≤ (∑ x, pairLaw i j w x * r x) / (∑ x, pairLaw i j w x * φ x) := by
  obtain ⟨w, hw0, hw1, hw⟩ := exists_weight (excess_nonpos hsi hi) (excess_nonneg hsj hj)
  have hS : 0 < ∑ x, pairLaw i j w x * s x := by
    rw [sum_pairLaw_mul]; exact pair_pos hsi hsj hw0 hw1
  have hR : c ≤ ∑ x, pairLaw i j w x * r x := by
    rw [sum_pairLaw_mul]; exact pair_ge hri hrj hw0 hw1
  refine ⟨w, hw0, hw1, pairLaw_nonneg hw0 hw1, sum_pairLaw i j w,
    fun x hx hy => pairLaw_support w hx hy, hS, ?_, hR, ?_⟩
  · unfold IPMCentreMobius.gam
    rw [div_eq_iff hS.ne', sum_pairLaw_mul, sum_pairLaw_mul]
    linear_combination hw
  · refine ratio_bound hc hR ?_ ?_
    · rw [sum_pairLaw_mul]; exact pair_pos hφi hφj hw0 hw1
    · rw [sum_pairLaw_mul]; exact pair_le hφi' hφj' hw0 hw1

/-- **Two cells, negative residual.** -/
theorem two_cell_neg {s g r φ : ι → ℝ} {G c Smax : ℝ} {i j : ι}
    (hsi : 0 < s i) (hsj : 0 < s j) (hi : g i / s i ≤ G) (hj : G ≤ g j / s j)
    (hc : 0 < c) (hri : r i ≤ -c) (hrj : r j ≤ -c)
    (hφi : 0 < φ i) (hφj : 0 < φ j) (hφi' : φ i ≤ Smax) (hφj' : φ j ≤ Smax) :
    ∃ w, 0 ≤ w ∧ w ≤ 1 ∧
      (∀ x, 0 ≤ pairLaw i j w x) ∧ ∑ x, pairLaw i j w x = 1 ∧
      (∀ x, x ≠ i → x ≠ j → pairLaw i j w x = 0) ∧
      0 < ∑ x, pairLaw i j w x * s x ∧
      IPMCentreMobius.gam g s (pairLaw i j w) = G ∧
      ∑ x, pairLaw i j w x * r x ≤ -c ∧
      (∑ x, pairLaw i j w x * r x) / (∑ x, pairLaw i j w x * φ x) ≤ -c / Smax := by
  obtain ⟨w, hw0, hw1, hpos, hsum, hsupp, hS, hγ, hR, -⟩ :=
    two_cell (r := fun x => -r x) (φ := φ) hsi hsj hi hj hc (by linarith) (by linarith)
      hφi hφj hφi' hφj'
  have hR' : ∑ x, pairLaw i j w x * r x ≤ -c := by
    have e : ∑ x, pairLaw i j w x * -r x = -∑ x, pairLaw i j w x * r x := by
      rw [← sum_neg_distrib]; simp
    rw [e] at hR; linarith
  refine ⟨w, hw0, hw1, hpos, hsum, hsupp, hS, hγ, hR', ratio_bound_neg hc hR' ?_ ?_⟩
  · rw [sum_pairLaw_mul]; exact pair_pos hφi hφj hw0 hw1
  · rw [sum_pairLaw_mul]; exact pair_le hφi' hφj' hw0 hw1

section Pairs

variable {τ : Type*} [Fintype τ]

/-- The mixture `K⁻¹ ∑_t pairLaw (p t) (q t) (w t)` of `K = card τ` pair laws. -/
noncomputable def mixLaw (p q : τ → ι) (w : τ → ℝ) : ι → ℝ :=
  fun x => (Fintype.card τ : ℝ)⁻¹ * ∑ t, pairLaw (p t) (q t) (w t) x

theorem sum_mixLaw_mul (p q : τ → ι) (w : τ → ℝ) (f : ι → ℝ) :
    ∑ x, mixLaw p q w x * f x =
      (Fintype.card τ : ℝ)⁻¹ * ∑ t, (w t * f (p t) + (1 - w t) * f (q t)) := by
  unfold mixLaw
  calc ∑ x, (Fintype.card τ : ℝ)⁻¹ * (∑ t, pairLaw (p t) (q t) (w t) x) * f x
      = (Fintype.card τ : ℝ)⁻¹ * ∑ x, ∑ t, pairLaw (p t) (q t) (w t) x * f x := by
        rw [mul_sum]; refine sum_congr rfl fun x _ => ?_; rw [mul_assoc, sum_mul]
    _ = (Fintype.card τ : ℝ)⁻¹ * ∑ t, ∑ x, pairLaw (p t) (q t) (w t) x * f x := by
        rw [sum_comm]
    _ = _ := by
        congr 1; exact sum_congr rfl fun t _ => sum_pairLaw_mul _ _ _ _

/-- **`K` pairs.** `K ≥ 1` straddling pairs with residuals `≥ c`, mixed at mass `1/K` each, give
a law of exact level `G` with residual `≥ c` and defect numerator `≥ c / Smax`; if distinct pairs
occupy distinct buckets, every bucket carries mass `≤ 1/K`. -/
theorem k_pairs {β : Type*} [DecidableEq β] (hK : 0 < Fintype.card τ)
    {s g r φ : ι → ℝ} {G c Smax : ℝ} (p q : τ → ι) (bucket : ι → β)
    (hsp : ∀ t, 0 < s (p t)) (hsq : ∀ t, 0 < s (q t))
    (hlo : ∀ t, g (p t) / s (p t) ≤ G) (hhi : ∀ t, G ≤ g (q t) / s (q t))
    (hc : 0 < c) (hrp : ∀ t, c ≤ r (p t)) (hrq : ∀ t, c ≤ r (q t))
    (hφp : ∀ t, 0 < φ (p t)) (hφq : ∀ t, 0 < φ (q t))
    (hφp' : ∀ t, φ (p t) ≤ Smax) (hφq' : ∀ t, φ (q t) ≤ Smax)
    (hdist : ∀ t u, t ≠ u → ∀ b, (bucket (p t) = b ∨ bucket (q t) = b) →
      bucket (p u) ≠ b ∧ bucket (q u) ≠ b) :
    ∃ w : τ → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧
      (∀ t, w t * (g (p t) - G * s (p t)) + (1 - w t) * (g (q t) - G * s (q t)) = 0) ∧
      (∀ x, 0 ≤ mixLaw p q w x) ∧ ∑ x, mixLaw p q w x = 1 ∧
      (∀ x, (∀ t, x ≠ p t ∧ x ≠ q t) → mixLaw p q w x = 0) ∧
      0 < ∑ x, mixLaw p q w x * s x ∧
      IPMCentreMobius.gam g s (mixLaw p q w) = G ∧
      c ≤ ∑ x, mixLaw p q w x * r x ∧
      c / Smax ≤ (∑ x, mixLaw p q w x * r x) / (∑ x, mixLaw p q w x * φ x) ∧
      ∀ b, ∑ x ∈ univ.filter (fun x => bucket x = b), mixLaw p q w x ≤
        1 / (Fintype.card τ : ℝ) := by
  have hex : ∀ t, ∃ v, 0 ≤ v ∧ v ≤ 1 ∧
      v * (g (p t) - G * s (p t)) + (1 - v) * (g (q t) - G * s (q t)) = 0 :=
    fun t => exists_weight (excess_nonpos (hsp t) (hlo t)) (excess_nonneg (hsq t) (hhi t))
  choose w hw0 hw1 hw using hex
  set K : ℝ := (Fintype.card τ : ℝ) with hKdef
  have hKpos : 0 < K := by rw [hKdef]; exact_mod_cast hK
  have hne : (univ : Finset τ).Nonempty := univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hK)
  have hcard : ∑ _t : τ, (1 : ℝ) = K := by simp [hKdef]
  -- average of per-pair values that are each `≥ c`
  have avg_ge : ∀ f : ι → ℝ, (∀ t, c ≤ f (p t)) → (∀ t, c ≤ f (q t)) →
      c ≤ ∑ x, mixLaw p q w x * f x := by
    intro f hp hq
    rw [sum_mixLaw_mul]
    have : ∑ _t : τ, c ≤ ∑ t, (w t * f (p t) + (1 - w t) * f (q t)) :=
      sum_le_sum fun t _ => pair_ge (hp t) (hq t) (hw0 t) (hw1 t)
    rw [sum_const, card_univ, nsmul_eq_mul, ← hKdef] at this
    rw [le_inv_mul_iff₀ hKpos]
    linarith
  have avg_pos : ∀ f : ι → ℝ, (∀ t, 0 < f (p t)) → (∀ t, 0 < f (q t)) →
      0 < ∑ x, mixLaw p q w x * f x := by
    intro f hp hq
    rw [sum_mixLaw_mul]
    exact mul_pos (inv_pos.mpr hKpos)
      (sum_pos (fun t _ => pair_pos (hp t) (hq t) (hw0 t) (hw1 t)) hne)
  have avg_le : ∀ f : ι → ℝ, (∀ t, f (p t) ≤ Smax) → (∀ t, f (q t) ≤ Smax) →
      ∑ x, mixLaw p q w x * f x ≤ Smax := by
    intro f hp hq
    rw [sum_mixLaw_mul]
    have : ∑ t, (w t * f (p t) + (1 - w t) * f (q t)) ≤ ∑ _t : τ, Smax :=
      sum_le_sum fun t _ => pair_le (hp t) (hq t) (hw0 t) (hw1 t)
    rw [sum_const, card_univ, nsmul_eq_mul, ← hKdef] at this
    rw [inv_mul_le_iff₀ hKpos]
    linarith
  have hS := avg_pos s hsp hsq
  have hR := avg_ge r hrp hrq
  refine ⟨w, fun t => ⟨hw0 t, hw1 t⟩, hw, ?_, ?_, ?_, hS, ?_, hR, ?_, ?_⟩
  · intro x
    exact mul_nonneg (inv_nonneg.mpr hKpos.le)
      (sum_nonneg fun t _ => pairLaw_nonneg (hw0 t) (hw1 t) x)
  · have h := sum_mixLaw_mul p q w (fun _ => 1)
    simp only [mul_one] at h
    rw [h, ← hKdef]
    have : ∑ t, (w t + (1 - w t)) = K := by rw [← hcard]; exact sum_congr rfl fun t _ => by ring
    rw [this, inv_mul_cancel₀ hKpos.ne']
  · intro x hx
    unfold mixLaw
    rw [sum_eq_zero fun t _ => pairLaw_support (w t) (hx t).1 (hx t).2, mul_zero]
  · unfold IPMCentreMobius.gam
    rw [div_eq_iff hS.ne', sum_mixLaw_mul, sum_mixLaw_mul, ← hKdef]
    have : ∑ t, (w t * g (p t) + (1 - w t) * g (q t)) =
        G * ∑ t, (w t * s (p t) + (1 - w t) * s (q t)) := by
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by linear_combination hw t
    rw [this]
    ring
  · exact ratio_bound hc hR (avg_pos φ hφp hφq) (avg_le φ hφp' hφq')
  · intro b
    set ind : ι → ℝ := fun x => if bucket x = b then 1 else 0 with hind
    have e : ∑ x ∈ univ.filter (fun x => bucket x = b), mixLaw p q w x =
        ∑ x, mixLaw p q w x * ind x := by
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by simp only [hind]; split_ifs <;> simp
    rw [e, sum_mixLaw_mul, ← hKdef]
    set T : τ → ℝ := fun t => w t * ind (p t) + (1 - w t) * ind (q t) with hT
    have hT1 : ∀ t, T t ≤ 1 := fun t =>
      pair_le (by simp only [hind]; split_ifs <;> norm_num)
        (by simp only [hind]; split_ifs <;> norm_num) (hw0 t) (hw1 t)
    have hsum : ∑ t, T t ≤ 1 := by
      by_cases hb : ∃ t0, bucket (p t0) = b ∨ bucket (q t0) = b
      · obtain ⟨t0, ht0⟩ := hb
        rw [sum_eq_single t0]
        · exact hT1 t0
        · intro u _ hu
          obtain ⟨h1, h2⟩ := hdist t0 u (Ne.symm hu) b ht0
          simp [hT, hind, h1, h2]
        · intro h; exact absurd (mem_univ t0) h
      · simp only [not_exists, not_or] at hb
        rw [sum_eq_zero fun t _ => by simp [hT, hind, (hb t).1, (hb t).2]]
        norm_num
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hKpos.le)).trans
      (by rw [mul_one, one_div])

end Pairs

#print axioms sum_pairLaw_mul
#print axioms exists_weight
#print axioms explicit_weight
#print axioms ratio_bound
#print axioms two_cell
#print axioms two_cell_neg
#print axioms sum_mixLaw_mul
#print axioms k_pairs

end CollatzConjecture.GammaCancellationMixing
