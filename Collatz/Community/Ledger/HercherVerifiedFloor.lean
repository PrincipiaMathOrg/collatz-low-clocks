import Mathlib
import Collatz.Community.Ledger.DiscreteHeavyMinima
import Collatz.Community.Ledger.MerleTwoLogBound

/-!
# Verified convergence floors and actual cycle minima

The main theorem `CollatzConjecture.HercherFloor.heavy_ge_of_verified_floor`
has only actual finite convergence strictly below B as its external input.
Its conservative profile has values 19, 35, 78 and 92 at the displayed
thresholds. It does not prove those convergence inputs or exclude words
with arbitrarily many minima. The 92 bound formalizes a known published
method, not a new literature record.

Analytic portions adapted from Azad and Shastri L. Nimmagadda,
https://github.com/azadveersingh/hercher-lean,
commit 161594dce3763b7c99412b3668c742bb82bfce18 (Apache-2.0):
HercherWindow.lean, HercherLog.lean, and the lattice lemma in HercherStep.lean.
The upstream code proves the corrected window inequality by an explicit
geometric convex mixture. Full Apache-2.0 license follows at the end.

This adaptation ports the pure proof to Lean 4.36, provides a maximal-window
selection and integer tail bound, supplies exact rational bootstrap
certificates, and connects the analysis to this project's actual integral
cycle words. Existing project results provide the verified 97/162 mean,
the 375-valley large-period cutoff and the finite logarithmic gap. Existing
HeavyActualMinima supplies the distinct physical-minima interpretation.

Mathematical source: Christian Hercher, J. Integer Seq. 26 (2023), Article
23.3.5, together with the official June 2026 corrigendum to Theorem 21.
https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf
-/

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
set_option exponentiation.threshold 2048

/-!
# Verified-floor minima bounds: analytic core

Adapted from Azad and Shastri L. Nimmagadda, hercher-lean,
commit 161594dce3763b7c99412b3668c742bb82bfce18,
formal/Collatz/HercherWindow.lean (Apache-2.0).
Changes: namespace moved to CollatzConjecture.HercherFloor; Lean 4.36 port.
Original mathematical argument: Hercher, JIS 2023 and 2026 corrigendum.
This is a port of a known proof, not a new literature bound.
The full upstream license is retained at the end of this source.
-/

/-!
# The window inequality behind Hercher's corrigendum

Hercher (J. Integer Seq. 26 (2023), Art. 23.3.5; corrigendum June 2026) needs, for the quantities
`xᵢ = log₂(nᵢ + 1)` of `m₂` consecutive local minima of a hypothetical Collatz cycle, the bound

    ∑ᵢ 3/(2^{xᵢ} − 1) ≤ ∑_{ℓ < m₂} 3/(2^{δ^ℓ v} − 1),

where the `xᵢ` satisfy the cyclic constraints `x_{i+1} ≤ δ xᵢ` and
`∑ xᵢ ≥ v (1 + δ + ⋯ + δ^{m₂-1})`.
The corrigendum argues via vertices of a polytope. Here we give a direct proof: a cyclic sequence
with `x_{i+1} ≤ δ xᵢ` is an explicit convex combination of the rotations of the geometric sequence
`(v, δv, …, δ^{N}v)`, with weights proportional to `δ x_{j-1} - x_j ≥ 0`. Jensen's inequality then
gives the bound for every convex `φ` (`sum_le_sum_geometric`).
-/

open Finset

namespace CollatzConjecture.HercherFloor

/-- `t % N` for `t < 2N`. -/
private theorem mod_of_lt_two_mul {t N : ℕ} (h : t < 2 * N) :
    t % N = if t < N then t else t - N := by
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The cyclic distance `(i - (k+1)) mod N`, plus one, is `(i - k) mod N` unless `k = i`. -/
theorem val_sub_add_one_add_one {N : ℕ} (i k : Fin (N + 1)) :
    (i - (k + 1)).val + 1 = if k = i then N + 1 else (i - k).val := by
  have hi := i.isLt
  have hk := k.isLt
  have e1 : (i - (k + 1)).val = (N + 1 - (k.val + 1) % (N + 1) + i.val) % (N + 1) := by
    rw [Fin.val_sub, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have e2 : (i - k).val = (N + 1 - k.val + i.val) % (N + 1) := Fin.val_sub _ _
  have hk1 := mod_of_lt_two_mul (t := k.val + 1) (N := N + 1) (by omega)
  by_cases h : k = i
  · subst h
    rw [ite_eq_left rfl, e1, hk1]
    split_ifs with ha
    · rw [mod_of_lt_two_mul (N := N + 1) (by omega)]; split_ifs <;> omega
    · rw [mod_of_lt_two_mul (N := N + 1) (by omega)]; split_ifs <;> omega
  · have hne : k.val ≠ i.val := fun h' => h (Fin.ext h')
    rw [ite_eq_right h, e1, e2, hk1,
      mod_of_lt_two_mul (t := N + 1 - k.val + i.val) (N := N + 1) (by omega)]
    split_ifs with ha hb hb <;>
      (rw [mod_of_lt_two_mul (N := N + 1) (by omega)]; split_ifs <;> omega)

variable {N : ℕ} {δ : ℝ}

/-- Telescoping identity: `(δ^{N+1} - 1) xᵢ = ∑ⱼ (δ x_{j-1} - x_j) δ^{(i-j) mod (N+1)}`. -/
theorem geom_identity (x : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (δ ^ (N + 1) - 1) * x i =
      ∑ j, (δ * x (j - 1) - x j) * δ ^ (i - j).val := by
  have hre : ∑ j : Fin (N + 1), δ * x (j - 1) * δ ^ (i - j).val =
      ∑ k : Fin (N + 1), x k * δ ^ ((i - (k + 1)).val + 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (N + 1)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, pow_succ]
    ring
  simp_rw [sub_mul, Finset.sum_sub_distrib, hre, val_sub_add_one_add_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (s := Finset.univ) (a := i) _ (Finset.mem_univ i)]
  rw [ite_eq_left rfl, sub_self, Fin.val_zero, pow_zero]
  have hrest : ∑ k ∈ Finset.univ.erase i, x k * δ ^ (if k = i then N + 1 else (i - k).val) =
      ∑ k ∈ Finset.univ.erase i, x k * δ ^ (i - k).val :=
    Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
  rw [hrest]
  ring

/-- **Window inequality.** Let `x₀, …, x_N > 0` satisfy the cyclic constraints `x_j ≤ δ x_{j-1}`
(indices mod `N+1`), and let `v = (∑ xᵢ) / (1 + δ + ⋯ + δ^N)`. Then for every `φ` convex on
`(0, ∞)`, `∑ φ(xᵢ) ≤ ∑_{ℓ ≤ N} φ(v δ^ℓ)`. -/
theorem sum_le_sum_geometric (hδ : 1 < δ) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ioi 0) φ)
    (x : Fin (N + 1) → ℝ) (hx : ∀ i, 0 < x i) (hchain : ∀ j, x j ≤ δ * x (j - 1)) :
    ∑ i, φ (x i) ≤
      ∑ ℓ ∈ range (N + 1), φ ((∑ i, x i) / (∑ l ∈ range (N + 1), δ ^ l) * δ ^ ℓ) := by
  set X := ∑ i, x i with hXdef
  set G := ∑ l ∈ range (N + 1), δ ^ l with hGdef
  have hX : 0 < X := Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  have hG : G * (δ - 1) = δ ^ (N + 1) - 1 := geom_sum_mul δ (N + 1)
  have hGpos : 0 < G := Finset.sum_pos (fun l _ => pow_pos (by linarith) l) (by simp)
  set v := X / G with hvdef
  have hv : 0 < v := div_pos hX hGpos
  set w : Fin (N + 1) → ℝ := fun j => δ * x (j - 1) - x j with hwdef
  have hw : ∀ j, 0 ≤ w j := fun j => by simp only [w]; linarith [hchain j]
  have hshift : ∑ j : Fin (N + 1), x (j - 1) = X :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin (N + 1))) x
  have hW : ∑ j, w j = (δ - 1) * X := by
    simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum, hshift]; ring
  have hWpos : 0 < ∑ j, w j := by rw [hW]; exact mul_pos (by linarith) hX
  set μ : Fin (N + 1) → ℝ := fun j => w j / ∑ k, w k with hμdef
  have hμ0 : ∀ j ∈ Finset.univ, 0 ≤ μ j := fun j _ => div_nonneg (hw j) hWpos.le
  have hμ1 : ∑ j, μ j = 1 := by simp only [μ, ← Finset.sum_div]; exact div_self hWpos.ne'
  -- each `xᵢ` is a `μ`-average of the rotated geometric sequence
  have hcomb : ∀ i, x i = ∑ j, μ j • (v * δ ^ (i - j).val) := by
    intro i
    have hid := geom_identity (δ := δ) x i
    have hden : δ ^ (N + 1) - 1 ≠ 0 := by rw [← hG]; exact (mul_pos hGpos (by linarith)).ne'
    have hcoef : v / ∑ k, w k = 1 / (δ ^ (N + 1) - 1) := by
      rw [hW, ← hG, hvdef]; field_simp
    calc x i = (∑ j, w j * δ ^ (i - j).val) * (1 / (δ ^ (N + 1) - 1)) := by
          rw [← hid]; field_simp
      _ = ∑ j, μ j • (v * δ ^ (i - j).val) := by
          rw [← hcoef, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [μ, smul_eq_mul]; ring
  have hmem : ∀ i j : Fin (N + 1), v * δ ^ (i - j).val ∈ Set.Ioi (0 : ℝ) :=
    fun i j => mul_pos hv (pow_pos (by linarith) _)
  calc ∑ i, φ (x i) ≤ ∑ i, ∑ j, μ j • φ (v * δ ^ (i - j).val) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hcomb i]
        exact hφ.map_sum_le hμ0 hμ1 fun j _ => hmem i j
    _ = ∑ j, μ j * ∑ i, φ (v * δ ^ (i - j).val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; rfl
    _ = ∑ j, μ j * ∑ ℓ ∈ range (N + 1), φ (v * δ ^ ℓ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [← Equiv.sum_comp (Equiv.addRight j) (fun i => φ (v * δ ^ (i - j).val))]
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        exact Fin.sum_univ_eq_sum_range (fun ℓ => φ (v * δ ^ ℓ)) (N + 1)
    _ = ∑ ℓ ∈ range (N + 1), φ (v * δ ^ ℓ) := by rw [← Finset.sum_mul, hμ1, one_mul]
    _ = _ := rfl

/-- Monotone version: if `φ` is also antitone and `∑ xᵢ ≥ V (1 + δ + ⋯ + δ^N)` with `V > 0`,
then `∑ φ(xᵢ) ≤ ∑_{ℓ ≤ N} φ(V δ^ℓ)`. -/
theorem sum_le_sum_geometric_of_le (hδ : 1 < δ) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Ioi 0) φ)
    (hanti : AntitoneOn φ (Set.Ioi 0)) (x : Fin (N + 1) → ℝ) (hx : ∀ i, 0 < x i)
    (hchain : ∀ j, x j ≤ δ * x (j - 1)) {V : ℝ} (hV : 0 < V)
    (hsum : V * ∑ l ∈ range (N + 1), δ ^ l ≤ ∑ i, x i) :
    ∑ i, φ (x i) ≤ ∑ ℓ ∈ range (N + 1), φ (V * δ ^ ℓ) := by
  have hGpos : 0 < ∑ l ∈ range (N + 1), δ ^ l :=
    Finset.sum_pos (fun l _ => pow_pos (by linarith) l) (by simp)
  refine (sum_le_sum_geometric hδ hφ x hx hchain).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  have hδℓ : 0 < δ ^ ℓ := pow_pos (by linarith) ℓ
  refine hanti (mul_pos hV hδℓ)
    (mul_pos (div_pos ((mul_pos hV hGpos).trans_le hsum) hGpos) hδℓ) ?_
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hGpos).2 hsum) hδℓ.le

/-! ## The function `3 / (2^x - 1)` -/

/-- Hercher's bound `T(n) < 3/n`, written in `x = log₂(n+1)`. -/
noncomputable def phi (x : ℝ) : ℝ := 3 / ((2 : ℝ) ^ x - 1)

theorem phi_eq {x : ℝ} (hx : 0 < x) :
    phi x = 3 * (1 / (1 - (1 / 2 : ℝ) ^ x) - 1) := by
  have h2 : (1 : ℝ) < 2 ^ x := Real.one_lt_rpow (by norm_num) hx
  have hh : (1 / 2 : ℝ) ^ x = 1 / 2 ^ x := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
  rw [phi, hh]
  have : (2 : ℝ) ^ x - 1 ≠ 0 := by linarith
  have : 1 - 1 / (2 : ℝ) ^ x ≠ 0 := by
    have : 1 / (2 : ℝ) ^ x < 1 := by rw [div_lt_one (by linarith)]; exact h2
    linarith
  field_simp
  ring

theorem antitoneOn_phi : AntitoneOn phi (Set.Ioi 0) := by
  intro a ha b hb hab
  have h2a : (1 : ℝ) < 2 ^ a := Real.one_lt_rpow (by norm_num) ha
  have hle : (2 : ℝ) ^ a ≤ 2 ^ b := Real.rpow_le_rpow_of_exponent_le (by norm_num) hab
  unfold phi
  gcongr

theorem convexOn_phi : ConvexOn ℝ (Set.Ioi 0) phi := by
  set f : ℝ → ℝ := fun x => (1 / 2 : ℝ) ^ x
  set g : ℝ → ℝ := fun s => 3 * (1 / (1 - s) - 1)
  have hf : ConvexOn ℝ (Set.Ioi 0) f :=
    (convexOn_rpow_left (by norm_num : (0 : ℝ) < 1 / 2)).subset (Set.subset_univ _) (convex_Ioi 0)
  have himg : f '' Set.Ioi 0 ⊆ Set.Iio 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hx
  have hconv : Convex ℝ (f '' Set.Ioi 0) := by
    have hc : ContinuousOn f (Set.Ioi 0) :=
      fun x _ => (Real.continuousAt_const_rpow (by norm_num)).continuousWithinAt
    exact ((isPreconnected_Ioi.image f hc).ordConnected).convex
  -- `s ↦ 1/(1-s)` is convex on `(-∞, 1)`
  have hinv : ConvexOn ℝ (Set.Iio 1) fun s : ℝ => 1 / (1 - s) := by
    set A : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (k := ℝ) (1 : ℝ) (0 : ℝ)
    have h := (convexOn_zpow (𝕜 := ℝ) (-1)).comp_affineMap A
    have hpre : A ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 1 := by
      ext s; simp [A, AffineMap.lineMap_apply]
    rw [hpre] at h
    refine h.congr fun s _ => ?_
    simp [A, AffineMap.lineMap_apply]
    ring
  have hg : ConvexOn ℝ (Set.Iio 1) g :=
    ((hinv.sub (concaveOn_const 1 (convex_Iio 1))).smul (by norm_num : (0 : ℝ) ≤ 3)).congr
      fun s _ => by simp [g, smul_eq_mul]
  have hgm : MonotoneOn g (Set.Iio 1) := by
    intro a ha b hb hab
    simp only [g]
    have ha' : 0 < 1 - a := by simp at ha; linarith
    have hb' : 0 < 1 - b := by simp at hb; linarith
    gcongr
  refine ((hg.subset himg hconv).comp hf (hgm.mono himg)).congr fun x hx => ?_
  simp only [Function.comp, f, g]
  exact (phi_eq hx).symm

/-- **Corrigendum bound for a window.** For `m₂ = N + 1` consecutive quantities
`xᵢ = log₂(nᵢ + 1)` with the cyclic constraints `x_j ≤ δ x_{j-1}` (`δ > 1`) and
`∑ xᵢ ≥ v (1 + δ + ⋯ + δ^N)`, `v > 0`:
`∑ 3/(2^{xᵢ} - 1) ≤ 3/(2^v - 1) + N · 3/(2^v - 1)^δ`. -/
theorem window_bound (hδ : 1 < δ) (x : Fin (N + 1) → ℝ) (hx : ∀ i, 0 < x i)
    (hchain : ∀ j, x j ≤ δ * x (j - 1)) {v : ℝ} (hv : 0 < v)
    (hsum : v * ∑ l ∈ range (N + 1), δ ^ l ≤ ∑ i, x i) :
    ∑ i, phi (x i) ≤ 3 / ((2 : ℝ) ^ v - 1) + N * (3 / ((2 : ℝ) ^ v - 1) ^ δ) := by
  refine (sum_le_sum_geometric_of_le hδ convexOn_phi antitoneOn_phi x hx hchain hv hsum).trans ?_
  rw [Finset.sum_range_succ', pow_zero, mul_one]
  have h2v : (1 : ℝ) < 2 ^ v := Real.one_lt_rpow (by norm_num) hv
  -- each later term is at most `phi (δ v) ≤ 3 / (2^v - 1)^δ`
  have hterm : ∀ ℓ ∈ range N, phi (v * δ ^ (ℓ + 1)) ≤ 3 / ((2 : ℝ) ^ v - 1) ^ δ := by
    intro ℓ _
    have hδv : v * δ ≤ v * δ ^ (ℓ + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hδ.le)) hv.le
    have hmon : phi (v * δ ^ (ℓ + 1)) ≤ phi (v * δ) :=
      antitoneOn_phi (show (0:ℝ) < v*δ by positivity)
        (show (0:ℝ) < v*δ^(ℓ+1) by positivity) hδv
    refine hmon.trans ?_
    unfold phi
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ v - 1) ^ δ := Real.rpow_pos_of_pos (by linarith) δ
    have hsuper : ((2 : ℝ) ^ v - 1) ^ δ + 1 ≤ (2 : ℝ) ^ (v * δ) := by
      have := Real.add_rpow_le_rpow_add (by linarith : (0 : ℝ) ≤ 2 ^ v - 1) zero_le_one hδ.le
      rw [Real.one_rpow, sub_add_cancel, ← Real.rpow_mul (by norm_num)] at this
      exact this
    gcongr
    linarith
  calc ∑ ℓ ∈ range N, phi (v * δ ^ (ℓ + 1)) + phi v
      ≤ ∑ _ℓ ∈ range N, 3 / ((2 : ℝ) ^ v - 1) ^ δ + phi v := by gcongr with ℓ hℓ; exact hterm ℓ hℓ
    _ = 3 / ((2 : ℝ) ^ v - 1) + N * (3 / ((2 : ℝ) ^ v - 1) ^ δ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, phi]; ring

end CollatzConjecture.HercherFloor



/-!
# Certified bounds on `log 2`, `log 3` and `δ = log 3 / log 2`

From the series `-log(1 - x) = ∑ x^(i+1)/(i+1)` with `x = 1/9` (56 terms) and `x = 1/4` (88 terms):
`log(9/8)` and `log(4/3)`, then `log 2 = log(9/8) + 2 log(4/3)` and `log 3 = 2 log(9/8) + 3 log(4/3)`.
Error bounds come from Mathlib's `Real.abs_log_sub_add_sum_range_le`. Width about `10^-53` (rounded to 60 digits).
-/

open Finset

namespace CollatzConjecture.HercherFloor.Num

theorem sumA : (∑ i ∈ range 56, ((1 : ℝ) / 9) ^ (i + 1) / (i + 1)) = (10328793372374556711368538224057932474915228389391484234357943691487557007 / 87693387378021530553819416811434786733599719279321506523595392685007314400 : ℝ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem sumB : (∑ i ∈ range 88, ((1 : ℝ) / 4) ^ (i + 1) / (i + 1)) = (5563268478393416508342677427393165335563657607707471164263290180129079986407494820668413 / 19338252227468533325786810438198452263189980829475736611039417600482923255788741475696640 : ℝ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem log_nine_eighths : |(10328793372374556711368538224057932474915228389391484234357943691487557007 / 87693387378021530553819416811434786733599719279321506523595392685007314400 : ℝ) - Real.log (9 / 8)| ≤ ((1 : ℝ) / 9) ^ 57 / (1 - 1 / 9) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 9) (by norm_num [abs_of_pos]) 56
  rw [sumA, show (1 : ℝ) - 1 / 9 = (9 / 8)⁻¹ by norm_num, Real.log_inv, ← sub_eq_add_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 9)] at h
  exact h

theorem log_four_thirds : |(5563268478393416508342677427393165335563657607707471164263290180129079986407494820668413 / 19338252227468533325786810438198452263189980829475736611039417600482923255788741475696640 : ℝ) - Real.log (4 / 3)| ≤ ((1 : ℝ) / 4) ^ 89 / (1 - 1 / 4) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 4) (by norm_num [abs_of_pos]) 88
  rw [sumB, show (1 : ℝ) - 1 / 4 = (4 / 3)⁻¹ by norm_num, Real.log_inv, ← sub_eq_add_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h
  exact h

theorem log_two_eq : Real.log 2 = Real.log (9 / 8) + 2 * Real.log (4 / 3) := by
  rw [two_mul, ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

theorem log_three_eq : Real.log 3 = 2 * Real.log (9 / 8) + 3 * Real.log (4 / 3) := by
  have h2 : Real.log (9 / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Real.log_pow]; push_cast; ring
  have h3 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [h2, h3]; ring

theorem log_two_lo : (43321698784996581838577007591136035504718758397515952913629 / 62500000000000000000000000000000000000000000000000000000000 : ℝ) ≤ Real.log 2 := by
  have hA := (abs_le.1 log_nine_eighths); have hB := (abs_le.1 log_four_thirds)
  rw [log_two_eq]; norm_num at hA hB ⊢; linarith [hA.1, hA.2, hB.1, hB.2]

theorem log_two_hi : Real.log 2 ≤ (17328679513998632735430803036454414201887503359006381536287 / 25000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  have hA := (abs_le.1 log_nine_eighths); have hB := (abs_le.1 log_four_thirds)
  rw [log_two_eq]; norm_num at hA hB ⊢; linarith [hA.1, hA.2, hB.1, hB.2]

theorem log_three_lo : (137326536083513711424405654615315713080936319727843680031073 / 125000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ Real.log 3 := by
  have hA := (abs_le.1 log_nine_eighths); have hB := (abs_le.1 log_four_thirds)
  rw [log_three_eq]; norm_num at hA hB ⊢; linarith [hA.1, hA.2, hB.1, hB.2]

theorem log_three_hi : Real.log 3 ≤ (1098612288668109691395245236922525704647490557822749462955091 / 1000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  have hA := (abs_le.1 log_nine_eighths); have hB := (abs_le.1 log_four_thirds)
  rw [log_three_eq]; norm_num at hA hB ⊢; linarith [hA.1, hA.2, hB.1, hB.2]

end CollatzConjecture.HercherFloor.Num


namespace CollatzConjecture.HercherFloor
theorem lattice {δ : ℝ} {a b c d P K : ℤ} (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (hb : 0 < b) (hd : 0 < d) (hsign : (a - b * δ) * (c - d * δ) < 0) (hK : 0 < K) (hKd : K < d) :
    |(a : ℝ) - b * δ| ≤ |(P : ℝ) - K * δ| := by
  set e : ℤ := a * d - b * c
  have he2 : e * e = 1 := by rcases hdet with h | h <;> rw [h] <;> norm_num
  set u : ℤ := (P * d - K * c) * e
  set v : ℤ := (K * a - P * b) * e
  have hP : P = u * a + v * c := by
    have : u * a + v * c = P * (e * e) := by simp only [u, v, e]; ring
    rw [this, he2, mul_one]
  have hKe : K = u * b + v * d := by
    have : u * b + v * d = K * (e * e) := by simp only [u, v, e]; ring
    rw [this, he2, mul_one]
  have hlin : (P : ℝ) - K * δ = u * (a - b * δ) + v * (c - d * δ) := by
    rw [hP, hKe]; push_cast; ring
  set α : ℝ := a - b * δ
  set β : ℝ := c - d * δ
  rw [hlin]
  by_cases hv : v = 0
  · have hu : 1 ≤ u := by
      rw [hv, zero_mul, add_zero] at hKe
      by_contra h; push Not at h
      nlinarith
    rw [hv, Int.cast_zero, zero_mul, add_zero, abs_mul]
    have : (1 : ℝ) ≤ |(u : ℝ)| := by
      rw [abs_of_pos (by exact_mod_cast (by omega : (0 : ℤ) < u))]; exact_mod_cast hu
    nlinarith [abs_nonneg α]
  by_cases hu : u = 0
  · exfalso
    rw [hu, zero_mul, zero_add] at hKe
    rcases lt_or_gt_of_ne hv with h | h
    · nlinarith
    · nlinarith
  -- `u` and `v` have opposite signs
  have huv : u * v < 0 := by
    rcases lt_or_gt_of_ne hu with h1 | h1 <;> rcases lt_or_gt_of_ne hv with h2 | h2
    · exfalso; nlinarith
    · exact mul_neg_of_neg_of_pos h1 h2
    · exact mul_neg_of_pos_of_neg h1 h2
    · exfalso; nlinarith
  have huv' : ((u : ℝ) * v) < 0 := by exact_mod_cast huv
  have hsame : 0 < (u * α) * (v * β) := by nlinarith
  have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by
    rcases lt_or_gt_of_ne hu with h | h
    · rw [abs_of_neg (by exact_mod_cast h)]; have : u ≤ -1 := by omega
      have : (u : ℝ) ≤ -1 := by exact_mod_cast this
      linarith
    · rw [abs_of_pos (by exact_mod_cast h)]; exact_mod_cast (by omega : (1 : ℤ) ≤ u)
  have habs : |(u : ℝ) * α + v * β| = |(u : ℝ) * α| + |(v : ℝ) * β| := by
    rcases lt_or_gt_of_ne (show (u : ℝ) * α ≠ 0 from fun h => by rw [h] at hsame; simp at hsame)
      with h | h
    · have : (v : ℝ) * β < 0 := by nlinarith
      rw [abs_of_neg h, abs_of_neg this, abs_of_neg (by linarith)]; ring
    · have : 0 < (v : ℝ) * β := by nlinarith
      rw [abs_of_pos h, abs_of_pos this, abs_of_pos (by linarith)]
  rw [habs, abs_mul]
  nlinarith [abs_nonneg ((v : ℝ) * β), abs_nonneg α]



end CollatzConjecture.HercherFloor

namespace CollatzConjecture.HercherFloor

open Finset Fin.CommRing

/-- A maximal clock window inherits its missing cyclic growth inequality.
This is the selection required by Hercher's 2026 corrigendum. -/
theorem exists_bounded_window {m N : ℕ} [NeZero m] {δ K V : ℝ}
    (hδ : 1 < δ) (X : Fin m → ℝ) (hX : ∀ i, 0 < X i)
    (hstep : ∀ i, X (i+1) ≤ δ*X i) (hK : K ≤ ∑ i, X i) (hV : 0 < V)
    (hsize : V*((m:ℝ)*∑ l ∈ range (N+1), δ^l) ≤ (N+1:ℕ)*K) :
    ∃ s : Fin m,
      (∑ j ∈ range (N+1), phi (X (s+(j:Fin m)))) ≤
        3/((2:ℝ)^V-1)+N*(3/((2:ℝ)^V-1)^δ) := by
  let W : Fin m → ℝ := fun s => ∑ j ∈ range (N+1), X (s+(j:Fin m))
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ W Finset.univ_nonempty
  have havg : ∑ s', W s' = (N+1:ℕ)*∑ i, X i := by
    simp only [W]
    rw [Finset.sum_comm]
    have hj : ∀ j ∈ range (N+1), (∑ i : Fin m, X (i+(j:Fin m)))=∑ i,X i :=
      fun j _ => Equiv.sum_comp (Equiv.addRight (j:Fin m)) X
    rw [Finset.sum_congr rfl hj]
    simp
  have hWs : V*(∑ l ∈ range (N+1),δ^l) ≤ W s := by
    have hh : ∑ s',W s' ≤ (m:ℝ)*W s := by
      calc
        _ ≤ ∑ _s' : Fin m,W s := Finset.sum_le_sum fun i _ => hs i (by simp)
        _ = _ := by simp
    rw [havg] at hh
    have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    nlinarith [mul_le_mul_of_nonneg_left hK (show (0:ℝ)≤(N+1:ℕ) by positivity)]
  have hwrap : X (s-1) ≤ X (s+(N:Fin m)) := by
    have hh := hs (s-1) (by simp)
    simp only [W] at hh
    rw [Finset.sum_range_succ',Finset.sum_range_succ] at hh
    have he : ∀ j ∈ range N, X (s-1+((j+1:ℕ):Fin m))=X (s+(j:Fin m)) :=
      fun j _ => by congr 1;push_cast;ring
    rw [Finset.sum_congr rfl he] at hh
    simp only [Nat.cast_zero,add_zero] at hh
    linarith
  let Y : Fin (N+1) → ℝ := fun j => X (s+(j.val:Fin m))
  have hY : ∀ j,0<Y j := fun j => hX _
  have hchain : ∀ j : Fin (N+1),Y j ≤ δ*Y (j-1) := by
    intro j
    by_cases hj : j=0
    · subst hj
      have hv : ((0:Fin (N+1))-1).val=N := by rw [zero_sub,Fin.coe_neg_one]
      simp only [Y,hv,Fin.val_zero,Nat.cast_zero,add_zero]
      have hh := hstep (s-1)
      rw [sub_add_cancel] at hh
      nlinarith
    · have hp : 0<j.val := Fin.pos_of_ne_zero hj
      have hv : (j-1).val=j.val-1 := by
        rw [Fin.val_sub];simp
        rw [show N+1-1%(N+1)+j.val=(j.val-1)+(N+1) by
          rcases N with _|N
          · omega
          · rw [Nat.one_mod_eq_one.2 (by omega)];omega]
        rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      simp only [Y,hv]
      have hh := hstep (s+((j.val-1:ℕ):Fin m))
      have he : s+((j.val-1:ℕ):Fin m)+1=s+(j.val:Fin m) := by
        rw [add_assoc];congr 1
        rw [←Nat.cast_succ];congr 1;omega
      rwa [he] at hh
  have hsum : W s=∑ j,Y j := by
    simp only [W,Y]
    exact (Fin.sum_univ_eq_sum_range _ (N+1)).symm
  refine ⟨s,?_⟩
  have hh := window_bound hδ Y hY hchain hV (hsum ▸ hWs)
  have he : (∑ j : Fin (N+1),phi (X (s+(j.val:Fin m)))) =
      ∑ j ∈ range (N+1),phi (X (s+(j:Fin m))) := Fin.sum_univ_eq_sum_range (fun j : ℕ => phi (X (s+(j:Fin m)))) (N+1)
  rw [←he]
  exact hh

/-- The full-cycle version works at every positive finite cardinality. -/
theorem cyclic_window_bound {m : ℕ} [NeZero m] {δ V : ℝ}
    (hδ : 1<δ) (X : Fin m → ℝ) (hX : ∀ i,0<X i)
    (hstep : ∀ i,X (i+1)≤δ*X i) (hV : 0<V)
    (hsum : V*(∑ j ∈ range m,δ^j)≤∑ i,X i) :
    ∑ i,phi (X i) ≤ 3/((2:ℝ)^V-1)+(m-1:ℕ)*(3/((2:ℝ)^V-1)^δ) := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N =>
    have hh : ∀ j : Fin (N+1),X j≤δ*X (j-1) := by
      intro j
      simpa only [sub_add_cancel] using hstep (j-1)
    simpa only [Nat.add_sub_cancel] using window_bound hδ X hX hh hV hsum

/-- Turn the real exponent in the corrected tail into an integer power
certificate, retaining the weak rational lower bound delta >= 1.58. -/
theorem integer_tail_bound {δ : ℝ} {V W : ℕ}
    (hδ : (158/100:ℝ)≤δ) (hV : 1≤V) (hW : 100*W≤158*(V-1)) :
    1/(((2:ℝ)^V-1)^δ) ≤ 1/(2:ℝ)^W := by
  have hp : (0:ℝ)<(2:ℝ)^V-1 := by
    have hh : (2:ℝ)≤2^V := by simpa only [pow_one] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hV)
    linarith
  have hpow : (2:ℝ)^(V-1)≤2^V-1 := by
    have hh : (1:ℝ)≤2^(V-1) := one_le_pow₀ (by norm_num)
    have he : (2:ℝ)^V=2*2^(V-1) := by
      rw [←pow_succ'];congr 1;omega
    linarith
  have hW' : (W:ℝ) ≤ (V-1:ℕ)*δ := by
    have hn : (100:ℝ)*W≤158*(V-1:ℕ) := by exact_mod_cast hW
    have hm := mul_le_mul_of_nonneg_left hδ (show (0:ℝ)≤(V-1:ℕ) by positivity)
    nlinarith
  have hbase : (2:ℝ)^W≤((2:ℝ)^(V-1))^δ := by
    rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hW'
  apply one_div_le_one_div_of_le (by positivity)
  exact hbase.trans (Real.rpow_le_rpow (by positivity) hpow (by linarith))

end CollatzConjecture.HercherFloor

namespace CollatzConjecture.HercherFloor

open Finset

noncomputable def delta : ℝ := Real.log 3/Real.log 2

def deltaLo : ℚ := 158496250072115618145373894394781650875981440769248/10^50

def deltaHi : ℚ := 158496250072115618145373894394781650875981440769249/10^50

theorem delta_bounds : (deltaLo:ℝ)≤delta ∧ delta≤(deltaHi:ℝ) := by
  have h2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  constructor
  · unfold delta
    rw [le_div_iff₀ h2]
    norm_num [deltaLo]
    nlinarith [Num.log_two_hi,Num.log_three_lo]
  · unfold delta
    rw [div_le_iff₀ h2]
    norm_num [deltaHi]
    nlinarith [Num.log_two_lo,Num.log_three_hi]

theorem log_two_coarse : (693/1000:ℝ)<Real.log 2 := by
  linarith [Real.log_two_gt_d9]

theorem delta_crude : (158/100:ℝ)≤delta ∧ delta≤1585/1000 := by
  obtain ⟨hl,hu⟩ := delta_bounds
  norm_num [deltaLo,deltaHi] at hl hu
  constructor <;> linarith

def geom (h : ℕ) : ℚ := ∑ j ∈ range h,(1585/1000:ℚ)^j

def prefixCap (B r : ℕ) : ℚ := if r=0 then 0 else (5*r+3)/(8*(B:ℚ))

def windowCap (B N H V W : ℕ) : ℚ :=
  prefixCap B (N-H)+1/((2:ℚ)^V-1)+(H-1:ℕ)/(2:ℚ)^W

def globalCap (B N : ℕ) : ℚ := 97*N/(162*(B:ℚ))

theorem geom_pos (h : ℕ) (hh : 0<h) : (0:ℚ)<geom h := by
  unfold geom
  apply sum_pos
  · intro j _;positivity
  · exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hh)

theorem geom_real (h : ℕ) : (geom h:ℝ)=∑ j∈range h,(1585/1000:ℝ)^j := by
  simp [geom]

theorem exact_geom_le (h : ℕ) : (∑ j∈range h,delta^j)≤(geom h:ℝ) := by
  rw [geom_real]
  exact sum_le_sum fun j _ => pow_le_pow_left₀ (by linarith [delta_crude.1]) delta_crude.2 j

theorem prefixCap_nonneg (B r : ℕ) : (0:ℚ)≤prefixCap B r := by
  unfold prefixCap
  split_ifs <;> positivity

theorem prefixCap_mono {B r s : ℕ} (hB : 0<B) (hrs : r ≤ s) : prefixCap B r≤prefixCap B s := by
  unfold prefixCap
  split_ifs with hr hs hs
  · rfl
  · positivity
  · omega
  · gcongr

/-- A rational bracket around log_2(3) certifies each global lattice gap.
The input is a pair of unimodular fractions, never a list of candidate cycle shapes. -/
theorem rational_lattice_step (a b c d : ℕ) (E C : ℚ)
    (hdet : (a:ℤ)*d-b*c=1 ∨ (a:ℤ)*d-b*c= -1)
    (hb : 0<b) (hd : 0<d) (hE : 0<E)
    (hsign : ((a:ℚ)-b*deltaLo≤ -E ∧ 0<(c:ℚ)-d*deltaHi) ∨
      (E≤(a:ℚ)-b*deltaHi ∧ (c:ℚ)-d*deltaLo<0))
    (hC : C<E*(693/1000)) {k s : ℕ} (hk : 0<k)
    (hpos : 0≤(s:ℝ)*Real.log 2-k*Real.log 3)
    (hcap : (s:ℝ)*Real.log 2-k*Real.log 3≤(C:ℝ)) : d≤k := by
  obtain ⟨hlo,hhi⟩ := delta_bounds
  have hEr : (0:ℝ)<E := by exact_mod_cast hE
  have hbr : (0:ℝ)<b := by exact_mod_cast hb
  have hdr : (0:ℝ)<d := by exact_mod_cast hd
  have hleft : (E:ℝ)≤|(a:ℝ)-b*delta| ∧
      ((a:ℝ)-b*delta)*((c:ℝ)-d*delta)<0 := by
    rcases hsign with ⟨hn,hp⟩|⟨hp,hn⟩
    · have hn' : (a:ℝ)-b*(deltaLo:ℝ)≤ -(E:ℝ) := by exact_mod_cast hn
      have hp' : 0<(c:ℝ)-d*(deltaHi:ℝ) := by exact_mod_cast hp
      have hneg : (a:ℝ)-b*delta≤ -(E:ℝ) := by nlinarith
      have hpositive : 0<(c:ℝ)-d*delta := by nlinarith
      exact ⟨by rw [abs_of_neg (by linarith)];linarith,
        mul_neg_of_neg_of_pos (by linarith) hpositive⟩
    · have hp' : (E:ℝ)≤(a:ℝ)-b*(deltaHi:ℝ) := by exact_mod_cast hp
      have hn' : (c:ℝ)-d*(deltaLo:ℝ)<0 := by exact_mod_cast hn
      have hpositive : (E:ℝ)≤(a:ℝ)-b*delta := by nlinarith
      have hneg : (c:ℝ)-d*delta<0 := by nlinarith
      exact ⟨by rw [abs_of_pos (by linarith)];exact hpositive,
        mul_neg_of_pos_of_neg (by linarith) hneg⟩
  have hlog : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hform : (s:ℝ)-k*delta=((s:ℝ)*Real.log 2-k*Real.log 3)/Real.log 2 := by
    unfold delta
    field_simp
  have hgap : |(s:ℝ)-k*delta|<(E:ℝ) := by
    rw [hform,abs_of_nonneg (div_nonneg hpos hlog.le)]
    apply (div_lt_iff₀ hlog).mpr
    have hc0 : (C:ℝ)<((E*(693/1000):ℚ):ℝ) := Rat.cast_lt.mpr hC
    have hc : (C:ℝ)<(E:ℝ)*(693/1000) := by simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using hc0
    nlinarith [log_two_coarse]
  by_contra! hdk
  have hh := lattice (δ:=delta) (a:=(a:ℤ)) (b:=(b:ℤ)) (c:=(c:ℤ)) (d:=(d:ℤ))
    (P:=(s:ℤ)) (K:=(k:ℤ)) hdet (by exact_mod_cast hb) (by exact_mod_cast hd)
    (by simpa only [Int.cast_natCast] using hleft.2)
    (by exact_mod_cast hk) (by exact_mod_cast hdk)
  simp only [Int.cast_natCast] at hh
  linarith [hleft.1]

/-- Window control derived from actual maximal heavy-destination windows. -/
def WindowControl (B N k s : ℕ) : Prop :=
  ∀ H V W : ℕ, 0<H → H≤N → 1≤V → 100*W≤158*(V-1) →
    (V:ℝ)*((N:ℝ)*(geom H:ℝ))≤(H:ℝ)*k →
    (s:ℝ)*Real.log 2-k*Real.log 3≤(windowCap B N H V W:ℝ)

/-- Scalar interface discharged from the actual word below. -/
def NumericObstruction (B N : ℕ) : Prop :=
  ∀ k s : ℕ, 0<k →
    (1:ℝ)/10^101≤(s:ℝ)*Real.log 2-k*Real.log 3 →
    (s:ℝ)*Real.log 2-k*Real.log 3≤(globalCap B N:ℝ) →
    WindowControl B N k s → False

theorem window_at_lower {B N K k s : ℕ} (hw : WindowControl B N k s) (hk : K≤k)
    (H V W : ℕ) (hH : 0<H) (hHN : H≤N) (hV : 1≤V) (hW : 100*W≤158*(V-1))
    (hshape : (V:ℚ)*((N:ℚ)*geom H)≤(H:ℚ)*K) :
    (s:ℝ)*Real.log 2-k*Real.log 3≤(windowCap B N H V W:ℝ) := by
  apply hw H V W hH hHN hV hW
  have hh : (V:ℝ)*((N:ℝ)*(geom H:ℝ))≤(H:ℝ)*(K:ℝ) := by exact_mod_cast hshape
  exact hh.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (Nat.cast_nonneg H))

end CollatzConjecture.HercherFloor

namespace CollatzConjecture.HercherFloor
open Finset
theorem numeric_19 : NumericObstruction 999999 18 := by
  intro k s hk hlow hg hw
  have hp : (0:ℝ)≤(s:ℝ)*Real.log 2-k*Real.log 3 :=
    (show (0:ℝ)≤1/10^101 by positivity).trans hlow
  have k0 : 31867≤k := by
    apply rational_lattice_step 24727 15601 50508 31867 (41/1562500:ℚ) (globalCap 999999 18)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp hg
  have cap1 := window_at_lower hw k0 14 22 33
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have k1 : 190537≤k := by
    apply rational_lattice_step 176251 111202 301994 190537 (2597/500000000:ℚ) (windowCap 999999 18 14 22 33)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by left;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp cap1
  have cap2 := window_at_lower hw k1 18 27 41
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have k2 : 53715833≤k := by
    apply rational_lattice_step 17087915 10781274 85137581 53715833 (1761/100000000000:ℚ) (windowCap 999999 18 18 27 41)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp cap2
  have hf := window_at_lower hw k2 18 512 512
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have hb : (windowCap 999999 18 18 512 512:ℝ)<1/10^101 := by
    norm_num [windowCap,prefixCap]
  linarith

theorem numeric_35 : NumericObstruction 7281311743 34 := by
  intro k s hk hlow hg hw
  have hp : (0:ℝ)≤(s:ℝ)*Real.log 2-k*Real.log 3 :=
    (show (0:ℝ)≤1/10^101 by positivity).trans hlow
  have k0 : 171928773≤k := by
    apply rational_lattice_step 85137581 53715833 272500658 171928773 (5009/1000000000000:ℚ) (globalCap 7281311743 34)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by left;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp hg
  have cap1 := window_at_lower hw k0 32 37 56
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have k1 : 397573379≤k := by
    apply rational_lattice_step 357638239 225644606 630138897 397573379 (607/250000000000:ℚ) (windowCap 7281311743 34 32 37 56)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by left;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp cap1
  have cap2 := window_at_lower hw k1 34 36 55
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have k2 : 6586818670≤k := by
    apply rational_lattice_step 9809721694 6189245291 10439860591 6586818670 (69/500000000000:ℚ) (windowCap 7281311743 34 34 36 55)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by left;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp cap2
  have hf := window_at_lower hw k2 34 512 512
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have hb : (windowCap 7281311743 34 34 512 512:ℝ)<1/10^101 := by
    norm_num [windowCap,prefixCap]
  linarith

theorem numeric_78 : NumericObstruction 1152921504606846975 77 := by
  intro k s hk hlow hg hw
  have hp : (0:ℝ)≤(s:ℝ)*Real.log 2-k*Real.log 3 :=
    (show (0:ℝ)≤1/10^101 by positivity).trans hlow
  have k0 : 6234549927241963≤k := by
    apply rational_lattice_step 9115015689657667 5750934602875680 9881527843552324 6234549927241963 (767/5000000000000000000:ℚ) (globalCap 1152921504606846975 77)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp hg
  have cap1 := window_at_lower hw k0 68 80 124
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have k1 : 130441933147714940≤k := by
    apply rational_lattice_step 9881527843552324 6234549927241963 206745572560704147 130441933147714940 (3771/500000000000000000000:ℚ) (windowCap 1152921504606846975 77 68 80 124)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by left;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp cap1
  have cap2 := window_at_lower hw k1 75 73 113
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have k2 : 397560349370386783≤k := by
    apply rational_lattice_step 423372672964960618 267118416222671843 630118245525664765 397560349370386783 (37/15625000000000000000:ℚ) (windowCap 1152921504606846975 77 75 73 113)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by left;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp cap2
  have cap3 := window_at_lower hw k2 77 92 143
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have k3 : 4242721909926539673≤k := by
    apply rational_lattice_step 630118245525664765 397560349370386783 6724555128221608268 4242721909926539673 (547/2500000000000000000000:ℚ) (windowCap 1152921504606846975 77 77 92 143)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp cap3
  have hf := window_at_lower hw k3 77 512 512
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have hb : (windowCap 1152921504606846975 77 77 512 512:ℝ)<1/10^101 := by
    norm_num [windowCap,prefixCap]
  linarith

theorem numeric_92 : NumericObstruction 811656739243220271103 91 := by
  intro k s hk hlow hg hw
  have hp : (0:ℝ)≤(s:ℝ)*Real.log 2-k*Real.log 3 :=
    (show (0:ℝ)≤1/10^101 by positivity).trans hlow
  have k0 : 4640282259296926456≤k := by
    apply rational_lattice_step 6724555128221608268 4242721909926539673 7354673373747273033 4640282259296926456 (1799/10000000000000000000000:ℚ) (globalCap 811656739243220271103 91)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by left;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp hg
  have cap1 := window_at_lower hw k0 82 96 150
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have k1 : 50247984153525417450≤k := by
    apply rational_lattice_step 43497921996957973433 27444133206411171953 79641170620168673833 50247984153525417450 (73/5000000000000000000000:ℚ) (windowCap 811656739243220271103 91 82 96 150)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp cap1
  have cap2 := window_at_lower hw k1 87 111 173
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have k2 : 77692117359936589403≤k := by
    apply rational_lattice_step 79641170620168673833 50247984153525417450 123139092617126647266 77692117359936589403 (4847/500000000000000000000000:ℚ) (windowCap 811656739243220271103 91 87 111 173)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by left;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp cap2
  have cap3 := window_at_lower hw k2 88 109 170
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have k3 : 205632218873398596256≤k := by
    apply rational_lattice_step 202780263237295321099 127940101513462006853 325919355854421968365 205632218873398596256 (4783/1000000000000000000000000:ℚ) (windowCap 811656739243220271103 91 88 109 170)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by left;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp cap3
  have cap4 := window_at_lower hw k3 91 75 116
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have k4 : 7736332199829210068325≤k := by
    apply rational_lattice_step 325919355854421968365 205632218873398596256 12261796429850908150604 7736332199829210068325 (321/2500000000000000000000000:ℚ) (windowCap 811656739243220271103 91 91 75 116)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp cap4
  have hf := window_at_lower hw k4 91 512 512
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have hb : (windowCap 811656739243220271103 91 91 512 512:ℝ)<1/10^101 := by
    norm_num [windowCap,prefixCap]
  linarith

end CollatzConjecture.HercherFloor

namespace CollatzConjecture.HercherFloor

open Finset Function Fin.CommRing
open HeavyCyclic TripleCost HeavyVerifiedActual

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
set_option exponentiation.threshold 2048

/-- The telescoping correction from VerifiedHeavyMinima, exposed for a finite
consecutive prefix rather than only its full-cycle sum. -/
noncomputable def boundaryCharge (B y : ℝ) : ℝ :=
  if 2*B≤y then (g B-g (4*B+1))/2 else 0

theorem g_difference_le {B : ℝ} (hB : 0<B) : g B-g (4*B+1)≤3/(4*B) := by
  let t := (3*B+1)/(B*(4*B+2))
  have ht : 0≤t := by dsimp [t];positivity
  have he : g B-g (4*B+1)=Real.log (1+t) := by
    have hr : 1+t=((B+1)*(4*B+1))/(B*(4*B+2)) := by dsimp [t];field_simp;ring
    rw [hr]
    unfold g
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring_nf
  rw [he]
  have hh := Real.log_le_sub_one_of_pos (show 0<1+t by linarith)
  have hb : t≤3/(4*B) := by
    dsimp [t]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  linarith

theorem boundaryCharge_bounds {B y : ℝ} (hB : 0<B) :
    0≤boundaryCharge B y ∧ boundaryCharge B y≤3/(8*B) := by
  have hg := g_antitone hB (show B≤4*B+1 by linarith)
  have hd := g_difference_le hB
  unfold boundaryCharge
  split_ifs
  · constructor
    · linarith
    · have he : (3/(4*B))/2=3/(8*B) := by ring
      rw [←he];linarith
  · constructor
    · rfl
    · positivity

/-- The existing verified two-height edge inequality, with its boundary
correction retained instead of cancelled over the whole cycle. -/
theorem edge_cost_bound {a : ℕ} {B x y : ℝ} (hB : 1≤B)
    (hy : B≤y) (ha : 2≤a) (hh : 3≤a → 2*B≤x) :
    cost a y≤(g B+g (4*B+1))/2+boundaryCharge B x-boundaryCharge B y := by
  have hBp : 0<B := by linarith
  have h₂ : 0<2*B := by positivity
  have hbase := (cost_le_g a (hBp.trans_le hy)).trans (g_antitone hBp hy)
  have hav := two_discounts_le (by linarith : (1:ℝ)/2≤B)
  by_cases highX : 2*B≤x
  · by_cases highY : 2*B≤y
    · rw [boundaryCharge,ite_eq_left highX,boundaryCharge,ite_eq_left highY]
      linarith [(cost_le_g a (hBp.trans_le hy)).trans (g_antitone h₂ highY)]
    · rw [boundaryCharge,ite_eq_left highX,boundaryCharge,ite_eq_right highY]
      linarith
  · have ha2 : a=2 := by
      by_contra h
      exact highX (hh (by omega))
    subst a
    rw [cost_two_eq (hBp.trans_le hy)]
    by_cases highY : 2*B≤y
    · rw [boundaryCharge,ite_eq_right highX,boundaryCharge,ite_eq_left highY]
      linarith [g_antitone (by positivity : 0<4*B+1) (show 4*B+1≤2*y+1 by linarith)]
    · rw [boundaryCharge,ite_eq_right highX,boundaryCharge,ite_eq_right highY]
      linarith [g_antitone h₂ (show 2*B≤2*y+1 by linarith)]

noncomputable def actualClock (w : List ℕ) (i : Fin (heavy w).card) : ℝ :=
  Real.logb 2 ((endpoint w i:ℝ)+1)

noncomputable def actualCost (w : List ℕ) (i : Fin (heavy w).card) : ℝ :=
  cost (exponent w i) (endpoint w i)

theorem actualClock_pos (w : List ℕ) (hd : 0<cycleDenominator w)
    (i : Fin (heavy w).card) : 0<actualClock w i := by
  have hy : 0<(endpoint w i:ℝ) := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  exact Real.logb_pos (by norm_num) (by linarith)

theorem actualCost_nonneg (w : List ℕ) (hd : 0<cycleDenominator w)
    (i : Fin (heavy w).card) : 0≤actualCost w i := by
  have hy : 0<(endpoint w i:ℝ) := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hp : (1:ℝ)≤2^(exponent w i-1) := one_le_pow₀ (by norm_num)
  have hh : 1/(2:ℝ)^(exponent w i-1)≤1 := by
    exact (div_le_one (by positivity)).mpr hp
  unfold actualCost cost
  apply Real.log_nonneg
  apply (one_le_div (by positivity)).mpr
  linarith

theorem actualCost_le_phi (w : List ℕ) (hd : 0<cycleDenominator w)
    (i : Fin (heavy w).card) : actualCost w i≤phi (actualClock w i)/3 := by
  have hy : 0<(endpoint w i:ℝ) := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hc := cost_le_g (exponent w i) hy
  have hl := Real.log_le_sub_one_of_pos (show 0<1+1/(endpoint w i:ℝ) by positivity)
  rw [g_eq_log hy] at hc
  have he : (2:ℝ)^actualClock w i=(endpoint w i:ℝ)+1 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  unfold phi
  rw [he,add_sub_cancel_right]
  unfold actualCost
  have hcancel : 3/(endpoint w i:ℝ)/3=1/(endpoint w i:ℝ) := by ring
  rw [hcancel]
  linarith

theorem actualClock_step (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    [NeZero (heavy w).card] (i : Fin (heavy w).card) :
    actualClock w (i+1)≤delta*actualClock w i := by
  let j := finRotate _ i
  have hy : 0<(endpoint w j:ℝ) := by exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hpow := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=exponent w j-1)
  have he : (endpoint w j:ℝ)+1≤(2:ℝ)^(exponent w j-1)*endpoint w j+1 := by
    nlinarith
  have hl := (Real.log_le_log (by positivity) he).trans
    (HeavyEpisode.log_episode_bound (episodeLength_pos w i) (exponent_heavy w _)
      (consecutive_episode w ha hd hi i))
  have h2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hh := div_le_div_of_nonneg_right hl h2.le
  simpa only [actualClock,Real.logb,delta,j,finRotate_apply,mul_div_assoc] using hh

theorem actual_period_le_clock (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hn : (heavy w).Nonempty) : (w.length:ℝ)≤∑ i,actualClock w i := by
  have hp (i : Fin (heavy w).card) : (episodeLength w i:ℝ)≤actualClock w i := by
    have hdiv := HeavyEpisode.start_dvd (episodeLength_pos w i) (exponent_heavy w _)
      (consecutive_episode w ha hd hi i)
    have ht : (2:ℝ)^episodeLength w i≤(endpoint w i:ℝ)+1 := by
      exact_mod_cast Nat.le_of_dvd (by omega : 0<endpoint w i+1) hdiv
    have hl := Real.log_le_log (by positivity) ht
    rw [Real.log_pow] at hl
    exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hl
  have hh := sum_le_sum (s:=univ) (fun i _ => hp i)
  simpa only [←Nat.cast_sum,sum_episodeLength w hn] using hh

theorem actual_edge_cost (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    {B : ℕ} (hB : 0<B) (hv : CycleHeightGap.LowConverges B)
    [NeZero (heavy w).card] (i : Fin (heavy w).card) :
    actualCost w i≤(g B+g (4*(B:ℝ)+1))/2+
      boundaryCharge B (endpoint w (i-1))-boundaryCharge B (endpoint w i) := by
  have he : (finRotate (heavy w).card).symm i=i-1 := by
    apply (finRotate _).injective
    simp only [Equiv.apply_symm_apply,finRotate_apply,sub_add_cancel]
  apply edge_cost_bound (by exact_mod_cast hB)
    (verified_heavy_floor w ha hd hi hne hv i) (exponent_heavy w _)
  intro hh
  simpa only [he] using verified_preceding_floor w ha hd hi hne hv i hh

/-- A finite actual prefix carries only the explicit telescoping boundary
3/(8B). This is the prefix input for the floor-dependent window proof. -/
theorem actual_prefix_cost (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    {B : ℕ} (hB : 0<B) (hv : CycleHeightGap.LowConverges B)
    [NeZero (heavy w).card] (s : Fin (heavy w).card) (r : ℕ) :
    (∑ j∈range r,actualCost w (s+(j:Fin (heavy w).card)))≤(prefixCap B r:ℝ) := by
  let mean := (g B+g (4*(B:ℝ)+1))/2
  let c : Fin (heavy w).card → ℝ := fun i => boundaryCharge B (endpoint w i)
  have run (t : ℕ) :
      (∑ j∈range t,actualCost w (s-1+((j+1:ℕ):Fin (heavy w).card)))≤
        (t:ℝ)*mean+c (s-1)-c (s-1+(t:Fin (heavy w).card)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ]
      have hh := actual_edge_cost w ha hd hi hne hB hv (s-1+((t+1:ℕ):Fin (heavy w).card))
      have he : s-1+((t+1:ℕ):Fin (heavy w).card)-1=s-1+(t:Fin (heavy w).card) := by
        push_cast;ring
      rw [he] at hh
      simp only [Nat.cast_add,Nat.cast_one] at hh ih ⊢
      dsimp only [c,mean] at ih ⊢
      nlinarith
  by_cases hr : r=0
  · subst r;simp [prefixCap]
  have he : ∀ j∈range r,s-1+((j+1:ℕ):Fin (heavy w).card)=s+(j:Fin (heavy w).card) :=
    fun j _ => by push_cast;ring
  have hh := run r
  rw [sum_congr rfl (fun j hj => congrArg (actualCost w) (he j hj))] at hh
  have hm := (verified_mean_lt_five_eighths (by exact_mod_cast hB : (0:ℝ)<B)).le
  have hc0 := (boundaryCharge_bounds (y:=(endpoint w (s-1+(r:Fin (heavy w).card)):ℝ))
    (by exact_mod_cast hB : (0:ℝ)<B)).1
  have hc1 := (boundaryCharge_bounds (y:=(endpoint w (s-1):ℝ))
    (by exact_mod_cast hB : (0:ℝ)<B)).2
  have hmean := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg r : (0:ℝ)≤r)
  have hcast : (prefixCap B r:ℝ)=(5*(r:ℝ)+3)/(8*(B:ℝ)) := by
    simp [prefixCap,hr]
  rw [hcast]
  dsimp only [c,mean] at hh
  calc
    _ ≤ (r:ℝ)*(5/(8*(B:ℝ)))+3/(8*(B:ℝ)) := by linarith
    _ = _ := by ring


theorem windowCap_real (B N H V W : ℕ) :
    (windowCap B N H V W:ℝ)=(prefixCap B (N-H):ℝ)+
      1/((2:ℝ)^V-1)+(H-1:ℕ)/(2:ℝ)^W := by
  simp [windowCap]

theorem phi_to_cost {δ d S : ℝ} {V W n : ℕ}
    (hδ : (158/100:ℝ)≤δ) (hV : 1≤V) (hW : 100*W≤158*(V-1))
    (hcost : 3*d≤S)
    (hphi : S≤3/((2:ℝ)^V-1)+(n:ℝ)*(3/((2:ℝ)^V-1)^δ)) :
    d≤1/((2:ℝ)^V-1)+(n:ℝ)/(2:ℝ)^W := by
  have ht := integer_tail_bound hδ hV hW
  calc
    d≤S/3 := by linarith
    _≤(3/((2:ℝ)^V-1)+(n:ℝ)*(3/((2:ℝ)^V-1)^δ))/3 :=
      div_le_div_of_nonneg_right hphi (by norm_num)
    _=1/((2:ℝ)^V-1)+(n:ℝ)*(1/((2:ℝ)^V-1)^δ) := by ring
    _≤1/((2:ℝ)^V-1)+(n:ℝ)*(1/(2:ℝ)^W) := by
      have hh := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
      linarith
    _=_ := by ring

theorem cyclic_sum_split {m : ℕ} [NeZero m] (f : Fin m→ℝ) (s : Fin m)
    {H : ℕ} (hH : H ≤ m) :
    (∑ i,f i)=(∑ j∈range H,f (s+(j:Fin m)))+
      ∑ j∈range (m-H),f (s+(H:Fin m)+(j:Fin m)) := by
  have hs : (∑ i : Fin m,f (s+i))=∑ i,f i := Equiv.sum_comp (Equiv.addLeft s) f
  have hr := Fin.sum_univ_eq_sum_range (fun j:ℕ=>f (s+(j:Fin m))) m
  simp only [Fin.cast_val_eq_self] at hr
  rw [hs] at hr
  have ha := Finset.sum_range_add (fun j:ℕ=>f (s+(j:Fin m))) H (m-H)
  have hn : H+(m-H)=m := by omega
  have he : (∑ j∈range m,f (s+(j:Fin m)))=
      (∑ j∈range H,f (s+(j:Fin m)))+
        ∑ j∈range (m-H),f (s+(H:Fin m)+(j:Fin m)) := by
    simpa only [hn,Nat.cast_add,add_assoc] using ha
  exact hr.trans he

/-- The corrected maximal-window bound applies to every actual full cycle
word, uniformly over any upper bound on its number of heavy destinations. -/
theorem actual_window_control (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    {B N : ℕ} (hB : 0<B) (hv : CycleHeightGap.LowConverges B)
    [NeZero (heavy w).card] (hm : (heavy w).card≤N) :
    WindowControl B N w.length w.sum := by
  intro H V W hH hHN hV hW hsize
  let m := (heavy w).card
  let X : Fin m→ℝ := actualClock w
  let c : Fin m→ℝ := actualCost w
  have hδ : 1<delta := by linarith [delta_crude.1]
  have hδ0 : 0≤delta := by linarith
  have hVp : (0:ℝ)<V := by exact_mod_cast hV
  have hN : (0:ℝ)<N := by exact_mod_cast lt_of_lt_of_le hH hHN
  have hperiod : (w.length:ℝ)≤∑ i,X i := actual_period_le_clock w ha hd hi
    (Finset.card_pos.mp (Nat.pos_of_ne_zero (NeZero.ne m)))
  have hX : ∀ i,0<X i := actualClock_pos w hd
  have hstep : ∀ i,X (i+1)≤delta*X i := actualClock_step w ha hd hi
  have hdef : (w.sum:ℝ)*Real.log 2-w.length*Real.log 3=∑ i,c i :=
    defect_eq_sum_cost w ha hd hi
  have hG : (∑ j∈range H,delta^j)≤(geom H:ℝ) := exact_geom_le H
  have h3 (i : Fin m) : 3*c i≤phi (X i) := by
    have hh := actualCost_le_phi w hd i
    change c i≤phi (X i)/3 at hh
    linarith
  rw [windowCap_real]
  by_cases hsmall : m≤H
  · have hg : (∑ j∈range m,delta^j)≤(geom H:ℝ) := by
      apply le_trans ?_ hG
      exact sum_le_sum_of_subset_of_nonneg (range_mono hsmall) (fun j _ _ => pow_nonneg hδ0 j)
    have hbase : (V:ℝ)*(geom H:ℝ)≤w.length := by
      apply (mul_le_mul_iff_left₀ hN).mp
      calc
        ((V:ℝ)*(geom H:ℝ))*(N:ℝ)=(V:ℝ)*((N:ℝ)*(geom H:ℝ)) := by ring
        _≤(H:ℝ)*w.length := hsize
        _≤(N:ℝ)*w.length := mul_le_mul_of_nonneg_right (by exact_mod_cast hHN) (Nat.cast_nonneg _)
        _=(w.length:ℝ)*N := by ring
    have hgsize : (V:ℝ)*(∑ j∈range m,delta^j)≤∑ i,X i :=
      ((mul_le_mul_of_nonneg_left hg hVp.le).trans hbase).trans hperiod
    have hb := cyclic_window_bound hδ X hX hstep hVp hgsize
    simp only [Real.rpow_natCast] at hb
    have hcost : 3*(∑ i,c i)≤∑ i,phi (X i) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => h3 i
    have hc := phi_to_cost delta_crude.1 hV hW hcost hb
    have hratio : ((m-1:ℕ):ℝ)/(2:ℝ)^W≤((H-1:ℕ):ℝ)/(2:ℝ)^W :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right hsmall 1) (by positivity)
    have hpre : (0:ℝ)≤(prefixCap B (N-H):ℝ) := by exact_mod_cast prefixCap_nonneg B (N-H)
    rw [hdef]
    linarith
  · have hHm : H < m := by omega
    obtain ⟨J,rfl⟩ : ∃ J,H=J+1 := ⟨H-1,by omega⟩
    have hprod : (m:ℝ)*(∑ j∈range (J+1),delta^j)≤(N:ℝ)*(geom (J+1):ℝ) :=
      mul_le_mul (by exact_mod_cast hm) hG
        (sum_nonneg fun j _ => pow_nonneg hδ0 j) (Nat.cast_nonneg N)
    have hsize' : (V:ℝ)*((m:ℝ)*(∑ j∈range (J+1),delta^j))≤(J+1:ℕ)*w.length :=
      (mul_le_mul_of_nonneg_left hprod hVp.le).trans hsize
    obtain ⟨s,hw⟩ := exists_bounded_window hδ X hX hstep hperiod hVp hsize'
    simp only [Real.rpow_natCast] at hw
    have hcost : 3*(∑ j∈range (J+1),c (s+(j:Fin m)))≤
        ∑ j∈range (J+1),phi (X (s+(j:Fin m))) := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => h3 _
    have hc := phi_to_cost delta_crude.1 hV hW hcost hw
    have hout := actual_prefix_cost w ha hd hi hne hB hv (s+((J+1:ℕ):Fin m)) (m-(J+1))
    have hp : (prefixCap B (m-(J+1)):ℝ)≤(prefixCap B (N-(J+1)):ℝ) := by
      exact_mod_cast prefixCap_mono hB (Nat.sub_le_sub_right hm (J+1))
    have htotal := cyclic_sum_split c s hHm.le
    rw [hdef,htotal]
    simp only [Nat.add_sub_cancel]
    change (∑ j∈range (J+1),c (s+(j:Fin m)))+
      (∑ j∈range (m-(J+1)),c (s+((J+1:ℕ):Fin m)+(j:Fin m)))≤_
    linarith


/-- Soundness of a checked rational profile for every actual integral word.
Large periods are discharged by the existing 375-valley theorem; the finite
remainder uses the already proved 10^-101 logarithmic gap. -/
theorem heavy_ge_of_numeric {B N : ℕ} (hB : 2≤B) (hN : N<375)
    (hnumeric : NumericObstruction B N) (hv : CycleHeightGap.LowConverges B)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    N+1≤w.countP (fun a=>decide (2≤a)) := by
  by_contra! hbad
  have hmcount : w.countP (fun a=>decide (2≤a))≤N := by omega
  have hmcard : (heavy w).card≤N := by simpa only [card_heavy] using hmcount
  have h12 := HeavyExponentDefect.twelve_le_heavy w ha hd hi hne
  have hcard : 0<(heavy w).card := by rw [card_heavy];omega
  have : NeZero (heavy w).card := ⟨Nat.ne_of_gt hcard⟩
  have hk : 0<w.length := by
    calc
      0<w.countP (fun a=>decide (2≤a)) := by omega
      _≤w.length := List.countP_le_length
  have hsmall : w.length<2^334 := by
    by_contra! hbig
    have hh := ValleyAnalytic.valley_count_ge_375 w ha hd hi hne hbig
    have hvh := HeavyExponentDefect.valleyCount_le_heavy w ha
    omega
  have hpos : 0≤(w.sum:ℝ)*Real.log 2-w.length*Real.log 3 := by
    rw [defect_eq_sum_cost w ha hd hi]
    exact sum_nonneg fun i _ => actualCost_nonneg w hd i
  have hbr : w.length<Logs23.qBr' := hsmall.trans_le (by norm_num [Logs23.qBr'])
  have hlo := (Logs23.bridge_value_thm).trans
    (Logs23.bridge_gap_thm w.length (w.sum:ℤ) hk hbr)
  simp only [Int.cast_natCast,abs_of_nonneg hpos] at hlo
  have hg := defect_le_discrete_verified w ha hd hi hne hB hv
  have hcount : (w.countP (fun a=>decide (2≤a)):ℝ)≤N := by exact_mod_cast hmcount
  have hglobal : (w.sum:ℝ)*Real.log 2-w.length*Real.log 3≤(globalCap B N:ℝ) := by
    calc
      _≤(w.countP (fun a=>decide (2≤a)):ℝ)*(97/(162*(B:ℝ))) := hg
      _≤(N:ℝ)*(97/(162*(B:ℝ))) := mul_le_mul_of_nonneg_right hcount (by positivity)
      _=_ := by norm_num [globalCap];ring
  exact hnumeric w.length w.sum hk hlo hglobal
    (actual_window_control w ha hd hi hne (by omega) hv hmcard)

/-- A certified lower profile, not a claim of optimality between thresholds.
Its six requested evaluation points match the independently audited paper
profile. The finite verification convention is strictly below B. -/
def verifiedMinimaBound (B : ℕ) : ℕ :=
  if 704*2^60≤B then 92 else
  if 2^60≤B then 78 else
  if 7281311744≤B then 35 else
  if 1000000≤B then 19 else 0

/-- The requested floor-parametric actual-word theorem. The sole external
input is finite convergence of every positive start strictly below B.
No separate gap, period, window, SdW, Rhin or primitive-word hypothesis
is present. This is a formalization of a known published bound. -/
theorem heavy_ge_of_verified_floor {B : ℕ}
    (verified : ∀ n : ℕ,0<n → n<B → ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    verifiedMinimaBound B≤w.countP (fun a=>decide (2≤a)) := by
  unfold verifiedMinimaBound
  split_ifs with h92 h78 h35 h19
  · norm_num at h92
    have hv : CycleHeightGap.LowConverges 811656739243220271103 := by
      intro n hn hb
      exact verified n hn (by omega)
    exact heavy_ge_of_numeric (by norm_num) (by norm_num) numeric_92 hv w ha hd hi hne
  · norm_num at h78
    have hv : CycleHeightGap.LowConverges 1152921504606846975 := by
      intro n hn hb
      exact verified n hn (by omega)
    exact heavy_ge_of_numeric (by norm_num) (by norm_num) numeric_78 hv w ha hd hi hne
  · have hv : CycleHeightGap.LowConverges 7281311743 := by
      intro n hn hb
      exact verified n hn (by omega)
    exact heavy_ge_of_numeric (by norm_num) (by norm_num) numeric_35 hv w ha hd hi hne
  · have hv : CycleHeightGap.LowConverges 999999 := by
      intro n hn hb
      exact verified n hn (by omega)
    exact heavy_ge_of_numeric (by norm_num) (by norm_num) numeric_19 hv w ha hd hi hne
  · exact Nat.zero_le _

/-- Hercher's 92-minimum conclusion at the requested verification range,
conditional only on that finite convergence input. -/
theorem ninety_two_of_verified_below
    (verified : ∀ n : ℕ,0<n → n<704*2^60 → ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    92≤w.countP (fun a=>decide (2≤a)) := by
  simpa [verifiedMinimaBound] using heavy_ge_of_verified_floor verified w ha hd hi hne

theorem ninety_two_of_lowConverges
    (verified : CycleHeightGap.LowConverges (704*2^60))
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    92≤w.countP (fun a=>decide (2≤a)) :=
  ninety_two_of_verified_below (fun n hn hb=>verified n hn hb.le) w ha hd hi hne

/-- Exact convention checks at all six floor values requested by the
maintainer audit, including the inclusive/strict endpoint distinction. -/
theorem profile_values :
    verifiedMinimaBound 1000000=19 ∧ verifiedMinimaBound 1106000=19 ∧
    verifiedMinimaBound 7281311744=35 ∧ verifiedMinimaBound (2^60)=78 ∧
    verifiedMinimaBound (704*2^60)=92 ∧ verifiedMinimaBound (2^71)=92 := by decide

/-- The profile excludes the corresponding actual-word family, with the
same hypotheses as the unrestricted long-word target plus its count bound. -/
theorem root_one_of_fewer_minima {B : ℕ}
    (verified : ∀ n : ℕ,0<n → n<B → ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1)
    (hcount : w.countP (fun a=>decide (2≤a))<verifiedMinimaBound B) :
    cycleRoot w=1 := by
  by_contra hne
  have hh := heavy_ge_of_verified_floor verified w ha hd hi hne
  omega

/-- The same bound counts distinct physical shortcut minima on any given
nontrivial ordinary periodic orbit, using the accepted primitive reduction.
The caller need not supply a primitive word or a least return time. -/
theorem distinct_minima_of_verified_floor {B n p : ℕ}
    (verified : ∀ t : ℕ,0<t → t<B → ReachesOne t)
    (hn : 0<n) (hp : 0<p) (hper : collatzStep^[p] n=n)
    (hbad : ¬(n=1 ∨ n=2 ∨ n=4)) :
    ∃ f : Fin (verifiedMinimaBound B)→ℕ,Injective f ∧
      ∀ i,HeavyActualMinima.MinimumVisited n (f i) :=
  HeavyActualMinima.distinct_minima_on_given_periodic_orbit hn hp hper hbad
    (heavy_ge_of_verified_floor verified)

end CollatzConjecture.HercherFloor

/-
Upstream Apache-2.0 license (retained in full):


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
