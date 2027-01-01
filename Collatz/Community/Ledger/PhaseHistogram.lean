import Collatz.Community.Ledger.PhaseVariation

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# How often can the finite trit sums fall in small sets?

Uses PhaseVariation, the return section of IntegerTritTrace and
TritBandScreen, and the community oscillation estimate h_osc in
the adjacent form of FourthLevelFlux. No orbit assumption in the
positive-range upper bound.

For l(y) = 1+floor(log_3 y), F(n) = finitePhase n, sum
  |h(l(y)+n+1,y)-h(l(y)+n,y)| / 3^l(y)
over positive y < 2^n with 2*y >= 3^l(y). Choose any finite set
S of cells [i*d,(i+1)*d] in a mesh d>0. Count once each n with
F(n) >= A and F(n) in at least one selected cell.

* positive_histogram. For A>0 and any e>0 there is w>0 such that
  for every mesh d, on every sufficiently long time interval,
  AT MOST fraction e of the dates qualify if |S|*d <= w. The
  minimum length can depend on d but is uniform in the starting
  date AND S. The cells may be chosen after reading the window.

* escape_histogram. If even one orbit escapes then this holds for
  A=0 as well. Conversely, if all are bounded, F(n) tends to zero.
  concentration_iff and histogram_complete state the equivalence
  and relation to the two-step project reduction.

* Quantitative. For A>0, write V = variation 0,
    G(w)=sum_x min(|newTrit 0 x|, sqrt(w*|newTrit 0 x|)).
  The upper density is at most 24*G(w)/A, uniformly in the mesh
  after taking the long-window limit (bin_density).
  finite_histogram gives the finite additive cost before taking
  that limit. Use scale_mesh to choose 3^k/2^m and use
  source_tail, initialCap_estimate and total_edge_error to bound
  the constants. The constant in h_osc can be very large.

Idea. Weight each column's absolute variation by its position p,
as in PhaseVariation. If R=3^k/2^m>1, each column is carried at
exactly R times its cost or at most R/2 times that cost, before
any cancellation. The square-root cap is subadditive and loses
a fixed fraction in a halving. The total clipped loss on moving k
returns is bounded by the decrease of a second variation, up to
a growth cost O((R-1)*G(w)). Cancellations are paid from the
original variation.

Now integrate the indicator of the selected mesh cells shifted by
two cells. This gives a monotone test with slope <= 1 and range
<= w. Choose R-1 between 3*d/A and 6*d/A. Each hit increases
the test by d under multiplication by R. Replacing R times the
phase sum by its actual successor costs at most the clipped loss.
Sum over dates. Only the end blocks of length k survive.

This bounds concentration away from the origin. Establishing
concentration somewhere, even for sparse selected windows,
remains open.
-/

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

/-!
## A concave weight for detecting rare small intervals

For small cutoff w, cap the linear weight u by sqrt(w*u).
It still records a fixed fraction of a halving loss up to w.
-/

noncomputable def sqrtCap (w u : ℝ) := min u (Real.sqrt (w*u))

lemma sqrtCap_nn (w : ℝ) (u : 0 ≤ u₁) : 0 ≤ sqrtCap w u₁ :=
  le_min u (Real.sqrt_nonneg _)

lemma sqrtCap_le (w u : ℝ) : sqrtCap w u ≤ u := min_le_left ..

lemma sqrtCap_mono (p : 0 ≤ w) (g : u₁ ≤ u₂) : sqrtCap w u₁ ≤ sqrtCap w u₂ :=
  min_le_min g (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left g p))

lemma sqrtCap_scale (p : 0 ≤ w) (g : 0 ≤ u₁) (q : 1 ≤ ρ) :
    sqrtCap w (ρ*u₁) ≤ ρ*sqrtCap w u₁ := by
  have r : 0 ≤ ρ := by linarith
  rw [sqrtCap,sqrtCap,mul_min_of_nonneg _ _ r]
  apply min_le_min le_rfl
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  have l := mul_le_mul_of_nonneg_right (show ρ ≤ ρ^2 by nlinarith) (mul_nonneg p g)
  linarith only [l]

lemma sqrtCap_lower (p : 0 ≤ w) (g : 0 ≤ u₁) :
    min w u₁ ≤ sqrtCap w u₁ := by
  apply le_min (min_le_right ..)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (mul_nonneg p g),sq]
  exact mul_le_mul (min_le_left ..) (min_le_right ..) (le_min p g) p

lemma sqrtCap_half (p : 0 ≤ w) (g : 0 ≤ u₁) (v : 0 ≤ u₂) (h : 2*u₂ ≤ u₁) :
    sqrtCap w u₂ ≤ (3/4)*sqrtCap w u₁ := by
  rw [sqrtCap,sqrtCap,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3/4)]
  apply min_le_min (by linarith only [h,g])
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (mul_nonneg p v),mul_pow,Real.sq_sqrt (mul_nonneg p g)]
  linarith only [mul_le_mul_of_nonneg_left h p,mul_nonneg p g]

lemma sqrtCap_ratio (p : 0 ≤ w) (g : 0 ≤ u₁) (l : u₁ ≤ u₂) :
    sqrtCap w u₂ * u₁ ≤ u₂ * sqrtCap w u₁ := by
  have v := g.trans l
  rcases g.eq_or_lt with h|h
  · subst u₁
    simp [sqrtCap]
  have z := sqrtCap_scale p h.le ((one_le_div h).mpr l)
  rw [div_mul_cancel₀ _ h.ne',div_mul_eq_mul_div,le_div_iff₀ h] at z
  exact z

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

/-!
## Subadditivity on countably many columns
-/

lemma sqrtCap_sum (w : ℝ) (s : Summable F) (e : ∀ x, 0 ≤ F x) :
    Summable (fun x => sqrtCap w (F x)) :=
  Summable.of_nonneg_of_le (fun x => sqrtCap_nn _ (e x)) (fun _ => sqrtCap_le ..) s

lemma sqrtCap_total (p : 0 ≤ w) (s : Summable F) (e : ∀ x, 0 ≤ F x) :
    sqrtCap w (∑' x, F x) ≤ ∑' x, sqrtCap w (F x) := by
  let t := ∑' x, F x
  have v : 0 ≤ t := tsum_nonneg e
  rcases v.eq_or_lt with l|l
  · exact ((sqrtCap_le _ t).trans_eq l.symm).trans (tsum_nonneg fun x => sqrtCap_nn w (e x))
  have g : (∑' x, sqrtCap w t * F x) ≤ ∑' x, t * sqrtCap w (F x) :=
    (s.mul_left _).tsum_le_tsum (fun x =>
      sqrtCap_ratio p (e x) (s.le_tsum x fun y _ => e y)) ((sqrtCap_sum w s e).mul_left _)
  rw [tsum_mul_left,tsum_mul_left,mul_comm (sqrtCap w t)] at g
  exact le_of_mul_le_mul_left g l

lemma sqrtCap_pushed (U : ℕ → ℕ) (p : 0 ≤ w) (s : Summable F) (e : ∀ x, 0 ≤ F x) :
    (∑' y, sqrtCap w (pushed U F y)) ≤ ∑' x, sqrtCap w (F x) := by
  have b (x y : ℕ) : 0 ≤ delivered U F x y := by unfold delivered;split;exact e _;exact le_rfl
  have a (y : ℕ) : 0 ≤ pushed U F y := tsum_nonneg fun x => b x y
  have g := sqrtCap_sum w s e
  refine ((sqrtCap_sum w (pushed_series U s) a).tsum_le_tsum ?_
    (pushed_series U g)).trans_eq (pushed_total U g)
  intro y
  refine (sqrtCap_total p (delivered_column U s y) (fun x => b x y)).trans_eq ?_
  refine tsum_congr fun x => ?_
  by_cases v : U x = y <;> simp [delivered,v,sqrtCap]

lemma sqrtCap_push (p : 0 ≤ w) (U : ℕ → ℕ) (s : Summable F) (e : ∀ x, 0 ≤ F x)
    (t : Summable G) (v : ∀ x, 0 ≤ G x) (b : ∀ x, G x ≤ pushed U F x) :
    (∑' x, sqrtCap w (G x)) ≤ ∑' x, sqrtCap w (F x) := by
  exact ((sqrtCap_sum w t v).tsum_le_tsum (fun x => sqrtCap_mono p (b x))
    (sqrtCap_sum w (pushed_series U s) fun x => (v x).trans (b x))).trans
      (sqrtCap_pushed U p s e)

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

/-!
## A majorant that is uniformly small at every date

The initial absolute variation is summable. Discounted transport,
merging and the factor p(y) can only decrease this bound.
-/

noncomputable def initialCap (w : ℝ) :=
  ∑' x, sqrtCap w ‖newTrit 0 x‖

lemma initialCap_nn (w : ℝ) : 0 ≤ initialCap w :=
  tsum_nonneg fun _ => sqrtCap_nn _ (norm_nonneg _)

theorem initialCap_small : Tendsto initialCap (𝓝 0) (𝓝 0) := by
  rw [← tsum_zero (α:=ℝ) (β:=ℕ)]
  unfold initialCap
  apply tendsto_tsum_of_dominated_convergence newTrit_first.norm
  · intro x
    have e : Continuous (fun w : ℝ => sqrtCap w ‖newTrit 0 x‖) := by
      unfold sqrtCap;fun_prop
    simpa [sqrtCap, zero_mul, min_eq_right (norm_nonneg _)] using e.tendsto 0
  refine Eventually.of_forall fun w x => ?_
  rw [Real.norm_of_nonneg (sqrtCap_nn _ (norm_nonneg _))]
  exact sqrtCap_le ..

noncomputable def atPhase (n x : ℕ) := position x * ‖newTrit n x‖

lemma atPhase_nn (n x : ℕ) : 0 ≤ atPhase n x :=
  mul_nonneg (position_nn _) (norm_nonneg _)

noncomputable def capSum (w : ℝ) (n : ℕ) := ∑' x, sqrtCap w (atPhase n x)

lemma capSum_nn (w : ℝ) (n : ℕ) : 0 ≤ capSum w n :=
  tsum_nonneg fun _ => sqrtCap_nn _ (atPhase_nn ..)

lemma capSum_small (p : 0 ≤ w) (n : ℕ) : capSum w n ≤ initialCap w := by
  let G (x : ℕ) := ‖discount x n * newTrit 0 x‖
  have g : Summable G := (trit_discount_sum 0 n).norm
  have u (x : ℕ) : G x ≤ ‖newTrit 0 x‖ := by
    unfold G
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (discount_pos ..)]
    exact mul_le_of_le_one_left (norm_nonneg _) (discount_le ..)
  have f (x : ℕ) : atPhase n x ≤ pushed (turn^[n]) G x := by
    refine (mul_le_of_le_one_left (norm_nonneg _) (position_le _)).trans ?_
    have e := trit_transport 0 n
    rw [zero_add] at e
    rw [e]
    exact abs_pushed _ (trit_discount_sum 0 n) x
  exact (sqrtCap_push p _ g (fun _ => norm_nonneg _) (phase_series n) (atPhase_nn n) f).trans
    ((sqrtCap_sum w g (fun _ => norm_nonneg _)).tsum_le_tsum (fun x => sqrtCap_mono p (u x))
      (sqrtCap_sum w newTrit_first.norm fun _ => norm_nonneg _))

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

/-!
## Controlling both the cancellation and the loss of position
-/

lemma after_nn (n k x : ℕ) : 0 ≤ afterCost position n k x :=
  mul_nonneg (mul_nonneg (discount_pos ..).le (position_nn _)) (norm_nonneg _)

lemma phase_upper (n k y : ℕ) :
    atPhase (n+k) y ≤ pushed (turn^[k]) (afterCost position n k) y := by
  rw [atPhase,trit_transport,funext (weighed_cost_eq position n k),
    weigh_after (turn^[k]) position (fun x => ‖discount x k * newTrit n x‖)]
  exact mul_le_mul_of_nonneg_left (abs_pushed _ (trit_discount_sum n k) y) (position_nn y)

lemma cap_after (p : 0 ≤ w) (n k : ℕ) :
    capSum w (n+k) ≤ ∑' x, sqrtCap w (afterCost position n k x) :=
  sqrtCap_push p _ (after_series position_nn position_le n k) (after_nn n k)
    (phase_series (n+k)) (atPhase_nn _) (phase_upper n k)

lemma cancel_cost (n k : ℕ) :
    (∑' x, afterCost position n k x) - phaseSum (n+k) ≤ variation n - variation (n+k) := by
  have a := (trit_summable (n+k)).norm
  have b := phase_series (n+k)
  have f := (trit_summable n).norm
  have g := after_series position_nn position_le n k
  let W (x : ℕ) := 1-position x
  have p (x : ℕ) : 0 ≤ W x := sub_nonneg.mpr (position_le _)
  have q (x : ℕ) : W x ≤ 1 := sub_le_self _ (position_nn _)
  have h : (∑' x, (‖newTrit (n+k) x‖ - position x * ‖newTrit (n+k) x‖)) ≤
      ∑' x, (‖newTrit n x‖ - afterCost position n k x) := by
    refine le_trans ?_ ((weight_trit p q n k).trans ?_)
    · refine le_of_eq (tsum_congr fun x => ?_)
      unfold W
      rw [sub_mul,one_mul]
    refine (after_series p q n k).tsum_le_tsum ?_ (f.sub g)
    intro x
    unfold afterCost W
    linarith only [mul_le_of_le_one_left (norm_nonneg (newTrit n x)) (discount_le x k)]
  rw [a.tsum_sub b, f.tsum_sub g] at h
  unfold phaseSum variation
  linarith only [h]

lemma raw_half (l : m < duration x k) :
    2*(discount x k * position (turn^[k] x)) ≤ (3:ℝ)^k/2^m * position x := by
  have f : (2:ℝ)*2^m ≤ 2^duration x k := by
    rw [← pow_succ'];exact pow_le_pow_right₀ (by norm_num) l
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^m by positivity)
  rw [phase_exact,← mul_assoc,mul_comm ((2:ℝ)^m)]
  exact mul_le_mul_of_nonneg_right f (mul_nonneg (discount_pos ..).le (position_nn _))

theorem after_choice (q : 1 < (3:ℝ)^k/2^m) (n x : ℕ) :
    afterCost position n k x = (3:ℝ)^k/2^m * atPhase n x ∨
    2*afterCost position n k x ≤ (3:ℝ)^k/2^m * atPhase n x := by
  unfold afterCost atPhase
  rw [← mul_assoc ((3:ℝ)^k/2^m)]
  by_cases a : High x
  · rcases (phase_floor a q).eq_or_lt with l|l
    · have h := phase_exact x m k
      rw [← l] at h
      rw [mul_left_cancel₀ (by positivity : (2:ℝ)^m ≠ 0) h]
      exact Or.inl rfl
    right
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (raw_half l) (norm_nonneg _)
  left
  simp [newTrit,onHalf,a]

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

/-!
## A bounded cost for the loss in the phase sum
-/

lemma cap_choice (p : 0 ≤ w) (a : 0 ≤ u₁) (b : 0 ≤ u₂)
    (q : 1 ≤ ρ) (h : u₂ = ρ*u₁ ∨ 2*u₂ ≤ ρ*u₁) :
    sqrtCap w (ρ*u₁-u₂) ≤ 4*(ρ*sqrtCap w u₁ - sqrtCap w u₂) := by
  have g := sqrtCap_scale p a q
  rcases h with l|l
  · rw [l,sub_self]
    exact (sqrtCap_le ..).trans (mul_nonneg (by norm_num) (sub_nonneg.mpr g))
  have v := sqrtCap_half p (mul_nonneg (by linarith : 0 ≤ ρ) a) b l
  exact (sqrtCap_mono p (sub_le_self (ρ*u₁) b)).trans (by linarith only [v,g])

lemma cap_charge (p : 0 ≤ w) (q : 1 < (3:ℝ)^k/2^m) (n : ℕ) :
    min w ((3:ℝ)^k/2^m * phaseSum n - ∑' x, afterCost position n k x) ≤
      4*((3:ℝ)^k/2^m * capSum w n - capSum w (n+k)) := by
  let R := (3:ℝ)^k/2^m
  have a : Summable (atPhase n) := phase_series n
  have b := after_series position_nn position_le n k
  let G (x : ℕ) := R * atPhase n x - afterCost position n k x
  have g : Summable G := (a.mul_left R).sub b
  have l (x : ℕ) : 0 ≤ G x := sub_nonneg.mpr (phase_charge q x n)
  have f : (∑' x, G x) = R*phaseSum n - ∑' x, afterCost position n k x := by
    unfold G
    rw [(a.mul_left R).tsum_sub b,tsum_mul_left];rfl
  have d := (sqrtCap_sum w a (atPhase_nn n)).mul_left R
  have e := sqrtCap_sum w b (after_nn n k)
  have h := (sqrtCap_sum w g l).tsum_le_tsum (fun x =>
    cap_choice p (atPhase_nn n x) (after_nn n k x) q.le (after_choice q n x))
    ((d.sub e).mul_left 4)
  have s := ((sqrtCap_lower p (tsum_nonneg l)).trans (sqrtCap_total p g l)).trans h
  rw [f,tsum_mul_left,d.tsum_sub e,tsum_mul_left] at s
  exact s.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (cap_after p n k) _) (by norm_num))

lemma min_error {x y z : ℝ} (h : x-y ≤ z) (u : 0 ≤ z) : min w x ≤ min w y + z := by
  rcases le_total w y with v|v
  · rw [min_eq_left v]
    exact (min_le_left ..).trans (le_add_of_nonneg_right u)
  rw [min_eq_right v]
  exact (min_le_right ..).trans (by linarith)

theorem capped_loss (p : 0 ≤ w) (q : 1 < (3:ℝ)^k/2^m) (n : ℕ) :
    min w ((3:ℝ)^k/2^m * phaseSum n - phaseSum (n+k)) ≤
      4*((3:ℝ)^k/2^m * capSum w n - capSum w (n+k)) + (variation n - variation (n+k)) := by
  have t := cap_charge p q n
  refine le_trans ?_ (add_le_add_left t _)
  exact min_error (by linarith only [cancel_cost n k])
    (sub_nonneg.mpr (variation_anti (Nat.le_add_right ..)))

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

variable {S : Finset ℕ} {a₃ ξ : ℝ} {φ : ℝ → ℝ}

/-!
## A family of test functions on the nonnegative line

The sum of the slopes is at most one, even when the number of
selected mesh intervals grows. Its height costs their total length.
-/

noncomputable def pastLevel (d : ℝ) (i : ℕ) (u : ℝ) :=
  max 0 (u - (i+2:ℝ)*d)

noncomputable def fillCell (d : ℝ) (i : ℕ) (u : ℝ) :=
  pastLevel d i u - pastLevel d (i+1) u

noncomputable def fillBins (d : ℝ) (S : Finset ℕ) (u : ℝ) :=
  ∑ i ∈ S, fillCell d i u

lemma fill_eq (p : 0 ≤ δ) (i : ℕ) (u : ℝ) :
    fillCell δ i u = min δ (pastLevel δ i u) := by
  unfold fillCell pastLevel
  rw [Nat.cast_succ]
  simp only [min_def,max_def]
  split_ifs <;> linarith

lemma fill_range (p : 0 ≤ δ) (i : ℕ) (u : ℝ) :
    0 ≤ fillCell δ i u ∧ fillCell δ i u ≤ δ := by
  rw [fill_eq p]
  exact ⟨le_min p (le_max_left ..),min_le_left ..⟩

lemma fill_mono (p : 0 ≤ δ) (v : u₁ ≤ u₂) (i : ℕ) :
    fillCell δ i u₁ ≤ fillCell δ i u₂ := by
  rw [fill_eq p,fill_eq p]
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub v le_rfl))

lemma bins_range (p : 0 ≤ δ) (S : Finset ℕ) (u : ℝ) :
    0 ≤ fillBins δ S u ∧ fillBins δ S u ≤ S.card*δ := by
  refine ⟨sum_nonneg (fun _ _ => (fill_range p _ _).1),?_⟩
  have t := sum_le_sum (s:=S) (fun i _ => (fill_range p i u).2)
  simpa only [fillBins,sum_const,nsmul_eq_mul] using t

lemma bins_mono (p : 0 ≤ δ) (S : Finset ℕ) : Monotone (fillBins δ S) :=
  fun _ _ g => sum_le_sum fun i _ => fill_mono p g i

lemma filled_prefix (d : ℝ) (N : ℕ) (u : ℝ) :
    (∑ i ∈ range N, fillCell d i u) = pastLevel d 0 u - pastLevel d N u := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,fillCell]
    ring

lemma bins_width (p : 0 ≤ δ) (S : Finset ℕ) (v : u₁ ≤ u₂) :
    fillBins δ S u₂ - fillBins δ S u₁ ≤ u₂-u₁ := by
  let N := S.sup id + 1
  have e : S ⊆ range N := fun i h => mem_range.mpr
    (Nat.lt_succ_of_le (show i ≤ S.sup id from le_sup (f:=id) h))
  unfold fillBins
  rw [← sum_sub_distrib]
  refine (sum_le_sum_of_subset_of_nonneg e
    (fun i _ _ => sub_nonneg.mpr (fill_mono p v i))).trans ?_
  rw [sum_sub_distrib,filled_prefix,filled_prefix]
  have z : pastLevel δ N u₁ ≤ pastLevel δ N u₂ :=
    max_le_max le_rfl (sub_le_sub v le_rfl)
  have f : pastLevel δ 0 u₂ ≤ pastLevel δ 0 u₁ + (u₂-u₁) := by
    unfold pastLevel
    apply max_le
    · exact add_nonneg (le_max_left ..) (sub_nonneg.mpr v)
    linarith only [le_max_right (0:ℝ) (u₁ - ((0:ℕ)+2:ℝ)*δ)]
  linarith only [z,f]

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

variable {S : Finset ℕ} {a₃ ξ : ℝ} {φ : ℝ → ℝ}

/-!
## A lower price per selected value
-/

def InBins (d : ℝ) (S : Finset ℕ) (u : ℝ) :=
  ∃ i ∈ S, (i:ℝ)*d ≤ u ∧ u ≤ (i+1:ℝ)*d

noncomputable def binHit (A d : ℝ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  if A ≤ finitePhase n ∧ InBins d S (finitePhase n) then 1 else 0

lemma fill_gain (d : 0 ≤ δ) (a : InBins δ S u₁) (g : u₁+3*δ ≤ u₂) :
    δ ≤ fillBins δ S u₂ - fillBins δ S u₁ := by
  obtain ⟨i,v,l,h⟩ := a
  unfold fillBins
  rw [← sum_sub_distrib]
  refine le_trans ?_ (single_le_sum (f:=fun i => fillCell δ i u₂ - fillCell δ i u₁)
    (fun j _ => sub_nonneg.mpr (fill_mono d (by linarith : u₁ ≤ u₂) j)) v)
  have f : pastLevel δ i u₁ = 0 := max_eq_left (by linarith)
  have p : δ ≤ pastLevel δ i u₂ := le_trans (by linarith : δ ≤ u₂-(i+2:ℝ)*δ)
    (le_max_right ..)
  rw [fill_eq d,fill_eq d,min_eq_left p,f,min_eq_right d,sub_zero]

lemma bin_price (d : 0 ≤ δ) (q : 1 < ρ) (r : 3*δ ≤ (ρ-1)*A) (S : Finset ℕ) (n : ℕ) :
    δ * binHit A δ S n ≤
      fillBins δ S (ρ*phaseSum n) - fillBins δ S (phaseSum n) + beyond n := by
  have v := le_mul_of_one_le_left (phase_nonneg n) q.le
  unfold binHit
  split
  next h =>
    have e : finitePhase n + 3*δ ≤ ρ*phaseSum n := by
      have l := mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr q.le)
      have t := mul_le_mul_of_nonneg_left (finite_le n) (by linarith : 0 ≤ ρ)
      linarith only [l,t,r]
    have b := fill_gain d h.2 e
    have c := bins_width d S (finite_le n)
    linarith only [b,c,phase_split n]
  rw [mul_zero]
  exact add_nonneg (sub_nonneg.mpr (bins_mono d S v)) (beyond_nn n)

lemma phase_growth (q : 1 < (3:ℝ)^k/2^m) (n : ℕ) :
    phaseSum (n+k) ≤ (3:ℝ)^k/2^m * phaseSum n := by
  refine (weight_trit position_nn position_le n k).trans ?_
  have h := (after_series position_nn position_le n k).tsum_le_tsum (fun y =>
    phase_charge q y n) ((phase_series n).mul_left ((3:ℝ)^k/2^m))
  rw [tsum_mul_left] at h
  exact h

lemma bin_loss (d : 0 ≤ δ) (a : (S.card:ℝ)*δ ≤ w) (g : u₁ ≤ u₂) :
    fillBins δ S u₂ - fillBins δ S u₁ ≤ min w (u₂-u₁) := by
  refine le_min ?_ (bins_width d S g)
  exact (sub_le_self _ (bins_range d S u₁).1).trans ((bins_range d S u₂).2.trans a)

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

variable {S : Finset ℕ} {a₃ ξ : ℝ} {φ : ℝ → ℝ}

/-!
## Uniform summation over intervals starting anywhere
-/

lemma sum_shift_loss (g : ∀ i, 0 ≤ G i) (b : ∀ i, G i ≤ B)
    (n L k : ℕ) :
    (∑ i ∈ range L, (G (n+i)-G (n+i+k))) ≤ k*B := by
  let f (i : ℕ) := G (n+i)
  have a : ∑ i ∈ range k, f i ≤ k*B := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s:=range k) (fun i _ => (show f i ≤ B from b _))
  have h : (∑ i ∈ range L, f i) + (∑ i ∈ range k, f (L+i)) =
      (∑ i ∈ range k, f i) + (∑ i ∈ range L, f (k+i)) := by
    rw [← sum_range_add,← sum_range_add,Nat.add_comm L k]
  have z : 0 ≤ ∑ i ∈ range k, f (L+i) := sum_nonneg fun _ _ => g _
  have e (i : ℕ) : n+i+k = n+(k+i) := by omega
  rw [sum_sub_distrib]
  simp_rw [e]
  change (∑ i ∈ range L, f i) - (∑ i ∈ range L, f (k+i)) ≤ _
  linarith only [a,h,z]

lemma edge_sum (p : 0 < ε) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n L : ℕ,
    (∑ i ∈ range L, beyond (n+i)) ≤ B+L*ε := by
  obtain ⟨N,r⟩ := eventually_atTop.1 (edge_limit.eventually (gt_mem_nhds p))
  have h (x : ℕ) : beyond x ≤ variation 0 := by
    linarith only [phase_split x,phase_bound x,finite_nn x]
  have v := variation_nonneg 0
  refine ⟨N*variation 0,by positivity,fun n L => ?_⟩
  have b (M : ℕ) : (∑ i ∈ range M, beyond (n+i)) ≤ M*variation 0 := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s:=range M) (fun i _ => h (n+i))
  rcases le_total L N with e|e
  · exact (b L).trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast e : (L:ℝ) ≤ N) v).trans
      (le_add_of_nonneg_right (by positivity)))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [sum_range_add]
  refine add_le_add (b N) ?_
  have t : (∑ i ∈ range m, beyond (n+(N+i))) ≤ m*ε := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s:=range m) (fun i _ => (r (n+(N+i)) (by omega)).le)
  exact t.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left m N) p.le)

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

variable {S : Finset ℕ} {a₃ ξ : ℝ} {φ : ℝ → ℝ}

/-!
## A quantitative bound for any finite mesh
-/

noncomputable def binBalance (w d : ℝ) (S : Finset ℕ) (n : ℕ) :=
  w - fillBins d S (phaseSum n) + 4*capSum w n + variation n

lemma binBalance_nn (d : 0 ≤ δ) (a : (S.card:ℝ)*δ ≤ w) (n : ℕ) :
    0 ≤ binBalance w δ S n :=
  add_nonneg (add_nonneg (sub_nonneg.mpr ((bins_range d S _).2.trans a))
    (mul_nonneg (by norm_num) (capSum_nn ..))) (variation_nonneg n)

lemma binBalance_le (d : 0 ≤ δ) (p : 0 ≤ w) (S : Finset ℕ) (n : ℕ) :
    binBalance w δ S n ≤ w + 4*initialCap w + variation 0 :=
  add_le_add (add_le_add (sub_le_self _ (bins_range d S _).1)
    (mul_le_mul_of_nonneg_left (capSum_small p n) (by norm_num))) (variation_anti (Nat.zero_le _))

lemma bin_bill (d : 0 ≤ δ) (p : 0 ≤ w) (a : (S.card:ℝ)*δ ≤ w)
    (q : 1 < (3:ℝ)^k/2^m) (r : 3*δ ≤ ((3:ℝ)^k/2^m-1)*A) (n : ℕ) :
    δ * binHit A δ S n ≤
      (binBalance w δ S n - binBalance w δ S (n+k)) +
        4*((3:ℝ)^k/2^m-1)*initialCap w + beyond n := by
  have t := bin_price d q r S n
  have z := (bin_loss d a (phase_growth q n)).trans (capped_loss p q n)
  have f := mul_le_mul_of_nonneg_left (capSum_small p n) (sub_nonneg.mpr q.le)
  unfold binBalance
  linarith only [f,t,z]

noncomputable def binCount (A d : ℝ) (S : Finset ℕ) (n L : ℕ) :=
  ∑ i ∈ range L, binHit A d S (n+i)

theorem bin_budget (d : 0 ≤ δ) (p : 0 ≤ w) (a : (S.card:ℝ)*δ ≤ w)
    (q : 1 < (3:ℝ)^k/2^m) (r : 3*δ ≤ ((3:ℝ)^k/2^m-1)*A) (n L : ℕ) :
    δ * binCount A δ S n L ≤
      k*(w+4*initialCap w+variation 0) +
        L*(4*((3:ℝ)^k/2^m-1)*initialCap w) + ∑ i ∈ range L, beyond (n+i) := by
  rw [binCount,mul_sum]
  refine (sum_le_sum (s:=range L) (fun i _ => bin_bill d p a q r (n+i))).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add (add_le_add (sum_shift_loss (binBalance_nn d a) (binBalance_le d p S) n L k)
    le_rfl) le_rfl

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

variable {S : Finset ℕ} {a₃ ξ : ℝ} {φ : ℝ → ℝ}

/-!
## A ratio in any prescribed forward interval
-/

lemma scale_between (p : 1 < t₁) (q : t₁ < t₂) :
    ∃ k m : ℕ, 0 < k ∧ t₁ < (3:ℝ)^k/2^m ∧ (3:ℝ)^k/2^m < t₂ := by
  have v := zero_lt_one.trans p
  obtain ⟨k,m,g,h,b⟩ := phase_ratio (div_pos (sub_pos.mpr q) v)
  let R := (3:ℝ)^k/2^m
  have r : 0 < R := zero_lt_one.trans h
  have z := pow_unbounded_of_one_lt t₁ h
  let i := Nat.find z
  have l : t₁ < R^i := Nat.find_spec z
  have a : 0 < i := Nat.pos_of_ne_zero fun f => by rw [f,pow_zero] at l; linarith
  have u : R^(i-1) ≤ t₁ := le_of_not_gt (Nat.find_min z (show i-1 < i by omega))
  refine ⟨k*i,m*i,Nat.mul_pos g a,?_⟩
  rw [pow_mul,pow_mul,← div_pow]
  refine ⟨l,?_⟩
  change R^i < _
  have f : R-1 < (t₂-t₁)/t₁ := by unfold R;linarith
  have e := (lt_div_iff₀ v).mp f
  have s := mul_le_mul_of_nonneg_right u r.le
  rw [← pow_succ,Nat.sub_add_cancel a] at s
  linarith only [s,e]

theorem scale_mesh (a : 0 < A) (d : 0 < δ) :
    ∃ k m : ℕ, 0 < k ∧ 1 < (3:ℝ)^k/2^m ∧ 3*δ ≤ ((3:ℝ)^k/2^m-1)*A ∧
        ((3:ℝ)^k/2^m-1)*A ≤ 6*δ := by
  obtain ⟨k,m,g,h,b⟩ := scale_between (show 1 < 1+(3*δ)/A by linarith [div_pos (show 0<3*δ by positivity) a])
    (show 1+(3*δ)/A < 1+(6*δ)/A by gcongr; linarith)
  have f : (3*δ)/A < (3:ℝ)^k/2^m-1 := by linarith
  have e : (3:ℝ)^k/2^m-1 < (6*δ)/A := by linarith
  exact ⟨k,m,g,by linarith [div_pos (show 0<3*δ by positivity) a],
    ((div_lt_iff₀ a).mp f).le,((lt_div_iff₀ a).mp e).le⟩

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

variable {S : Finset ℕ} {a₃ ξ : ℝ} {φ : ℝ → ℝ}

/-!
## A uniform upper density estimate

The mesh size is arbitrary. For fixed mesh size the selection of
the intervals may depend on the observation window itself.
-/

lemma bin_scale_bound (a : 0 < A)
    (u : (ρ-1)*A ≤ 6*δ) :
    4*(ρ-1)*initialCap w ≤ δ*(24*initialCap w/A) := by
  rw [← mul_div_assoc,le_div_iff₀ a]
  linarith only [mul_le_mul_of_nonneg_right u (initialCap_nn w)]

theorem bin_density (p : 0 ≤ w) (a : 0 < A) (d : 0 < δ) (e : 0 < ε) :
    ∃ M : ℕ, ∀ L ≥ M, ∀ n : ℕ, ∀ S : Finset ℕ, (S.card:ℝ)*δ ≤ w →
      binCount A δ S n L ≤ (24*initialCap w/A + ε)*L := by
  obtain ⟨k,m,_,q,r,u⟩ := scale_mesh a d
  let C := (k:ℝ)*(w+4*initialCap w+variation 0)
  have f : 0 < δ*ε/2 := by positivity
  obtain ⟨B,_,b⟩ := edge_sum f
  obtain ⟨M,h⟩ := exists_nat_gt ((C+B)/(δ*ε/2))
  refine ⟨M,fun L l n S g => ?_⟩
  have t := (div_lt_iff₀ f).mp (h.trans_le (show (M:ℝ) ≤ L by exact_mod_cast l))
  have v := mul_le_mul_of_nonneg_left (bin_scale_bound (w:=w) a u) (Nat.cast_nonneg (α:=ℝ) L)
  apply le_of_mul_le_mul_left _ d
  have z := bin_budget d.le p g q r n L
  unfold C at t
  linarith only [v,t,z,b n L]

theorem positive_histogram (a : 0 < A) (e : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ L ≥ M, ∀ n : ℕ,
      ∀ S : Finset ℕ, (S.card:ℝ)*δ ≤ w → binCount A δ S n L ≤ ε*L := by
  have r : 0 < (ε/2*A)/24 := by positivity
  have t : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  obtain ⟨w,p,g⟩ := (t.and ((initialCap_small.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds r))).exists
  have d : 24*initialCap w/A + ε/2 ≤ ε := by
    have h : initialCap w < (ε/2*A)/24 := g
    apply add_le_of_le_sub_right
    rw [div_le_iff₀ a]
    linarith only [h]
  refine ⟨w,p,fun δ q => ?_⟩
  obtain ⟨M,h⟩ := bin_density (le_of_lt (show 0 < w from p)) a q (half_pos e)
  exact ⟨M,fun L l n S v => (h L l n S v).trans
    (mul_le_mul_of_nonneg_right d (Nat.cast_nonneg L))⟩

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

variable {S : Finset ℕ} {a₃ ξ : ℝ} {φ : ℝ → ℝ}

/-!
## If any one orbit escapes, the origin is excluded as well
-/

theorem escape_phase_floor (p : ¬Bounded x) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, A ≤ finitePhase n := by
  obtain ⟨y,_,b,c,h,t⟩ := fixed_wave p
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [t.eventually (lt_mem_nhds (half_lt_self h)),turn_window b,
    eventually_gt_atTop 0] with n a k u
  have v := late_high (escaping_pos b) u
  refine le_trans ?_ (single_le_sum (f:=phaseCell n)
    (fun z _ => by rw [phase_cell]; exact atPhase_nn n z) (mem_range.mpr k))
  rw [phase_cell]
  have z : c/2 ≤ ‖newTrit n (turn^[n] y)‖ := by
    rw [Real.norm_eq_abs];exact a.le.trans (le_abs_self _)
  linarith only [mul_le_mul (position_ge v) z (by positivity) (position_nn _)]

lemma binCount_start (v : ∀ i ≥ N, A ≤ finitePhase i) (δ : ℝ)
    (S : Finset ℕ) (n L : ℕ) :
    binCount 0 δ S n L ≤ N + binCount A δ S (n+N) L := by
  have a (i : ℕ) : 0 ≤ binHit 0 δ S i := by unfold binHit; split <;> norm_num
  have b (i : ℕ) : binHit 0 δ S i ≤ 1 := by unfold binHit;split <;> norm_num
  have h := sum_shift_loss a b n L N
  rw [sum_sub_distrib,mul_one] at h
  have e (i : ℕ) : binHit 0 δ S (n+i+N) = binHit A δ S (n+N+i) := by
    rw [show n+i+N=n+N+i by omega]
    simp only [binHit,finite_nn,v _ (show N ≤ n+N+i by omega),true_and]
  simp_rw [e] at h
  exact sub_le_iff_le_add.mp h

theorem escape_histogram (p : ¬Bounded x) (e : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ L ≥ M, ∀ n : ℕ,
      ∀ S : Finset ℕ, (S.card:ℝ)*δ ≤ w → binCount 0 δ S n L ≤ ε*L := by
  obtain ⟨A,a,v⟩ := escape_phase_floor p
  obtain ⟨N,r⟩ := eventually_atTop.1 v
  obtain ⟨w,z,g⟩ := positive_histogram a (half_pos e)
  refine ⟨w,z,fun δ q => ?_⟩
  obtain ⟨M,h⟩ := g δ q
  obtain ⟨J,t⟩ := exists_nat_gt ((N:ℝ)/(ε/2))
  refine ⟨M+J,fun L l n S m => ?_⟩
  have f := (div_lt_iff₀ (half_pos e)).mp
    (t.trans_le (show (J:ℝ) ≤ L by exact_mod_cast (show J ≤ L by omega)))
  linarith only [binCount_start r δ S n L,h L (by omega) (n+N) S m,f]

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

variable {S : Finset ℕ} {a₃ ξ : ℝ} {φ : ℝ → ℝ}

/-!
## A cluster test on empirical histograms

The width and mesh are chosen first. After that, an arbitrarily
long observation window, its location and the selected cells may
all be chosen together.
-/

def Concentrates :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → ∃ δ : ℝ, 0 < δ ∧
    ∀ M : ℕ, ∃ L ≥ M, ∃ n : ℕ, ∃ S : Finset ℕ, (S.card:ℝ)*δ ≤ w ∧
      ε*L < binCount 0 δ S n L

lemma binCount_card (A δ : ℝ) (S : Finset ℕ) (n L : ℕ) :
    binCount A δ S n L =
      ((range L).filter (fun j =>
        A ≤ finitePhase (n+j) ∧ InBins δ S (finitePhase (n+j)))).card := by
  simp [binCount,binHit]

lemma home_cluster (p : NoDivergentOrbit) (d : 0 < δ) :
    ∃ n, ∀ L, binCount 0 δ {0} n L = L := by
  obtain ⟨n,h⟩ := eventually_atTop.1 ((finite_zero p).eventually (gt_mem_nhds d))
  refine ⟨n,fun L => ?_⟩
  have a (i : ℕ) : InBins δ {0} (finitePhase (n+i)) :=
    ⟨0,mem_singleton_self _,by simpa using finite_nn (n+i),by simpa using (h (n+i) (by omega)).le⟩
  simp only [binCount,binHit,a,finite_nn,true_and,ite_true,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem concentration_iff : Concentrates ↔ NoDivergentOrbit := by
  constructor
  · rintro ⟨ε,e,z⟩ x _
    by_contra v
    obtain ⟨w,p,g⟩ := escape_histogram v e
    obtain ⟨δ,d,t⟩ := z w p
    obtain ⟨M,h⟩ := g δ d
    obtain ⟨L,l,n,S,c,b⟩ := t M
    exact b.not_ge (h L l n S c)
  intro p
  refine ⟨1/2,by norm_num,fun w u => ⟨w,u,fun M => ?_⟩⟩
  obtain ⟨n,h⟩ := home_cluster p u
  refine ⟨M+1,by omega,n,{0},by simp,?_⟩
  rw [h]
  linarith only [show (0:ℝ) < ↑(M+1) by positivity]

theorem histogram_complete :
    NoNontrivialCycle ∧ Concentrates ↔
      ∀ n : ℕ, 0 < n → ∃ t : ℕ, collatzStep^[t] n = 1 := by
  rw [concentration_iff,← small_drops_iff,phase_complete]

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

variable {S : Finset ℕ} {a₃ ξ : ℝ} {φ : ℝ → ℝ}

variable {C : ℝ}

/-!
## A tail for the full initial variation

Use the project's adjacent-trit estimate once per shell.
-/

lemma source_le (v : kk x = k) :
    ‖newTrit 0 x‖ ≤ 2/(3:ℝ)^k * |h (k+1) x - h k x| := by
  by_cases a : High x
  · have g := position_ge a
    have d : 0 < (x:ℝ) := by exact_mod_cast high_pos a
    rw [position,v,le_div_iff₀ (by positivity)] at g
    rw [read_entry a,add_zero,v,Real.norm_eq_abs,abs_div,abs_of_pos d,
      div_eq_inv_mul _ (x:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (by rw [← one_div,div_le_div_iff₀ d (by positivity)];linarith) (abs_nonneg _)
  simp only [newTrit,onHalf,ite_eq_right a,sub_zero,norm_zero]
  positivity

lemma source_shell (c : AdjacentBound C) (L : ℕ) :
    ∑ y ∈ Ico (3^L) (3^(L+1)), ‖newTrit 0 y‖ ≤ 2*(3*C/((L+1:ℕ):ℝ)^6) := by
  let k := L+1
  have p := c.2 k (by unfold k;omega)
  have f : Ico (3^L) (3^(L+1)) ⊆ range (3^(k+1)) := by
    intro x g
    exact mem_range.mpr ((mem_Ico.mp g).2.trans_le (Nat.pow_le_pow_right (by decide)
      (by unfold k;omega)))
  have v : ∑ y ∈ Ico (3^L) (3^(L+1)), ‖newTrit 0 y‖ ≤
      2/(3:ℝ)^k * ∑ y ∈ range (3^(k+1)), |h (k+1) y - h k y| := by
    rw [mul_sum]
    refine le_trans (sum_le_sum (fun y m => ?_))
      (sum_le_sum_of_subset_of_nonneg f (fun _ _ _ =>
        mul_nonneg (by positivity) (abs_nonneg _)))
    have q := mem_Ico.mp m
    exact source_le (congrArg (· + 1) (shell_kk q.1 q.2))
  refine v.trans ((mul_le_mul_of_nonneg_left p (by positivity)).trans_eq ?_)
  rw [pow_succ]
  unfold k
  field_simp
  ring

lemma source_budget (c : AdjacentBound C) (l : 1 ≤ L) (n : ℕ) :
    (∑ y ∈ range (3^(L+n)), ‖newTrit 0 y‖) + 2*allowance C (L+n) ≤
      (∑ y ∈ range (3^L), ‖newTrit 0 y‖) + 2*allowance C L := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [← Nat.add_assoc,← sum_range_add_sum_Ico _
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ (L+n)))]
    linarith only [ih,source_shell c (L+n),allowance_drop c (by omega : 1 ≤ L+n)]

theorem source_tail (c : AdjacentBound C) (l : 1 ≤ L) :
    variation 0 ≤ (∑ y ∈ range (3^L), ‖newTrit 0 y‖) + 2*allowance C L := by
  have a : Tendsto (fun n : ℕ => L+n) atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    filter_upwards [eventually_ge_atTop t] with n v
    omega
  have u : Tendsto (fun n : ℕ => 3^(L+n)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 3)).comp a
  refine le_of_tendsto' (newTrit_first.norm.hasSum.tendsto_sum_nat.comp u) fun n => ?_
  have h := c.1
  exact (le_add_of_nonneg_right (by unfold allowance;positivity)).trans (source_budget c l n)

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

variable {S : Finset ℕ} {a₃ ξ : ℝ} {φ : ℝ → ℝ}

variable {C : ℝ}

/-!
## A quantitative replacement for eventual entry in the window

The estimate applies to every source, including bounded paths.
A source which is still too far out must have received a large
discount. We only need the weight after multiplying by position.
-/

lemma late_factor (x n : ℕ) :
    (discount x n * position (turn^[n] x))^3 * ((turn^[n] x:ℝ)+1)^5 ≤
      (27:ℝ)^n * ((x:ℝ)+1)^5 := by
  let t := duration x n
  let b := discount x n * position (turn^[n] x)
  have f : (2:ℝ)^t * b ≤ 3^n := by
    unfold b t
    rw [← mul_assoc,phase_identity]
    exact mul_le_of_le_one_right (by positivity) (position_le _)
  have u : 0 ≤ b := mul_nonneg (discount_pos ..).le (position_nn _)
  have v := shortcut_speed x t
  unfold t at v
  rw [steps_at_return] at v
  have g : (((3:ℝ)/2)^t)^5 ≤ ((2:ℝ)^t)^3 := by
    rw [← pow_mul,← pow_mul,mul_comm t,mul_comm t,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have s : b^3 * (((3:ℝ)/2)^t)^5 ≤ 27^n := by
    refine (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ b^3)).trans ?_
    rw [mul_comm,← mul_pow]
    refine (pow_le_pow_left₀ (by positivity) f 3).trans_eq ?_
    rw [← pow_mul,mul_comm n,pow_mul];norm_num
  have z : ((turn^[n] x:ℝ)+1)^5 ≤ (((3:ℝ)/2)^t)^5*((x:ℝ)+1)^5 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) v 5
  refine (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ b^3)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right s (by positivity)

lemma outside_power (a : 2^n ≤ turn^[n] x) :
    (discount x n * position (turn^[n] x))^3 ≤ (27/32:ℝ)^n * ((x:ℝ)+1)^5 := by
  have e : (2:ℝ)^n ≤ (turn^[n] x:ℝ)+1 := by exact_mod_cast (show 2^n ≤ turn^[n] x+1 by omega)
  have g : (32:ℝ)^n ≤ ((turn^[n] x:ℝ)+1)^5 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) e 5)
    rw [← pow_mul,mul_comm n,pow_mul];norm_num
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left g
    (pow_nonneg (mul_nonneg (discount_pos ..).le (position_nn _)) _)).trans (late_factor x n)

theorem outside_decay (a : 2^n ≤ turn^[n] x) (q : x < 3^L) (z : 64*L ≤ n) :
    discount x n * position (turn^[n] x) ≤ (1/2:ℝ)^L := by
  have f : (27/32:ℝ)^n ≤ ((27/32:ℝ)^64)^L := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) z
  have g : ((x:ℝ)+1)^5 ≤ ((3:ℝ)^5)^L := by
    rw [← pow_mul,mul_comm 5,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast q) 5
  have u := (outside_power a).trans (mul_le_mul f g (by positivity) (by positivity))
  rw [← mul_pow] at u
  have t := u.trans (pow_le_pow_left₀ (by positivity)
    (show (27/32:ℝ)^64*3^5 ≤ (1/2)^3 by norm_num) L)
  rw [← pow_mul,mul_comm 3 L,pow_mul] at t
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) t

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

variable {S : Finset ℕ} {a₃ ξ : ℝ} {φ : ℝ → ℝ}

variable {C : ℝ}

/-!
## Two explicit bounds in the same initial variation
-/

lemma pay_tail (c : AdjacentBound C) (l : 1 ≤ L) (s : Summable F)
    (e : ∀ x, F x ≤ ‖newTrit 0 x‖) :
    (∑' x, F x) ≤ (∑ x ∈ range (3^L), F x) + 2*allowance C L := by
  have t := (newTrit_first.norm.sub s).sum_le_tsum (range (3^L))
    (fun x _ => sub_nonneg.mpr (e x))
  rw [newTrit_first.norm.tsum_sub s,sum_sub_distrib] at t
  have v := source_tail c l
  unfold variation at v
  linarith only [t,v]

lemma early_edge (q : x < 3^L) (z : 64*L ≤ n) :
    afterCost (pastEdge n) 0 n x ≤ (1/2:ℝ)^L * ‖newTrit 0 x‖ := by
  unfold afterCost pastEdge
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  split
  · rw [mul_zero];positivity
  next v => exact outside_decay (le_of_not_gt v) q z

theorem edge_estimate (c : AdjacentBound C) (l : 1 ≤ L) (z : 64*L ≤ n) :
    beyond n ≤ (1/2:ℝ)^L * variation 0 + 2*allowance C L := by
  have e := weight_trit (edge_nn n) (edge_le n) 0 n
  rw [zero_add] at e
  have f := pay_tail c l (after_series (edge_nn n) (edge_le n) 0 n)
    (fun x => (le_abs_self _).trans (edge_charge n x))
  refine (e.trans f).trans (add_le_add_left ?_ _)
  refine (sum_le_sum (s:=range (3^L)) (fun _ m => early_edge (mem_range.mp m) z)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (newTrit_first.norm.sum_le_tsum _ (fun _ _ => norm_nonneg _))
    (by positivity)

theorem initialCap_estimate (c : AdjacentBound C) (l : 1 ≤ L) (p : 0 ≤ w) :
    initialCap w ≤ (3:ℝ)^L * Real.sqrt (w*variation 0) + 2*allowance C L := by
  have f := pay_tail c l (sqrtCap_sum w newTrit_first.norm fun _ => norm_nonneg _)
    (fun _ => sqrtCap_le ..)
  refine f.trans (add_le_add_left ?_ _)
  have e (x : ℕ) : sqrtCap w ‖newTrit 0 x‖ ≤ Real.sqrt (w*variation 0) := by
    refine (min_le_right ..).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ p))
    exact newTrit_first.norm.le_tsum x fun _ _ => norm_nonneg _
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using
    sum_le_sum (s:=range (3^L)) (fun i _ => e i)

end CollatzConjecture.Ceiling.PhaseHistogram

namespace CollatzConjecture.Ceiling.PhaseHistogram
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace TritBandScreen PhaseVariation
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ} {c : ℝ}

variable {F G : ℕ → ℝ} {a₁ a₂ q r₁ r₂ ρ δ ε : ℝ} {d L₁ L₂ : ℕ}

variable {U : ℕ → ℕ} {u₁ u₂ w A B au av t₁ t₂ : ℝ} {M₁ M₂ J : ℕ}

variable {S : Finset ℕ} {a₃ ξ : ℝ} {φ : ℝ → ℝ}

variable {C : ℝ}

/-!
## A single finite allowance for all window errors
-/

noncomputable def edgeBill (C : ℝ) (i : ℕ) :=
  2*variation 0*(1/2:ℝ)^i + 8*C/(i+1:ℝ)

lemma edgeBill_nn (c : AdjacentBound C) (i : ℕ) : 0 ≤ edgeBill C i := by
  have := variation_nonneg 0
  have := c.1
  unfold edgeBill
  positivity

lemma fifth_drop (p : 0 < C) (l : 1 ≤ i) :
    2*allowance C i ≤ 8*C/(i+1:ℝ)-8*C/(i+2:ℝ) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  unfold allowance
  push_cast
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma shell_edge (c : AdjacentBound C) (u : 64*i ≤ n) :
    beyond n ≤ edgeBill C i - edgeBill C (i+1) := by
  unfold edgeBill
  rw [pow_succ,Nat.cast_succ]
  rcases Nat.eq_zero_or_pos i with rfl|v
  · norm_num
    linarith only [c.1,phase_split n,phase_bound n,finite_nn n]
  have z : ((i:ℝ)+1+1) = i+2 := by ring
  rw [z]
  linarith only [edge_estimate c v u, fifth_drop c.1 v]

lemma edge_blocks (c : AdjacentBound C) (n i : ℕ) :
    (∑ j ∈ range (64*i), beyond (n+j)) ≤ 64*(edgeBill C 0-edgeBill C i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,sum_range_add]
    have a : ∑ j ∈ range 64, beyond (n+(64*i+j)) ≤ 64*(edgeBill C i-edgeBill C (i+1)) := by
      simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] using
        sum_le_sum (s:=range 64) (fun j _ => shell_edge c (show 64*i ≤ n+(64*i+j) by omega))
    linarith only [ih,a]

theorem total_edge_error (c : AdjacentBound C) (n L : ℕ) :
    (∑ i ∈ range L, beyond (n+i)) ≤ 64*(2*variation 0 + 8*C) := by
  have e : range L ⊆ range (64*L) := range_mono (by omega)
  refine (sum_le_sum_of_subset_of_nonneg e (fun _ _ _ => beyond_nn _)).trans ?_
  refine (edge_blocks c n L).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (sub_le_self _ (edgeBill_nn c L)).trans_eq (by simp [edgeBill])

theorem sum_edge_errors : Summable beyond := by
  obtain ⟨C,c⟩ := some_bound
  apply summable_of_sum_range_le beyond_nn (c:=64*(2*variation 0 + 8*C))
  intro L
  simpa only [zero_add] using total_edge_error c 0 L

theorem finite_histogram (c : AdjacentBound C) (a : 0 < A) (d : 0 < δ)
    (q : 1 < (3:ℝ)^k/2^m) (r : 3*δ ≤ ((3:ℝ)^k/2^m-1)*A)
    (u : ((3:ℝ)^k/2^m-1)*A ≤ 6*δ)
    (v : (S.card:ℝ)*δ ≤ w) (n L : ℕ) :
    δ*binCount A δ S n L ≤
      k*(w+4*initialCap w+variation 0) + L*(δ*(24*initialCap w/A)) +
        64*(2*variation 0+8*C) := by
  have f : 0 ≤ w := (by positivity : 0 ≤ (S.card:ℝ)*δ).trans v
  exact (bin_budget d.le f v q r n L).trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (bin_scale_bound a u) (Nat.cast_nonneg _))) (total_edge_error c n L))

end CollatzConjecture.Ceiling.PhaseHistogram
