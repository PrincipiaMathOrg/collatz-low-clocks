import Collatz.Community.Ledger.TritRawMoments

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
# Exactly two prescribed tables per index

Use the raw sum of TritRawMoments
    Z(k,m)=sum_{y odd, 0<y<3^k} h_k(y) exp(2 pi i m log_2 y) / y.
Call n quiet at tolerance eps if
    |Z(n^2+n,m)-Z(n^2,m)| <= n eps   for every 1<=m<=n^2.

* sweep_tests. All orbits are bounded iff for every positive eps
  the quiet indices have divergent reciprocal sum. Equivalently
  for every positive eps all sufficiently large n are quiet.
* sweep_exception. Under escape the quiet indices at tolerance
  netLimit/16 have finite reciprocal sum.
* stride_peak_test. Both tests also work for the clipped table.
* stride_change. For the current phases with limiting signed
  weights, the variation costs at most 2 pi m/log 2 times the
  loss of one decreasing quantity. This pays for all disjoint
  windows, including those starting at n^2 of length n.
* sweep_shell. The elementary shell correction in TritRawMoments
  has o(1) error uniformly for frequencies at most the table depth.

Neither the required divergence of the reciprocal sum nor the
exclusion of a cycle is proved. No unknown threshold for the
starting depth appears inside either test. This uses the community
trit distribution, trit oscillation and discounted odd transport.
-/

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def strideAt (k x : ℕ) := rowPath x (k-kk x)

lemma stride_pos (k x : ℕ) : 0 < strideAt k x := (odd_discount_range ..).1

lemma stride_decreases (x : ℕ) : Antitone (fun k => strideAt k x) := by
  have a : Antitone (rowPath x) := by
    refine antitone_nat_of_succ_le fun i => ?_
    rw [rowPath,rowPath,oddDiscount,prod_range_succ]
    exact mul_le_of_le_one_right (odd_discount_range ..).1.le (factor_le _)
  exact fun _ _ g => a (Nat.sub_le_sub_right g _)

lemma stride_kept (k x : ℕ) : kept x ≤ strideAt k x := by
  obtain ⟨t,_,_,e⟩ := chronological_odd x (k-kk x)
  exact (retained_product x t).trans_eq e

noncomputable def strideCharge (k x : ℕ) := strideAt k x * ‖newTrit 0 x‖
noncomputable def strideCost (k : ℕ) := ∑' x, strideCharge k x

lemma stride_charge_sum (k : ℕ) : Summable (strideCharge k) :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg (stride_pos k x).le (norm_nonneg _))
    (fun _ => mul_le_of_le_one_left (norm_nonneg _) (odd_discount_range ..).2)
    newTrit_first.norm

lemma stride_cost : Antitone strideCost := by
  intro i j h
  exact Summable.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_right
    (stride_decreases x h) (norm_nonneg _)) (stride_charge_sum j) (stride_charge_sum i)

lemma stride_limit : Tendsto strideCost atTop (𝓝 (∑' x, ‖keptTrit x‖)) := by
  unfold strideCost
  refine tendsto_tsum_of_dominated_convergence newTrit_first.norm (fun x => ?_)
    (Eventually.of_forall fun k x => ?_)
  · rw [keptTrit,norm_mul,Real.norm_eq_abs,abs_of_nonneg (kept_range x).1]
    exact ((weight_path_limit x).comp (foil_age _)).mul_const _
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ strideCharge k x from
    mul_nonneg (stride_pos k x).le (norm_nonneg _))]
  exact mul_le_of_le_one_left (norm_nonneg _) (odd_discount_range ..).2

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def strideRate : ℝ := 2*Real.pi/Real.log 2

lemma stride_rate_pos : 0 < strideRate :=
  div_pos (by positivity) (Real.log_pos (by norm_num))

lemma stride_chord (m : ℕ) (u : 1 ≤ a₁) :
    ‖(prism a₁:ℂ)^m - 1‖ ≤ strideRate * m * (a₁ - 1) := by
  have g : Circle.exp (strideRate*m*Real.log a₁) = prism a₁^m := by
    rw [prism,← Circle.exp_natCast_mul,strideRate]
    congr 1
    ring
  have a := prism_chord (strideRate*m*Real.log a₁)
  have f := stride_rate_pos
  rw [g,Circle.coe_pow,abs_of_nonneg
    (mul_nonneg (by positivity) (Real.log_nonneg u))] at a
  exact a.trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (zero_lt_one.trans_le u)) (by positivity))

lemma stride_diff (m : ℕ) (z : Circle) (u : 0 < a₂) (r : a₂ ≤ a₁) :
    a₂ * ‖((z / prism a₂:Circle):ℂ)^m - ((z / prism a₁:Circle):ℂ)^m‖ ≤
      strideRate * m * (a₁ - a₂) := by
  have e : z / prism a₂ = z / prism a₁ * prism (a₁/a₂) := by
    have g : prism (a₁/a₂) * prism a₂ = prism a₁ := by
      rw [← prism_mul (div_pos (u.trans_le r) u) u,div_mul_cancel₀ _ u.ne']
    rw [div_eq_iff_eq_mul,mul_assoc,g,div_mul_cancel]
  rw [e,Circle.coe_mul,mul_pow,← mul_sub_one,norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]
  refine (mul_le_mul_of_nonneg_left (stride_chord m ((le_div_iff₀ u).mpr
    (by simpa only [one_mul] using r))) u.le).trans_eq ?_
  field_simp

noncomputable def strideHere (k x : ℕ) : Circle :=
  (prism x / prism 3 ^ kk x) / prism (strideAt k x)

lemma stride_here (u : 0 < x) (v : kk x ≤ k) :
    strideHere k x = prismHere k (foilFront k x) := by
  rw [prism_place u v,strideHere,strideAt,div_div]

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def stridePoint (k m x : ℕ) :=
  (keptTrit x:ℂ) * (strideHere k x:ℂ)^m

noncomputable def strideValue (k m : ℕ) :=
  ∑' x, stridePoint k m x

lemma stride_point_sum (k m : ℕ) : Summable (stridePoint k m) := by
  refine Summable.of_norm_bounded keptTrit_summable.norm fun x => ?_
  rw [stridePoint,norm_mul,Complex.norm_real,norm_pow,Circle.norm_coe,one_pow,mul_one]

lemma stride_point_diff (m x : ℕ) (u : k ≤ j) :
    ‖stridePoint j m x - stridePoint k m x‖ ≤
      strideRate * m * (strideCharge k x - strideCharge j x) := by
  have t := stride_diff m (prism x / prism 3 ^ kk x) (stride_pos j x) (stride_decreases x u)
  rw [stridePoint,stridePoint,← mul_sub,norm_mul,Complex.norm_real,
    keptTrit,norm_mul,Real.norm_eq_abs,abs_of_nonneg (kept_range x).1]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (stride_kept j x) (norm_nonneg _)) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right t (norm_nonneg (newTrit 0 x))).trans_eq
    (by unfold strideCharge;ring)

/-- The total variation over a window costs at most the frequency
times the loss of a single decreasing real sequence. -/
theorem stride_change (m : ℕ) (u : k ≤ j) :
    ‖strideValue j m - strideValue k m‖ ≤ strideRate * m * (strideCost k - strideCost j) := by
  rw [strideValue,strideValue,← (stride_point_sum j m).tsum_sub (stride_point_sum k m),
    strideCost,strideCost,← (stride_charge_sum k).tsum_sub (stride_charge_sum j),
    ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm ((stride_point_sum j m).sub (stride_point_sum k m)).norm).trans
    (Summable.tsum_le_tsum (fun x => stride_point_diff m x u)
      ((stride_point_sum j m).sub (stride_point_sum k m)).norm
      (((stride_charge_sum k).sub (stride_charge_sum j)).mul_left _))

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def strideErr (k : ℕ) := ∑' x, ‖swellEdge k x - keptTrit x‖

lemma stride_err_sum (k : ℕ) : Summable (fun x => ‖swellEdge k x - keptTrit x‖) :=
  ((Summable.of_norm_bounded newTrit_first.norm (swell_edge_bound k)).sub
    keptTrit_summable).norm

theorem stride_err_limit : Tendsto strideErr atTop (𝓝 0) := by
  have t : Tendsto (fun k => ∑' x, ‖swellEdge k x - keptTrit x‖)
      atTop (𝓝 (∑' _x : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (newTrit_first.norm.add keptTrit_summable.norm)
      (fun x => ?_) (Eventually.of_forall fun k x => ?_)
    · simpa only [sub_self,norm_zero] using ((foil_edge x).sub_const (keptTrit x)).norm
    rw [norm_norm]
    exact (norm_sub_le ..).trans (add_le_add (swell_edge_bound k x) le_rfl)
  rw [tsum_zero] at t
  exact t

lemma stride_price (k m x : ℕ) :
    ‖prismTerm k m x - stridePoint k m x‖ = ‖swellEdge k x - keptTrit x‖ := by
  by_cases q : swellEdge k x = 0
  · rw [prismTerm,stridePoint,q,Complex.ofReal_zero,zero_mul,zero_sub,zero_sub,norm_neg,
      norm_neg,norm_mul,Complex.norm_real,norm_pow,Circle.norm_coe,one_pow,mul_one]
  have u : 0 < x := by
    by_contra! h
    exact q (by simp [swellEdge,newTrit_off (show ¬High x from
      fun t => (high_pos t).not_ge h)])
  have v : kk x ≤ k := by
    by_contra n
    exact q (ite_eq_right n)
  rw [prismTerm,stridePoint,stride_here u v,← sub_mul,norm_mul,← Complex.ofReal_sub,
    Complex.norm_real,norm_pow,Circle.norm_coe,one_pow,mul_one]

lemma stride_approx (k m : ℕ) :
    ‖prismTest k m / ((prism 3:ℂ)^k)^m - strideValue k m‖ ≤ strideErr k := by
  have h := Summable.of_norm_bounded newTrit_first.norm (prism_term_bound k m)
  rw [prism_demodulate,strideValue,← h.tsum_sub (stride_point_sum k m)]
  exact (norm_tsum_le_tsum_norm (h.sub (stride_point_sum k m)).norm).trans_eq
    (tsum_congr (stride_price k m))

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- The multiplier also works at every finite table. No use of a
rate of convergence of any one phase is needed. -/
theorem stride_multiples (u : 0 < C) :
    ∃ D : ℕ, 0 < D ∧ ∀ k q : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ D ∧
      dist (strideValue k (q*d)) (netLimit:ℂ) < C := by
  by_contra v
  push Not at v
  choose k q h using fun i : ℕ => v (i+1) (Nat.succ_pos i)
  let F : ℕ → ℕ → Circle := fun n x => strideHere (k n) x ^ q n
  obtain ⟨z,f,b,p⟩ := CompactSpace.tendsto_subseq F
  obtain ⟨d,l,t⟩ := prism_one_multiple z u
  have w : Tendsto (fun n x => F (f n) x ^ d) atTop (𝓝 (fun x => z x ^ d)) :=
    tendsto_pi_nhds.mpr fun x => (tendsto_pi_nhds.mp p x).pow d
  have e := (prism_value_limit w).dist (tendsto_const_nhds (x:=(netLimit:ℂ)))
  obtain ⟨n,g,a⟩ := ((eventually_ge_atTop d).and (e.eventually (gt_mem_nhds t))).exists
  have r : d ≤ f n+1 := (g.trans (b.le_apply (x:=n))).trans (Nat.le_succ _)
  apply (h (f n) d l r).not_gt
  simpa only [prismValue,strideValue,stridePoint,F,Circle.coe_pow,pow_mul] using a


lemma stride_frequency (p : ¬Bounded x) :
    ∃ B : ℕ, 0 < B ∧ ∀ k t : ℕ, 0 < t → ∃ m : ℕ, 0 < m ∧ m ≤ B*t ∧
      (t:ℝ)/2 ≤ ‖prismArc m t‖ ∧ netLimit/2 < ‖strideValue k m‖ := by
  obtain ⟨D,u,h⟩ := stride_multiples (half_pos (net_pos p))
  refine ⟨16*D*D,by positivity,fun k t v => ?_⟩
  obtain ⟨q,a,b,g⟩ := prism_close u v
  obtain ⟨d,l,r,j⟩ := h k q
  refine ⟨q*d,by positivity,(Nat.mul_le_mul b r).trans_eq (by ring),prism_arc_size ?_,?_⟩
  · intro i e
    rw [Nat.mul_assoc]
    exact g _ (Nat.mul_le_mul r e.le)
  have z := norm_sub_norm_le (netLimit:ℂ) (strideValue k (q*d))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (net_pos p),← dist_eq_norm,dist_comm] at z
  linarith

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma stride_normal (m k i t : ℕ) (u : i ≤ t) (v : strideErr (k+i) ≤ C) :
    ‖prismTest (k+i) m / ((prism 3:ℂ)^(k+i))^m - strideValue k m‖ ≤
      C + strideRate*m*(strideCost k-strideCost (k+t)) := by
  have e := dist_triangle (prismTest (k+i) m / ((prism 3:ℂ)^(k+i))^m)
    (strideValue (k+i) m) (strideValue k m)
  simp only [dist_eq_norm] at e
  have := stride_rate_pos
  exact e.trans (add_le_add ((stride_approx _ _).trans v) ((stride_change m
    (Nat.le_add_right k i)).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (stride_cost (Nat.add_le_add_left u k)) _) (by positivity))))

theorem stride_window (m k t : ℕ) (v : ∀ i < t, strideErr (k+i) ≤ C) :
    |‖prismTable (k+t) m - prismTable k m‖ - ‖prismArc m t‖ * ‖strideValue k m‖| ≤
      t * (C + strideRate*m*(strideCost k-strideCost (k+t))) := by
  have w := abs_norm_sub_norm_le ((prismTable (k+t) m - prismTable k m) / ((prism 3:ℂ)^k)^m)
    (prismArc m t * strideValue k m)
  rw [norm_div,norm_pow,norm_pow,Circle.norm_coe,one_pow,one_pow,div_one,norm_mul,prism_finite,
    prismArc,sum_mul,← sum_sub_distrib] at w
  refine w.trans ((norm_sum_le ..).trans ?_)
  refine le_trans (b:=∑ _i ∈ range t, (C + strideRate*m*(strideCost k-strideCost (k+t))))
    (sum_le_sum fun i e => ?_) (by rw [sum_const,card_range,nsmul_eq_mul])
  rw [← mul_sub,norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]
  exact stride_normal _ _ _ _ (mem_range.mp e).le (v i (mem_range.mp e))

theorem stride_large (p : ¬Bounded x) :
    ∃ B : ℕ, 0 < B ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop, ∀ t : ℕ, 0 < t →
      (t:ℝ)*(strideCost k - strideCost (k+t)) ≤ η →
      ∃ m : ℕ, 0 < m ∧ m ≤ B*t ∧ t*(netLimit/8) <
        ‖prismTable (k+t) m - prismTable k m‖ := by
  obtain ⟨B,h,g⟩ := stride_frequency p
  have a := net_pos p
  have d := stride_rate_pos
  refine ⟨B,h,netLimit/16/(strideRate*B),by positivity,?_⟩
  obtain ⟨K,s⟩ := eventually_atTop.mp (stride_err_limit.eventually
    (gt_mem_nhds (show 0 < netLimit/16 by positivity)))
  filter_upwards [eventually_ge_atTop K] with k u t r y
  obtain ⟨m,l,e,v,b⟩ := g k t r
  refine ⟨m,l,e,?_⟩
  have z := (abs_le.mp (stride_window m k t (fun i _ =>
    (s _ (u.trans (Nat.le_add_right k i))).le))).1
  have f : (m:ℝ) ≤ B*(t:ℝ) := by exact_mod_cast e
  have w : strideRate*m*(strideCost k-strideCost (k+t)) ≤ netLimit/16 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f d.le)
      (sub_nonneg.mpr (stride_cost (Nat.le_add_right k t)))).trans ?_
    have q := (le_div_iff₀ (by positivity : 0 < strideRate*B)).mp y
    linarith only [q]
  have i := (mul_lt_mul_of_pos_left b (by positivity : 0 < (t:ℝ)/2)).trans_le
    (mul_le_mul_of_nonneg_right v (norm_nonneg _))
  linarith only [i,z,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg t)]

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def strideLoss (n : ℕ) :=
  strideCost (n^2) - strideCost (n^2+n)

lemma stride_loss_nonneg (n : ℕ) : 0 ≤ strideLoss n :=
  sub_nonneg.mpr (stride_cost (Nat.le_add_right ..))

lemma stride_loss_sum : Summable strideLoss := by
  refine summable_of_sum_range_le (c:=strideCost 0) stride_loss_nonneg fun N => ?_
  refine le_trans (b:=∑ n ∈ range N, (strideCost (n^2) - strideCost ((n+1)^2)))
    (sum_le_sum (fun n _ => sub_le_sub_left (stride_cost (by nlinarith : n^2+n ≤ (n+1)^2)) _)) ?_
  have e := sum_range_sub (fun n => strideCost (n^2)) N
  rw [sum_sub_distrib] at e
  have a : 0 ≤ strideCost (N^2) := tsum_nonneg fun x =>
    mul_nonneg (stride_pos _ _).le (norm_nonneg _)
  rw [sum_sub_distrib]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0)] at e
  linarith

def strideLow (Z : ℕ → ℕ → ℂ) (ε : ℝ) (n : ℕ) :=
  ∀ m : ℕ, 0 < m → m ≤ n^2 → ‖Z (n^2+n) m - Z (n^2) m‖ ≤ n*ε

noncomputable def strideQuiet (Z : ℕ → ℕ → ℂ) (ε : ℝ) (n : ℕ) :=
  if strideLow Z ε n then (1:ℝ)/n else 0

/-- Under escape, the sum of reciprocals of all quiet indices is finite.
Both depths and the range of frequencies are fixed in advance. -/
theorem stride_rare (p : ¬Bounded x) :
    Summable (strideQuiet prismTable (netLimit/8)) := by
  obtain ⟨B,h,η,e,b⟩ := stride_large p
  obtain ⟨K,v⟩ := eventually_atTop.mp b
  refine Summable.of_norm_bounded_eventually_nat (stride_loss_sum.div_const η) ?_
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop K] with n u j
  have f := h.trans_le u
  rw [strideQuiet]
  split
  · rename_i g
    have d : 0 < (n:ℝ) := by positivity
    rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_le_div_iff₀ d e,one_mul,mul_comm]
    by_contra! r
    obtain ⟨m,l,y,z⟩ := v _ (j.trans (by nlinarith : n ≤ n^2)) n f r.le
    exact z.not_ge (g m l (y.trans (by rw [sq];exact Nat.mul_le_mul_right _ u)))
  rw [norm_zero]
  exact div_nonneg (stride_loss_nonneg _) e.le

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma stride_all_zero (q : NoDivergentOrbit) (k m : ℕ) : strideValue k m = 0 := by
  have b (x : ℕ) : Bounded x := by
    by_contra v
    exact v (q x (escaping_pos v))
  simp [strideValue,stridePoint,fun x => foil_zero (b x)]

lemma stride_calm (q : NoDivergentOrbit) (e : 0 < C) :
    ∀ᶠ k in atTop, ∀ t m : ℕ, ‖prismTable (k+t) m - prismTable k m‖ ≤ t*C := by
  obtain ⟨K,s⟩ := eventually_atTop.mp (stride_err_limit.eventually (gt_mem_nhds e))
  filter_upwards [eventually_ge_atTop K] with k u t m
  have g := sum_range_sub (fun i => prismTable (k+i) m) t
  rw [Nat.add_zero] at g
  rw [← g]
  refine le_trans (norm_sum_le ..) (le_trans (b:=∑ _i ∈ range t, C) (sum_le_sum
    fun i _ => ?_) (by rw [sum_const,card_range,nsmul_eq_mul]))
  have h := stride_approx (k+i) m
  rw [stride_all_zero q,sub_zero,norm_div,norm_pow,norm_pow,Circle.norm_coe,one_pow,
    one_pow,div_one] at h
  rw [← Nat.add_assoc,prism_change]
  exact h.trans (s _ (u.trans (Nat.le_add_right k i))).le

def strideTest (Z : ℕ → ℕ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ¬Summable (strideQuiet Z ε)

def strideSmall (Z : ℕ → ℕ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, strideLow Z ε n

theorem stride_test_of_small {Z : ℕ → ℕ → ℂ} (h : strideSmall Z) : strideTest Z := by
  intro ε e g
  apply Real.not_summable_one_div_natCast
  apply g.congr_atTop
  filter_upwards [h ε e] with n q
  exact ite_eq_left q

theorem stride_test : NoDivergentOrbit ↔ strideTest prismTable := by
  constructor
  · intro p
    apply stride_test_of_small
    intro ε e
    obtain ⟨K,f⟩ := eventually_atTop.mp (stride_calm p e)
    filter_upwards [eventually_ge_atTop K] with n v m _ _
    exact f _ (v.trans (by nlinarith : n ≤ n^2)) n m
  intro h x _
  by_contra v
  exact h _ (by have := net_pos v;positivity) (stride_rare v)

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def strideSpan (Z : ℕ → ℕ → ℂ) (n m : ℕ) :=
  Z (n^2+n) m - Z (n^2) m

def strideNear (Z : ℕ → ℕ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m : ℕ, 0 < m → m ≤ n^2 →
    ‖strideSpan Z n m - strideSpan prismTable n m‖ ≤ n*ε

variable {Z : ℕ → ℕ → ℂ}

lemma stride_quiet (g : strideNear Z) (p : NoDivergentOrbit) : strideSmall Z := by
  intro ε e
  obtain ⟨K,f⟩ := eventually_atTop.mp (stride_calm p (half_pos e))
  filter_upwards [eventually_ge_atTop K,g _ (half_pos e)] with n v h m a b
  have t := (norm_sub_norm_le (strideSpan Z n m) (strideSpan prismTable n m)).trans (h m a b)
  unfold strideSpan at t
  linarith only [t,f _ (v.trans (by nlinarith : n ≤ n^2)) n m]

theorem stride_loud (g : strideNear Z) (p : ¬Bounded x) :
    Summable (strideQuiet Z (netLimit/16)) := by
  have d := net_pos p
  refine Summable.of_norm_bounded_eventually_nat (stride_rare p) ?_
  filter_upwards [g (netLimit/16) (by positivity)] with n h
  rw [strideQuiet,strideQuiet]
  split
  · rename_i v
    have r : strideLow prismTable (netLimit/8) n := by
      intro m a b
      have t := norm_sub_norm_le (strideSpan prismTable n m) (strideSpan Z n m)
      rw [norm_sub_rev (strideSpan prismTable n m)] at t
      have e := t.trans (h m a b)
      unfold strideSpan at e
      linarith only [e,v m a b]
    rw [ite_eq_left r,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [norm_zero]
  split <;> positivity

theorem stride_tests (g : strideNear Z) :
    (NoDivergentOrbit ↔ strideTest Z) ∧ (NoDivergentOrbit ↔ strideSmall Z) := by
  have v : strideTest Z → NoDivergentOrbit := by
    intro w x _
    by_contra q
    have e := net_pos q
    exact w (netLimit/16) (by positivity) (stride_loud g q)
  exact ⟨⟨fun p => stride_test_of_small (stride_quiet g p),v⟩,
    ⟨stride_quiet g,fun p => v (stride_test_of_small p)⟩⟩

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma stride_constant (u : 0 < C) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B ≤ (n:ℝ)*C := by
  obtain ⟨K,h⟩ := exists_nat_gt (B/C)
  filter_upwards [eventually_ge_atTop K] with n v
  exact (div_le_iff₀ u).mp (h.le.trans (Nat.cast_le.mpr v))

lemma stride_peak_bound (p : DepthBound C) (u : 0 < k) (m : ℕ) :
    ‖prismPeak k m - prismTable k m‖ ≤ ∑' y, swellBill swellCut y := by
  rw [prism_peak_identity m u]
  have h (y : ℕ) : ‖(swellAt swellCut k y:ℂ) * (prism y:ℂ)^m‖ ≤ swellBill swellCut y := by
    rw [norm_mul,Complex.norm_real,norm_pow,Circle.norm_coe,one_pow,mul_one]
    exact swell_error p swell_admissible u y
  have v := swell_bill_sum p swell_admissible
  have e := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h v
  exact (norm_tsum_le_tsum_norm e).trans (e.tsum_le_tsum h v)

theorem stride_peak : strideNear prismPeak := by
  obtain ⟨C,p⟩ : ∃ C, DepthBound C := h_osc
  let L := ∑' y, swellBill swellCut y
  intro ε e
  filter_upwards [eventually_gt_atTop 0,stride_constant e (L+L)] with n r h m _ _
  rw [strideSpan,strideSpan,sub_sub_sub_comm]
  exact (norm_sub_le ..).trans ((add_le_add (stride_peak_bound p (by positivity) _)
    (stride_peak_bound p (by positivity) _)).trans h)

theorem stride_peak_test :
    (NoDivergentOrbit ↔ strideTest prismPeak) ∧ (NoDivergentOrbit ↔ strideSmall prismPeak) :=
  stride_tests stride_peak

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def sweepShape (m : ℕ) (u : ℝ) : ℂ :=
  (prism u:ℂ)^m / (u:ℂ)

lemma sweep_deriv (m : ℕ) (u : 0 < a₁) :
    HasDerivAt (fun y : ℝ => (prism y:ℂ)^m) (sweepShape m a₁ * chordRate m) a₁ := by
  have e : (fun u : ℝ => (prism u:ℂ)^m) =
      fun u => Complex.exp ((Real.log u:ℂ) * chordRate m) := by
    funext u
    rw [prism,Circle.coe_exp,← Complex.exp_nat_mul,chordRate]
    push_cast
    congr 1
    ring
  have t := ((Real.hasDerivAt_log u.ne').ofReal_comp.mul_const (chordRate m)).cexp
  rw [sweepShape,show (prism a₁:ℂ)^m = Complex.exp ((Real.log a₁:ℂ) * chordRate m)
    from congrFun e a₁,e]
  simpa only [Complex.ofReal_inv,div_eq_mul_inv,mul_assoc] using t

lemma sweep_base (m : ℕ) (u : 0 < a₁) :
    HasDerivAt (chordBase m) (sweepShape m a₁/2) a₁ := by
  unfold chordBase
  by_cases e : m = 0
  · simpa only [ite_true,sweepShape,e,pow_zero,one_div,Complex.ofReal_inv] using
      ((Real.hasDerivAt_log u.ne').ofReal_comp.div_const (2:ℂ))
  have g : sweepShape m a₁ * chordRate m / (2*chordRate m) = sweepShape m a₁ / 2 := by
    have := chord_rate_ne (Nat.pos_of_ne_zero e)
    field_simp
  simpa only [ite_eq_right e,g] using (sweep_deriv m u).div_const (2*chordRate m)

lemma sweep_diff (m : ℕ) (u : 1 ≤ a₁) :
    ‖sweepShape m a₁ - 1‖ ≤ (strideRate*m+1)*(a₁-1) := by
  have g := zero_lt_one.trans_le u
  have e := stride_chord m u
  have h : ‖(prism a₁:ℂ)^m - (a₁:ℂ)‖ ≤ (strideRate*m+1)*(a₁-1) := by
    have f := dist_triangle ((prism a₁:ℂ)^m) 1 (a₁:ℂ)
    rw [dist_comm (1:ℂ) (a₁:ℂ),dist_eq_norm,dist_eq_norm,dist_eq_norm,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr u)] at f
    rw [Complex.ofReal_one] at f
    linarith
  rw [sweepShape,div_sub_one (Complex.ofReal_ne_zero.mpr g.ne'),norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos g]
  exact (div_le_self (norm_nonneg _) u).trans h

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma sweep_endpoint (m : ℕ) (u : 0 ≤ a₁) :
    ‖chordBase m (1+a₁) - chordBase m 1 - (a₁:ℂ)/2‖ ≤ (strideRate*m+1)*a₁*a₁ := by
  let f (z : ℝ) := chordBase m z - (z:ℂ)/2
  let d (z : ℝ) := sweepShape m z/2 - (1:ℂ)/2
  have v := stride_rate_pos
  have g : ∀ z ∈ Set.Icc 1 (1+a₁), HasDerivWithinAt f (d z) (Set.Icc 1 (1+a₁)) z := by
    intro z h
    have e : HasDerivAt (fun a : ℝ => (a:ℂ)/2) ((1:ℂ)/2) z := by
      simpa only [Complex.ofReal_one] using ((hasDerivAt_id' z).ofReal_comp.div_const (2:ℂ))
    exact ((sweep_base m (zero_lt_one.trans_le h.1)).sub e).hasDerivWithinAt
  have h : ∀ z ∈ Set.Icc 1 (1+a₁), ‖d z‖ ≤ (strideRate*m+1)*a₁ := by
    intro z q
    rw [show d z = (sweepShape m z - 1)/2 from (sub_div ..).symm,norm_div,
      show ‖(2:ℂ)‖ = 2 by norm_num]
    refine (div_le_self (norm_nonneg _) (by norm_num)).trans ((sweep_diff m q.1).trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith [q.2]) (by positivity)
  have w := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le g h (convex_Icc 1 (1+a₁))
    (show (1:ℝ) ∈ Set.Icc 1 (1+a₁) from ⟨le_rfl,by linarith⟩)
    (show 1+a₁ ∈ Set.Icc 1 (1+a₁) from ⟨by linarith,le_rfl⟩)
  rw [add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg u] at w
  have r : chordBase m (1+a₁) - chordBase m 1 - (a₁:ℂ)/2 = f (1+a₁) - f 1 := by
    unfold f
    push_cast
    ring
  rwa [r]

lemma sweep_span (m j : ℕ) (u : 0 < b) :
    ‖chordSpan m j b - (3:ℂ)^j‖ ≤
      (strideRate*m+1) * (4*((3:ℝ)^j)^2) / b := by
  have v := stride_rate_pos
  have g := sweep_endpoint m (by positivity : 0 ≤ 2*((3^j:ℕ):ℝ)/b)
  have t := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg b)
  rw [← Complex.norm_natCast,← norm_mul,Complex.norm_natCast] at t
  refine le_trans (le_of_eq ?_) (t.trans_eq ?_)
  · rw [chordSpan,chordRatio,mul_sub (b:ℂ) (_ - _)]
    congr 2
    push_cast
    have hb : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr u.ne'
    field_simp
  push_cast
  field_simp
  ring

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma sweep_calc (m j : ℕ) (u : 0 < b) :
    ‖chordCalc m j b - (3:ℂ)^j‖ ≤
      (strideRate*m+1) * (2*((3:ℝ)^j)^2) / b := by
  have v := stride_rate_pos
  have e := ((per_weight j).sum_binary 1 0).trans (h_sum j)
  simp only [pow_one,add_zero] at e
  have r : (∑ i ∈ range (3^j), (h j (2*i):ℂ)) = (3:ℂ)^j := by exact_mod_cast e
  rw [chordCalc,← r,← sum_sub_distrib]
  refine le_trans (norm_sum_le ..) ?_
  refine le_trans (b:=∑ i ∈ range (3^j), h j (2*i)*((strideRate*m+1)*(2*(3:ℝ)^j/b)))
    (sum_le_sum fun i a => ?_) ?_
  · rw [← mul_sub_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h_nonneg ..)]
    refine mul_le_mul_of_nonneg_left ((sweep_diff m (show 1 ≤ chordRatio i b from
      le_add_of_nonneg_right (by positivity))).trans ?_) (h_nonneg ..)
    rw [chordRatio,add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_range.mp a).le) (by positivity))
      (by positivity)) (by positivity)
  rw [← sum_mul,e]
  exact le_of_eq (by ring)

lemma sweep_cost (m : ℕ) (v : 3^j ∣ b) (u : 0 < b) :
    ‖chordCost m j b‖ ≤ (strideRate*m+1) * (6*((3:ℝ)^j)^2) / b / b := by
  have t := dist_triangle (chordCalc m j b) ((3:ℂ)^j) (chordSpan m j b)
  rw [dist_comm ((3:ℂ)^j) (chordSpan m j b)] at t
  simp only [dist_eq_norm] at t
  rw [chord_cost m v u,norm_mul,norm_div,norm_pow,Circle.norm_coe,one_pow,Complex.norm_natCast,
    div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right ((t.trans (add_le_add (sweep_calc m j u)
    (sweep_span m j u))).trans_eq (by ring)) (by positivity)

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma sweep_bound (u : j ≤ k) (v : m ≤ k) :
    ‖chordShell m j k - chordEdge m k‖ ≤ (strideRate*k+1) * (6*((3:ℝ)^j)^2) / 3^k := by
  have p := stride_rate_pos
  let L : ℝ := (strideRate*k+1) * (6*((3:ℝ)^j)^2)
  have f : 0 < L := by unfold L; positivity
  rw [chord_grid m u]
  refine le_trans (norm_sum_le ..) ?_
  refine le_trans (b:=∑ _a ∈ range (3^(k-j)), L/3^k/3^k) (sum_le_sum fun a _ => ?_) ?_
  · let b := 3^k+2*(a*3^j)
    have l : 3^k ≤ b := Nat.le_add_right ..
    have ub := lt_of_lt_of_le (by positivity : 0 < (3:ℕ)^k) l
    have r : 3^j ∣ b := dvd_add (pow_dvd_pow _ u) (dvd_mul_of_dvd_right (dvd_mul_left ..) _)
    have t : (3:ℝ)^k ≤ b := by exact_mod_cast l
    have h : (strideRate*m+1) * (6*((3:ℝ)^j)^2) ≤ L := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr v) p.le) le_rfl) (by positivity)
    exact (sweep_cost m r ub).trans (div_le_div₀ (by positivity)
      (div_le_div₀ f.le h (by positivity) t) (by positivity) t)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have z := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.sub_le k j)
  exact (mul_le_mul_of_nonneg_right z (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))

lemma sweep_limit (j : ℕ) :
    Tendsto (fun k : ℕ => (strideRate*k+1) * (6*((3:ℝ)^j)^2) / 3^k) atTop (𝓝 0) := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 3)
  have g := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 3)
  have e := ((t.const_mul strideRate).add g).mul_const (6*((3:ℝ)^j)^2)
  simp only [pow_one,pow_zero,mul_zero,zero_add,zero_mul] at e
  refine e.congr fun k => ?_
  ring

theorem sweep_shell (e : 0 < a₁) :
    ∀ᶠ k in atTop, ∀ m ≤ k, ‖chordShell m (k+1) k - chordEdge m k‖ ≤ a₁ := by
  obtain ⟨C,p⟩ : ∃ C, DepthBound C := h_osc
  have t : Tendsto (fun j : ℕ => 3 * (C / (j:ℝ)^6)) atTop (𝓝 0) := by
    have d : Tendsto (fun j : ℕ => C / (j:ℝ)^6) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp
        tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using d.const_mul 3
  obtain ⟨j,u,h⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds (half_pos e)))).exists
  filter_upwards [eventually_ge_atTop j,
    (sweep_limit j).eventually (gt_mem_nhds (half_pos e))] with k v g m r
  have f := dist_triangle (chordShell m (k+1) k) (chordShell m j k) (chordEdge m k)
  simp only [dist_eq_norm] at f
  exact f.trans ((add_le_add ((chord_shell_compare p m u v).trans h.le)
    ((sweep_bound v r).trans g.le)).trans_eq (add_halves a₁))

end CollatzConjecture.Ceiling.TritScheduledMoments

namespace CollatzConjecture.Ceiling.TritScheduledMoments
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport TritPhaseMoments TritCollision TritRawMoments
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

lemma sweep_adjust (m : ℕ) (u : 0 < k) :
    chordAdjust m (k+1) - chordAdjust m k = chordShell m (k+1) k - chordEdge m k := by
  rw [← chord_birth_step,← chord_birth m (Nat.succ_pos k),← chord_birth m u,
    chordEdge,chordAdjust,chordAdjust,chordTable,chordTable]
  ring

lemma sweep_table : strideNear chordTable := by
  intro ε e
  obtain ⟨K,f⟩ := eventually_atTop.mp (sweep_shell e)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop K] with n v u m _ r
  have t := sum_range_sub (fun i => chordAdjust m (n^2+i)) n
  rw [Nat.add_zero] at t
  rw [strideSpan,strideSpan,sub_sub_sub_comm,← chordAdjust,← chordAdjust,← t]
  refine le_trans (norm_sum_le ..) (le_trans (b:=∑ _i ∈ range n, ε)
    (sum_le_sum fun i _ => ?_) (by rw [sum_const,card_range,nsmul_eq_mul]))
  rw [← Nat.add_assoc,sweep_adjust _ (by positivity)]
  exact f _ (by nlinarith) m (by omega)

theorem sweep_raw : strideNear chordRaw := by
  intro ε e
  filter_upwards [sweep_table _ (half_pos e),stride_constant (half_pos e) 2] with n h c m u r
  have t := dist_triangle (strideSpan chordRaw n m) (strideSpan chordTable n m)
    (strideSpan prismTable n m)
  simp only [dist_eq_norm] at t
  have f : ‖strideSpan chordRaw n m - strideSpan chordTable n m‖ ≤ 2 := by
    rw [strideSpan,strideSpan,sub_sub_sub_comm]
    exact (norm_sub_le ..).trans ((add_le_add (chord_near _ u)
      (chord_near _ u)).trans_eq (by norm_num))
  linarith only [t,f,h m u r,c]

/-- At each index n use only raw rows at depths n² and n²+n, and
only positive frequencies at most n². A quiet set of indices with
divergent reciprocal sum, for each threshold, suffices. -/
theorem sweep_tests :
    (NoDivergentOrbit ↔ strideTest chordRaw) ∧ (NoDivergentOrbit ↔ strideSmall chordRaw) :=
  stride_tests sweep_raw

theorem sweep_exception (p : ¬Bounded x) :
    Summable (strideQuiet chordRaw (netLimit/16)) :=
  stride_loud sweep_raw p

end CollatzConjecture.Ceiling.TritScheduledMoments
