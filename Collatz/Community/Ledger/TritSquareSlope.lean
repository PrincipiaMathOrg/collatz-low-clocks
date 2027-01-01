import Collatz.Community.Ledger.TritPeakSlope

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
# Unaveraged growth of the capped square measures common escape

Write h_k for 3^k times the Syracuse probability at depth k. Use
    B(k) = sum_{y odd, 0<y<3^k} min(1,h_k(y)/y)^2.
OddTableSquare identified the Cesaro mean B(k)/k. Here we prove

* square_increment. B(k+1) - B(k) converges to raySquare.
* square_increment_rate. For the community two-path limit law,
  the result is between c^2 lambda^2 mu(Infinite) and lambda^2
  mu(Infinite) with c>0 absolute and lambda=log(4/3)/2.
* square_growth_iff. All positive trajectories are bounded iff
  there are arbitrarily late increments <= eps for each eps>0.
  No restriction on cycles. The required upper bounds remain open.

The main calculation applies to every Lipschitz profile of the
centered odd table with a convergent spatial shift (foil_slope).
It also applies to the raw table for profiles flat to first order
at zero (foil_raw_slope). At each depth, distribute nonlinear row
changes by absolute incoming weights. Each row moves with the newest
odd visit. A source meeting it once in the allotted number of steps
continues to meet it. This also handles cancellations and corners.
-/

namespace CollatzConjecture.Ceiling.TritSquareSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- Endpoint of the single new odd visit at a depth change.
The edge weight is zero until the starting integer fits. -/
noncomputable def foilFront (k x : ℕ) := oddPath x (k-kk x)

lemma foil_age (a : ℕ) : Tendsto (fun k : ℕ => k - a) atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [eventually_ge_atTop (i+a)] with j h
  omega

lemma foil_high (p : ¬Bounded x) :
    Tendsto (fun k => foilFront k x) atTop atTop :=
  (odd_high p).comp (foil_age _)

lemma foil_edge (x : ℕ) :
    Tendsto (fun k => swellEdge k x) atTop (𝓝 (keptTrit x)) := by
  refine (((weight_path_limit x).comp (foil_age (kk x))).mul_const (newTrit 0 x)).congr' ?_
  filter_upwards [eventually_ge_atTop (kk x)] with k h
  exact (ite_eq_left h).symm

lemma foil_off (h : 3^k ≤ x) : swellEdge k x = 0 := by
  have v : ¬kk x ≤ k := by
    intro e
    exact h.not_gt ((level_top x).trans_le (Nat.pow_le_pow_right (by decide) e))
  exact ite_eq_right v

lemma foil_shift (h : kk x ≤ k) (t : ℕ) :
    foilFront (k+t) x = oddPath x (t+(k-kk x)) := by
  rw [foilFront,show k+t-kk x = t+(k-kk x) by omega]

lemma foil_equal (a : kk x ≤ k) (b : kk y ≤ k) (v : foilFront k x = foilFront k y)
    (t : ℕ) : foilFront (k+t) x = foilFront (k+t) y := by
  rw [foil_shift a,foil_shift b]
  exact odd_relay v _

lemma foil_single (k x : ℕ) (g : ℕ → ℝ) :
    (pulseLine (k+1) x g - pulseLine k x g)*newTrit 0 x =
      g (foilFront k x)*swellEdge k x := by
  rw [line_weight,line_weight,swellEdge]
  split
  · rename_i h
    rw [show k+1-kk x = k-kk x+1 by omega,sum_range_succ,add_sub_cancel_left,foilFront]
    ring
  rename_i h
  simp [Nat.sub_eq_zero_of_le (by omega : k+1 ≤ kk x),Nat.sub_eq_zero_of_le (by omega : k ≤ kk x)]

lemma foil_line_sum (k : ℕ) (g : ℕ → ℝ) :
    Summable (fun x => pulseLine k x g*newTrit 0 x) := by
  apply summable_of_ne_finset_zero (s:=range (3^k))
  intro x hx
  rw [line_off (le_of_not_gt (mt mem_range.mpr hx)),zero_mul]

lemma foil_step (o : Odd y) (k : ℕ) :
    pulse (k+1) y - pulse k y =
      ∑ x ∈ range (3^k), if foilFront k x = y then swellEdge k x else 0 := by
  rw [pulse_mark o,pulse_mark o,← (foil_line_sum (k+1) _).tsum_sub (foil_line_sum k _)]
  simp_rw [← sub_mul,foil_single]
  rw [tsum_eq_sum (s:=range (3^k)) (fun x hx => by
    rw [foil_off (le_of_not_gt (mt mem_range.mpr hx)),mul_zero])]
  refine sum_congr rfl fun x _ => ?_
  by_cases v : foilFront k x = y
  · rw [markOdd,flag_yes v,one_mul,ite_eq_left v]
  rw [markOdd,flag_no v,zero_mul,ite_eq_right v]

end CollatzConjecture.Ceiling.TritSquareSlope

namespace CollatzConjecture.Ceiling.TritSquareSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- Once a source has reached a moving row in the allotted number
of odd steps, it follows that row at every later depth. -/
lemma foil_catch (p : ¬Bounded x) (q : kk x ≤ k)
    (h : i < k+b-kk y) (e : oddPath y i = foilFront k x) (t : ℕ) :
    pulseLine (k+t+b) y (markOdd (foilFront (k+t) x)) = rowPath y (t+i) := by
  apply line_once (both_escape (infinite_mark p e)).2 (by omega : t+i < k+t+b-kk y)
  rw [foil_shift q]
  exact odd_relay e _

theorem foil_line (p : ¬Bounded x) (y b : ℕ) :
    ∃ a : ℝ, Tendsto (fun k => pulseLine (k+b) y (markOdd (foilFront k x))) atTop (𝓝 a) := by
  by_cases q : ∃ k ≥ kk x, ∃ i < k+b-kk y, oddPath y i = foilFront k x
  · obtain ⟨k,v,i,h,e⟩ := q
    refine ⟨kept y,((weight_path_limit y).comp
      ((tendsto_add_atTop_nat i).comp (foil_age k))).congr' ?_⟩
    filter_upwards [eventually_ge_atTop k] with n hn
    have r := foil_catch p v h e (n-k)
    rw [Nat.add_sub_of_le hn] at r
    exact r.symm
  push Not at q
  refine ⟨0,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (kk x)] with k h
  exact (line_none (q k h)).symm

theorem foil_pulse (p : ¬Bounded x) (b : ℕ) :
    ∃ a : ℝ, Tendsto (fun k => pulse (k+b) (foilFront k x)) atTop (𝓝 a) := by
  choose L a using fun y => foil_line p y b
  let V (k y : ℕ) := pulseLine (k+b) y (markOdd (foilFront k x))*newTrit 0 y
  have t : Tendsto (fun k => ∑' y, V k y) atTop (𝓝 (∑' y, L y * newTrit 0 y)) := by
    refine tendsto_tsum_of_dominated_convergence newTrit_first.norm
      (fun y => (a y).mul_const _) (Eventually.of_forall fun k y => ?_)
    unfold V
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (line_bound p ..)
  refine ⟨_,t.congr fun k => ?_⟩
  exact (pulse_mark (visits_odd (escaping_pos p) _) (k+b)).symm

end CollatzConjecture.Ceiling.TritSquareSlope

namespace CollatzConjecture.Ceiling.TritSquareSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- Total absolute weight arriving at a common endpoint. -/
noncomputable def foilShare (k y x : ℕ) :=
  if foilFront k x = y then ‖swellEdge k x‖ else 0

noncomputable def foilMass (k y : ℕ) := ∑ x ∈ range (3^k), foilShare k y x

lemma foil_share_nn (k y x : ℕ) : 0 ≤ foilShare k y x :=
  ite_nonneg (norm_nonneg _) le_rfl

lemma foil_share_bound (k y x : ℕ) : ‖foilShare k y x‖ ≤ ‖newTrit 0 x‖ := by
  rw [Real.norm_eq_abs,abs_of_nonneg (foil_share_nn ..)]
  unfold foilShare
  split
  · exact swell_edge_bound ..
  exact norm_nonneg _

lemma foil_mass_nn (k y : ℕ) : 0 ≤ foilMass k y :=
  sum_nonneg fun _ _ => foil_share_nn _ _ _

lemma foil_in_mass (k x : ℕ) : ‖swellEdge k x‖ ≤ foilMass k (foilFront k x) := by
  by_cases q : x < 3^k
  · have h := single_le_sum (f:=foilShare k (foilFront k x))
      (fun i _ => foil_share_nn ..) (mem_range.mpr q)
    rwa [foilShare,ite_eq_left rfl] at h
  rw [foil_off (le_of_not_gt q),norm_zero]
  exact foil_mass_nn ..

lemma foil_mass_tsum (k y : ℕ) : foilMass k y = ∑' x, foilShare k y x := by
  symm
  apply tsum_eq_sum
  intro x hx
  simp [foilShare,foil_off (le_of_not_gt (mt mem_range.mpr hx) : 3^k ≤ x)]

lemma foil_dominates (o : Odd y) (k : ℕ) :
    |pulse (k+1) y - pulse k y| ≤ foilMass k y := by
  rw [foil_step o]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
  rw [foilShare,Real.norm_eq_abs]
  split <;> simp

lemma foil_pair (x y : ℕ) : ∃ a : ℝ,
    Tendsto (fun k => foilShare k (foilFront k x) y) atTop (𝓝 a) := by
  by_cases g : ∃ k, kk y ≤ k ∧ kk x ≤ k ∧ foilFront k y = foilFront k x
  · obtain ⟨k,u,v,e⟩ := g
    refine ⟨_,(foil_edge y).norm.congr' ?_⟩
    filter_upwards [eventually_ge_atTop k] with n hn
    have r := foil_equal u v e (n-k)
    rw [Nat.add_sub_of_le hn] at r
    exact (ite_eq_left r).symm
  push Not at g
  refine ⟨0,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (kk y),eventually_ge_atTop (kk x)] with k h l
  exact (ite_eq_right (g k h l)).symm

theorem foil_mass (x : ℕ) :
    ∃ a : ℝ, ‖keptTrit x‖ ≤ a ∧ Tendsto (fun k => foilMass k (foilFront k x)) atTop (𝓝 a) := by
  choose L b using fun y => foil_pair x y
  have t : Tendsto (fun k => foilMass k (foilFront k x)) atTop (𝓝 (∑' y, L y)) := by
    simp_rw [foil_mass_tsum]
    exact tendsto_tsum_of_dominated_convergence newTrit_first.norm b
      (Eventually.of_forall fun _ _ => foil_share_bound ..)
  exact ⟨_,le_of_tendsto_of_tendsto' (foil_edge x).norm t (fun k => foil_in_mass k x),t⟩

end CollatzConjecture.Ceiling.TritSquareSlope

namespace CollatzConjecture.Ceiling.TritSquareSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {φ : ℝ → ℝ}

def FoilBound (C : ℝ) (φ : ℝ → ℝ) :=
  0 ≤ C ∧ ∀ a b, |φ a - φ b| ≤ C*|a-b|

lemma FoilBound.continuous (l : FoilBound C φ) : Continuous φ := by
  apply LipschitzWith.continuous (K:=⟨C,l.1⟩)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq,Real.dist_eq]
  exact l.2 a b

noncomputable def foilRow (φ : ℝ → ℝ) (w : ℕ → ℝ) (k y : ℕ) :=
  if Odd y then φ (w y + pulse k y) - φ (w y) else 0

noncomputable def foilTotal (φ : ℝ → ℝ) (w : ℕ → ℝ) (k : ℕ) :=
  ∑ y ∈ range (3^k), foilRow φ w k y

/-- Split the change of a nonlinear reading in proportion to absolute
arrivals. Use Lean's convention that zero divided by zero gives zero. -/
noncomputable def foilBill (φ : ℝ → ℝ) (w : ℕ → ℝ) (k y : ℕ) :=
  (foilRow φ w (k+1) y - foilRow φ w k y) / foilMass k y

lemma foil_row_off (h : 3^k ≤ y) : foilRow φ w k y = 0 := by
  simp [foilRow,pulse_boundary h]

lemma foil_bill_off (h : 3^(k+1) ≤ y) : foilBill φ w k y = 0 := by
  have g : 3^k ≤ y := le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) h
  rw [foilBill,foil_row_off h,foil_row_off g,sub_zero,zero_div]

lemma foil_row_bound (l : FoilBound C φ) (w : ℕ → ℝ) (k y : ℕ) :
    |foilRow φ w (k+1) y - foilRow φ w k y| ≤ C*foilMass k y := by
  by_cases o : Odd y
  · rw [foilRow,foilRow,ite_eq_left o,ite_eq_left o,sub_sub_sub_cancel_right]
    refine (l.2 _ _).trans (mul_le_mul_of_nonneg_left ?_ l.1)
    rw [add_sub_add_left_eq_sub]
    exact foil_dominates o k
  rw [foilRow,foilRow,ite_eq_right o,ite_eq_right o,sub_zero,abs_zero]
  exact mul_nonneg l.1 (foil_mass_nn k y)

lemma foil_bill_bound (l : FoilBound C φ) (w : ℕ → ℝ) (k y : ℕ) :
    ‖foilBill φ w k y‖ ≤ C := by
  rw [foilBill,Real.norm_eq_abs,abs_div,abs_of_nonneg (foil_mass_nn ..)]
  rcases (foil_mass_nn k y).eq_or_lt with h|h
  · rw [← h,div_zero]
    exact l.1
  exact (div_le_iff₀ h).mpr (foil_row_bound l ..)

lemma foil_invoice (l : FoilBound C φ) (w : ℕ → ℝ) (k y : ℕ) :
    foilMass k y * foilBill φ w k y = foilRow φ w (k+1) y - foilRow φ w k y := by
  rw [foilBill]
  by_cases h : foilMass k y = 0
  · have q := foil_row_bound l w k y
    rw [h,mul_zero,abs_nonpos_iff] at q
    rw [h,zero_mul,q]
  exact mul_div_cancel₀ _ h

end CollatzConjecture.Ceiling.TritSquareSlope

namespace CollatzConjecture.Ceiling.TritSquareSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {φ : ℝ → ℝ}

noncomputable def foilCost (φ : ℝ → ℝ) (w : ℕ → ℝ) (k x : ℕ) :=
  ‖swellEdge k x‖ * foilBill φ w k (foilFront k x)

lemma foil_cost_bound (l : FoilBound C φ) (w : ℕ → ℝ) (k x : ℕ) :
    ‖foilCost φ w k x‖ ≤ ‖newTrit 0 x‖ * C := by
  rw [foilCost,norm_mul,norm_norm]
  exact mul_le_mul (swell_edge_bound ..) (foil_bill_bound l ..) (norm_nonneg _) (norm_nonneg _)

lemma foil_distribute (φ : ℝ → ℝ) (w : ℕ → ℝ) (k x : ℕ) :
    ∑ y ∈ range (3^(k+1)), foilShare k y x * foilBill φ w k y = foilCost φ w k x := by
  by_cases q : foilFront k x < 3^(k+1)
  · rw [sum_eq_single_of_mem _ (mem_range.mpr q),foilShare,ite_eq_left rfl]
    · rfl
    intro y _ h
    rw [foilShare,ite_eq_right (Ne.symm h),zero_mul]
  rw [foilCost,foil_bill_off (le_of_not_gt q),mul_zero]
  exact sum_eq_zero fun y m => by
    have e : foilFront k x ≠ y := fun h => q (h.symm ▸ mem_range.mp m)
    rw [foilShare,ite_eq_right e,zero_mul]

lemma foil_wide (φ : ℝ → ℝ) (w : ℕ → ℝ) (k : ℕ) :
    ∑ y ∈ range (3^(k+1)), foilRow φ w k y = foilTotal φ w k := by
  symm
  refine sum_subset (range_mono (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))) ?_
  exact fun _ _ h => foil_row_off (le_of_not_gt (mt mem_range.mpr h))

theorem foil_change (l : FoilBound C φ) (w : ℕ → ℝ) (k : ℕ) :
    foilTotal φ w (k+1) - foilTotal φ w k = ∑' x, foilCost φ w k x := by
  have g : ∀ x ∉ range (3^k), foilCost φ w k x = 0 := by
    intro x h
    rw [foilCost,foil_off (le_of_not_gt (mt mem_range.mpr h)),norm_zero,zero_mul]
  rw [← foil_wide φ w k,foilTotal,← sum_sub_distrib,tsum_eq_sum g]
  simp_rw [← foil_invoice l,foilMass,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => foil_distribute ..

end CollatzConjecture.Ceiling.TritSquareSlope

namespace CollatzConjecture.Ceiling.TritSquareSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {φ : ℝ → ℝ}

lemma foil_zero (h : Bounded x) : keptTrit x = 0 := by
  rcases Nat.eq_zero_or_pos x with rfl|u
  · have g : ¬High 0 := fun t => (high_pos t).false
    rw [keptTrit,newTrit_off g,mul_zero]
  rw [keptTrit,bounded_discount h u,zero_mul]

lemma foil_small (l : FoilBound C φ) (w : ℕ → ℝ) (q : keptTrit x = 0) :
    Tendsto (fun k => foilCost φ w k x) atTop (𝓝 0) := by
  have t := (foil_edge x).norm.mul_const C
  rw [q,norm_zero,zero_mul] at t
  refine squeeze_zero_norm (fun k => ?_) t
  rw [foilCost,norm_mul,norm_norm]
  exact mul_le_mul_of_nonneg_left (foil_bill_bound l ..) (norm_nonneg _)

/-- The new contribution of each fixed source converges. This includes
fronts with cancellation and profiles with corners. -/
theorem foil_one (l : FoilBound C φ) (h : Tendsto w atTop (𝓝 a₁)) (x : ℕ) :
    ∃ a : ℝ, Tendsto (fun k => foilCost φ w k x) atTop (𝓝 a) := by
  by_cases q : keptTrit x = 0
  · exact ⟨_,foil_small l w q⟩
  have p : ¬Bounded x := mt foil_zero q
  obtain ⟨v,e,t⟩ := foil_mass x
  have hv := (lt_of_lt_of_le (norm_pos_iff.mpr q) e).ne'
  obtain ⟨a,u⟩ := foil_pulse p 0
  obtain ⟨b,r⟩ := foil_pulse p 1
  have g := h.comp (foil_high p)
  have f := (l.continuous.tendsto _).comp (g.add r)
  have j := (l.continuous.tendsto _).comp (g.add u)
  refine ⟨_,((foil_edge x).norm.mul ((f.sub j).div t hv)).congr fun k => ?_⟩
  have o : Odd (foilFront k x) := visits_odd (escaping_pos p) _
  simp only [Function.comp_apply,Pi.div_apply,Nat.add_zero,foilCost,foilBill,foilRow,ite_eq_left o,
    sub_sub_sub_cancel_right]

/-- Every Lipschitz profile of the centered odd table has a limiting
one-depth increment. A converging spatial shift is allowed. -/
theorem foil_slope (l : FoilBound C φ) (h : Tendsto w atTop (𝓝 a₁)) :
    ∃ a : ℝ, Tendsto (fun k => foilTotal φ w (k+1) - foilTotal φ w k) atTop (𝓝 a) := by
  choose L b using foil_one l h
  simp_rw [foil_change l]
  refine ⟨∑' x, L x,?_⟩
  exact tendsto_tsum_of_dominated_convergence (newTrit_first.norm.mul_right C) b
    (Eventually.of_forall fun _ _ => foil_cost_bound l ..)

end CollatzConjecture.Ceiling.TritSquareSlope

namespace CollatzConjecture.Ceiling.TritSquareSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {φ : ℝ → ℝ}

noncomputable def foilBase (φ : ℝ → ℝ) (k : ℕ) :=
  ∑ y ∈ range (3^k), if Odd y then φ (TaoDensity.H y) else 0

noncomputable def foilRaw (φ : ℝ → ℝ) (k : ℕ) :=
  ∑ y ∈ range (3^k), if Odd y then φ (hRow k y) else 0

lemma foil_raw (φ : ℝ → ℝ) (hk : 0 < k) :
    foilTotal φ TaoDensity.H k + foilBase φ k = foilRaw φ k := by
  rw [foilTotal,foilBase,foilRaw,← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [foilRow,pulse_inside ((fits_trits hk).mpr (mem_range.mp hy))]
  split
  · rw [add_sub_cancel,sub_add_cancel]
  exact zero_add _

lemma foil_level (l : 3^k ≤ y) (r : y < 3^(k+1)) :
    TaoDensity.H y = hRow (k+1) y := by
  have a : kk y ≤ k+1 := (fits_trits (Nat.succ_pos k)).mpr r
  have b : ¬kk y ≤ k := fun z =>
    l.not_gt ((level_top y).trans_le (Nat.pow_le_pow_right (by decide) z))
  rw [H,hRow,show kk y = k+1 by omega]

lemma foil_baseline (k : ℕ) :
    ∑ y ∈ Ico (3^k) (3^(k+1)), TaoDensity.H y ≤ 3 := by
  refine le_trans (b:=∑ y ∈ Ico (3^k) (3^(k+1)), hRow (k+1) y)
    (le_of_eq (sum_congr rfl (fun _ m =>
      foil_level (mem_Ico.mp m).1 (mem_Ico.mp m).2))) ?_
  refine (row_tail _ (by positivity)).trans_eq ?_
  push_cast
  rw [pow_succ]
  field_simp

lemma foil_base_bound {δ : ℝ} (hd : 0 ≤ δ)
    (g : ∀ y ≥ 3^k, |φ (TaoDensity.H y)| ≤ δ * TaoDensity.H y) :
    |foilBase φ (k+1) - foilBase φ k| ≤ δ * 3 := by
  rw [foilBase,foilBase,← sum_Ico_eq_sub _
    (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (Nat.le_succ k))]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b:=∑ y ∈ Ico (3^k) (3^(k+1)), δ*TaoDensity.H y) (sum_le_sum ?_) ?_
  · intro y m
    split
    · exact g _ (mem_Ico.mp m).1
    rw [abs_zero]
    exact mul_nonneg hd (H_nonneg _)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (foil_baseline k) hd

lemma foil_base_limit
    (g : ∀ δ : ℝ, 0 < δ → ∀ᶠ y in atTop, |φ (TaoDensity.H y)| ≤ δ * TaoDensity.H y) :
    Tendsto (fun k => foilBase φ (k+1)-foilBase φ k) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨B,h⟩ := eventually_atTop.mp (g (ε/4) (by positivity))
  filter_upwards [eventually_ge_atTop B] with k hk
  have b : B ≤ 3^k := hk.trans (Nat.lt_pow_self (by decide : 1 < 3)).le
  rw [Real.dist_eq,sub_zero]
  exact (foil_base_bound (by positivity : 0 ≤ ε/4)
    (fun y hy => h y (b.trans hy))).trans_lt (by linarith)

end CollatzConjecture.Ceiling.TritSquareSlope

namespace CollatzConjecture.Ceiling.TritSquareSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {φ : ℝ → ℝ}

/-- For profiles with vanishing sensitivity at zero, even the
uncentered odd table has a limiting increment. -/
theorem foil_raw_slope (l : FoilBound C φ)
    (g : ∀ δ : ℝ, 0 < δ → ∀ᶠ y in atTop, |φ (TaoDensity.H y)| ≤ δ * TaoDensity.H y) :
    ∃ a : ℝ, Tendsto (fun k => foilRaw φ (k+1) - foilRaw φ k) atTop (𝓝 a) := by
  obtain ⟨a,t⟩ := foil_slope l H_fade
  have r := t.add (foil_base_limit g)
  rw [add_zero] at r
  refine ⟨a,r.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [← foil_raw φ hk,← foil_raw φ (Nat.succ_pos k)]
  ring

lemma foil_lip_one {a b : ℝ} (q : b ≤ a) :
    0 ≤ stopOne a - stopOne b ∧ stopOne a - stopOne b ≤ a-b := by
  refine ⟨sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl q)),?_⟩
  unfold stopOne
  rcases le_total 1 (max 0 b) with h|h
  · rw [min_eq_left h];linarith only [q,min_le_left (1:ℝ) (max 0 a)]
  rw [min_eq_right h]
  rcases le_total 0 a with p|p
  · rw [max_eq_right p]
    linarith only [min_le_right (1:ℝ) a,le_max_right (0:ℝ) b]
  rw [max_eq_left p]
  linarith only [q,min_le_right (1:ℝ) 0,le_max_left (0:ℝ) b]

lemma foil_lip_two {a b : ℝ} (q : b ≤ a) :
    |stopOne a^2 - stopOne b^2| ≤ 2*|a-b| := by
  obtain ⟨u,v⟩ := foil_lip_one q
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (stop_one_range a).1 (stop_one_range b).1),
    abs_of_nonneg u,abs_of_nonneg (sub_nonneg.mpr q)]
  exact mul_le_mul (by linarith only [(stop_one_range a).2,(stop_one_range b).2]) v u
    (by norm_num)

lemma foil_square_bound : FoilBound 2 (fun t => stopOne t ^ 2) := by
  refine ⟨by norm_num,fun a b => ?_⟩
  rcases le_total b a with q|q
  · exact foil_lip_two q
  rw [abs_sub_comm,abs_sub_comm a]
  exact foil_lip_two q

lemma foil_square_small (δ : ℝ) (e : 0 < δ) :
    ∀ᶠ y in atTop, |stopOne (TaoDensity.H y) ^ 2| ≤ δ * TaoDensity.H y := by
  filter_upwards [H_fade.eventually (gt_mem_nhds e)] with y h
  have q : stopOne (TaoDensity.H y) ≤ TaoDensity.H y := by
    rw [stopOne,max_eq_right (H_nonneg y)]
    exact min_le_right ..
  rw [abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul (q.trans h.le) q (stop_one_range _).1 e.le

end CollatzConjecture.Ceiling.TritSquareSlope

namespace CollatzConjecture.Ceiling.TritSquareSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- The raw square at one full depth. -/
noncomputable def squareTotal (k : ℕ) :=
  ∑ y ∈ range (3^k), if Odd y then (min 1 (hRow k y))^2 else 0

lemma foil_square (k : ℕ) :
    foilRaw (fun t => stopOne t^2) k = squareTotal k := by
  refine sum_congr rfl fun y _ => ?_
  simp only [stopOne,max_eq_right (h_row_nn k y)]

/-- An unaveraged one-trit measurement of the infinite common set. -/
theorem square_increment :
    Tendsto (fun k => squareTotal (k+1)-squareTotal k) atTop (𝓝 raySquare) := by
  obtain ⟨a,t⟩ := foil_raw_slope foil_square_bound foil_square_small
  simp_rw [foil_square] at t
  have g : a = raySquare := tendsto_nhds_unique (increment_mean t) trit_square_law
  exact g ▸ t

theorem square_increment_rate :
    ∃ c : ℝ, 0 < c ∧ ∀ μ, CommonLaw μ →
      c^2*(scale^2*μ Set.Infinite) ≤ raySquare ∧
      raySquare ≤ scale^2*μ Set.Infinite ∧
      Tendsto (fun k => squareTotal (k+1)-squareTotal k) atTop (𝓝 raySquare) := by
  obtain ⟨c,l,h⟩ := square_comparison
  exact ⟨c,l,fun μ g => ⟨(h μ g).1,(h μ g).2,square_increment⟩⟩

theorem square_increment_zero :
    Tendsto (fun k => squareTotal (k+1)-squareTotal k) atTop (𝓝 0) ↔ NoDivergentOrbit := by
  rw [← trit_square_zero]
  exact ⟨fun h => tendsto_nhds_unique square_increment h,fun e => e ▸ square_increment⟩

def SquareGrowthTest :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ k ≥ M, squareTotal (k+1) ≤ squareTotal k + ε

theorem square_growth_iff : SquareGrowthTest ↔ NoDivergentOrbit := by
  constructor
  · intro test
    apply trit_square_zero.mp
    have a : 0 ≤ raySquare := ge_of_tendsto' trit_square_law fun k =>
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl)
    by_contra v
    have l := lt_of_le_of_ne a (Ne.symm v)
    obtain ⟨M,h⟩ := eventually_atTop.mp (square_increment.eventually
      (lt_mem_nhds (half_lt_self l)))
    obtain ⟨k,hk,hp⟩ := test (raySquare/2) (half_pos l) M
    exact (h k hk).not_ge (by linarith only [hp])
  intro q ε e M
  obtain ⟨n,k,v⟩ := ((eventually_ge_atTop M).and
    ((square_increment_zero.mpr q).eventually (gt_mem_nhds e))).exists
  exact ⟨n,k,by linarith only [v]⟩

end CollatzConjecture.Ceiling.TritSquareSlope
