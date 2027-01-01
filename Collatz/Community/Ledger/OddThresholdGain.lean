import Collatz.Community.Ledger.AdjacentGenerationBalance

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
# Gains at two odd dates from fixed-target first contacts

The analytic transfer of n-1194cc7722. Take any common finite sample
satisfying WeftFirst with density scale r>0. Keep just the two final odd
targets at generations n+1,n+2. Read the gain of a function of their
reciprocal masses over odd targets strictly greater than 1.

* warp_gain. For each fixed positive threshold the gain of the positive
  part above that threshold tends to the sum of permanent threshold
  imbalances less r*b_8. This includes the finite telescoping identity
  warp_gain_eq and absolute error convergence on all ordinary vertices
  in warp_norm.
* warp_plateau. At every threshold at least r the limit is r times the
  sum of ordinary entrance densities excluding 8, called warpForeign.
* warp_h. The single function x*min(1,x) has limiting gain
  r^2 times the common-infinite probability plus r*warpForeign.
* warp_zero. At threshold zero the limit is -r*b_8 by conservation.

Thanks to Fugue for the independent check and the sharper fork bound
in warp_cross. This file does not use a decomposition along escaping
paths. The interpretation of smaller thresholds by component densities
is separate. The cofinal upper remains open.
-/

namespace CollatzConjecture.Ceiling.OddThresholdGain
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ParentBalanceReserve CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare AdjacentGenerationBalance
open RayAccounting (oddStem visit_nonneg visit_fork)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- Excess over a threshold. -/
def warpRise (τ x : ℝ) := x-min τ x

def warpJoin (τ x y : ℝ) := min τ x + min τ y - min τ (x+y)

variable {τ : ℝ}

lemma warp_rise (τ X Y : ℝ) :
    warpRise τ (X+Y) - (warpRise τ X + warpRise τ Y) = warpJoin τ X Y := by
  unfold warpJoin warpRise
  ring

lemma warp_pos (e : 0 ≤ τ) (p : 0 ≤ X) (q : 0 ≤ Y) : 0 ≤ warpJoin τ X Y := by
  rw [warpJoin]
  rcases le_total τ X with h|h
  · rw [min_eq_left h,min_eq_left (h.trans (le_add_of_nonneg_right q))]
    exact sub_nonneg.mpr (le_add_of_nonneg_right (le_min e q))
  rcases le_total τ Y with w|w
  · rw [min_eq_left w,min_eq_left (w.trans (le_add_of_nonneg_left p))]
    exact sub_nonneg.mpr (le_add_of_nonneg_left (le_min e p))
  rw [min_eq_right h,min_eq_right w]
  exact sub_nonneg.mpr (min_le_right ..)

lemma warp_small (q : 0 ≤ Y) (τ X : ℝ) : warpJoin τ X Y ≤ Y := by
  have a : min τ X ≤ min τ (X+Y) := min_le_min le_rfl (le_add_of_nonneg_right q)
  unfold warpJoin
  linarith only [a,min_le_right τ Y]

lemma warp_swap (τ X Y : ℝ) : warpJoin τ X Y = warpJoin τ Y X := by
  rw [warpJoin,warpJoin,add_comm X Y,add_comm (min τ X)]

lemma warp_cross (e : 0 < τ) (p : 0 ≤ X) (q : 0 ≤ Y) :
    τ * warpJoin τ X Y ≤ X*Y := by
  rcases le_total τ X with h|h
  · exact mul_le_mul h (warp_small q _ _) (warp_pos e.le p q) p
  rcases le_total τ Y with w|w
  · rw [warp_swap,mul_comm X]
    exact mul_le_mul w (warp_small p _ _) (warp_pos e.le q p) q
  rw [warpJoin,min_eq_right h,min_eq_right w]
  rcases le_total τ (X+Y) with g|g
  · rw [min_eq_left g]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr w)]
  rw [min_eq_right g,sub_self,mul_zero]
  exact mul_nonneg p q

end CollatzConjecture.Ceiling.OddThresholdGain

namespace CollatzConjecture.Ceiling.OddThresholdGain
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ParentBalanceReserve CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare AdjacentGenerationBalance
open RayAccounting (oddStem visit_nonneg visit_fork)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

variable {τ : ℝ} {G : ℕ → ℝ}

noncomputable def warpBound (f : ℕ → ℝ) (C τ : ℝ) (z : ℕ) :=
  C^2 * |targetBalance f z| / (2*τ) + C * loomFee f z

lemma warp_cost (p : DensityList f) (C τ : ℝ) : Summable (warpBound f C τ) :=
  (((junco_summable p).mul_left (C^2)).div_const (2*τ)).add ((loom_fees p).mul_left C)

lemma warp_cross_cost (p : DensityList f) (c : 0 ≤ C) (e : 0 < τ) (v : ¬Cyclic z)
    (a : parents (2*z) z = {x,y}) (d : x ≠ y) (r : collatzStep x = z)
    (s : collatzStep y = z) (m : 0 ≤ X) (n : 0 ≤ Y) (j : X ≤ C * f x) (k : Y ≤ C * f y) :
    warpJoin τ X Y ≤ warpBound f C τ z := by
  have b := visit_fork p v d r s
  have h := pow_le_pow_left₀ (add_nonneg (visit_nonneg p x) (visit_nonneg p y)) b 2
  have t : 2*f x*f y ≤ |targetBalance f z| := by
    refine le_trans ?_ (le_abs_self _)
    rw [targetBalance,a,sum_pair d]
    linarith only [h]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg c (loom_fee_nn p z))
  rw [le_div_iff₀ (by positivity : 0 < 2*τ),mul_comm (warpJoin ..),mul_assoc]
  calc
    _ ≤ 2*X*Y := by rw [mul_assoc (2:ℝ) X]; exact mul_le_mul_of_nonneg_left (warp_cross e m n) (by norm_num)
    _ ≤ 2*(C*f x)*(C*f y) := mul_le_mul (mul_le_mul_of_nonneg_left j (by norm_num)) k n
      (mul_nonneg (by norm_num) (m.trans j))
    _ = C^2*(2*f x*f y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t (sq_nonneg C)

lemma warp_gate_cost (p : DensityList f) (c : 0 ≤ C) (e : 0 < τ)
    (r : collatzStep x = z) (s : collatzStep y = z)
    (d : x ≠ y) (w : Cyclic x) (X : ℝ) (n : 0 ≤ Y)
    (k : ¬Cyclic y → Y ≤ C * f y) :
    warpJoin τ X Y ≤ warpBound f C τ z := by
  have t : ¬Cyclic y := fun h => d (w.injective h (r.trans s.symm))
  unfold warpBound
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact (warp_small n _ _).trans ((k t).trans
    (mul_le_mul_of_nonneg_left (loom_fee p s t (w.forward ⟨1,r⟩)) c))

end CollatzConjecture.Ceiling.OddThresholdGain

namespace CollatzConjecture.Ceiling.OddThresholdGain
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ParentBalanceReserve CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare AdjacentGenerationBalance
open RayAccounting (oddStem visit_nonneg visit_fork)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

variable {τ : ℝ} {G : ℕ → ℝ}

noncomputable def warpRead (F G : ℕ → ℝ) (τ : ℝ) (z : ℕ) :=
  (∑ u ∈ parents (2*z) z, min τ (G u)) - min τ (F z)

lemma warp_majorant (p : DensityList f)
    (c : 0 ≤ C) (e : 0 < τ) (h : LoomConserved F G) (v : LoomPaid f G C) (z : ℕ) :
    0 ≤ warpRead F G τ z ∧ warpRead F G τ z ≤ warpBound f C τ z := by
  rw [warpRead,h z]
  rcases loom_options z with a|⟨u,d,a⟩
  · rw [a,sum_singleton,sum_singleton,sub_self]
    exact ⟨le_rfl,add_nonneg (by positivity) (mul_nonneg c (loom_fee_nn p z))⟩
  rw [a,sum_pair d,sum_pair d]
  refine ⟨warp_pos e.le (v u).1 (v _).1,?_⟩
  change warpJoin τ _ _ ≤ _
  have r := loom_par.mp (show u ∈ parents (2*z) z by rw [a];simp)
  have s : collatzStep (2*z) = z := by simp [collatzStep]
  by_cases b : Cyclic z
  · obtain ⟨i,m,l,_⟩ := loom_cycle b
    rw [a,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact warp_gate_cost p c e r s d l _ (v _).1 (v _).2
    rw [warp_swap]
    exact warp_gate_cost p c e s r d.symm l _ (v _).1 (v _).2
  exact warp_cross_cost p c e b a d r s (v _).1 (v _).1
    ((v _).2 (fun t => b (t.forward ⟨1,r⟩)))
    ((v _).2 (fun t => b (t.forward ⟨1,s⟩)))

lemma warp_rise_read (h : LoomConserved F G) (τ : ℝ) (z : ℕ) :
    warpRead F G τ z = warpRise τ (F z) -
      ∑ u ∈ parents (2*z) z, warpRise τ (G u) := by
  unfold warpRead warpRise
  rw [sum_sub_distrib,h z]
  ring

end CollatzConjecture.Ceiling.OddThresholdGain

namespace CollatzConjecture.Ceiling.OddThresholdGain
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ParentBalanceReserve CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare AdjacentGenerationBalance
open RayAccounting (oddStem visit_nonneg visit_fork)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

variable {τ : ℝ} {V₁ : ℕ → Finset ℕ}

noncomputable def warpMark (f : ℕ → ℝ) (ρ τ : ℝ) (z : ℕ) :=
  if Cyclic z then (if z=0 then min τ 1 else τ) else min τ (ρ*f z)

noncomputable def warpLimit (f : ℕ → ℝ) (ρ τ : ℝ) (z : ℕ) :=
  (∑ u ∈ parents (2*z) z, min τ (ρ*f u)) - min τ (ρ*f z)

lemma warp_identify (p : DensityList f) (ρ τ : ℝ) (z : ℕ) :
    (∑ u ∈ parents (2*z) z, warpMark f ρ τ u) - warpMark f ρ τ z =
      warpLimit f ρ τ z := by
  suffices warpMark f ρ τ z - min τ (ρ*f z) =
      ∑ u ∈ parents (2*z) z, (warpMark f ρ τ u - min τ (ρ*f u)) by
    rw [sum_sub_distrib] at this
    unfold warpLimit
    linarith only [this]
  by_cases b : Cyclic z
  · obtain ⟨i,m,e,_⟩ := loom_cycle b
    have d : i=0 ↔ z=0 := by
      have l := loom_par.mp m
      simp only [collatzStep,Nat.even_iff] at l
      split at l <;> omega
    rw [sum_eq_single_of_mem i m]
    · rw [warpMark,warpMark,ite_eq_left b,ite_eq_left e,loom_cycle_eq p e (loom_par.mp m)]
      simp only [d]
    intro j t q
    have v : ¬Cyclic j :=
      fun x => q (x.injective e ((loom_par.mp t).trans (loom_par.mp m).symm))
    rw [warpMark,ite_eq_right v,sub_self]
  rw [warpMark,ite_eq_right b,sub_self]
  symm
  apply sum_eq_zero
  intro u m
  have v : ¬Cyclic u := fun x => b (x.forward ⟨1,loom_par.mp m⟩)
  rw [warpMark,ite_eq_right v,sub_self]

lemma warp_odd_full (p : DensityList f) (o : Odd y) (v : Cyclic y)
    (h : WeftFirst f ρ V₁) (r : 0 < ρ) (i : ℕ) (τ : ℝ) :
    ∀ᶠ n in atTop, τ ≤ spoolRow (V₁ n) (n+1-i) y := by
  have b := mul_pos r (weft_positive p o v)
  obtain ⟨t,l,u⟩ := weft_loop o v
  obtain ⟨a,s⟩ := exists_nat_gt (τ/(ρ*f y/2))
  have g := (div_lt_iff₀ (half_pos b)).mp s
  filter_upwards [weft_many o l u h b a i] with n q
  exact g.le.trans q

lemma warp_full (p : DensityList f) (v : Cyclic z) (a : 0 < z)
    (h : WeftFirst f ρ V₁) (r : 0 < ρ) (i : ℕ) (τ : ℝ) :
    ∀ᶠ n in atTop, τ ≤ spoolRow (V₁ n) (n+1-i) z := by
  have e : reachesTarget (oddStem z) z := odd_reached z 0
  obtain ⟨d,j⟩ := weft_shift (weft_back v e)
  filter_upwards [warp_odd_full p (visits_odd_stem a) (v.forward e) h r (i+d) τ,
    eventually_gt_atTop (i+d)] with n g b
  have q := j (V₁ n) (n+1-(i+d)) (by omega)
  rw [show n+1-(i+d)+d=n+1-i by omega] at q
  exact g.trans q

end CollatzConjecture.Ceiling.OddThresholdGain

namespace CollatzConjecture.Ceiling.OddThresholdGain
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ParentBalanceReserve CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare AdjacentGenerationBalance
open RayAccounting (oddStem visit_nonneg visit_fork)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

variable {τ : ℝ} {V₁ : ℕ → Finset ℕ}
noncomputable def warpActual (V₁ : ℕ → Finset ℕ) (τ : ℝ) (n : ℕ) :=
  warpRead (spoolRow (V₁ n) (n+1)) (spoolFeed (V₁ n) n) τ

lemma warp_fixed (p : DensityList f) (h : WeftFirst f ρ V₁)
    (r : 0 < ρ) (i z : ℕ) (τ : ℝ) :
    Tendsto (fun n => min τ (spoolRow (V₁ n) (n+1-i) z)) atTop (𝓝 (warpMark f ρ τ z)) := by
  by_cases v : Cyclic z
  · rw [warpMark,ite_eq_left v]
    rcases Nat.eq_zero_or_pos z with rfl|a
    · simp [spoolRow]
    rw [ite_eq_right a.ne']
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [warp_full p v a h r i τ] with n b
    rw [min_eq_left b]
  rw [warpMark,ite_eq_right v]
  refine ((tendsto_const_nhds (x:=τ)).min (weft_raw p v (weft_odd h i) r.le)).congr' ?_
  filter_upwards [eventually_ge_atTop i] with n a
  rw [show n-i+1=n+1-i by omega]

lemma warp_feeds (p : DensityList f) (h : WeftFirst f ρ V₁) (r : 0 < ρ) (z : ℕ) (τ : ℝ) :
    Tendsto (fun n => min τ (spoolFeed (V₁ n) n z)) atTop (𝓝 (warpMark f ρ τ z)) := by
  by_cases o : Odd z
  · simpa only [spoolFeed,ite_eq_left o,Nat.add_sub_cancel] using warp_fixed p h r 1 z τ
  simpa only [spoolFeed,ite_eq_right o,Nat.sub_zero] using warp_fixed p h r 0 z τ

lemma warp_point (p : DensityList f) (h : WeftFirst f ρ V₁) (r : 0 < ρ) (z : ℕ) (τ : ℝ) :
    Tendsto (fun n => warpActual V₁ τ n z) atTop (𝓝 (warpLimit f ρ τ z)) := by
  rw [← warp_identify p]
  exact (tendsto_finsetSum (f:=fun u n => min τ (spoolFeed (V₁ n) n u))
    (a:=warpMark f ρ τ) (parents (2*z) z) (fun u _ => warp_feeds p h r u τ)).sub
    (warp_fixed p h r 0 z τ)

end CollatzConjecture.Ceiling.OddThresholdGain

namespace CollatzConjecture.Ceiling.OddThresholdGain
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ParentBalanceReserve CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare AdjacentGenerationBalance
open RayAccounting (oddStem visit_nonneg visit_fork)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

variable {τ : ℝ} {V₁ : ℕ → Finset ℕ}

theorem warp_envelope (p : DensityList f) (h : WeftFirst f ρ V₁)
    (r : 0 < ρ) (e : 0 < τ) :
    ∃ B : ℕ → ℝ, Summable B ∧
      (∀ n z, 0 ≤ warpActual V₁ τ n z ∧ warpActual V₁ τ n z ≤ B z) ∧
      (∀ z, 0 ≤ warpLimit f ρ τ z ∧ warpLimit f ρ τ z ≤ B z) := by
  obtain ⟨C,c⟩ := dahlia_floor
  let B := warpBound f (6*C) τ
  have a : ∀ n z, 0 ≤ warpActual V₁ τ n z ∧ warpActual V₁ τ n z ≤ B z :=
    fun n z => warp_majorant p (mul_nonneg (by norm_num) c.1.le) e
      (spool_conserved _ _) (spool_paid p c (V₁ n) n) z
  exact ⟨B,warp_cost p _ _,a,fun z =>
    ⟨ge_of_tendsto' (warp_point p h r z τ) fun n => (a n z).1,
     le_of_tendsto' (warp_point p h r z τ) fun n => (a n z).2⟩⟩

theorem warp_total (p : DensityList f) (h : WeftFirst f ρ V₁)
    (r : 0 < ρ) (e : 0 < τ) :
    Summable (warpLimit f ρ τ) ∧
    Tendsto (fun n => ∑' z, warpActual V₁ τ n z) atTop (𝓝 (∑' z, warpLimit f ρ τ z)) := by
  obtain ⟨B,k,b,d⟩ := warp_envelope p h r e
  refine ⟨Summable.of_nonneg_of_le (fun z => (d z).1) (fun z => (d z).2) k,?_⟩
  refine tendsto_tsum_of_dominated_convergence k (fun z => warp_point p h r z τ) ?_
  refine Eventually.of_forall fun n z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (b n z).1]
  exact (b n z).2

theorem warp_norm (p : DensityList f) (h : WeftFirst f ρ V₁)
    (r : 0 < ρ) (e : 0 < τ) :
    Tendsto (fun n => ∑' z, |warpActual V₁ τ n z - warpLimit f ρ τ z|) atTop (𝓝 0) := by
  obtain ⟨B,k,b,d⟩ := warp_envelope p h r e
  have t := tendsto_tsum_of_dominated_convergence (𝓕:=atTop)
    (f:=fun n z => |warpActual V₁ τ n z - warpLimit f ρ τ z|)
    (g:=fun _ => (0:ℝ)) (k.add k)
  simp only [tsum_zero] at t
  refine t (fun z => ?_) (Eventually.of_forall fun n z => ?_)
  · have j := ((warp_point p h r z τ).sub_const (warpLimit f ρ τ z)).abs
    rw [sub_self,abs_zero] at j
    exact j
  rw [Real.norm_eq_abs,abs_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (b n z).1,abs_of_nonneg (d z).1]
  exact add_le_add (b n z).2 (d z).2

end CollatzConjecture.Ceiling.OddThresholdGain

namespace CollatzConjecture.Ceiling.OddThresholdGain
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ParentBalanceReserve CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare AdjacentGenerationBalance
open RayAccounting (oddStem visit_nonneg visit_fork)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

variable {τ : ℝ} {V₁ : ℕ → Finset ℕ}
variable {φ : ℝ → ℝ}

lemma warp_trim (a : φ 0=0) (S : Finset ℕ) (n z : ℕ) :
    (∑ u ∈ parents (2*z) z, φ (spoolFeed S n u)) =
    ∑ u ∈ (range (spoolStop S n)).filter (fun u => collatzStep u = z),
      φ (spoolFeed S n u) := by
  symm
  apply sum_subset
  · exact fun _ h => loom_par.mpr (mem_filter.mp h).2
  intro u m h
  have b : spoolStop S n ≤ u :=
    Nat.le_of_not_gt fun t => h (mem_filter.mpr ⟨mem_range.mpr t,loom_par.mp m⟩)
  rw [(spool_both b).2,a]

lemma warp_fibers (a : φ 0=0) (S : Finset ℕ) (n : ℕ) :
    (∑ z ∈ range (spoolEnd S n), ∑ u ∈ parents (2*z) z, φ (spoolFeed S n u)) =
    ∑ u ∈ range (spoolEnd S n), φ (spoolFeed S n u) := by
  have h : ∀ i ∈ range (spoolStop S n), collatzStep i ∈ range (spoolEnd S n) := by
    intro i m
    rw [mem_range] at m ⊢
    unfold collatzStep spoolEnd
    split <;> omega
  simp_rw [warp_trim a]
  rw [sum_fiberwise_of_maps_to h]
  refine sum_subset (range_mono (by unfold spoolEnd;omega)) ?_
  intro u _ q
  rw [(spool_both (Nat.le_of_not_gt (fun b => q (mem_range.mpr b)))).2,a]

noncomputable def warpGain (φ : ℝ → ℝ) (S : Finset ℕ) (n : ℕ) :=
  ∑ z ∈ ((range (spoolEnd S n)).filter Odd).erase 1,
    (φ (spoolRow S (n+1) z) - φ (spoolRow S n z))

lemma warp_center (φ : ℝ → ℝ) (S : Finset ℕ) (n : ℕ) :
    (∑ z ∈ (range (spoolEnd S n)).filter Odd,
      (φ (spoolRow S (n+1) z) - φ (spoolRow S n z))) =
    warpGain φ S n + (φ (spoolRow S (n+1) 1) - φ (spoolRow S n 1)) := by
  have a : 1 ∈ (range (spoolEnd S n)).filter Odd :=
    mem_filter.mpr ⟨mem_range.mpr (by unfold spoolEnd;omega),odd_one⟩
  exact (sum_erase_add _ _ a).symm

lemma warp_read_gain (a : φ 0=0) (S : Finset ℕ) (n : ℕ) :
    (∑' z, (φ (spoolRow S (n+1) z) - ∑ u ∈ parents (2*z) z, φ (spoolFeed S n u))) =
    warpGain φ S n + (φ (spoolRow S (n+1) 1) - φ (spoolRow S n 1)) := by
  rw [← warp_center,tsum_eq_sum (s:=range (spoolEnd S n)),sum_filter]
  · rw [sum_sub_distrib,warp_fibers a,← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by by_cases o : Odd z <;> simp [spoolFeed,o]
  intro z q
  have b : spoolEnd S n ≤ z := Nat.le_of_not_gt fun v => q (mem_range.mpr v)
  have k : spoolStop S n ≤ z := by unfold spoolEnd at b;omega
  rw [(spool_both k).1,a,sum_eq_zero,sub_zero]
  intro u h
  have t := loom_par.mp h
  have c : spoolStop S n ≤ u := by
    unfold collatzStep at t
    unfold spoolEnd at b
    split at t <;> omega
  rw [(spool_both c).2,a]

theorem warp_gain_eq (V₁ : ℕ → Finset ℕ) (e : 0 < τ) (n : ℕ) :
    (∑' z, warpActual V₁ τ n z) = warpGain (warpRise τ) (V₁ n) n +
      (warpRise τ (spoolRow (V₁ n) (n+1) 1) - warpRise τ (spoolRow (V₁ n) n 1)) := by
  have a : warpRise τ 0=0 := by rw [warpRise,min_eq_right e.le,sub_self]
  rw [← warp_read_gain a]
  exact tsum_congr fun z => warp_rise_read (spool_conserved _ _) τ z

end CollatzConjecture.Ceiling.OddThresholdGain

namespace CollatzConjecture.Ceiling.OddThresholdGain
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ParentBalanceReserve CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare AdjacentGenerationBalance
open RayAccounting (oddStem visit_nonneg visit_fork)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

variable {τ : ℝ} {V₁ : ℕ → Finset ℕ}

lemma warp_1 : Cyclic 1 := ⟨3,by decide,by decide⟩
lemma warp_8 : Door 8 := Cyclic.door (u:=1) warp_1 (by decide)

lemma warp_increment (S : Finset ℕ) (n : ℕ) :
    spoolRow S (n+1) 1 - spoolRow S n 1 = spoolRow S (n+1) 8 := by
  have a : parents (2*1) 1 = {2} := by
    ext x;rw [loom_par,mem_singleton];simp only [collatzStep,Nat.even_iff];split <;> omega
  have b : parents (2*2) 2 = {4} := by
    ext x;rw [loom_par,mem_singleton];simp only [collatzStep,Nat.even_iff];split <;> omega
  have c : parents (2*4) 4 = {1,8} := by
    ext x;rw [loom_par,mem_insert,mem_singleton];simp only [collatzStep,Nat.even_iff];split <;> omega
  rw [spool_conserved S n 1,a,sum_singleton,spool_even (by decide : Even 2),
    spool_conserved S n 2,b,sum_singleton,spool_even (by decide : Even 4),
    spool_conserved S n 4,c,sum_pair (by decide),spool_even (by decide : Even 8),
    spoolFeed,ite_eq_left odd_one,add_sub_cancel_left]

lemma warp_fixed_8 (p : DensityList f) (h : WeftFirst f ρ V₁) (r : 0 < ρ) :
    Tendsto (fun n => spoolRow (V₁ n) (n+1) 8) atTop (𝓝 (ρ * f 8)) :=
  weft_raw p warp_8.1 (weft_odd h 0) r.le

lemma warp_central_rise (p : DensityList f) (h : WeftFirst f ρ V₁) (r : 0 < ρ) (τ : ℝ) :
    Tendsto (fun n => warpRise τ (spoolRow (V₁ n) (n+1) 1) -
      warpRise τ (spoolRow (V₁ n) n 1)) atTop (𝓝 (ρ * f 8)) := by
  refine (warp_fixed_8 p h r).congr' ?_
  filter_upwards [warp_full p warp_1 (by decide) h r 0 τ,
    warp_full p warp_1 (by decide) h r 1 τ] with n a b
  rw [Nat.sub_zero] at a
  rw [Nat.add_sub_cancel] at b
  rw [warpRise,warpRise,min_eq_left a,min_eq_left b,sub_sub_sub_cancel_right,
    warp_increment]

theorem warp_gain (p : DensityList f) (h : WeftFirst f ρ V₁) (r : 0 < ρ) (e : 0 < τ) :
    Tendsto (fun n => warpGain (warpRise τ) (V₁ n) n) atTop
      (𝓝 ((∑' z, warpLimit f ρ τ z) - ρ * f 8)) := by
  refine (((warp_total p h r e).2).sub (warp_central_rise p h r τ)).congr fun n => ?_
  rw [warp_gain_eq _ e,add_sub_cancel_right]

end CollatzConjecture.Ceiling.OddThresholdGain

namespace CollatzConjecture.Ceiling.OddThresholdGain
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ParentBalanceReserve CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare AdjacentGenerationBalance
open RayAccounting (oddStem visit_nonneg visit_fork)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

variable {τ : ℝ} {V₁ : ℕ → Finset ℕ}

lemma warp_doors (m : i ∈ parents (2*z) z) (v : Cyclic i) :
    loomDoors z = (parents (2*z) z).erase i := by
  ext j
  rw [loomDoors,mem_filter,mem_erase]
  have r := loom_par.mp m
  have a : Cyclic z := v.forward ⟨1,r⟩
  refine ⟨fun h => ⟨?_,h.1⟩,fun h => ⟨h.2,?_,?_⟩⟩
  · exact fun b => h.2.1 (b.symm ▸ v)
  · exact fun t => h.1 (t.injective v ((loom_par.mp h.2).trans r.symm))
  rw [loom_par.mp h.2]
  exact a

lemma warp_fees (p : DensityList f) (z : ℕ) :
    (∑ u ∈ parents (2*z) z, f u) - f z = loomFee f z := by
  by_cases a : Cyclic z
  · obtain ⟨i,m,v,_⟩ := loom_cycle a
    rw [loomFee,warp_doors m v,← sum_erase_add _ _ m,loom_cycle_eq p v (loom_par.mp m),
      add_sub_cancel_right]
  have b : loomDoors z = ∅ := by
    refine filter_false_of_mem fun u h k => a ?_
    have w := k.2
    rw [loom_par.mp h] at w
    exact w
  rw [← weft_equal p a,sub_self,loomFee,b,sum_empty]

theorem warp_fee (p : DensityList f) (r : 0 ≤ ρ) (l : ρ ≤ τ) (z : ℕ) :
    warpLimit f ρ τ z = ρ * loomFee f z := by
  have b (x : ℕ) : ρ*f x ≤ τ := (mul_le_of_le_one_right r (loom_one p x)).trans l
  simp only [warpLimit,min_eq_right (b _)]
  rw [← mul_sum,← mul_sub,warp_fees p]

noncomputable def warpForeign (f : ℕ → ℝ) := (∑' z, loomFee f z) - f 8

theorem warp_plateau (p : DensityList f) (h : WeftFirst f ρ V₁)
    (r : 0 < ρ) (l : ρ ≤ τ) :
    Tendsto (fun n => warpGain (warpRise τ) (V₁ n) n) atTop (𝓝 (ρ * warpForeign f)) := by
  have q := warp_gain p h r (r.trans_le l)
  simp_rw [warp_fee p r.le l,tsum_mul_left,← mul_sub] at q
  exact q

end CollatzConjecture.Ceiling.OddThresholdGain

namespace CollatzConjecture.Ceiling.OddThresholdGain
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ParentBalanceReserve CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare AdjacentGenerationBalance
open RayAccounting (oddStem visit_nonneg visit_fork)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

variable {τ : ℝ} {V₁ : ℕ → Finset ℕ} {μ : (Set ℕ → Prop) → ℝ}

def warpH (x : ℝ) := x*min 1 x

lemma warp_split (x : ℝ) : warpH x = loomCap x + warpRise 1 x := by
  unfold warpH loomCap warpRise
  rcases le_total x 1 with q|q
  · rw [min_eq_right q]
    ring
  rw [min_eq_left q]
  ring

lemma warp_gains (S : Finset ℕ) (n : ℕ) :
    warpGain warpH S n = warpGain loomCap S n + warpGain (warpRise 1) S n := by
  unfold warpGain
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [warp_split,warp_split]
  ring

theorem warp_h (p : DensityList f) (w : CommonLaw μ) (h : WeftFirst f ρ V₁)
    (r : 0 < ρ) (l : ρ ≤ 1) :
    Tendsto (fun n => warpGain warpH (V₁ n) n) atTop
      (𝓝 (ρ^2 * μ Set.Infinite + ρ * warpForeign f)) := by
  refine ((weft_pair p w h r l).1.add (warp_plateau p h r l)).congr' ?_
  filter_upwards [weft_full p warp_1 h r 0,weft_full p warp_1 h r 1] with n a b
  rw [Nat.sub_zero] at a
  rw [Nat.add_sub_cancel] at b
  rw [warp_gains,spoolGain,warp_center,loomCap,loomCap,min_eq_left a,min_eq_left b,
    sub_self,add_zero]

lemma warp_zero_eq (S : Finset ℕ) (n : ℕ) :
    warpGain (warpRise 0) S n = - spoolRow S (n+1) 8 := by
  have a : ∑' z, (warpRise 0 (spoolRow S (n+1) z) -
      ∑ u ∈ parents (2*z) z, warpRise 0 (spoolFeed S n u)) = 0 := by
    refine (tsum_congr (g:=fun _ => (0:ℝ)) fun z => ?_).trans tsum_zero
    rw [← warp_rise_read (spool_conserved _ _),warpRead,
      min_eq_left (spool_row_nn ..),sum_eq_zero (fun u _ => min_eq_left (spool_feed_nn ..)),
      sub_zero]
  rw [warp_read_gain (φ:=warpRise 0) (by simp [warpRise]),warpRise,warpRise,
    min_eq_left (spool_row_nn ..),min_eq_left (spool_row_nn ..),sub_zero,sub_zero,
    warp_increment] at a
  exact eq_neg_of_add_eq_zero_left a

theorem warp_zero (p : DensityList f) (h : WeftFirst f ρ V₁) (r : 0 < ρ) :
    Tendsto (fun n => warpGain (warpRise 0) (V₁ n) n) atTop (𝓝 (-(ρ*f 8))) :=
  (warp_fixed_8 p h r).neg.congr fun n => (warp_zero_eq _ n).symm

end CollatzConjecture.Ceiling.OddThresholdGain
