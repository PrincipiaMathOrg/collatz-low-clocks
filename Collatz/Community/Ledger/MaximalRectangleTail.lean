import Collatz.Community.Ledger.LocalRectangleBalance
import Collatz.Community.Ledger.ParentBalancePowers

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
# Rectangular suprema inside the entire balance tail

Tail comparison (2) of n-c1c46c7f72 and convergence under independent
sample sizes on every row. Uses the pointwise comparison from
LocalRectangleBalance, the s-power input of ParentBalancePowers, and
the community limiting common-set law in CommonOrbitPower.

* canton_magnet. The gap between the limiting obstruction and the
  signed comparison through K, K at least four, is comparable up to
  one absolute constant with the sum over z > K of the supremal
  absolute rectangular balance, with two freely chosen sample sizes
  at every site. The shift has multiplicity at most six.
* canton_powers transfers every summable positive power at the same
  cutoff, including 19/20 by canton_summable.
* canton_moving and canton_power_limit. Take the supremum of the
  error at every site above two sample-size lower bounds, then the
  entire sum of powers. The limit is zero. It suffices that the
  lower bound tends to infinity on each fixed positive site.
* canton_uniform applies this to the signed score at every large
  cutoff at once, with a different rectangle at each site.

All rows use unrestricted eventual visits. The observed clock cuts
of n-5a1f5aeb41 require an additional argument. No rate of convergence
or vanishing of the obstruction is proved here.
-/

namespace CollatzConjecture.Ceiling.MaximalRectangleTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier LocalRectangleBalance ParentBalancePowers CommonOrbitPower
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


/-- Over any row there are at most five dyadic preimages and at
most one preimage in the remaining progression. -/
lemma canton_fibre (S : Finset ℕ) (y : ℕ) :
    (S.filter fun z => whipcordShift z = y).card ≤ 6 := by
  have b : S.filter (fun z => whipcordShift z = y) ⊆
      {y,y/2,y/4,y/8,y/16,(y-4)/6} := by
    intro z h
    have e := (mem_filter.mp h).2
    simp only [mem_insert,mem_singleton]
    unfold whipcordShift at e
    split_ifs at e <;> omega
  refine (card_le_card b).trans ?_
  have j (u : ℕ) (T : Finset ℕ) (n : ℕ) (a : T.card ≤ n) : (insert u T).card ≤ n+1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ a)
  exact j _ _ 5 (j _ _ 4 (j _ _ 3 (j _ _ 2 (card_le_two))))

lemma canton_list (S : Finset ℕ) (q : ∀ z, 0 ≤ f z) :
    ∑ z ∈ S, f (whipcordShift z) ≤ 6 * ∑ z ∈ S.image whipcordShift, f z := by
  have h : ∀ z ∈ S, whipcordShift z ∈ S.image whipcordShift :=
    fun z b => mem_image_of_mem _ b
  rw [← sum_fiberwise_of_maps_to' h f,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast canton_fibre S y) (q y)

lemma canton_sum (p : Summable f) (q : ∀ z, 0 ≤ f z) :
    Summable (fun z => f (whipcordShift z)) ∧
    ∑' z, f (whipcordShift z) ≤ 6 * ∑' z, f z := by
  have w (S : Finset ℕ) : ∑ z ∈ S, f (whipcordShift z) ≤ 6 * ∑' z, f z :=
    (canton_list S q).trans (mul_le_mul_of_nonneg_left
      (p.sum_le_tsum _ (fun z _ => q z)) (by norm_num))
  have a : Summable (fun z => f (whipcordShift z)) :=
    summable_of_sum_le (fun z => q _) w
  exact ⟨a,a.tsum_le_of_sum_le w⟩

noncomputable def cantonCut (K : ℕ) (f : ℕ → ℝ) (z : ℕ) : ℝ :=
  if K < z then f z else 0

lemma canton_nn (a : ∀ z, 0 < z → 0 ≤ w z) (K z : ℕ) : 0 ≤ cantonCut K w z := by
  unfold cantonCut
  split
  · exact a z (by omega)
  exact le_rfl

lemma canton_cut (q : ∀ z, 0 ≤ f z) (p : Summable f) (K : ℕ) :
    Summable (cantonCut K f) :=
  Summable.of_nonneg_of_le (canton_nn (fun z _ => q z) K)
    (fun z => by unfold cantonCut; split; exact le_rfl; exact q z) p

end CollatzConjecture.Ceiling.MaximalRectangleTail

namespace CollatzConjecture.Ceiling.MaximalRectangleTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier LocalRectangleBalance ParentBalancePowers CommonOrbitPower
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


lemma canton_comparison (q : ∀ z, 0 ≤ f z) (u : ∀ z, 0 < z → f z ≤ w z)
    (b : 0 < B) (v : ∀ z, 0 < z → w z ≤ B * f (whipcordShift z))
    (p : Summable f) (K : ℕ) :
    Summable (cantonCut K w) ∧
    ∑' z, cantonCut K f z ≤ ∑' z, cantonCut K w z ∧
    ∑' z, cantonCut K w z ≤ (6*B) * ∑' z, cantonCut K f z := by
  have t := canton_cut q p K
  have a := canton_nn (w:=f) (fun z _ => q z) K
  obtain ⟨r,l⟩ := canton_sum t a
  have d (z : ℕ) : cantonCut K f z ≤ cantonCut K w z := by
    unfold cantonCut
    split
    · exact u z (by omega)
    exact le_rfl
  have g (z : ℕ) : cantonCut K w z ≤ B * cantonCut K f (whipcordShift z) := by
    by_cases h : K < z
    · rw [cantonCut,ite_eq_left h,cantonCut,ite_eq_left (h.trans_le (whipcord_le z))]
      exact v z (by omega)
    rw [cantonCut,ite_eq_right h]
    exact mul_nonneg b.le (a _)
  have m := r.mul_left B
  have j := Summable.of_nonneg_of_le (fun z => (a z).trans (d z)) g m
  refine ⟨j,t.tsum_le_tsum d j,(j.tsum_le_tsum g m).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left l b.le).trans_eq (by ring)

noncomputable def cantonPower (f : ℕ → ℝ) (s : ℝ) (z : ℕ) :=
  |targetBalance f z| ^ s

noncomputable def cantonPeak (s : ℝ) (z : ℕ) := whipcordPeak z ^ s

/-- At every exponent, the tails compare at exactly the same height K. -/
theorem canton_powers :
    ∃ B : ℝ, 0 < B ∧ ∀ f, DensityList f → ∀ s : ℝ, 0 < s →
    Summable (cantonPower f s) → ∀ K,
    Summable (cantonCut K (cantonPeak s)) ∧
    ∑' z, cantonCut K (cantonPower f s) z ≤ ∑' z, cantonCut K (cantonPeak s) z ∧
    ∑' z, cantonCut K (cantonPeak s) z ≤ 6 * B^s * ∑' z, cantonCut K (cantonPower f s) z := by
  obtain ⟨D,d,g⟩ := whipcord_sandwich
  refine ⟨D,d,fun f p s h q K => canton_comparison
    (fun z => Real.rpow_nonneg (abs_nonneg _) _)
    (fun z l => Real.rpow_le_rpow (abs_nonneg _) (g f p l).1 h.le)
    (Real.rpow_pos_of_pos d s) ?_ q K⟩
  intro z l
  obtain ⟨a,b⟩ := g f p l
  have t := Real.rpow_le_rpow ((abs_nonneg _).trans a) b h.le
  rw [Real.mul_rpow d.le (abs_nonneg _)] at t
  exact t

theorem canton_summable (p : DensityList f) :
    Summable (cantonCut 0 (cantonPeak (19/20))) := by
  obtain ⟨_,_,u⟩ := canton_powers
  exact (u _ p _ (by norm_num : (0:ℝ) < 19/20) (poplar_power p) 0).1

end CollatzConjecture.Ceiling.MaximalRectangleTail

namespace CollatzConjecture.Ceiling.MaximalRectangleTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier LocalRectangleBalance ParentBalancePowers CommonOrbitPower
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


variable {μ : (Set ℕ → Prop) → ℝ}

lemma canton_true (p : DensityList f) : Summable (fun z => |targetBalance f z|) := by
  refine Summable.of_nonneg_of_le (fun z => abs_nonneg _) (fun z => ?_) (poplar_power p)
  have a : |targetBalance f z| ≤ 1 :=
    le_of_tendsto' (balance_limit p z).abs (fun N => poplar_unit N z)
  exact Real.self_le_rpow_of_le_one (abs_nonneg _) a (by norm_num)

lemma canton_interval (f : ℕ → ℝ) (k : 4 ≤ K) (l : K ≤ N) :
    ∑ z ∈ range (N+1), cantonCut K (fun z => |targetBalance f z|) z =
      targetExcess N f - targetExcess K f := by
  have a := sum_range_sub_sum_range (f:=fun z => |targetBalance f z|)
    (Nat.succ_le_succ l)
  have h (n : ℕ) (u : 4 ≤ n) :
      (∑ z ∈ range (n+1), |targetBalance f z|) =
        (∑ z ∈ (range (n+1)).erase 4, |targetBalance f z|) + |targetBalance f 4| :=
    (sum_erase_add _ _ (mem_range.mpr (by omega : 4 < n+1))).symm
  rw [h N (k.trans l),h K k,sum_filter] at a
  unfold cantonCut targetExcess
  rw [sub_sub_sub_cancel_right]
  exact a.symm.trans (add_sub_add_right_eq_sub ..)

/-- The target deficit equals the entire remaining absolute tail.
No atom at height zero is included. -/
theorem canton_gap (p : DensityList f) (h : CommonLaw μ) (k : 4 ≤ K) :
    ∑' z, cantonCut K (fun z => |targetBalance f z|) z =
      obstruction μ - targetExcess K f := by
  have b := canton_cut (fun z => abs_nonneg _) (canton_true p) K
  refine tendsto_nhds_unique
    (b.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) ?_
  refine ((excess_limit p h).sub_const (targetExcess K f)).congr' ?_
  filter_upwards [eventually_ge_atTop K] with n a using (canton_interval f k a).symm

/-- At each height, the supremum inside the sum costs an absolute
factor on the gap. This leaves the value of the obstruction open. -/
theorem canton_magnet :
    ∃ B : ℝ, 0 < B ∧ ∀ f, DensityList f → ∀ μ, CommonLaw μ → ∀ K, 4 ≤ K →
      Summable (cantonCut K whipcordPeak) ∧
      obstruction μ - targetExcess K f ≤ ∑' z, cantonCut K whipcordPeak z ∧
      ∑' z, cantonCut K whipcordPeak z ≤ B * (obstruction μ - targetExcess K f) := by
  obtain ⟨D,d,g⟩ := whipcord_sandwich
  refine ⟨6*D,by positivity,?_⟩
  intro f p μ h K k
  rw [← canton_gap p h k]
  exact canton_comparison (fun z => abs_nonneg _) (fun z l => (g f p l).1)
    d (fun z l => (g f p l).2) (canton_true p) K

end CollatzConjecture.Ceiling.MaximalRectangleTail

namespace CollatzConjecture.Ceiling.MaximalRectangleTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier LocalRectangleBalance ParentBalancePowers CommonOrbitPower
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


lemma canton_pair_limit (p : DensityList f) (z : ℕ) :
    Tendsto (fun r : ℕ × ℕ => whipcordRow r.1 r.2 z) atTop (𝓝 (targetBalance f z)) := by
  have a : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have b : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have e (u : ℕ) := ((p u).comp a).mul ((p u).comp b)
  have r := (e z).sub (tendsto_finsetSum (parents (2*z) z) (fun u _ => e u))
  simpa only [Function.comp_def,whipcordRow,targetBalance,densitiesAt,sq] using r

noncomputable def cantonError (f : ℕ → ℝ) (K z : ℕ) : ℝ :=
  ⨆ r : ℕ × ℕ, |whipcordRow (K+r.1) (K+r.2) z - targetBalance f z|

lemma canton_price (p : DensityList f) (l : 0 < z) (M N : ℕ) :
    |whipcordRow M N z - targetBalance f z| ≤ 2*whipcordPeak z := by
  obtain ⟨_,_,a⟩ := whipcord_sandwich
  refine (abs_sub ..).trans ?_
  rw [two_mul]
  exact add_le_add (whipcord_peak p l M N) (a f p l).1

lemma canton_error (p : DensityList f) (l : 0 < z) (K : ℕ) :
    (∀ M ≥ K, ∀ N ≥ K, |whipcordRow M N z - targetBalance f z| ≤ cantonError f K z) ∧
    0 ≤ cantonError f K z ∧ cantonError f K z ≤ 2*whipcordPeak z := by
  have b : BddAbove (Set.range (fun r : ℕ × ℕ =>
      |whipcordRow (K+r.1) (K+r.2) z - targetBalance f z|)) := by
    refine ⟨2*whipcordPeak z,?_⟩
    rintro _ ⟨r,rfl⟩
    exact canton_price p l _ _
  have t (r : ℕ × ℕ) := le_ciSup b r
  refine ⟨?_,(abs_nonneg _).trans (t (0,0)),ciSup_le fun _ => canton_price p l _ _⟩
  intro M u N v
  simpa only [cantonError,Nat.add_sub_of_le u,Nat.add_sub_of_le v] using t (M-K,N-K)

lemma canton_vanish (p : DensityList f) (l : 0 < z) :
    Tendsto (fun K => cantonError f K z) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨⟨M,N⟩,g⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (canton_pair_limit p z) _ (half_pos e))
  filter_upwards [eventually_ge_atTop (max M N)] with K k
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (canton_error p l K).2.1]
  refine lt_of_le_of_lt ?_ (half_lt_self e)
  apply ciSup_le
  intro r
  have t := g (K+r.1,K+r.2) (Prod.mk_le_mk.mpr ⟨by omega,by omega⟩)
  rw [Real.dist_eq] at t
  exact t.le

end CollatzConjecture.Ceiling.MaximalRectangleTail

namespace CollatzConjecture.Ceiling.MaximalRectangleTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier LocalRectangleBalance ParentBalancePowers CommonOrbitPower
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


noncomputable def cantonPowerError (f : ℕ → ℝ) (s : ℝ) (K z : ℕ) :=
  if 0 < z then cantonError f K z ^ s else 0

lemma canton_dominate (p : DensityList f) (h : 0 < ρ) (K z : ℕ) :
    0 ≤ cantonPowerError f ρ K z ∧
    cantonPowerError f ρ K z ≤ (2:ℝ)^ρ * cantonCut 0 (cantonPeak ρ) z := by
  unfold cantonPowerError cantonCut cantonPeak
  split
  next b =>
    obtain ⟨_,u,v⟩ := canton_error p b K
    have d := Real.rpow_le_rpow u v h.le
    have g := (abs_nonneg _).trans (whipcord_peak p b 1 1)
    rw [Real.mul_rpow (by norm_num) g] at d
    exact ⟨Real.rpow_nonneg u _,d⟩
  simp

/-- Only pointwise growth in the lower sample sizes. The moving
tail can use observations of arbitrarily small size. -/
theorem canton_moving (p : DensityList f) (h : 0 < ρ) (q : Summable (cantonPower f ρ))
    (m : ℕ → ℕ → ℕ) (u : ∀ z, 0 < z → Tendsto (fun n => m n z) atTop atTop) :
    (∀ n, Summable (fun z => cantonPowerError f ρ (m n z) z)) ∧
    Tendsto (fun n => ∑' z, cantonPowerError f ρ (m n z) z) atTop (𝓝 0) := by
  obtain ⟨_,_,a⟩ := canton_powers
  have b := (a _ p _ h q 0).1.mul_left ((2:ℝ)^ρ)
  refine ⟨fun n => Summable.of_nonneg_of_le (fun z => (canton_dominate p h (m n z) z).1)
    (fun z => (canton_dominate p h (m n z) z).2) b,?_⟩
  have d (z : ℕ) : Tendsto (fun n => cantonPowerError f ρ (m n z) z) atTop (𝓝 0) := by
    rcases z.eq_zero_or_pos with rfl|e
    · simpa only [cantonPowerError,lt_self_iff_false,ite_false] using
        (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
    simpa only [Function.comp_def,cantonPowerError,ite_eq_left e,Real.zero_rpow h.ne'] using
      (((canton_vanish p e).comp (u z e)).rpow_const (p:=ρ) (Or.inr h.le))
  have g : ∀ᶠ n : ℕ in atTop, ∀ z, ‖cantonPowerError f ρ (m n z) z‖ ≤
      (2:ℝ)^ρ * cantonCut 0 (cantonPeak ρ) z := by
    filter_upwards with n z
    obtain ⟨l,r⟩ := canton_dominate p h (m n z) z
    rw [Real.norm_eq_abs,abs_of_nonneg l]
    exact r
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f:=fun n z => cantonPowerError f ρ (m n z) z) (g:=fun _ => 0) b d g

/-- Uniform in the entire choice of two sample sizes for each site.
The lower bound K on both sides tends to infinity. -/
theorem canton_converges (p : DensityList f) (h : 0 < ρ) (q : Summable (cantonPower f ρ)) :
    (∀ K, Summable (cantonPowerError f ρ K)) ∧
    Tendsto (fun K => ∑' z, cantonPowerError f ρ K z) atTop (𝓝 0) :=
  canton_moving p h q (fun n _ => n) (fun _ _ => tendsto_id)

theorem canton_power_limit (p : DensityList f) :
    Tendsto (fun K => ∑' z, cantonPowerError f (19/20) K z) atTop (𝓝 0) :=
  (canton_converges p (by norm_num : (0:ℝ) < 19/20) (poplar_power p)).2

theorem canton_abs_limit (p : DensityList f) :
    (∀ K, Summable (cantonPowerError f 1 K)) ∧
    Tendsto (fun K => ∑' z, cantonPowerError f 1 K z) atTop (𝓝 0) := by
  refine canton_converges p (by norm_num) ?_
  unfold cantonPower
  simpa only [Real.rpow_one] using canton_true p

end CollatzConjecture.Ceiling.MaximalRectangleTail

namespace CollatzConjecture.Ceiling.MaximalRectangleTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier LocalRectangleBalance ParentBalancePowers CommonOrbitPower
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


lemma canton_point (p : DensityList f) (h : K ≤ M) (l : K ≤ N) (z : ℕ) :
    |whipcordRow M N z - targetBalance f z| ≤ cantonPowerError f 1 K z := by
  rcases z.eq_zero_or_pos with rfl|e
  · have g : parents (2*0) 0 = {0} := by
      ext u
      simp [parents,collatzStep]
      rintro rfl
      decide
    simp only [whipcordRow,targetBalance,g,sum_singleton,sq,sub_self,abs_zero]
    exact (canton_dominate p (by norm_num : (0:ℝ) < 1) K 0).1
  rw [cantonPowerError,ite_eq_left e,Real.rpow_one]
  exact (canton_error p e K).1 M h N l

end CollatzConjecture.Ceiling.MaximalRectangleTail

namespace CollatzConjecture.Ceiling.MaximalRectangleTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier LocalRectangleBalance ParentBalancePowers CommonOrbitPower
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


/-- The two sample sizes may depend on the target. At four use the
signed row. Elsewhere take absolute values. All visits use all dates. -/
noncomputable def cantonScore (H : ℕ) (u v : ℕ → ℕ) : ℝ :=
  (∑ z ∈ (range (H+1)).erase 4, |whipcordRow (u z) (v z) z|) + whipcordRow (u 4) (v 4) 4

lemma canton_reference (p : DensityList f) : targetBalance f 4 = -f 8^2 :=
  tendsto_nhds_unique (balance_limit p 4)
    (((p 8).pow 2).neg.congr fun N => (reference N).symm)

lemma canton_difference (p : DensityList f) (H : ℕ) (m u v : ℕ → ℕ)
    (a : ∀ z, m z ≤ u z) (b : ∀ z, m z ≤ v z) :
    |cantonScore H u v - targetExcess H f| ≤
      ∑ z ∈ insert 4 (range (H+1)), cantonPowerError f 1 (m z) z := by
  let S := (range (H+1)).erase 4
  have e : insert 4 (range (H+1)) = insert 4 S := by simp [S]
  rw [e,sum_insert (show 4 ∉ S by simp [S]),cantonScore,targetExcess,
    sub_eq_add_neg (∑ z ∈ (range (H+1)).erase 4, |targetBalance f z|),
    ← canton_reference p,add_sub_add_comm,← sum_sub_distrib,
    add_comm (cantonPowerError f 1 (m 4) 4)]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ =>
      (abs_abs_sub_abs_le ..).trans (canton_point p (a z) (b z) z)))
    (canton_point p (a 4) (b 4) 4))

/-- The failure score of the common law is unchanged by any
row-dependent choice of rectangles, uniformly above pointwise
diverging lower bounds, at any sufficiently high cutoff. -/
theorem canton_uniform {μ : (Set ℕ → Prop) → ℝ} (p : DensityList f)
    (h : CommonLaw μ) (m : ℕ → ℕ → ℕ)
    (q : ∀ z, 0 < z → Tendsto (fun n => m n z) atTop atTop) (r : 0 < ε) :
    ∀ᶠ n in atTop, ∀ H ≥ n, ∀ u v : ℕ → ℕ,
    (∀ z, m n z ≤ u z) → (∀ z, m n z ≤ v z) →
    |cantonScore H u v - obstruction μ| < ε := by
  have g : Summable (cantonPower f 1) := by
    unfold cantonPower
    simpa only [Real.rpow_one] using canton_true p
  obtain ⟨s,t⟩ := canton_moving p (by norm_num) g m q
  obtain ⟨L,l⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (excess_limit p h) _ (half_pos r))
  filter_upwards [eventually_ge_atTop L,t.eventually (gt_mem_nhds (half_pos r))] with n a b
  intro H c u v i j
  have d := l H (a.trans c)
  rw [Real.dist_eq] at d
  have e := (canton_difference p H (m n) u v i j).trans
    ((s n).sum_le_tsum _ (fun z _ => (canton_dominate p (by norm_num : (0:ℝ) < 1)
      (m n z) z).1))
  refine (abs_sub_le _ (targetExcess H f) _).trans_lt ?_
  exact (add_lt_add (e.trans_lt b) d).trans_eq (add_halves ε)

end CollatzConjecture.Ceiling.MaximalRectangleTail
