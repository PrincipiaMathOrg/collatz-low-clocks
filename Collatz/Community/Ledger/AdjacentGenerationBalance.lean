import Collatz.Community.Ledger.OddGenerationRows
import Collatz.Community.Ledger.RelativeCommonOrbit
import Collatz.Community.Ledger.SparseNonperiodicCover
import Collatz.Community.Ledger.HarmonicProgressions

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
# One finite input sample and two consecutive odd generations

The full-cutoff version of n-13fdb2d004, from OddGenerationRows and
CappedParentBalance. Let m=n+2. Take all odd x < 2^(12*m) with
weight 1/x. Compute spoolScore and spoolGain on generations m-1
and m with these same inputs. Include all the ordinary vertices
in the final run of halvings. The dummy zero loop cancels.

* weft_scores. The signed difference of the two capped square sums
  over odd vertices converges to scale^2 times the probability of
  a common infinite path. The sum of absolute ordinary balances
  less twice the fourth row tends to scale^2 times the full obstruction.
* weft_norm. The entire vector converges in absolute error.
* weft_test, weft_escape. The cofinal upper tests characterize
  convergence of all starts and boundedness, respectively.

The reusable hypothesis WeftFirst asks only for the reciprocal weight
of odd first hits at every fixed lag at fixed odd targets. The transfer
weft_two treats off-cycle even vertices by truncating the chain of
halving parents using mist_visits and the uniform off-cycle bound.
For cycles, count disjoint first hits followed by a fixed number of
laps. The cap saturates. For the stated input sample use the odd
progression window in HarmonicProgressions and HarmonicLevels.

The cofinal upper bound is open. The central cutoff version from the
paper is separate.
-/

namespace CollatzConjecture.Ceiling.AdjacentGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along visit_fork scale_small)
open FourthLevelFlux (scale scale_pos)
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



lemma weft_early (v : ¬Cyclic z) (x : ℕ) :
    ∀ᶠ i : ℕ in atTop, ¬reachesTarget (2^i*z) x := by
  by_cases r : reachesTarget z x
  · obtain ⟨j,r⟩ := r
    filter_upwards [eventually_gt_atTop j] with i h
    rintro ⟨k,b⟩
    have e : collatzStep^[i+k] x = z := by rw [Function.iterate_add_apply,b,spool_down]
    refine v ⟨i+k-j,by omega,?_⟩
    rw [show i+k = (i+k-j)+j by omega,Function.iterate_add_apply,r] at e
    exact e
  exact Eventually.of_forall fun i u => r (follows u ⟨i,spool_down i z⟩)

lemma weft_sample (v : ¬Cyclic z) (M : ℕ) :
    ∀ᶠ i : ℕ in atTop, positiveStartsFraction (reachesTarget (2^i*z)) M = 0 := by
  have t := (eventually_all_finset (Icc 1 M)).mpr (fun x _ => weft_early v x)
  filter_upwards [t] with i r
  rw [← total_norm,total,sum_eq_zero (fun x m => flag_no (r _ m)),zero_div]

theorem weft_tail (p : DensityList f) (v : ¬Cyclic z) :
    Tendsto (fun i : ℕ => f (2^i*z)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨B,_,h⟩ := mist_visits 1 (by norm_num : (0:ℝ) < 1)
  have w : Tendsto (fun t : ℕ => B/(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨t,a,b⟩ := (h.and (w.eventually (gt_mem_nhds e))).exists
  let M := 2^(1200*t)
  filter_upwards [weft_sample v M] with i u
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (visit_nonneg p _)]
  refine lt_of_le_of_lt (le_of_tendsto (p _) ?_) b
  filter_upwards [eventually_ge_atTop M] with n l
  have d := a n M l le_rfl (2^i*z)
  rw [u,mul_zero,zero_add,pow_one] at d
  exact d

end CollatzConjecture.Ceiling.AdjacentGenerationBalance

namespace CollatzConjecture.Ceiling.AdjacentGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along visit_fork scale_small)
open FourthLevelFlux (scale scale_pos)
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



lemma weft_flags (z x : ℕ) :
    flag (reachesTarget z x) ≤ flag (z=x) +
      ∑ u ∈ parents (2*z) z, flag (reachesTarget u x) := by
  by_cases e : reachesTarget z x
  · rw [flag_yes e]
    obtain ⟨i,r⟩ := e
    cases i with
    | zero =>
      have s : z=x := r.symm
      rw [flag_yes s]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => (flag_bounds _).1)
    | succ i =>
      rw [Function.iterate_succ_apply'] at r
      refine le_add_of_nonneg_of_le (flag_bounds _).1 ?_
      refine le_trans ?_ (single_le_sum (f:=fun u => flag (reachesTarget u x))
        (fun _ _ => (flag_bounds _).1) (loom_par.mpr r))
      rw [flag_yes (show reachesTarget (collatzStep^[i] x) x from ⟨i,rfl⟩)]
  rw [flag_no e]
  exact add_nonneg (flag_bounds _).1 (sum_nonneg fun _ _ => (flag_bounds _).1)

lemma weft_upper (p : DensityList f) (z : ℕ) :
    f z ≤ ∑ u ∈ parents (2*z) z, f u := by
  have t := tendsto_finsetSum (f:=fun u => predecessorFraction u)
    (parents (2*z) z) (fun u _ => p u)
  have w : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [← zero_add (∑ u ∈ parents (2*z) z, f u)]
  refine le_of_tendsto_of_tendsto' (p z) (w.add t) fun n => ?_
  simp only [predecessorFraction,← total_norm,← sum_div,← add_div,total]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := sum_le_sum (s:=Icc 1 n) fun x _ => weft_flags z x
  rw [sum_add_distrib,sum_comm (s:=Icc 1 n) (t:=parents (2*z) z)] at h
  refine h.trans (add_le_add_left ?_ _)
  by_cases a : z ∈ Icc 1 n
  · rw [sum_eq_single_of_mem z a]
    · exact (flag_bounds _).2
    exact fun x _ d => flag_no (Ne.symm d)
  rw [sum_eq_zero fun x m => flag_no (show z ≠ x from fun d => a (d.symm ▸ m))]
  exact zero_le_one

lemma weft_equal (p : DensityList f) (v : ¬Cyclic z) :
    f z = ∑ u ∈ parents (2*z) z, f u := by
  refine le_antisymm (weft_upper p z) ?_
  rcases loom_options z with a|⟨u,d,a⟩
  · rw [a,sum_singleton]
    exact visit_along p ⟨1,by simp [collatzStep]⟩
  rw [a,sum_pair d]
  exact visit_fork p v d (loom_par.mp (by rw [a];simp)) (by simp [collatzStep])

end CollatzConjecture.Ceiling.AdjacentGenerationBalance

namespace CollatzConjecture.Ceiling.AdjacentGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along visit_fork scale_small)
open FourthLevelFlux (scale scale_pos)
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


variable {J : ℕ → ℕ} {V₁ : ℕ → Finset ℕ}

def WeftOdd (f : ℕ → ℝ) (ρ : ℝ) (V₁ : ℕ → Finset ℕ) (J : ℕ → ℕ) :=
  ∀ y, Odd y → ¬Cyclic y →
    Tendsto (fun n => spoolRow (V₁ n) (J n) y) atTop (𝓝 (ρ * f y))

lemma weft_step (p : DensityList f) (v : ¬Cyclic z) (h : WeftOdd f ρ V₁ J) :
    Tendsto (fun n => spoolRow (V₁ n) (J n+1) z - spoolRow (V₁ n) (J n+1) (2*z))
      atTop (𝓝 (ρ*f z-ρ*f (2*z))) := by
  have b := weft_equal p v
  have a (n : ℕ) := spool_conserved (V₁ n) (J n) z
  rcases loom_options z with d|⟨u,n,d⟩
  · rw [d,sum_singleton] at b
    rw [b,sub_self]
    refine tendsto_const_nhds.congr fun i => ?_
    have t := a i
    rw [d,sum_singleton,spool_even (even_two_mul _)] at t
    rw [t,sub_self]
  obtain ⟨o,_⟩ := spool_branch n d
  have s : ¬Cyclic u :=
    fun r => v (r.forward ⟨1,loom_par.mp (by rw [d];simp)⟩)
  rw [d,sum_pair n] at b
  rw [b,mul_add,add_sub_cancel_right]
  refine (h u o s).congr fun i => ?_
  have t := a i
  rw [d,sum_pair n,spool_even (even_two_mul _),spoolFeed,ite_eq_left o] at t
  rw [t,add_sub_cancel_right]

lemma weft_extend (p : DensityList f) (v : ¬Cyclic z) (h : WeftOdd f ρ V₁ J) (i : ℕ) :
    Tendsto (fun n => spoolRow (V₁ n) (J n+1) z - spoolRow (V₁ n) (J n+1) (2^i*z))
      atTop (𝓝 (ρ*f z-ρ*f (2^i*z))) := by
  induction i with
  | zero =>
    simp only [pow_zero,one_mul,sub_self]
    exact tendsto_const_nhds
  | succ i t =>
    rw [pow_succ',mul_assoc]
    have w : ¬Cyclic (2^i*z) := fun c => v (c.forward ⟨i,spool_down _ _⟩)
    have a := t.add (weft_step p w h)
    rw [sub_add_sub_cancel] at a
    exact a.congr (fun n => sub_add_sub_cancel _ _ _)

end CollatzConjecture.Ceiling.AdjacentGenerationBalance

namespace CollatzConjecture.Ceiling.AdjacentGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along visit_fork scale_small)
open FourthLevelFlux (scale scale_pos)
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


variable {J : ℕ → ℕ} {V₁ : ℕ → Finset ℕ}

theorem weft_raw (p : DensityList f) (v : ¬Cyclic z) (h : WeftOdd f ρ V₁ J)
    (r : 0 ≤ ρ) :
    Tendsto (fun n => spoolRow (V₁ n) (J n+1) z) atTop (𝓝 (ρ*f z)) := by
  obtain ⟨C,c⟩ := dahlia_floor
  rw [Metric.tendsto_nhds]
  intro ε e
  have t := (weft_tail p v).const_mul (6*C+ρ)
  rw [mul_zero] at t
  obtain ⟨i,u⟩ := (t.eventually (gt_mem_nhds (half_pos e))).exists
  have w : ¬Cyclic (2^i*z) := fun c => v (c.forward ⟨i,spool_down _ _⟩)
  filter_upwards [Metric.tendsto_nhds.mp (weft_extend p v h i) _ (half_pos e)] with n a
  rw [Real.dist_eq,abs_lt] at a ⊢
  have b := spool_off p w c (V₁ n) (J n+1)
  have k := spool_row_nn (V₁ n) (J n+1) (2^i*z)
  have q := mul_nonneg r (visit_nonneg p (2^i*z))
  change (6*C+ρ)*f (2^i*z) < ε/2 at u
  constructor <;> linarith only [a,b,k,q,u]

lemma weft_cap (p : DensityList f) (v : ¬Cyclic z) (h : WeftOdd f ρ V₁ J)
    (r : 0 ≤ ρ) (l : ρ ≤ 1) :
    Tendsto (fun n => loomCap (spoolRow (V₁ n) (J n+1) z)) atTop (𝓝 (loomMark f ρ z)) := by
  have a : ρ*f z ≤ 1 := (mul_le_of_le_one_left (visit_nonneg p z) l).trans (loom_one p z)
  have t := (tendsto_const_nhds (x:=(1:ℝ)) |>.min (weft_raw p v h r)).pow 2
  rw [min_eq_right a] at t
  rw [loomMark,ite_eq_right v]
  exact t

end CollatzConjecture.Ceiling.AdjacentGenerationBalance

namespace CollatzConjecture.Ceiling.AdjacentGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along visit_fork scale_small)
open FourthLevelFlux (scale scale_pos)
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



lemma weft_back (g : Cyclic x) (q : reachesTarget z x) : reachesTarget x z := by
  obtain ⟨i,rfl⟩ := q
  exact vale_return g i

lemma weft_loop (o : Odd y) (g : Cyclic y) : ∃ t : ℕ, 0 < t ∧ oddAdvance^[t] y = y := by
  have u := weft_back g (clock_reach odd_advance_clock y 1)
  obtain ⟨j,h⟩ := (dahlia_odd o _).mp u
  change oddPath (oddAdvance y) j = y at h
  rw [oddPath,stem_odd (show Odd (oddAdvance y) from spool_odd o 1)] at h
  exact ⟨j+1,by omega,by rw [Function.iterate_succ_apply,h]⟩

lemma weft_unit (o : Odd y) (g : Cyclic y) : ¬3 ∣ y := by
  obtain ⟨t,a,h⟩ := weft_loop o g
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  rw [Function.iterate_succ_apply',oddAdvance] at h
  have v := T_odd (spool_odd o i)
  obtain ⟨k,u⟩ := spool_factor (T (oddAdvance^[i] y))
  rw [h] at u
  rintro ⟨b,w⟩
  have d : 3 ∣ T (oddAdvance^[i] y) := by
    exact ⟨2^k*b,by rw [u,w];ring⟩
  omega

lemma weft_positive (p : DensityList f) (o : Odd y) (g : Cyclic y) : 0 < f y := by
  obtain ⟨C,c⟩ := dahlia_floor
  have a := c.2 _ p y o (weft_unit o g)
  have l := o.pos
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) a) c.1.le

lemma weft_shift (u : reachesTarget z y) :
    ∃ d : ℕ, ∀ S n, 0 < n → spoolRow S n y ≤ spoolRow S (n+d) z := by
  obtain ⟨i,rfl⟩ := u
  induction i with
  | zero => exact ⟨0,fun _ _ _ => le_rfl⟩
  | succ i h =>
    obtain ⟨d,a⟩ := h
    rw [Function.iterate_succ_apply']
    by_cases o : Odd (collatzStep^[i] y)
    · refine ⟨d+1,fun S n q => ?_⟩
      have b := spool_along S (n+d) (collatzStep^[i] y)
      rw [spoolFeed,ite_eq_left o,Nat.add_assoc] at b
      exact (a S n q).trans b
    refine ⟨d,fun S n q => ?_⟩
    have e : 1 ≤ n+d := by omega
    have b := spool_along S (n+d-1) (collatzStep^[i] y)
    rw [spoolFeed,ite_eq_right o,Nat.sub_add_cancel e] at b
    exact (a S n q).trans b

end CollatzConjecture.Ceiling.AdjacentGenerationBalance

namespace CollatzConjecture.Ceiling.AdjacentGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along visit_fork scale_small)
open FourthLevelFlux (scale scale_pos)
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



noncomputable def weftHits (S : Finset ℕ) (k y : ℕ) := ∑ x ∈ S, ashWeight {y} k x

def WeftFirst (f : ℕ → ℝ) (ρ : ℝ) (V₁ : ℕ → Finset ℕ) :=
  ∀ y, Odd y → ∀ i : ℕ,
    Tendsto (fun n => weftHits (V₁ n) (n+2-i) y) atTop (𝓝 (ρ * f y))

lemma weft_first_eq (v : ¬Cyclic y) (o : Odd y) (S : Finset ℕ) (n : ℕ) :
    spoolRow S n y = weftHits S (n+1) y := by
  rw [spoolRow,ite_eq_right o.pos.ne']
  refine sum_congr rfl fun x _ => ?_
  by_cases b : Odd x
  · simp only [ashWeight,b,true_and,spool_hit_odd o b,dahlia_time b v]
  have s : ¬SpoolHit n x y := fun h => b h.1
  simp [s,ashWeight,b]

lemma weft_lap (o : Odd y) (l : 0 < t) (u : oddAdvance^[t] y = y) (n x : ℕ) :
    (if SpoolHit n x y then 1/(x:ℝ) else 0) +
      ashWeight {y} (n+t+1) x ≤
    (if SpoolHit (n+t) x y then 1/(x:ℝ) else 0) := by
  by_cases e : SpoolHit n x y
  · have a := (spool_hit_odd o e.1).mp e
    have r : SpoolHit (n+t) x y := (spool_hit_odd o e.1).mpr (by
      rw [show n+t+1=t+(n+1) by omega,Function.iterate_add_apply,a,u])
    have b : ¬AshHit {y} (n+t+1) x := fun h => h.2 (n+1) (by omega)
      (mem_singleton.mpr (by rw [oddPath,stem_odd e.1,a]))
    simp [e,r,ashWeight,b]
  rw [ite_eq_right e,zero_add,ashWeight]
  split
  · rename_i h
    have r : SpoolHit (n+t) x y := (spool_hit_odd o h.1).mpr (by
      have a := mem_singleton.mp h.2.1
      rwa [oddPath,stem_odd h.1] at a)
    rw [ite_eq_left r]
  split <;> positivity

lemma weft_add (o : Odd y) (l : 0 < t) (u : oddAdvance^[t] y = y)
    (S : Finset ℕ) (n : ℕ) :
    spoolRow S n y + weftHits S (n+t+1) y ≤ spoolRow S (n+t) y := by
  simp only [spoolRow,ite_eq_right o.pos.ne',spoolMass,weftHits,← sum_add_distrib]
  exact sum_le_sum fun x _ => weft_lap o l u n x

end CollatzConjecture.Ceiling.AdjacentGenerationBalance

namespace CollatzConjecture.Ceiling.AdjacentGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along visit_fork scale_small)
open FourthLevelFlux (scale scale_pos)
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


variable {V₁ : ℕ → Finset ℕ}

lemma weft_many (o : Odd y) (l : 0 < t) (u : oddAdvance^[t] y = y)
    (h : WeftFirst f ρ V₁) (b : 0 < ρ*f y) (a i : ℕ) :
    ∀ᶠ n in atTop, (a:ℝ)*(ρ*f y/2) ≤ spoolRow (V₁ n) (n+1-i) y := by
  induction a generalizing i with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact Eventually.of_forall fun _ => spool_row_nn _ _ _
  | succ a ih =>
    filter_upwards [ih (i+t),(h y o i).eventually (lt_mem_nhds (half_lt_self b)),
      eventually_ge_atTop (i+t)] with n g k v
    have d := weft_add o l u (V₁ n) (n+1-(i+t))
    rw [show n+1-(i+t)+t=n+1-i by omega,show n+1-i+1=n+2-i by omega] at d
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add g k.le).trans d

lemma weft_odd_full (p : DensityList f) (o : Odd y) (v : Cyclic y)
    (h : WeftFirst f ρ V₁) (r : 0 < ρ) (i : ℕ) :
    ∀ᶠ n in atTop, 1 ≤ spoolRow (V₁ n) (n+1-i) y := by
  have b := mul_pos r (weft_positive p o v)
  obtain ⟨t,l,u⟩ := weft_loop o v
  obtain ⟨a,s⟩ := exists_nat_gt (1/(ρ*f y/2))
  have g := (div_lt_iff₀ (half_pos b)).mp s
  filter_upwards [weft_many o l u h b a i] with n q
  exact g.le.trans q

lemma weft_full (p : DensityList f) (v : Cyclic z) (h : WeftFirst f ρ V₁)
    (r : 0 < ρ) (i : ℕ) :
    ∀ᶠ n in atTop, 1 ≤ spoolRow (V₁ n) (n+1-i) z := by
  rcases Nat.eq_zero_or_pos z with rfl|a
  · exact Eventually.of_forall fun n => by simp [spoolRow]
  have e : reachesTarget (oddStem z) z := odd_reached z 0
  obtain ⟨d,j⟩ := weft_shift (weft_back v e)
  filter_upwards [weft_odd_full p (visits_odd_stem a) (v.forward e) h r (i+d),
    eventually_gt_atTop (i+d)] with n g b
  have q := j (V₁ n) (n+1-(i+d)) (by omega)
  rw [show n+1-(i+d)+d=n+1-i by omega] at q
  exact g.trans q

end CollatzConjecture.Ceiling.AdjacentGenerationBalance

namespace CollatzConjecture.Ceiling.AdjacentGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along visit_fork scale_small)
open FourthLevelFlux (scale scale_pos)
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


variable {V₁ : ℕ → Finset ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma weft_odd (h : WeftFirst f ρ V₁) (i : ℕ) :
    WeftOdd f ρ V₁ (fun n => n-i) := by
  intro y o v
  refine (h y o (i+1)).congr' ?_
  filter_upwards [eventually_ge_atTop i] with n a
  rw [weft_first_eq v o,show n+2-(i+1) = n-i+1 by omega]

lemma weft_settled (p : DensityList f) (h : WeftFirst f ρ V₁)
    (r : 0 < ρ) (l : ρ ≤ 1) (i : ℕ) :
    LoomSettles f ρ (fun n => spoolRow (V₁ n) (n+1-i)) := by
  intro z
  by_cases v : Cyclic z
  · rw [loomMark,ite_eq_left v]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [weft_full p v h r i] with n b
    rw [loomCap,min_eq_left b,one_pow]
  refine (weft_cap p v (weft_odd h i) r.le l).congr' ?_
  filter_upwards [eventually_ge_atTop i] with n a
  rw [show n-i+1=n+1-i by omega]

theorem weft_two (p : DensityList f) (h : WeftFirst f ρ V₁)
    (r : 0 < ρ) (l : ρ ≤ 1) : SpoolSettled f ρ V₁ := by
  constructor
  · simpa only [Nat.add_sub_cancel] using weft_settled p h r l 1
  simpa only [Nat.sub_zero] using weft_settled p h r l 0

theorem weft_pair (p : DensityList f) (w : CommonLaw μ) (h : WeftFirst f ρ V₁)
    (r : 0 < ρ) (l : ρ ≤ 1) :
    Tendsto (fun n => spoolGain (V₁ n) n) atTop (𝓝 (ρ^2 * μ Set.Infinite)) ∧
    Tendsto (fun n => spoolScore (V₁ n) n) atTop (𝓝 (ρ^2 * obstruction μ)) :=
  ⟨spool_gain p w (weft_two p h r l),spool_score p w (weft_two p h r l)⟩

end CollatzConjecture.Ceiling.AdjacentGenerationBalance

namespace CollatzConjecture.Ceiling.AdjacentGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along visit_fork scale_small)
open FourthLevelFlux (scale scale_pos)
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



def weftSample (n : ℕ) := range (2^(12*(n+2)))

lemma weft_nn (k u x : ℕ) : 0 ≤ ashWeight {u} k x := by
  rw [ashWeight]
  split <;> positivity

lemma weft_compare (n y i : ℕ) :
    harmonicWindow {y} 1 0 1 (n+2-i) ≤ weftHits (weftSample n) (n+2-i) y ∧
    weftHits (weftSample n) (n+2-i) y ≤ harmonicLevel {y} (n+2-i) := by
  constructor
  · rw [harmonic_table]
    simp only [pow_zero,mul_one,pow_one,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have d : Ico (2^(5*((n+2-i)/4096))) (2^(12*(n+2-i))) ⊆ weftSample n := by
      intro x m
      exact mem_range.mpr ((mem_Ico.mp m).2.trans_le (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left 12 (Nat.sub_le ..))))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=ashWeight {y} (n+2-i)) d
      (fun x _ _ => weft_nn _ _ _))
    exact le_of_eq (sum_congr rfl fun x _ => by simp only [ashWeight,Nat.odd_iff])
  exact (harmonic_summable {y} _).sum_le_tsum _ (fun x _ => weft_nn _ _ _)

lemma weft_density (p : DensityList f) (o : Odd y) :
    Tendsto (positiveStartsFraction (AshReach {y})) atTop (𝓝 (f y)) := by
  rw [show AshReach {y} = reachesTarget y from funext fun _ => propext (dahlia_reach o _)]
  exact p y

lemma weft_first (p : DensityList f) : WeftFirst f scale weftSample := by
  intro y o i
  have t : Tendsto (fun n : ℕ => n+2-i) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k+i)] with n a
    omega
  obtain ⟨E,_,v⟩ := harmonic_progression_window
  have b := v {y} (dahlia_set o) _ (weft_density p o)
    (fun _ => 1) (fun _ => 0) (fun _ => 1)
    (by filter_upwards [eventually_ge_atTop E] with n a;simpa using a)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (b.comp t) ((harmonic_limit (dahlia_set o) (weft_density p o)).comp t)
    (fun n => (weft_compare n y i).1) (fun n => (weft_compare n y i).2)

end CollatzConjecture.Ceiling.AdjacentGenerationBalance

namespace CollatzConjecture.Ceiling.AdjacentGenerationBalance
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along visit_fork scale_small)
open FourthLevelFlux (scale scale_pos)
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

theorem weft_data (p : DensityList f) :
    LoomData f scale (fun n => spoolRow (weftSample n) (n+1)) (fun n => spoolFeed (weftSample n) n) :=
  spool_data p (weft_two p (weft_first p) scale_pos scale_small)

theorem weft_norm (p : DensityList f) :
    Tendsto (fun n => ∑' z, |loomRead (spoolRow (weftSample n) (n+1)) (spoolFeed (weftSample n) n) z -
      scale^2 * targetBalance f z|) atTop (𝓝 0) :=
  (loom_norm p (weft_data p)).2

theorem weft_scores (w : CommonLaw μ) :
    Tendsto (fun n => spoolGain (weftSample n) n) atTop (𝓝 (scale^2 * μ Set.Infinite)) ∧
    Tendsto (fun n => spoolScore (weftSample n) n) atTop (𝓝 (scale^2 * obstruction μ)) := by
  obtain ⟨f,p⟩ := density_list
  exact weft_pair p w (weft_first p) scale_pos scale_small

theorem weft_test :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, spoolScore (weftSample n) n < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  obtain ⟨f,p⟩ := density_list
  exact spool_test p scale_pos (weft_two p (weft_first p) scale_pos scale_small)

lemma weft_escape_form (w : CommonLaw μ) (t : Tendsto F atTop (𝓝 (scale^2 * μ Set.Infinite))) :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, F n < ε) ↔
      NoDivergentOrbit := by
  rw [← w.infinite_zero]
  constructor
  · intro l
    by_contra v
    have d : 0 < μ Set.Infinite := lt_of_le_of_ne (event_nonneg w _) (Ne.symm v)
    have a : 0 < scale^2 * μ Set.Infinite := mul_pos (pow_pos scale_pos _) d
    obtain ⟨N,b⟩ := eventually_atTop.1 (t.eventually (lt_mem_nhds (half_lt_self a)))
    obtain ⟨n,k,g⟩ := l _ (half_pos a) N
    exact (not_lt.mpr (b n k).le) g
  intro v ε e N
  rw [v,mul_zero] at t
  exact ((eventually_ge_atTop N).and (t.eventually (gt_mem_nhds e))).exists

theorem weft_escape :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, spoolGain (weftSample n) n < ε) ↔
      NoDivergentOrbit := by
  obtain ⟨μ,w⟩ := common_law
  exact weft_escape_form w (weft_scores w).1

end CollatzConjecture.Ceiling.AdjacentGenerationBalance
