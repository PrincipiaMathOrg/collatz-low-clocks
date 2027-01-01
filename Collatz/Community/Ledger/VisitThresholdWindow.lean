import Collatz.Community.Ledger.VisitThresholdIndex
import Collatz.Community.Ledger.LocalBalanceSupport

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
# Exact threshold count near zero

For ordinary Collatz use natural visit densities, with time zero
included. This is the initial part of the range in n-e8f2a05e63.
A direct count suffices. No density approximation is used.

* bengaline_exact. If t >= 0 and 12*C*K*t <= 1, the signed count
  of VisitThresholdIndex equals twice the number of positive
  entrance masses through K excluding 4, minus the number of sites
  through K congruent to 4 or 16 modulo 18. C is any constant in
  the odd unit lower bound of MovingOddLevels.
* bengaline_harmonic and bengaline_sparse. The sites with positive
  entrance mass have a finite reciprocal sum and zero density.
* bengaline_zero, bengaline_window and bengaline_negative. Throughout
  a closed interval [0,delta/K] with fixed positive delta, the count
  divided by K tends uniformly to -1/9 and is eventually below -1/10.
* bengaline_integral. For s in [0,delta], the contribution through
  s/K to the original weighted sign, multiplied by K, tends to -s^2/9.

The interval tends to zero. The open test at arbitrarily small FIXED
thresholds and control of the rest of the weighted sign are distinct
questions. Uses LocalBalanceSupport for odd multiples of three,
RayAccounting for visit monotonicity and CappedParentBalance for
summability of extra mass.
-/

namespace CollatzConjecture.Ceiling.VisitThresholdWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex
open RayAccounting (visit_nonneg visit_along visit_twice)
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


/-- Any unit has an odd unit ancestor of size less than six times
its own size. The second admissible power of two suffices. -/
lemma bengaline_parent (h : ¬3 ∣ x) :
    ∃ y : ℕ, Odd y ∧ ¬3 ∣ y ∧ y < 6*x ∧ reachesTarget x y := by
  have two := visit_twice x
  have four : reachesTarget x (4*x) := by
    rw [show 4*x = 2*(2*x) by omega]
    exact follows (visit_twice _) two
  have eight : reachesTarget x (8*x) := by
    rw [show 8*x = 2*(4*x) by omega]
    exact follows (visit_twice _) four
  have sixteen : reachesTarget x (16*x) := by
    rw [show 16*x = 2*(8*x) by omega]
    exact follows (visit_twice _) eight
  have t (z : ℕ) (g : reachesTarget x z) (u : z % 2 = 0)
      (b : z % 9 = 4 ∨ z % 9 = 7) (l : z ≤ 16*x) :
      ∃ y : ℕ, Odd y ∧ ¬3 ∣ y ∧ y < 6*x ∧ reachesTarget x y := by
    refine ⟨z/3,Nat.odd_iff.mpr (by omega),by omega,by omega,follows ⟨1,?_⟩ g⟩
    change collatzStep (z/3) = z
    simp only [collatzStep,Nat.even_iff]
    split <;> omega
  by_cases a : (2*x)%9 = 4 ∨ (2*x)%9 = 7
  · exact t _ two (by omega) a (by omega)
  by_cases b : (4*x)%9 = 4 ∨ (4*x)%9 = 7
  · exact t _ four (by omega) b (by omega)
  by_cases c : (8*x)%9 = 4 ∨ (8*x)%9 = 7
  · exact t _ eight (by omega) c (by omega)
  refine t _ sixteen (by omega) ?_ le_rfl
  have e : x = x % 9 + 9 * (x / 9) := by omega
  have d : x%9 = 1 ∨ x%9 = 2 ∨ x%9 = 4 ∨ x%9 = 5 ∨ x%9 = 7 ∨ x%9 = 8 := by omega
  rcases d with d|d|d|d|d|d <;> omega

lemma bengaline_positive (c : DahliaFloor C) (p : DensityList f)
    (u : x ≤ 2*K) (h : ¬3 ∣ x) :
    1 < 12*C*K*f x := by
  obtain ⟨y,o,d,l,r⟩ := bengaline_parent h
  have b := c.2 _ p y o d
  have v := c.1
  have m : (0:ℝ) < y := by exact_mod_cast o.pos
  have a : (y:ℝ) < 12*K := by exact_mod_cast (show y < 12*K by omega)
  rw [div_le_iff₀ m] at b
  have t : 0 < C*f y := pos_of_mul_pos_left (zero_lt_one.trans_le b) m.le
  calc
    _ ≤ _ := b
    _ < C * f y * (12*K) := mul_lt_mul_of_pos_left a t
    _ = 12*C*K*f y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (visit_along p r) (by positivity)

lemma bengaline_multiple (p : DensityList f) (a : 0 < x) (q : 3 ∣ x) : f x = 0 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases o : Odd x
    · exact canvas_multiple p o q
    have e := mt Nat.odd_iff.mpr o
    have l := ih (x/2) (by omega) (by omega) (by omega)
    have m := visit_along p (visit_twice (x/2))
    rw [show 2*(x/2) = x by omega,l] at m
    exact m.antisymm (visit_nonneg p _)

end CollatzConjecture.Ceiling.VisitThresholdWindow

namespace CollatzConjecture.Ceiling.VisitThresholdWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex
open RayAccounting (visit_nonneg visit_along visit_twice)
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


lemma bengaline_cut (c : DahliaFloor C) (p : DensityList f)
    (u : x ≤ 2*K) (a : 0 < x) (e : 0 ≤ ε) (t : 12*C*K*ε ≤ 1) :
    ε < f x ↔ ¬3 ∣ x := by
  constructor
  · intro l d
    rw [bengaline_multiple p a d] at l
    exact e.not_gt l
  intro d
  have v := c.1
  exact lt_of_mul_lt_mul_left (t.trans_lt (bengaline_positive c p u d)) (by positivity)

/-- The extra-parent count also freezes all the way down to zero. -/
lemma bengaline_extra (c : DahliaFloor C) (p : DensityList f)
    (k : z ≤ K) (e : 0 ≤ ε) (t : 12*C*K*ε ≤ 1) :
    ε < surtoutExtra f z ↔ 0 < loomFee f z := by
  rw [surtoutExtra,warp_fees p]
  refine ⟨fun h => e.trans_lt h,fun d => ?_⟩
  have l : ∃ x ∈ loomDoors z, 0 < f x := by
    by_contra! h
    exact d.not_ge (sum_nonpos h)
  obtain ⟨x,m,h⟩ := l
  have v := loom_par.mp (mem_filter.mp m).1
  have y : x ≤ 2*K := by have := surtout_below x;omega
  have a : 0 < x := by
    by_contra! s
    have r : x = 0 := by omega
    subst x
    have b : Door 0 := (mem_filter.mp m).2
    exact b.1 ⟨1,by decide,by decide⟩
  have r := (bengaline_cut c p y a le_rfl (by simp)).mp h
  exact lt_of_lt_of_le ((bengaline_cut c p y a e t).mpr r)
    (single_le_sum (f:=f) (fun u _ => visit_nonneg p u) m)

noncomputable def bengalineUnit (x : ℕ) := flag (¬3 ∣ x)

lemma bengaline_edge (c : DahliaFloor C) (p : DensityList f)
    (e : 0 ≤ ε) (t : 12*C*K*ε ≤ 1) :
    surtoutCount (surtoutOut K) f ε - surtoutCount (surtoutIn K) f ε =
      ∑ z ∈ range (K+1),
        (bengalineUnit z - ∑ x ∈ parents (2*z) z, bengalineUnit x) := by
  rw [← surtout_flux]
  unfold surtoutCount bengalineUnit
  congr 1
  · refine sum_congr rfl fun x u => ?_
    obtain ⟨a,o,_⟩ := surtout_odd.mp u
    rw [bengaline_cut c p (by omega : x ≤ 2*K) o.pos e t]
  · refine sum_congr rfl fun x u => ?_
    obtain ⟨a,b,_⟩ := surtout_even.mp u
    rw [bengaline_cut c p b (by omega) e t]

end CollatzConjecture.Ceiling.VisitThresholdWindow

namespace CollatzConjecture.Ceiling.VisitThresholdWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex
open RayAccounting (visit_nonneg visit_along visit_twice)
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


/-- The two ordinary parents are both units precisely at 4 and 16
modulo 18. -/
def BengalinePair (z : ℕ) := z%18 = 4 ∨ z%18 = 16

lemma bengaline_local (z : ℕ) :
    bengalineUnit z - (∑ x ∈ parents (2*z) z, bengalineUnit x) =
      -flag (BengalinePair z) := by
  have b : bengalineUnit (2*z) = bengalineUnit z := by
    unfold bengalineUnit
    rw [show (¬3 ∣ 2*z) ↔ ¬3 ∣ z by omega]
  by_cases a : ∃ x : ℕ, Odd x ∧ z = 3*x+1
  · obtain ⟨x,o,rfl⟩ := a
    have d := Nat.odd_iff.mp o
    have v : BengalinePair (3*x+1) ↔ ¬3 ∣ x := by unfold BengalinePair;omega
    have s : parents (2*(3*x+1)) (3*x+1) = {x,2*(3*x+1)} := by
      ext t
      simp only [loom_par,mem_insert,mem_singleton,collatzStep,Nat.even_iff]
      split <;> omega
    rw [s,sum_pair (by omega : x ≠ 2*(3*x+1)),b,v]
    change _ = -bengalineUnit x
    ring
  have v : ¬BengalinePair z := by
    intro g
    unfold BengalinePair at g
    exact a ⟨z/3,Nat.odd_iff.mpr (by omega),by omega⟩
  have s : parents (2*z) z = {2*z} := by
    ext x
    simp only [loom_par,mem_singleton,collatzStep,Nat.even_iff]
    by_cases h : x%2 = 0
    · rw [ite_eq_left h];omega
    rw [ite_eq_right h]
    have m : z ≠ 3*x+1 := fun r => a ⟨x,Nat.odd_iff.mpr (by omega),r⟩
    omega
  rw [s,sum_singleton,b,sub_self]
  simp [flag,v]

/-- Number of sites through K having two unit parents. -/
def bengalinePairs (K : ℕ) := (K+14)/18 + (K+2)/18

lemma bengaline_pairs (K : ℕ) :
    ∑ z ∈ range (K+1), flag (BengalinePair z) = (bengalinePairs K : ℝ) := by
  induction K with
  | zero => simp [flag,BengalinePair,bengalinePairs]
  | succ K ih =>
    rw [sum_range_succ,ih]
    by_cases h : BengalinePair (K+1)
    · rw [flag,ite_eq_left h,← Nat.cast_add_one]
      congr 1
      unfold BengalinePair at h
      unfold bengalinePairs
      omega
    rw [flag,ite_eq_right h,add_zero]
    congr 1
    unfold BengalinePair at h
    unfold bengalinePairs
    omega

/-- Count sites with positive extra-parent mass, ignoring site 4. -/
noncomputable def bengalineGates (K : ℕ) (f : ℕ → ℝ) :=
  (((range (K+1)).erase 4).filter (fun z => 0 < loomFee f z)).card

theorem bengaline_exact (c : DahliaFloor C) (p : DensityList f)
    (e : 0 ≤ ε) (t : 12*C*K*ε ≤ 1) :
    surtoutIndex K f ε = 2*(bengalineGates K f : ℝ) - (bengalinePairs K : ℝ) := by
  have g : surtoutCount ((range (K+1)).erase 4) (surtoutExtra f) ε =
      (bengalineGates K f : ℝ) := by
    rw [surtout_count,bengalineGates]
    congr 2
    exact filter_congr fun z hz =>
      bengaline_extra c p (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hz).2)) e t
  rw [surtoutIndex,bengaline_edge c p e t,g]
  simp only [bengaline_local,sum_neg_distrib,bengaline_pairs]
  ring

end CollatzConjecture.Ceiling.VisitThresholdWindow

namespace CollatzConjecture.Ceiling.VisitThresholdWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex
open RayAccounting (visit_nonneg visit_along visit_twice)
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


lemma bengaline_dom (c : DahliaFloor C) (p : DensityList f)
    (k : 0 < K) (l : z ≤ K) (h : 0 < loomFee f z) :
    1/(K:ℝ) ≤ 12*C*loomFee f z := by
  have v := c.1
  have t : 0 < (K:ℝ) := by exact_mod_cast k
  have w : 0 < 12*C*K := by positivity
  have r := (bengaline_extra c p l (show 0 ≤ 1/(12*C*K) by positivity)
    (by rw [mul_one_div,div_self w.ne'])).mpr h
  rw [surtoutExtra,warp_fees p,div_lt_iff₀ w] at r
  rw [div_le_iff₀ t]
  exact r.le.trans_eq (by ring)

theorem bengaline_harmonic (p : DensityList f) :
    Summable fun z : ℕ => flag (0 < loomFee f z) / (z:ℝ) := by
  obtain ⟨C,c⟩ := dahlia_floor
  have v := c.1
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_)
    ((loom_fees p).mul_left (12*C))
  · unfold flag;split <;> positivity
  have b := loom_fee_nn p z
  by_cases a : z = 0
  · rw [a,Nat.cast_zero,div_zero]
    exact mul_nonneg (by positivity) (loom_fee_nn p _)
  unfold flag
  split
  · exact bengaline_dom c p (Nat.pos_of_ne_zero a) le_rfl (by assumption)
  rw [zero_div]
  positivity

theorem bengaline_sparse (p : DensityList f) :
    Tendsto (fun K : ℕ => (bengalineGates K f : ℝ) / K) atTop (𝓝 0) := by
  let S (K : ℕ) := ((range (K+1)).erase 4).filter fun z => 0 < loomFee f z
  let g (K z : ℕ) := if z ∈ S K then 1/(K:ℝ) else 0
  have a (K : ℕ) : ∑' z, g K z = (bengalineGates K f : ℝ) / K := by
    rw [tsum_eq_sum (s:=S K) (fun z h => by simp [g,h])]
    calc
      _ = ∑ _z ∈ S K, 1/(K:ℝ) := sum_congr rfl fun z h => by simp [g,h]
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div];rfl
  have b (z : ℕ) : Tendsto (fun K => g K z) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
    · exact Eventually.of_forall fun K => by unfold g;split <;> positivity
    exact Eventually.of_forall fun K => by unfold g;split <;> first | exact le_rfl | positivity
  obtain ⟨C,c⟩ := dahlia_floor
  have v := c.1
  have u := tendsto_tsum_of_dominated_convergence (f:=g) (g:=fun _ => 0)
    ((loom_fees p).mul_left (12*C)) b (by
      filter_upwards [eventually_gt_atTop 0] with K k z
      have h := loom_fee_nn p z
      unfold g
      split
      · next e =>
        obtain ⟨t,d⟩ := mem_filter.mp e
        rw [Real.norm_of_nonneg (by positivity)]
        exact bengaline_dom c p k (Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp t).2)) d
      rw [norm_zero]
      positivity)
  simp only [a,tsum_zero] at u
  exact u

end CollatzConjecture.Ceiling.VisitThresholdWindow

namespace CollatzConjecture.Ceiling.VisitThresholdWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex
open RayAccounting (visit_nonneg visit_along visit_twice)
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


lemma bengaline_freq :
    Tendsto (fun K : ℕ => (bengalinePairs K : ℝ) / K) atTop (𝓝 (1/9:ℝ)) := by
  have a : Tendsto (fun n : ℕ => 2 * (1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2
  have b : Tendsto (fun _ : ℕ => (1/9:ℝ)) atTop (𝓝 (1/9:ℝ)) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => (1/9:ℝ)-2*(1/(n:ℝ))) atTop (𝓝 (1/9:ℝ)) by
      simpa using b.sub a)
    (show Tendsto (fun n : ℕ => (1/9:ℝ)+2*(1/(n:ℝ))) atTop (𝓝 (1/9:ℝ)) by
      simpa using b.add a) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with K k
    have d : (K:ℝ) ≤ 9 * (bengalinePairs K : ℝ) + 18 := by
      exact_mod_cast (show K ≤ 9*bengalinePairs K+18 by unfold bengalinePairs;omega)
    have h : (0:ℝ) < K := by exact_mod_cast k
    field_simp
    linarith
  filter_upwards [eventually_gt_atTop 0] with K k
  have d : 9 * (bengalinePairs K : ℝ) ≤ (K:ℝ) + 18 := by
    exact_mod_cast (show 9*bengalinePairs K ≤ K+18 by unfold bengalinePairs;omega)
  have h : (0:ℝ) < K := by exact_mod_cast k
  field_simp
  linarith

theorem bengaline_zero (p : DensityList f) :
    Tendsto (fun K : ℕ => surtoutIndex K f 0 / K) atTop (𝓝 (-1/9:ℝ)) := by
  obtain ⟨C,c⟩ := dahlia_floor
  have q (K : ℕ) : surtoutIndex K f 0 / K =
      2*((bengalineGates K f:ℝ)/K) - (bengalinePairs K:ℝ)/K := by
    rw [bengaline_exact c p le_rfl (by simp)]
    ring
  simp only [q]
  simpa only [mul_zero,zero_sub,neg_div] using
    ((bengaline_sparse p).const_mul 2).sub bengaline_freq

/-- A fixed positive width works for every list of limiting densities.
The equality includes zero and the upper endpoint. -/
theorem bengaline_window :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ f : ℕ → ℝ, DensityList f → ∀ K : ℕ, 0 < K →
        ∀ t : ℝ, 0 ≤ t → t ≤ δ/K → surtoutIndex K f t = surtoutIndex K f 0 := by
  obtain ⟨C,c⟩ := dahlia_floor
  have v := c.1
  refine ⟨1/(12*C),by positivity,?_⟩
  intro f p K k t e l
  have y : 12*C*K*t ≤ 1 := by
    rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)] at l
    exact le_trans (le_of_eq (by ring : 12*C*K*t = t*K*(12*C))) l
  rw [bengaline_exact c p e y,bengaline_exact c p le_rfl (by simp)]

theorem bengaline_negative (p : DensityList f) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ K : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ δ/K →
        surtoutIndex K f t < -(K:ℝ)/10 := by
  obtain ⟨δ,v,a⟩ := bengaline_window
  refine ⟨δ,v,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (bengaline_zero p).eventually (gt_mem_nhds (by norm_num : (-1/9:ℝ) < -1/10))] with K k l t e u
  have h : (0:ℝ) < K := by exact_mod_cast k
  rw [a f p K k t e u]
  exact ((div_lt_iff₀ h).mp l).trans_eq (by ring)

end CollatzConjecture.Ceiling.VisitThresholdWindow

namespace CollatzConjecture.Ceiling.VisitThresholdWindow
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels LocalBalanceSupport OddThresholdGain VisitThresholdIndex
open RayAccounting (visit_nonneg visit_along visit_twice)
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


open MeasureTheory

/-- A nonzero part of the weighted signed test is explicitly negative
at scale 1/K. Its size after multiplication by K is quadratic in the
chosen width. -/
theorem bengaline_integral (p : DensityList f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ δ →
      Tendsto (fun K : ℕ => (K:ℝ) * ∫ t in (0:ℝ)..(s/K), 2*t*surtoutIndex K f t)
        atTop (𝓝 (-s^2/9)) := by
  obtain ⟨δ,v,a⟩ := bengaline_window
  refine ⟨δ,v,?_⟩
  intro s e l
  have b := (bengaline_zero p).const_mul (s^2)
  rw [show s^2*(-1/9) = -s^2/9 by ring] at b
  apply b.congr'
  filter_upwards [eventually_gt_atTop 0] with K k
  have u : (0:ℝ) < K := by exact_mod_cast k
  have d : 0 ≤ s/(K:ℝ) := by positivity
  have g : (∫ t in (0:ℝ)..(s/K), 2*t*surtoutIndex K f t) =
      ∫ t in (0:ℝ)..(s/K), 2*t*surtoutIndex K f 0 := by
    refine intervalIntegral.integral_congr fun t h => ?_
    rw [Set.uIcc_of_le d] at h
    rw [a f p K k t h.1 (h.2.trans (div_le_div_of_nonneg_right l u.le))]
  rw [g,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_id]
  field_simp
  ring

end CollatzConjecture.Ceiling.VisitThresholdWindow
