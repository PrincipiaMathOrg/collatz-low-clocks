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
# First arrivals at every odd target reduce to a fixed finite set

Use the odd map and count only odd inputs. weftHits S n y is the
reciprocal sum over inputs in S making their first visit to y at
odd date n. The target, date and sample may be chosen together.

* hem_bound. For every positive date this sum is at most 12*C*f y,
  including on cycles. Separate periodic and nonperiodic sources.
  Within each group the visit events of the possible sources are
  disjoint. Raise multiples of three by x ↦ 4*x+1.
* hem_watch. All targets with visit density above a fixed error
  have a bounded odd ancestor with nearly the same visit density.
  On a periodic target choose the target itself.
* hem_finite. For every error there is one fixed H. Either every
  selection of sufficiently light starts gives a small first-hit
  sum, or one row a <= H at a fixed earlier offset reproduces the
  row up to the error at all dates past that offset. Before that,
  including equality, the mass is at most twice the error.
* hem_killed. First-hit rows of paths staying above the fixed list
  throughout have uniformly small mass.
* hem_lead. For any fixed positive mass threshold a heavy selection
  above A has a bounded ancestor. The required lead in odd dates
  tends to infinity with A, uniformly in the target and date.

This proves the finite reduction for n-0a10163132. The normal
approximation and the numerical lead there are separate. No claim
that any particular heavy generation exists.
-/

namespace CollatzConjecture.Ceiling.OddFirstHitCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along)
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

/-- First contact at positive time. Allow a return from the target itself. -/
def HemAt (y n x : ℕ) :=
  Odd x ∧ oddAdvance^[n] x = y ∧ ∀ j, 0 < j → j < n → oddAdvance^[j] x ≠ y

lemma hem_at (o : Odd x) (g : AshHit {y} n x) : HemAt y n x := by
  simp only [AshHit,oddPath,stem_odd o,mem_singleton] at g
  exact ⟨o,g.1,fun j _ l => g.2 j l⟩

lemma hem_sibling (h : HemAt y n x) (l : 0 < n) : HemAt y n (4*x+1) := by
  have b (j : ℕ) (u : 0 < j) : oddAdvance^[j] (4*x+1) = oddAdvance^[j] x := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,violet_quad h.1]
  exact ⟨Nat.odd_iff.mpr (by omega),(b n l).trans h.2.1,fun j u k v =>
    h.2.2 _ u k ((b j u).symm.trans v)⟩

lemma hem_late (h : HemAt y n x) (g : HemAt y n z) (v : ¬Cyclic z)
    (l : oddPath a i = x) (r : oddPath a j = z) (u : i < j) : False := by
  have b := (dahlia_chain l n).trans h.2.1
  have t := (dahlia_chain r n).trans g.2.1
  rcases lt_or_ge j (i+n) with p|p
  · have s := dahlia_chain r (i+n-j)
    rw [Nat.add_sub_of_le p.le,b] at s
    exact g.2.2 _ (by omega) (by omega) s.symm
  have k := dahlia_chain b (j-(i+n))
  rw [Nat.add_sub_of_le p,r] at k
  have w := (dahlia_chain t (j-(i+n))).trans k.symm
  have := dahlia_once v r w
  omega

lemma hem_off (h : HemAt y n x) (g : HemAt y n z) (p : ¬Cyclic x) (v : ¬Cyclic z)
    (l : reachesTarget x a) (r : reachesTarget z a) : x = z := by
  obtain ⟨i,s⟩ := (dahlia_odd h.1 a).mp l
  obtain ⟨j,t⟩ := (dahlia_odd g.1 a).mp r
  rcases lt_trichotomy i j with u|u|u
  · exact (hem_late h g v s t u).elim
  · subst j
    exact s.symm.trans t
  exact (hem_late g h p t s u).elim

end CollatzConjecture.Ceiling.OddFirstHitCover

namespace CollatzConjecture.Ceiling.OddFirstHitCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along)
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

lemma hem_cycle (h : HemAt y n x) (g : HemAt y n z) (p : Cyclic x) (v : Cyclic z) :
    x = z := by
  obtain ⟨t,l,b⟩ := weft_loop h.1 p
  obtain ⟨s,r,w⟩ := weft_loop g.1 v
  have a : n ≤ t*s*n := by rw [mul_comm];exact Nat.le_mul_of_pos_right _ (Nat.mul_pos l r)
  have q : oddAdvance^[t*s*n] x = oddAdvance^[t*s*n] z := by
    conv => lhs;rw [← Nat.sub_add_cancel a,Function.iterate_add_apply,h.2.1]
    conv => rhs;rw [← Nat.sub_add_cancel a,Function.iterate_add_apply,g.2.1]
  conv at q => lhs;rw [Nat.mul_assoc,Function.iterate_mul,Function.iterate_fixed b]
  rw [show t*s*n=s*(t*n) by ring,Function.iterate_mul,Function.iterate_fixed w] at q
  exact q

lemma hem_flags (h : ∀ x ∈ S, HemAt y n x)
    (u : ∀ x ∈ S, ∀ z ∈ S, Cyclic x ↔ Cyclic z) (a : ℕ) :
    (∑ x ∈ S, flag (reachesTarget x a)) ≤ flag (reachesTarget y a) := by
  by_cases e : ∃ x ∈ S, reachesTarget x a
  · obtain ⟨x,m,r⟩ := e
    have d : reachesTarget y x := (h x m).2.1 ▸ clock_reach odd_advance_clock x n
    rw [sum_eq_single_of_mem x m,flag_yes r,flag_yes (follows r d)]
    intro z t b
    refine flag_no fun g => b ?_
    by_cases v : Cyclic x
    · exact hem_cycle (h z t) (h x m) ((u x m z t).mp v) v
    exact hem_off (h z t) (h x m) (mt (u z t x m).mp v) v g r
  rw [sum_eq_zero fun x m => flag_no fun r => e ⟨x,m,r⟩]
  exact (flag_bounds _).1

lemma hem_pack (p : DensityList f) (h : ∀ x ∈ S, HemAt y n x)
    (u : ∀ x ∈ S, ∀ z ∈ S, Cyclic x ↔ Cyclic z) :
    (∑ x ∈ S, f x) ≤ f y := by
  refine le_of_tendsto_of_tendsto'
    (tendsto_finsetSum (f:=fun a => predecessorFraction a) S (fun a _ => p a)) (p y) ?_
  intro N
  change (∑ x ∈ S, positiveStartsFraction (reachesTarget x) N) ≤
    positiveStartsFraction (reachesTarget y) N
  simp only [← total_norm,← sum_div,total]
  rw [sum_comm]
  exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => hem_flags h u a) (Nat.cast_nonneg _)

end CollatzConjecture.Ceiling.OddFirstHitCover

namespace CollatzConjecture.Ceiling.OddFirstHitCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along)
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

lemma hem_both (p : DensityList f) (h : ∀ x ∈ S, HemAt y n x) :
    (∑ x ∈ S, f x) ≤ 2*f y := by
  rw [← sum_filter_add_sum_filter_not S Cyclic,two_mul]
  exact add_le_add
    (hem_pack p (fun x m => h x (mem_filter.mp m).1)
      (fun x m z t => iff_of_true (mem_filter.mp m).2 (mem_filter.mp t).2))
    (hem_pack p (fun x m => h x (mem_filter.mp m).1)
      (fun x m z t => iff_of_false (mem_filter.mp m).2 (mem_filter.mp t).2))

lemma hem_units (p : DensityList f) (c : DahliaFloor C)
    (h : ∀ x ∈ S, HemAt y n x ∧ ¬3 ∣ x) :
    (∑ x ∈ S, 1/(x:ℝ)) ≤ C*(2*f y) := by
  have t := hem_both (S:=S) (n:=n) p fun x m => (h x m).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t c.1.le)
  rw [mul_sum]
  exact sum_le_sum fun x m => c.2 _ p x (h x m).1.1 (h x m).2

lemma hem_three (p : DensityList f) (c : DahliaFloor C) (l : 0 < n)
    (h : ∀ x ∈ S, HemAt y n x ∧ 3 ∣ x) :
    (∑ x ∈ S, 1/(x:ℝ)) ≤ 5*(C*(2*f y)) := by
  let r (x : ℕ) := 4*x+1
  have u : Function.Injective r := by intro x y b;unfold r at b;omega
  have e (x : ℕ) (hx : x ∈ S.image r) : HemAt y n x ∧ ¬3 ∣ x := by
    obtain ⟨z,m,rfl⟩ := mem_image.mp hx
    have b := (h z m).2
    exact ⟨hem_sibling (h z m).1 l,by unfold r;omega⟩
  have w := hem_units p c e
  rw [sum_image u.injOn] at w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 5))
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  have a := (h z hz).1.1.pos
  have d : 0 < r z := by unfold r;omega
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show r z ≤ 5*z by unfold r;omega)

theorem hem_bound (p : DensityList f) (c : DahliaFloor C) (y : ℕ)
    (S : Finset ℕ) (l : 0 < n) :
    weftHits S n y ≤ 12*C*f y := by
  let R := S.filter fun x => Odd x ∧ AshHit {y} n x
  have h : ∀ x ∈ R, HemAt y n x := fun x k =>
    hem_at (mem_filter.mp k).2.1 (mem_filter.mp k).2.2
  rw [weftHits]
  simp only [ashWeight]
  rw [← sum_filter]
  change (∑ x ∈ R, 1/(x:ℝ)) ≤ _
  rw [← sum_filter_add_sum_filter_not R (fun x => 3 ∣ x)]
  have a := hem_three p c l (S:=R.filter fun x => 3 ∣ x)
    (fun x m => ⟨h x (mem_filter.mp m).1,(mem_filter.mp m).2⟩)
  have r := hem_units p c (n:=n) (S:=R.filter fun x => ¬3 ∣ x)
    (fun x m => ⟨h x (mem_filter.mp m).1,(mem_filter.mp m).2⟩)
  linarith only [a,r]

end CollatzConjecture.Ceiling.OddFirstHitCover

namespace CollatzConjecture.Ceiling.OddFirstHitCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along)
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

lemma hem_many (p : DensityList f) (l : 0 < ε) :
    ∃ M : ℕ, ∀ y, ε < f y → ∃ x ∈ Icc 1 M, reachesTarget y x := by
  obtain ⟨B,_,h⟩ := mist_visits 1 (by norm_num : (0:ℝ) < 1)
  have w : Tendsto (fun t : ℕ => B/(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨t,a,d⟩ := (h.and (w.eventually (gt_mem_nhds l))).exists
  let M := 2^(1200*t)
  refine ⟨M,?_⟩
  intro y u
  by_contra! r
  have v : positiveStartsFraction (reachesTarget y) M = 0 := by
    rw [← total_norm,total,sum_eq_zero (fun x m => flag_no (r _ m)),zero_div]
  refine d.not_ge (u.le.trans (le_of_tendsto (p y) ?_))
  filter_upwards [eventually_ge_atTop M] with n q
  have g := a n M q le_rfl y
  rw [v,mul_zero,zero_add,pow_one] at g
  exact g

def HemAnchor (f : ℕ → ℝ) (ε : ℝ) (H y : ℕ) :=
  ∃ b ≤ H, Odd b ∧ ∃ i : ℕ, oddAdvance^[i] b = y ∧
    f y - f b ≤ ε ∧ (i=0 ∨ ¬Cyclic y)

lemma hem_one (o : Odd y) (l : y ≤ H) (e : 0 < ε) : HemAnchor f ε H y :=
  ⟨y,l,o,0,rfl,by rw [sub_self];exact e.le,Or.inl rfl⟩

lemma hem_seed (p : DensityList f) (o : Odd a) (e : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ i : ℕ, HemAnchor f ε H (oddAdvance^[i] a) := by
  by_cases v : Bounded a
  · obtain ⟨B,v⟩ := v
    filter_upwards [eventually_ge_atTop B] with H u i
    obtain ⟨k,t⟩ := clock_reach odd_advance_clock a i
    exact hem_one (spool_odd o i) (t ▸ (v k).trans u) e
  obtain ⟨j,l⟩ := ((dahlia_density p a).eventually
    (lt_mem_nhds (sub_lt_self _ e))).exists
  have w : ∀ᶠ H : ℕ in atTop, ∀ i ∈ range (j+1), oddAdvance^[i] a ≤ H :=
    (Finset.eventually_all _).mpr fun i _ => eventually_ge_atTop _
  filter_upwards [w] with H g i
  rcases le_total i j with u|u
  · exact hem_one (spool_odd o i) (g i (mem_range.mpr (by omega))) e
  refine ⟨_,g j (mem_range.mpr (by omega)),spool_odd o j,i-j,?_,?_,Or.inr (dahlia_off v _)⟩
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel u]
  linarith only [l,dahlia_bound p a i]

theorem hem_watch (p : DensityList f) (e : 0 < ε) :
    ∃ H, ∀ y, Odd y → ε < f y → HemAnchor f ε H y := by
  obtain ⟨M,h⟩ := hem_many p e
  have g : ∀ᶠ H in atTop, ∀ x ∈ Icc 1 M, ∀ i : ℕ,
      HemAnchor f ε H (oddAdvance^[i] (oddStem x)) :=
    (Finset.eventually_all _).mpr fun x m =>
      hem_seed p (visits_odd_stem (mem_Icc.mp m).1) e
  obtain ⟨H,u⟩ := g.exists
  refine ⟨H,fun y o b => ?_⟩
  obtain ⟨x,m,r⟩ := h y b
  obtain ⟨i,rfl⟩ := (dahlia_odd o x).mp r
  exact u x m i

end CollatzConjecture.Ceiling.OddFirstHitCover

namespace CollatzConjecture.Ceiling.OddFirstHitCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along)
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

lemma hem_gain (p : DensityList f) (c : DahliaFloor C)
    (o : Odd a) (v : ¬Cyclic (oddAdvance^[i] a)) (S : Finset ℕ) (n : ℕ) :
    let d := weftHits S (n+i) (oddAdvance^[i] a) - weftHits S n a
    0 ≤ d ∧ d ≤ 22*C * (f (oddAdvance^[i] a)-f a) := by
  dsimp only [weftHits]
  rw [← sum_sub_distrib]
  have z : (∑ x ∈ S, (ashWeight {oddAdvance^[i] a} (n+i) x - ashWeight {a} n x)) =
      ∑ x ∈ S.filter (DahliaNew a n i), 1/(x:ℝ) := by
    rw [sum_filter]
    exact sum_congr rfl fun x _ => dahlia_row v n x
  rw [z]
  exact ⟨sum_nonneg fun _ _ => by positivity,
    dahlia_all_cut p o v c (fun _ m => (mem_filter.mp m).2)⟩

lemma hem_nn (S : Finset ℕ) (n y : ℕ) : 0 ≤ weftHits S n y := by
  refine sum_nonneg fun x _ => ?_
  unfold ashWeight
  split <;> positivity

def HemLight (S : Finset ℕ) (ε : ℝ) := ∀ x ∈ S, 1/(x:ℝ) ≤ ε

lemma hem_zero (l : HemLight S ε) (e : 0 < ε) (y : ℕ) :
    weftHits S 0 y ≤ ε := by
  have h (x : ℕ) (v : x ≠ y) : ashWeight {y} 0 x = 0 := by
    rw [ashWeight,ite_eq_right]
    rintro ⟨o,w⟩
    exact v (mem_singleton.mp ((ash_base o).mp w))
  rw [weftHits]
  by_cases b : y ∈ S
  · rw [sum_eq_single_of_mem y b (fun x _ => h x),ashWeight]
    split
    · exact l y b
    exact e.le
  rw [sum_eq_zero (fun x m => h x (fun u => b (u ▸ m)))]
  exact e.le

end CollatzConjecture.Ceiling.OddFirstHitCover

namespace CollatzConjecture.Ceiling.OddFirstHitCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along)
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

lemma hem_delay (p : DensityList f) (c : DahliaFloor C)
    (o : Odd a) (v : ¬Cyclic (oddAdvance^[i] a))
    (l : HemLight S ε) (e : 0 < ε) (b : f (oddAdvance^[i] a)-f a ≤ δ)
    (g : n ≤ i) :
    weftHits S n (oddAdvance^[i] a) ≤ ε + 22*C*δ := by
  let z := oddAdvance^[i-n] a
  have t : oddAdvance^[n] z = oddAdvance^[i] a := by
    unfold z
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le g]
  have u := (hem_gain p c (spool_odd o (i-n)) (show ¬Cyclic (oddAdvance^[n] z) by rwa [t]) S 0).2
  rw [Nat.zero_add,t] at u
  have k : f a ≤ f z := dahlia_mono p a (Nat.zero_le (i-n))
  have j := mul_le_mul_of_nonneg_left ((sub_le_sub le_rfl k).trans b)
    (show 0 ≤ 22*C by exact mul_nonneg (by norm_num) c.1.le)
  linarith only [u,j,hem_zero l e z]

def HemCopy (H y : ℕ) (ε : ℝ) :=
  ∃ a ≤ H, Odd a ∧ ∃ i : ℕ, oddAdvance^[i] a = y ∧
   ∀ n : ℕ, ∀ S : Finset ℕ, HemLight S ε →
     if i < n then
       0 ≤ weftHits S n y - weftHits S (n-i) a ∧
       weftHits S n y - weftHits S (n-i) a ≤ ε
     else weftHits S n y ≤ 2*ε

lemma hem_copy (p : DensityList f) (c : DahliaFloor C)
    (e : 0 < ε) (u : 22*C*δ ≤ ε)
    (h : HemAnchor f δ H y) : HemCopy H y ε := by
  obtain ⟨a,b,o,i,rfl,d,w⟩ := h
  refine ⟨a,b,o,i,rfl,fun n S l => ?_⟩
  rcases w with rfl|w
  · split
    · simp [e.le]
    rename_i t
    obtain rfl : n=0 := by omega
    rw [Function.iterate_zero_apply]
    linarith only [hem_zero l e a,e]
  split
  · rename_i r
    obtain ⟨q,g⟩ := hem_gain p c o w S (n-i)
    rw [Nat.sub_add_cancel r.le] at q g
    exact ⟨q,g.trans ((mul_le_mul_of_nonneg_left d
      (mul_nonneg (by norm_num) c.1.le)).trans u)⟩
  rename_i r
  have g := hem_delay p c o w l e d (le_of_not_gt r)
  linarith only [g,u]

end CollatzConjecture.Ceiling.OddFirstHitCover

namespace CollatzConjecture.Ceiling.OddFirstHitCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along)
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

def HemSmall (y : ℕ) (ε : ℝ) :=
  ∀ n : ℕ, ∀ S : Finset ℕ, HemLight S ε → weftHits S n y ≤ ε

theorem hem_finite (e : 0 < ε) :
    ∃ H, ∀ y, Odd y → HemSmall y ε ∨ HemCopy H y ε := by
  obtain ⟨f,p⟩ := density_list
  obtain ⟨C,c⟩ := dahlia_floor
  have b : 0 < 22*C := mul_pos (by norm_num) c.1
  let δ := ε/(22*C)
  have t : 0 < δ := div_pos e b
  have k : 22*C*δ ≤ ε := (mul_div_cancel₀ _ b.ne').le
  obtain ⟨H,h⟩ := hem_watch p t
  refine ⟨H,fun y o => ?_⟩
  rcases le_or_gt (f y) δ with l|l
  · left
    intro n S v
    rcases Nat.eq_zero_or_pos n with rfl|u
    · exact hem_zero v e _
    have a : 12*C ≤ 22*C := mul_le_mul_of_nonneg_right (by norm_num) c.1.le
    exact (hem_bound p c y S u).trans ((mul_le_mul a l (visit_nonneg p y) b.le).trans k)
  exact Or.inr (hem_copy p c e k (h y o l))

theorem hem_witness (e : 0 < ε) :
    ∃ H, ∀ y, Odd y → ∀ n : ℕ, ∀ S : Finset ℕ, HemLight S ε →
      2*ε < weftHits S n y →
      ∃ a ≤ H, Odd a ∧ ∃ i < n, oddAdvance^[i] a = y ∧
        ε < weftHits S (n-i) a ∧ weftHits S n y ≤ weftHits S (n-i) a + ε := by
  obtain ⟨H,h⟩ := hem_finite e
  refine ⟨H,fun y o n S g k => ?_⟩
  rcases h y o with l|⟨a,b,t,i,d,r⟩
  · linarith only [k,l n S g,e]
  have w := r n S g
  split at w
  · rename_i u
    exact ⟨a,b,t,i,u,d,by linarith only [w.2,k],sub_le_iff_le_add'.mp w.2⟩
  exact (k.not_ge w).elim

theorem hem_killed (e : 0 < ε) :
    ∃ H, ∀ y, Odd y → ∀ n : ℕ, ∀ S : Finset ℕ, HemLight S ε →
      (∀ x ∈ S, ∀ j ≤ n, H < oddAdvance^[j] x) → weftHits S n y ≤ 2*ε := by
  obtain ⟨H,h⟩ := hem_witness e
  refine ⟨H,fun y o n S l w => ?_⟩
  by_contra! r
  obtain ⟨a,b,_,i,_,_,t,_⟩ := h y o n S l r
  have u : weftHits S (n-i) a = 0 := by
    refine sum_eq_zero fun x m => ?_
    rw [ashWeight,ite_eq_right]
    rintro ⟨v,j⟩
    exact (w x m (n-i) (Nat.sub_le ..)).not_ge ((hem_at v j).2.1.trans_le b)
  exact e.not_ge (t.trans_eq u).le

end CollatzConjecture.Ceiling.OddFirstHitCover

namespace CollatzConjecture.Ceiling.OddFirstHitCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows IntegerTritTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicProgressions RelativeCommonOrbit SparseNonperiodicCover AdjacentGenerationBalance SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem visit_nonneg visit_along)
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

lemma hem_tail (y n : ℕ) (e : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ S : Finset ℕ, (∀ x ∈ S, A ≤ x) → weftHits S n y ≤ ε := by
  have t := (harmonic_summable {y} n).hasSum.tendsto_sum_nat
  filter_upwards [t.eventually (lt_mem_nhds (sub_lt_self _ e))] with a g S l
  have u : Disjoint (range a) S :=
    Finset.disjoint_left.mpr fun x m v => (mem_range.mp m).not_ge (l x v)
  have w := (harmonic_summable {y} n).sum_le_tsum (range a ∪ S) (fun x _ => by
    unfold ashWeight
    split <;> positivity)
  rw [sum_union u] at w
  unfold weftHits
  linarith only [w,g]

lemma hem_light (e : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ S : Finset ℕ, (∀ x ∈ S, A ≤ x) → HemLight S ε := by
  have t : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N,g⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds e))
  filter_upwards [eventually_ge_atTop N] with a r S l x m
  exact (g x (r.trans (l x m))).le

theorem hem_lead (e : 0 < ε) :
    ∃ H, ∀ L : ℕ, ∀ᶠ A : ℕ in atTop, ∀ y, Odd y → ∀ n : ℕ, ∀ S : Finset ℕ,
      (∀ x ∈ S, A ≤ x) → 2*ε < weftHits S n y →
      ∃ a ≤ H, Odd a ∧ ∃ i : ℕ, i+L < n ∧ oddAdvance^[i] a = y ∧
        ε < weftHits S (n-i) a ∧ weftHits S n y ≤ weftHits S (n-i) a + ε := by
  obtain ⟨H,h⟩ := hem_witness e
  refine ⟨H,fun L => ?_⟩
  have g : ∀ᶠ A : ℕ in atTop, ∀ a ∈ range (H+1), ∀ j ∈ range (L+1),
      ∀ S : Finset ℕ, (∀ x ∈ S, A ≤ x) → weftHits S j a ≤ ε :=
    (Finset.eventually_all _).mpr fun a _ =>
      (Finset.eventually_all _).mpr fun j _ => hem_tail a j e
  filter_upwards [g,hem_light e] with A r b y o n S l u
  obtain ⟨a,t,v,i,w,d,z,k⟩ := h y o n S (b _ l) u
  have q : L < n-i := lt_of_not_ge fun f =>
    z.not_ge (r a (mem_range.mpr (by omega)) (n-i) (mem_range.mpr (by omega)) S l)
  exact ⟨a,t,v,i,by omega,d,z,k⟩

end CollatzConjecture.Ceiling.OddFirstHitCover
