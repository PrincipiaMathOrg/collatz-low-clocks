import Collatz.Community.Ledger.SameOddDateMass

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
# First arrivals at a moving odd target

Write y = U^t a, b for visit densities and H_n(a) for the first
arrival sum of 1/x on odd x at odd date n. Use the project's trace
floor, which gives one A > 0 with 1/x <= A*b(x) on odd units.

* dahlia_all, dahlia_move. If a is odd and y is nonperiodic, then
  H_{n+t}(y) - H_n(a) is between 0 and 22*A*(b(y)-b(a)).
  For n>0 replace 22 by 6. The extra starts form an antichain.
  For multiples of three use 4x+1 or 16x+5 as a paying unit.
* dahlia_sandwich. The supremum over n is comparable to the density
  difference in both directions. The lower constant is ln(4/3)/2.
* dahlia_variation. On an escape the sum of the one-step increases
  is finite even when maximizing over n separately at each step.
* dahlia_partners. The entire reciprocal mass of the equal-date
  class on an escape is at most 1/a plus 22*A times the remaining
  increase in visit density.
* dahlia_uniform. The harmonic level limit holds at date n+t
  for target U^t a as n tends to infinity, uniformly in t. This
  last theorem is unconditional for all positive odd starts.

This extends HarmonicLevels and SameOddDateMass. No assumption
of uniformity in the initial start is made or proved.
-/

namespace CollatzConjecture.Ceiling.MovingOddLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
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



lemma dahlia_set (o : Odd a) : AshSet {a} :=
  fun _ h => (mem_singleton.mp h).symm ▸ o

lemma dahlia_reach (o : Odd a) (x : ℕ) :
    AshReach {a} x ↔ reachesTarget a x := by
  constructor
  · rintro ⟨i,u⟩
    rw [← mem_singleton.mp u]
    exact clock_reach shortcut_clock x i
  intro h
  obtain ⟨i,v⟩ := arrive_ordinary_odd o h
  exact ⟨i,mem_singleton.mpr v⟩

lemma dahlia_odd (o : Odd a) (x : ℕ) :
    reachesTarget a x ↔ ∃ n, oddPath x n = a := by
  rw [← dahlia_reach o,ash_reach (dahlia_set o)]
  simp only [mem_singleton]

lemma dahlia_chain (q : oddPath x n = a) (t : ℕ) :
    oddPath x (n+t) = oddAdvance^[t] a := by
  rw [oddPath,Nat.add_comm n,Function.iterate_add_apply,← q,oddPath]

lemma dahlia_once (v : ¬Cyclic y) (l : oddPath x i = y) (r : oddPath x j = y) :
    i = j := by
  have g (a b : ℕ) (u : a < b) (h : oddPath x a = y) (w : oddPath x b = y) : False := by
    obtain ⟨k,d,e⟩ := clock_moves odd_advance_clock y (b-a)
    have f := dahlia_chain h (b-a)
    rw [Nat.add_sub_of_le u.le,w] at f
    exact v ⟨k,by omega,e.trans f.symm⟩
  rcases lt_trichotomy i j with u|u|u
  · exact (g i j u l r).elim
  · exact u
  exact (g j i u r l).elim

lemma dahlia_time (o : Odd x) (v : ¬Cyclic y) (n : ℕ) :
    AshHit {y} n x ↔ oddAdvance^[n] x = y := by
  have g (i : ℕ) : oddPath x i = y ↔ oddAdvance^[i] x = y := by
    rw [oddPath,stem_odd o]
  refine ⟨fun h => (g n).mp (mem_singleton.mp h.1),fun h => ?_⟩
  have p := (g n).mpr h
  exact ⟨mem_singleton.mpr p,fun i hi r => hi.ne (dahlia_once v (mem_singleton.mp r) p)⟩

/-- At the later date, the extra odd starts hit the advanced target
without hitting the old target at its indicated date. -/
def DahliaNew (a n t z : ℕ) :=
  Odd z ∧ oddAdvance^[n+t] z = oddAdvance^[t] a ∧ oddAdvance^[n] z ≠ a

lemma dahlia_extend (g : DahliaNew a n t z) (q : reachesTarget z x) :
    ∃ i, oddPath x i = z ∧ oddPath x (i+(n+t)) = oddAdvance^[t] a := by
  obtain ⟨i,b⟩ := (dahlia_odd g.1 x).mp q
  exact ⟨i,b,(dahlia_chain b (n+t)).trans g.2.1⟩

end CollatzConjecture.Ceiling.MovingOddLevels

namespace CollatzConjecture.Ceiling.MovingOddLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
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



lemma dahlia_disjoint (v : ¬Cyclic (oddAdvance^[t] a))
    (h : DahliaNew a n t u) (g : DahliaNew a n t z)
    (l : reachesTarget u x) (r : reachesTarget z x) : u=z := by
  obtain ⟨i,b,c⟩ := dahlia_extend h l
  obtain ⟨j,f,d⟩ := dahlia_extend g r
  have e : i=j := Nat.add_right_cancel (dahlia_once v c d)
  exact b.symm.trans (e.symm ▸ f)

lemma dahlia_avoid (o : Odd a) (v : ¬Cyclic (oddAdvance^[t] a))
    (g : DahliaNew a n t z) (r : reachesTarget z x) : ¬reachesTarget a x := by
  intro u
  obtain ⟨i,b,c⟩ := dahlia_extend g r
  obtain ⟨j,f⟩ := (dahlia_odd o x).mp u
  have e := dahlia_once v c (dahlia_chain f t)
  have w : i+n=j := by omega
  exact g.2.2 ((dahlia_chain b n).symm.trans (w.symm ▸ f))

lemma dahlia_flags (o : Odd a) (v : ¬Cyclic (oddAdvance^[t] a))
    (g : ∀ z ∈ S, DahliaNew a n t z) (x : ℕ) :
    (∑ z ∈ S, flag (reachesTarget z x)) + flag (reachesTarget a x) ≤
      flag (reachesTarget (oddAdvance^[t] a) x) := by
  by_cases b : ∃ z ∈ S, reachesTarget z x
  · obtain ⟨z,h,r⟩ := b
    have d : reachesTarget (oddAdvance^[t] a) z :=
      (g z h).2.1 ▸ clock_reach odd_advance_clock z (n+t)
    rw [flag_no (dahlia_avoid o v (g z h) r),add_zero,
      flag_yes (follows r d),sum_eq_single_of_mem z h,flag_yes r]
    intro u hu y
    exact flag_no fun w => y (dahlia_disjoint v (g u hu) (g z h) w r)
  rw [sum_eq_zero (fun z hz => flag_no (show ¬reachesTarget z x from fun r => b ⟨z,hz,r⟩)),zero_add]
  by_cases q : reachesTarget a x
  · rw [flag_yes q,flag_yes (follows q (clock_reach odd_advance_clock a t))]
  rw [flag_no q]
  exact (flag_bounds _).1

lemma dahlia_fraction (o : Odd a) (v : ¬Cyclic (oddAdvance^[t] a))
    (g : ∀ z ∈ S, DahliaNew a n t z) (N : ℕ) :
    (∑ z ∈ S, positiveStartsFraction (reachesTarget z) N) +
      positiveStartsFraction (reachesTarget a) N ≤
        positiveStartsFraction (reachesTarget (oddAdvance^[t] a)) N := by
  simp only [← total_norm,← sum_div,← add_div,total]
  rw [sum_comm (s:=S),← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => dahlia_flags o v g x)
    (Nat.cast_nonneg _)

theorem dahlia_pack (p : DensityList f) (o : Odd a) (v : ¬Cyclic (oddAdvance^[t] a))
    (g : ∀ z ∈ S, DahliaNew a n t z) :
    (∑ z ∈ S, f z) ≤ f (oddAdvance^[t] a)-f a := by
  have b := tendsto_finsetSum (f:=fun z => predecessorFraction z) S
    (fun z _ => p z)
  exact le_sub_iff_add_le.mpr (le_of_tendsto_of_tendsto' (b.add (p a))
    (p (oddAdvance^[t] a)) (dahlia_fraction o v g))

end CollatzConjecture.Ceiling.MovingOddLevels

namespace CollatzConjecture.Ceiling.MovingOddLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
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



def DahliaFloor (A : ℝ) :=
  0 < A ∧ ∀ f : ℕ → ℝ, DensityList f → ∀ x : ℕ, Odd x → ¬3 ∣ x → 1/(x:ℝ) ≤ A*f x

lemma dahlia_floor : ∃ A : ℝ, DahliaFloor A := by
  obtain ⟨A,u,b⟩ := unit_floor
  obtain ⟨w,c⟩ := has_cell_law
  refine ⟨A,u,?_⟩
  intro f p x o h
  have v := b w c x x (mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.odd_iff.mp o,h⟩)
  have g : (x:ℝ) > 0 := by exact_mod_cast o.pos
  rw [div_le_iff₀ g]
  refine v.trans ?_
  calc
    _ ≤ A*x*f x := mul_le_mul_of_nonneg_left (cell_to_visit p c x x) (by positivity)
    _ = _ := by ring

lemma dahlia_pay (p : DensityList f) (o : Odd a)
    (v : ¬Cyclic (oddAdvance^[t] a)) (c : DahliaFloor C)
    (g : ∀ z ∈ S, DahliaNew a n t z ∧ ¬3 ∣ z) :
    (∑ z ∈ S, 1/(z:ℝ)) ≤ C*(f (oddAdvance^[t] a)-f a) := by
  have h := dahlia_pack (n:=n) p o v (S:=S) fun z hz => (g z hz).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h c.1.le)
  rw [mul_sum]
  exact sum_le_sum fun z hz => c.2 _ p z (g z hz).1.1 (g z hz).2

lemma dahlia_quad (h : 0 < n) (g : DahliaNew a n t z) : DahliaNew a n t (4*z+1) := by
  have e (k : ℕ) (u : 0 < k) : oddAdvance^[k] (4*z+1) = oddAdvance^[k] z := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,violet_quad g.1]
  refine ⟨Nat.odd_iff.mpr (by omega),(e _ (by omega)).trans g.2.1,?_⟩
  rw [e n h]
  exact g.2.2

lemma dahlia_side (p : DensityList f) (o : Odd a)
    (v : ¬Cyclic (oddAdvance^[t] a)) (c : DahliaFloor C) (h : 0 < n)
    (g : ∀ z ∈ S, DahliaNew a n t z ∧ 3 ∣ z) :
    (∑ z ∈ S, 1/(z:ℝ)) ≤ 5*(C*(f (oddAdvance^[t] a)-f a)) := by
  let r (z : ℕ) := 4*z+1
  have u : Function.Injective r := by intro x y b;unfold r at b;omega
  have e (x : ℕ) (hx : x ∈ S.image r) : DahliaNew a n t x ∧ ¬3 ∣ x := by
    obtain ⟨z,l,rfl⟩ := mem_image.mp hx
    have b := (g z l).2
    exact ⟨dahlia_quad h (g z l).1,by unfold r;omega⟩
  have w := dahlia_pay p o v c e
  rw [sum_image u.injOn] at w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 5))
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  have a := (g z hz).1.1.pos
  have l : 0 < r z := by unfold r;omega
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show r z ≤ 5*z by unfold r;omega)

end CollatzConjecture.Ceiling.MovingOddLevels

namespace CollatzConjecture.Ceiling.MovingOddLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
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



lemma dahlia_cut (p : DensityList f) (o : Odd a)
    (v : ¬Cyclic (oddAdvance^[t] a)) (c : DahliaFloor C) (h : 0 < n)
    (g : ∀ z ∈ S, DahliaNew a n t z) :
    (∑ z ∈ S, 1/(z:ℝ)) ≤ 6*C*(f (oddAdvance^[t] a)-f a) := by
  rw [← sum_filter_add_sum_filter_not S (fun z => 3 ∣ z)]
  have l := dahlia_side p o v c h (S:=S.filter fun z => 3 ∣ z)
    (fun z hz => ⟨g z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
  have r := dahlia_pay (n:=n) p o v c (S:=S.filter fun z => ¬3 ∣ z)
    (fun z hz => ⟨g z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
  linarith only [l,r]

lemma dahlia_row (v : ¬Cyclic (oddAdvance^[t] a)) (n z : ℕ) :
    ashWeight {oddAdvance^[t] a} (n+t) z - ashWeight {a} n z =
      if DahliaNew a n t z then 1/(z:ℝ) else 0 := by
  have g : ¬Cyclic a := fun e => v (e.forward (clock_reach odd_advance_clock a t))
  by_cases o : Odd z
  · simp only [ashWeight,DahliaNew,o,true_and,dahlia_time o v,dahlia_time o g]
    by_cases q : oddAdvance^[n] z = a
    · have r : oddAdvance^[n+t] z = oddAdvance^[t] a := by
        rw [Nat.add_comm n,Function.iterate_add_apply,q]
      simp [q,r]
    simp [q]
  simp [ashWeight,DahliaNew,o]

/-- Difference of two entire inverse levels. The target need only be
nonperiodic at the later endpoint. The constants depend on neither
the initial target, nor either of the two dates. -/
theorem dahlia_move (p : DensityList f) (o : Odd a)
    (v : ¬Cyclic (oddAdvance^[t] a)) (c : DahliaFloor C) (h : 0 < n) :
    let d := harmonicLevel {oddAdvance^[t] a} (n+t) - harmonicLevel {a} n
    0 ≤ d ∧ d ≤ 6*C*(f (oddAdvance^[t] a)-f a) := by
  dsimp only [harmonicLevel]
  have z := harmonic_summable {oddAdvance^[t] a} (n+t)
  have w := harmonic_summable {a} n
  rw [← z.tsum_sub w]
  constructor
  · apply tsum_nonneg
    intro x
    rw [dahlia_row v]
    split <;> positivity
  apply (z.sub w).tsum_le_of_sum_le
  intro S
  have b := dahlia_cut p o v c h (S:=S.filter (DahliaNew a n t))
    (fun _ hx => (mem_filter.mp hx).2)
  rw [sum_filter] at b
  exact le_trans (sum_le_sum fun x _ => (dahlia_row v n x).le) b

end CollatzConjecture.Ceiling.MovingOddLevels

namespace CollatzConjecture.Ceiling.MovingOddLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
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



/-- At time zero the usual replacement 4z+1 could coincide with
the old root. If that root is 1 modulo 3, use 16z+5 throughout. -/
def dahliaRaise (a z : ℕ) := violetRaise (if a%3=1 then 0 else 1) z

lemma dahlia_raise (g : DahliaNew a 0 t z) (q : 3 ∣ z) :
    DahliaNew a 0 t (dahliaRaise a z) ∧ ¬3 ∣ dahliaRaise a z := by
  have b : 0 < t := by
    by_contra! h
    obtain rfl : t = 0 := by omega
    exact g.2.2 g.2.1
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  have e : dahliaRaise a z ≠ a ∧ ¬3 ∣ dahliaRaise a z := by
    by_cases w : a%3=1
    · rw [dahliaRaise,ite_eq_left w]
      change 16*z+5 ≠ a ∧ ¬3 ∣ 16*z+5
      omega
    rw [dahliaRaise,ite_eq_right w]
    change 4*z+1 ≠ a ∧ ¬3 ∣ 4*z+1
    omega
  refine ⟨⟨violet_odd ..,?_,e.1⟩,e.2⟩
  rw [dahliaRaise,Nat.zero_add,Function.iterate_succ_apply,violet_keep g.1,
    ← Function.iterate_succ_apply]
  simpa only [Nat.zero_add] using g.2.1

lemma dahlia_side_zero (p : DensityList f) (o : Odd a)
    (v : ¬Cyclic (oddAdvance^[t] a)) (c : DahliaFloor C)
    (g : ∀ z ∈ S, DahliaNew a 0 t z ∧ 3 ∣ z) :
    (∑ z ∈ S, 1/(z:ℝ)) ≤ 21*(C*(f (oddAdvance^[t] a)-f a)) := by
  have u : Function.Injective (dahliaRaise a) := violet_inj _
  have e (x : ℕ) (hx : x ∈ S.image (dahliaRaise a)) :
      DahliaNew a 0 t x ∧ ¬3 ∣ x := by
    obtain ⟨z,l,rfl⟩ := mem_image.mp hx
    exact dahlia_raise (g z l).1 (g z l).2
  have w := dahlia_pay p o v c e
  rw [sum_image u.injOn] at w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 21))
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  have h := (g z hz).1.1.pos
  have l : 0 < dahliaRaise a z := (violet_odd ..).pos
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show dahliaRaise a z ≤ 21*z by unfold dahliaRaise violetRaise;split_ifs <;> omega)

lemma dahlia_all_cut (p : DensityList f) (o : Odd a)
    (v : ¬Cyclic (oddAdvance^[t] a)) (c : DahliaFloor C)
    (g : ∀ z ∈ S, DahliaNew a n t z) :
    (∑ z ∈ S, 1/(z:ℝ)) ≤ 22*C*(f (oddAdvance^[t] a)-f a) := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · rw [← sum_filter_add_sum_filter_not S (fun z => 3 ∣ z)]
    have l := dahlia_side_zero p o v c (S:=S.filter fun z => 3 ∣ z)
      (fun z hz => ⟨g z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
    have r := dahlia_pay (n:=0) p o v c (S:=S.filter fun z => ¬3 ∣ z)
      (fun z hz => ⟨g z (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩)
    linarith only [l,r]
  exact (dahlia_cut p o v c h g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) c.1.le)
    (sub_nonneg.mpr (visit_along p (clock_reach odd_advance_clock a t))))

end CollatzConjecture.Ceiling.MovingOddLevels

namespace CollatzConjecture.Ceiling.MovingOddLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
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



/-- All offsets, including date zero. -/
theorem dahlia_all (p : DensityList f) (o : Odd a)
    (v : ¬Cyclic (oddAdvance^[t] a)) (c : DahliaFloor C) (n : ℕ) :
    let d := harmonicLevel {oddAdvance^[t] a} (n+t) - harmonicLevel {a} n
    0 ≤ d ∧ d ≤ 22*C*(f (oddAdvance^[t] a)-f a) := by
  dsimp only [harmonicLevel]
  have z := harmonic_summable {oddAdvance^[t] a} (n+t)
  have w := harmonic_summable {a} n
  rw [← z.tsum_sub w]
  constructor
  · apply tsum_nonneg
    intro x
    rw [dahlia_row v]
    split <;> positivity
  apply (z.sub w).tsum_le_of_sum_le
  intro S
  have b := dahlia_all_cut p o v c (n:=n) (S:=S.filter (DahliaNew a n t))
    (fun _ hx => (mem_filter.mp hx).2)
  rw [sum_filter] at b
  exact le_trans (sum_le_sum fun x _ => (dahlia_row v n x).le) b

lemma dahlia_limit (p : DensityList f) (o : Odd a) :
    Tendsto (harmonicLevel {a}) atTop (𝓝 (scale*f a)) := by
  apply harmonic_limit (dahlia_set o)
  rw [show AshReach {a} = reachesTarget a from funext fun _ => propext (dahlia_reach o _)]
  exact p a

noncomputable def dahliaRise (a t : ℕ) :=
  ⨆ n, harmonicLevel {oddAdvance^[t] a} (n+t) - harmonicLevel {a} n

theorem dahlia_sandwich (p : DensityList f) (o : Odd a)
    (v : ¬Cyclic (oddAdvance^[t] a)) (c : DahliaFloor C) :
    scale*(f (oddAdvance^[t] a)-f a) ≤ dahliaRise a t ∧
    dahliaRise a t ≤ 22*C*(f (oddAdvance^[t] a)-f a) := by
  have b := dahlia_all p o v c
  constructor
  · rw [mul_sub]
    have z := ((dahlia_limit p (laurel_odd o t)).comp (tendsto_add_atTop_nat t)).sub
      (dahlia_limit p o)
    apply le_of_tendsto' z
    intro n
    exact le_ciSup (f:=fun i => harmonicLevel {oddAdvance^[t] a} (i+t) -
      harmonicLevel {a} i) ⟨_,Set.forall_mem_range.mpr fun i => (b i).2⟩ n
  exact ciSup_le fun n => (b n).2

end CollatzConjecture.Ceiling.MovingOddLevels

namespace CollatzConjecture.Ceiling.MovingOddLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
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



/-- Supremum of the visit densities along the odd path. -/
noncomputable def dahliaMass (f : ℕ → ℝ) (a : ℕ) :=
  ⨆ j : ℕ, f (oddAdvance^[j] a)

lemma dahlia_mono (p : DensityList f) (a : ℕ) :
    Monotone fun j : ℕ => f (oddAdvance^[j] a) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact visit_along p (clock_reach odd_advance_clock _ 1)

lemma dahlia_bdd (p : DensityList f) (a : ℕ) :
    BddAbove (Set.range fun j : ℕ => f (oddAdvance^[j] a)) := by
  refine ⟨1,Set.forall_mem_range.mpr fun i => ?_⟩
  apply le_of_tendsto' (p (oddAdvance^[i] a))
  exact fun n => prob_le n _

lemma dahlia_bound (p : DensityList f) (a i : ℕ) :
    f (oddAdvance^[i] a) ≤ dahliaMass f a :=
  le_ciSup (dahlia_bdd p a) i

lemma dahlia_density (p : DensityList f) (a : ℕ) :
    Tendsto (fun j => f (oddAdvance^[j] a)) atTop (𝓝 (dahliaMass f a)) :=
  tendsto_atTop_ciSup (dahlia_mono p a) (dahlia_bdd p a)

lemma dahlia_off (v : ¬Bounded a) (j : ℕ) : ¬Cyclic (oddAdvance^[j] a) :=
  fun h => escaping_later v (clock_reach odd_advance_clock a j) h.bounded

lemma dahlia_step (p : DensityList f) (o : Odd a)
    (v : ¬Bounded a) (c : DahliaFloor C) (i : ℕ) :
    let r := f (oddAdvance^[i+1] a)-f (oddAdvance^[i] a)
    scale*r ≤ dahliaRise (oddAdvance^[i] a) 1 ∧
    dahliaRise (oddAdvance^[i] a) 1 ≤ 22*C*r := by
  dsimp only
  rw [Function.iterate_succ_apply']
  exact dahlia_sandwich p (laurel_odd o i)
    (dahlia_off (escaping_later v (clock_reach odd_advance_clock _ i)) 1) c

end CollatzConjecture.Ceiling.MovingOddLevels

namespace CollatzConjecture.Ceiling.MovingOddLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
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



lemma dahlia_partial (p : DensityList f) (o : Odd a)
    (v : ¬Bounded a) (c : DahliaFloor C) (n : ℕ) :
    let r := f (oddAdvance^[n] a)-f a
    scale*r ≤ ∑ i ∈ range n, dahliaRise (oddAdvance^[i] a) 1 ∧
    ∑ i ∈ range n, dahliaRise (oddAdvance^[i] a) 1 ≤ 22*C*r := by
  let g (i : ℕ) := f (oddAdvance^[i] a)
  have e : f (oddAdvance^[n] a)-f a = ∑ i ∈ range n, (g (i+1)-g i) :=
    (sum_range_sub g n).symm
  dsimp only
  rw [e,mul_sum,mul_sum]
  exact ⟨sum_le_sum fun i _ => (dahlia_step p o v c i).1,
    sum_le_sum fun i _ => (dahlia_step p o v c i).2⟩

/-- Uniform in the inverse depth, even when maximized anew at each step. -/
theorem dahlia_variation (p : DensityList f) (o : Odd a)
    (v : ¬Bounded a) (c : DahliaFloor C) :
    let r := dahliaMass f a-f a
    let w := fun i : ℕ => dahliaRise (oddAdvance^[i] a) 1
    Summable w ∧ scale*r ≤ ∑' i, w i ∧ ∑' i, w i ≤ 22*C*r := by
  let w := fun i : ℕ => dahliaRise (oddAdvance^[i] a) 1
  have b := dahlia_partial p o v c
  have h : Summable w := by
    refine summable_of_sum_range_le (c:=22*C*(dahliaMass f a-f a)) (fun i => ?_) (fun i => ?_)
    · exact le_trans (mul_nonneg scale_pos.le (sub_nonneg.mpr (dahlia_mono p a
        (Nat.le_succ i)))) (dahlia_step p o v c i).1
    exact (b i).2.trans (mul_le_mul_of_nonneg_left (sub_le_sub (dahlia_bound p a i) le_rfl) (mul_nonneg (by norm_num) c.1.le))
  have g := (dahlia_density p a).sub_const (f a)
  have l := h.hasSum.tendsto_sum_nat
  exact ⟨h,le_of_tendsto_of_tendsto' (g.const_mul scale) l (fun n => (b n).1),
    le_of_tendsto_of_tendsto' l (g.const_mul (22*C)) (fun n => (b n).2)⟩

end CollatzConjecture.Ceiling.MovingOddLevels

namespace CollatzConjecture.Ceiling.MovingOddLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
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



lemma dahlia_partner_eq (v : ¬Bounded a) (n : ℕ) :
    harmonicLevel {oddAdvance^[n] a} n = woadMass 0 n a := by
  rw [harmonicLevel,woadMass,ash_equal]
  refine tsum_congr fun x => ?_
  by_cases u : Odd x
  · rw [ashOdd,ashOdd,show AshHit {oddAdvance^[n] a} n x = WoadAt a n x from
      propext ((dahlia_time u (dahlia_off v _) _).trans (woad_odd u ..).symm)]
  simp [ashOdd,rowOdd,u]

/-- At every finite date on an escape, the mass of all distinct partners
already synchronized is paid for by the increase in visit density. -/
theorem dahlia_partners_at (p : DensityList f) (o : Odd a)
    (v : ¬Bounded a) (c : DahliaFloor C) (n : ℕ) :
    woadMass 0 n a ≤ 1/(a:ℝ) + 22*C*(f (oddAdvance^[n] a)-f a) := by
  have g := (dahlia_all p o (dahlia_off v n) c 0).2
  rw [Nat.zero_add,dahlia_partner_eq v,show harmonicLevel {a} 0 = woadMass 0 0 a from
    dahlia_partner_eq v 0,woad_zero o,hRow,trit_zeroth] at g
  exact sub_le_iff_le_add'.mp g

theorem dahlia_partners (p : DensityList f) (o : Odd a)
    (v : ¬Bounded a) (c : DahliaFloor C) :
    woadTotal a ≤ 1/(a:ℝ) + 22*C*(dahliaMass f a-f a) := by
  have g := ((dahlia_density p a).sub_const (f a)).const_mul (22*C)
  exact le_of_tendsto_of_tendsto' (woad_limit o v)
    (g.const_add (1/(a:ℝ))) (dahlia_partners_at p o v c)

end CollatzConjecture.Ceiling.MovingOddLevels

namespace CollatzConjecture.Ceiling.MovingOddLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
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



/-- Error measured with respect to the endpoint at the specified date. -/
noncomputable def dahliaErr (f : ℕ → ℝ) (a n i : ℕ) :=
  harmonicLevel {oddAdvance^[i] a} (n+i) - scale*f (oddAdvance^[i] a)

lemma dahlia_finite (p : DensityList f) (o : Odd a)
    (e : 0 < ε) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ range (N+1), |dahliaErr f a n i| < ε := by
  refine (eventually_all_finset _).mpr fun i _ => ?_
  have h := (dahlia_limit p (laurel_odd o i)).comp (tendsto_add_atTop_nat i)
  simpa only [Metric.ball,Real.dist_eq,Set.mem_ofPred,Function.comp_apply,dahliaErr]
    using h.eventually (Metric.ball_mem_nhds _ e)

lemma dahlia_diff (p : DensityList f) (o : Odd a)
    (v : ¬Bounded a) (c : DahliaFloor C) (h : i ≤ j) (n : ℕ) :
    |dahliaErr f a n j - dahliaErr f a n i| ≤
      (22*C+scale)*(dahliaMass f a-f (oddAdvance^[i] a)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  have b := dahlia_all p (laurel_odd o i)
    (dahlia_off (escaping_later v (clock_reach odd_advance_clock _ i)) t) c (n+i)
  have w : oddAdvance^[t] (oddAdvance^[i] a) = oddAdvance^[i+t] a := by
    rw [add_comm i,Function.iterate_add_apply]
  dsimp only at b
  rw [w,add_assoc] at b
  have d := sub_nonneg.mpr (dahlia_mono p a (show i ≤ i+t by omega))
  have l := sub_nonneg.mpr (dahlia_bound p a (i+t))
  have u := sub_nonneg.mpr (dahlia_bound p a i)
  unfold dahliaErr
  rw [abs_le]
  constructor
  · linarith only [b.1,mul_nonneg scale_pos.le l,mul_nonneg c.1.le u]
  linarith only [b.2,mul_nonneg scale_pos.le d,mul_nonneg scale_pos.le u,
    mul_nonneg c.1.le l]

end CollatzConjecture.Ceiling.MovingOddLevels

namespace CollatzConjecture.Ceiling.MovingOddLevels
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritPeakSlope TritSquareSlope TritRowTransport UniformFirstWeight UniformTraceFloor MaximalOccupation SingleTableDrop SparseTritDeficit TritTableDrawdown OddSegmentRates ValuationListRatio HarmonicLevels SameOddDateMass
open ShortcutSparsity (every_depth single_trace_limit integer_nonneg)
open TritBandScreen (kept_pos trit_zeroth unit_trit)
open Fork FirstExitPredecessors Erdos1135.Tao
open Frontier hiding flag path_limit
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



lemma dahlia_escape_uniform (p : DensityList f) (o : Odd a)
    (v : ¬Bounded a) (c : DahliaFloor C) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, |dahliaErr f a n i| < ε := by
  have g : Tendsto (fun j => (22*C+scale)*(dahliaMass f a-f (oddAdvance^[j] a)))
      atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using
      ((dahlia_density p a).const_sub (dahliaMass f a)).const_mul (22*C+scale)
  obtain ⟨N,h⟩ := (g.eventually (gt_mem_nhds (half_pos e))).exists
  filter_upwards [dahlia_finite p o (half_pos e) N] with n hn
  intro i
  rcases le_total i N with l|l
  · exact (hn i (mem_range.mpr (by omega))).trans (half_lt_self e)
  have w := (dahlia_diff p o v c l n).trans_lt h
  have b := hn N (mem_range.mpr (by omega))
  rw [abs_lt] at w b ⊢
  constructor <;> linarith only [w.1,w.2,b.1,b.2]

lemma dahlia_bounded_uniform (p : DensityList f)
    (v : Bounded a) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, Odd x → reachesTarget x a →
      |harmonicLevel {x} n - scale*f x| < ε := by
  obtain ⟨B,h⟩ := v
  have g : ∀ᶠ n : ℕ in atTop, ∀ x ∈ range (B+1), Odd x →
      |harmonicLevel {x} n - scale*f x| < ε := by
    refine (eventually_all_finset _).mpr fun x _ => ?_
    by_cases q : Odd x
    · exact ((dahlia_limit p q).eventually (Metric.ball_mem_nhds _ e)).mono
        fun n hn _ => by simpa only [Metric.mem_ball,Real.dist_eq] using hn
    exact Eventually.of_forall fun _ u => (q u).elim
  filter_upwards [g] with n hn
  rintro x u ⟨i,rfl⟩
  exact hn _ (mem_range.mpr (Nat.lt_succ_iff.mpr (h i))) u

/-- Uniform in the forward displacement of the target. For a periodic
endpoint the inverse levels count only first visits. -/
theorem dahlia_uniform (p : DensityList f) (o : Odd a) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      |harmonicLevel {oddAdvance^[i] a} (n+i) - scale*f (oddAdvance^[i] a)| < ε := by
  by_cases v : Bounded a
  · obtain ⟨N,h⟩ := eventually_atTop.mp (dahlia_bounded_uniform p v e)
    refine eventually_atTop.mpr ⟨N,fun n hN i => ?_⟩
    exact h (n+i) (by omega) _ (laurel_odd o i) (clock_reach odd_advance_clock _ _)
  obtain ⟨C,c⟩ := dahlia_floor
  exact dahlia_escape_uniform p o v c e

end CollatzConjecture.Ceiling.MovingOddLevels
