import Collatz.Community.Ledger.UniformTraceFloor
import Collatz.Community.Ledger.UniformFirstWeight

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
# Uniform maximal inequality for first visits and discounted occupation

Compare Matthew Hart n-d9bdcaa9fd on odd samples of hitting starts,
Sven Ullrich n-930859ffdf on reciprocal sums, and Anton Shakov
n-e2e992da0f on first landings. The proof uses the community trit
law, actual first-entry products and the port of Lech Mazur's work.

* segment_allowance and simple_product bound the price of any
  nonrepeating segment by combining the capped trace with the
  summable trace losses. There is no restriction on the endpoint.
* maximal_sample compares any given initial sample with every
  sufficiently large one, simultaneously for EVERY PastTest. These
  two one-step rules require no limiting density hypothesis.
* maximal_visit: the proportion through N ever visiting unit y by
  shortcut steps is at most an absolute multiple of hitTrace y
  (the value divided by scale gives the limiting first-weight
  mean). On periodic targets this includes the one-lap correction.
* occupation_series identifies the corresponding all-visits kernel.
* occupation_total_variation works for any test integrable against
  rootValue and zero on multiples of three. No bound on the test
  or a common truncation of the paths is required.

The trace is not assumed to be summable itself. The absolute
constant in maximal_visit is not claimed to be small or effective.
Neither open Collatz step follows from this estimate alone.
-/

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def TraceFloor (c : ℝ) :=
  0 < c ∧ ∀ y : ℕ, ¬3 ∣ y → c ≤ traceValue y

variable {c d : ℝ}

lemma floor_exists : ∃ c, TraceFloor c := unit_trace_floor

lemma double_input (o : Odd x) :
    factor x * rootValue x + rootValue (2*T x) ≤ rootValue (T x) := by
  let f := pieceTo T factor rootValue (T x)
  have e : x ≠ 2*T x := by have := T_odd o;omega
  have g : ({x,2*T x}:Finset ℕ) ⊆ range (2*T x+1) := by
    intro i p
    have := shortcut_parent (x:=x) rfl
    simp only [mem_insert,mem_singleton] at p
    exact mem_range.mpr (by omega)
  have l : ∀ i, 0 ≤ f i := by
    intro i
    unfold f pieceTo
    split
    · exact mul_nonneg (factor_pos _).le (root_nonneg _)
    exact le_rfl
  have t := sum_le_sum_of_subset_of_nonneg g (fun i _ _ => l i)
  rw [← root_harmonic (show 2*T x < 2*T x+1 by omega)]
  refine le_trans ?_ t
  rw [sum_insert (by simpa only [mem_singleton] using e),sum_singleton]
  simp only [f,pieceTo,ite_true,T_even,even_factor,one_mul,le_refl]

lemma sibling_topup (p : TraceFloor c) (o : Odd x) :
    (1-factor x)*c ≤ rootValue (2*T x) := by
  have u : ¬3 ∣ 2*T x := by have := T_odd o;omega
  have h := p.2 _ u
  rw [traceValue,T_odd o] at h
  rw [factor,ite_eq_left o,T_odd o]
  push_cast at h
  have f : 1-3*(x:ℝ)/(3*x+1)=1/(3*x+1) := by field_simp;ring
  rw [f,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  exact h

theorem root_climb (p : TraceFloor c) (x : ℕ) :
    factor x*rootValue x + (1-factor x)*c ≤ rootValue (T x) := by
  rcases Nat.even_or_odd x with ⟨k,e⟩|o
  · rw [e,← two_mul,even_factor,sub_self,zero_mul,add_zero,one_mul,T_even]
    exact root_half_step _
  exact (add_le_add_right (sibling_topup p o) _).trans (double_input o)

end CollatzConjecture.Ceiling.MaximalOccupation

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def allPayments := ∑' x, traceCost x

lemma allPayments_nn : 0 ≤ allPayments := tsum_nonneg cost_nonneg

variable {c d A B : ℝ} {g : ℕ → ℝ}

/-!
## Combining the trace floor and the entire loss budget

The truncated trace can rise by at most c on a segment. Even if
the untruncated trace at the end is enormous, the total of the
other terms on a segment without repetitions is at most allPayments.
-/

noncomputable def clippedTrace (c : ℝ) (x : ℕ) := min c (rootValue x)

lemma clipped_payment (p : TraceFloor c) (x : ℕ) :
    c * (1-factor x) ≤ clippedTrace c (T x) - clippedTrace c x + traceCost x := by
  have t := mul_le_mul_of_nonneg_left (min_le_right c (rootValue x)) (factor_pos x).le
  have u := mul_le_mul_of_nonneg_left (min_le_left c (rootValue x)) (factor_pos x).le
  have a : factor x * clippedTrace c x + (1-factor x)*c ≤ clippedTrace c (T x) :=
    le_min (by unfold clippedTrace;linarith only [u])
      ((add_le_add_left t _).trans (root_climb p _))
  have b := mul_le_mul_of_nonneg_left (min_le_right c (rootValue x))
    (sub_nonneg.mpr (factor_le x))
  rw [cost_eq,paid]
  unfold clippedTrace at *
  linarith only [a,b]

theorem segment_allowance (p : TraceFloor c)
    (u : Set.InjOn (fun i => T^[i] x) ↑(range t)) :
    c * (∑ i ∈ range t, (1-factor (T^[i] x))) ≤ c + allPayments := by
  have b := sum_le_sum (s:=range t) (fun i _ => clipped_payment p (T^[i] x))
  simp_rw [← Function.iterate_succ_apply' T] at b
  rw [← mul_sum,sum_add_distrib,sum_range_sub (fun i => clippedTrace c (T^[i] x)),Function.iterate_zero_apply] at b
  have z : 0 ≤ clippedTrace c x := le_min p.1.le (root_nonneg _)
  have f : ∑ i ∈ range t, traceCost (T^[i] x) ≤ allPayments := by
    rw [← sum_image u]
    exact trace_cost_sum.sum_le_tsum _ (fun y _ => cost_nonneg _)
  exact b.trans (add_le_add ((sub_le_self _ z).trans (min_le_left ..)) f)

end CollatzConjecture.Ceiling.MaximalOccupation

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {c d A B : ℝ} {g : ℕ → ℝ}

lemma factor_floor (x : ℕ) : (3:ℝ)/4 ≤ factor x := by
  rw [factor]
  split
  · next o =>
    have : (1:ℝ) ≤ x := by exact_mod_cast o.pos
    rw [le_div_iff₀ (by positivity)]
    linarith
  norm_num

lemma factor_exponential (x : ℕ) :
    Real.exp (-(2*(1-factor x))) ≤ factor x := by
  have p := factor_pos x
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have q : 1 ≤ (2*(1-factor x) + 1)*factor x := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (factor_le x))
      (show 0 ≤ 2*factor x-1 by linarith only [factor_floor x])]
  rw [mul_comm (factor x)]
  exact q.trans (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) p.le)

lemma path_exponential (x t : ℕ) :
    Real.exp (-(2*∑ i ∈ range t, (1-factor (T^[i] x)))) ≤ pathWeight x t := by
  induction t generalizing x with
  | zero => simp [pathWeight]
  | succ t ih =>
    rw [pathWeight,sum_range_succ',mul_add,neg_add,add_comm,Real.exp_add]
    simp_rw [Function.iterate_succ_apply,Function.iterate_zero_apply]
    exact mul_le_mul (factor_exponential x) (ih _) (Real.exp_pos _).le (factor_pos x).le

theorem simple_product :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x t : ℕ,
    Set.InjOn (fun i => T^[i] x) ↑(range t) → c ≤ pathWeight x t := by
  obtain ⟨d,h⟩ := floor_exists
  have p := h.1
  have q := allPayments_nn
  refine ⟨Real.exp (-(2*((d+allPayments)/d))),Real.exp_pos _,Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)),fun x t j => ?_⟩
  have r := (le_div_iff₀' p).mpr (segment_allowance h j)
  exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left r (by norm_num :
    (0:ℝ) ≤ 2)))).trans (path_exponential _ _)

lemma first_segment (h : Arrive y x) :
    Set.InjOn (fun i => T^[i] x) ↑(range (Nat.find h)) := by
  have b (i j : ℕ) (u : j < Nat.find h) (p : i < j)
      (e : T^[i] x = T^[j] x) : False := by
    refine Nat.find_min h (show Nat.find h - j + i < Nat.find h by omega) ?_
    rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,Nat.sub_add_cancel u.le]
    exact Nat.find_spec h
  intro i u j v e
  rcases lt_trichotomy i j with l|l|l
  · exact (b i j (mem_range.mp v) l e).elim
  · exact l
  exact (b j i (mem_range.mp u) l e.symm).elim

theorem first_product :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ y x : ℕ, Arrive y x → c ≤ firstWeight y x := by
  obtain ⟨c,l,w,h⟩ := simple_product
  refine ⟨c,l,w,fun y x a => ?_⟩
  rw [firstWeight,dite_eq_left a]
  exact h _ _ (first_segment a)

end CollatzConjecture.Ceiling.MaximalOccupation

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma from_double (r : reachesTarget (2*y) x) : Arrive y x := by
  obtain ⟨i,u⟩ := r
  induction i using Nat.strong_induction_on generalizing x with
  | _ i ih =>
    by_cases q : i = 0
    · subst i
      rw [Function.iterate_zero_apply] at u
      subst x
      exact ⟨1,by rw [Function.iterate_one,T_even]⟩
    rcases Nat.even_or_odd x with ⟨a,rfl⟩|o
    · rw [← two_mul] at u ⊢
      have g : collatzStep^[i-1] a = 2*y := by
        have h : collatzStep (2*a) = a := by simp [collatzStep]
        conv_rhs => rw [← u,← Nat.sub_add_cancel (by omega : 1 ≤ i),Function.iterate_succ_apply,h]
      apply arrive_pre
      rw [T_even]
      exact ih _ (by omega) g
    apply arrive_pre
    have e : collatzStep x = 2*T x := by
      rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]
    by_cases l : i = 1
    · rw [l,Function.iterate_one,e] at u
      rw [show T x = y by omega]
      exact arrive_zero y
    have g : collatzStep^[i-2] (T x) = 2*y := by
      have h : collatzStep (2*T x) = T x := by simp [collatzStep]
      conv_rhs => rw [← u,← Nat.sub_add_cancel (by omega : 2 ≤ i),
        Function.iterate_succ_apply,e,Function.iterate_succ_apply,h]
    exact ih _ (by omega) g

end CollatzConjecture.Ceiling.MaximalOccupation

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma arrive_ordinary_odd (o : Odd x) (q : reachesTarget x y) : Arrive x y := by
  obtain ⟨_|i,v⟩ := q
  · exact ⟨0,v⟩
  rw [Function.iterate_succ_apply'] at v
  apply from_double
  refine ⟨i,?_⟩
  obtain ⟨k,w⟩ := o
  rcases Nat.even_or_odd (collatzStep^[i] y) with ⟨j,h⟩|r
  · rw [collatzStep,ite_eq_left (show Even (collatzStep^[i] y) from ⟨j,h⟩)] at v
    omega
  rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr r)] at v
  obtain ⟨j,h⟩ := r
  omega

end CollatzConjecture.Ceiling.MaximalOccupation

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {c d A B : ℝ} {g : ℕ → ℝ}

/-!
## A family for which large samples dominate all earlier samples

A test can grow at the next step by the reciprocal of the
one-step factor. Its value at a multiple of three may not
exceed its value at the next step. This second restriction
is needed because such a singleton can have zero visit density.
-/

def PastTest (g : ℕ → ℝ) : Prop :=
  (∀ x, 0 ≤ g x) ∧ (∀ x, factor x * g (T x) ≤ g x) ∧
  ∀ x, 3 ∣ x → g x ≤ g (T x)

def HoldsBack (c : ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ y x, Arrive y x → c*g y ≤ g x

def ProductFloor (c : ℝ) : Prop :=
  0 < c ∧ c ≤ 1 ∧ ∀ y x : ℕ, Arrive y x → c ≤ firstWeight y x

lemma PastTest.track (p : PastTest g) (x t : ℕ) :
    pathWeight x t * g (T^[t] x) ≤ g x := by
  induction t generalizing x with
  | zero => simp [pathWeight]
  | succ t ih =>
    rw [pathWeight,Function.iterate_succ_apply,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih _) (factor_pos _).le).trans (p.2.1 x)

theorem PastTest.holds (p : PastTest g) (b : ProductFloor c) : HoldsBack c g := by
  intro y x a
  have v := p.track x (Nat.find a)
  rw [Nat.find_spec a] at v
  have t := b.2.2 y x a
  rw [firstWeight,dite_eq_left a] at t
  exact (mul_le_mul_of_nonneg_right t (p.1 _)).trans v

lemma weight_past (u : ¬3 ∣ y) : PastTest (firstWeight y) := by
  refine ⟨fun x => (first_range ..).1,step_lower y, fun x a => ?_⟩
  have v : x ≠ y := by omega
  rw [hit_weight_step v]
  exact mul_le_of_le_one_left (first_range ..).1 (factor_le _)

noncomputable def unitWindow (N : ℕ) := (Icc 1 N).filter (fun x => Odd x ∧ ¬3 ∣ x)

lemma within_window (v : a ∈ unitWindow R) (u : firstOddLanding R x = some a) :
    Arrive a x := by
  obtain ⟨r,o,_⟩ := mem_filter.mp v
  obtain ⟨i,t,_⟩ := cell_iff.mp u
  exact arrive_ordinary_odd o ⟨i,t⟩

end CollatzConjecture.Ceiling.MaximalOccupation

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {c d A B : ℝ} {g : ℕ → ℝ}

/-!
## A lower estimate on a finite sample for a whole list of cells
-/

noncomputable def sampleLanding (R a M : ℕ) :=
  positiveStartsFraction (fun x => firstOddLanding R x = some a) M

lemma landing_mean (R a M : ℕ) :
    sampleLanding R a M =
      (∑ x ∈ Icc 1 M, if firstOddLanding R x = some a then (1:ℝ) else 0) / M := by
  rw [sampleLanding,sum_boole]
  have t : Icc 1 M = Ico 1 (M+1) := by ext;simp
  rw [← sum_boole,t,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [sum_boole,positiveStartsFraction,add_comm 1]

def SampleFloor (A : ℝ) (M R : ℕ) :=
  ∀ a ∈ unitWindow R, 1 ≤ A*R*sampleLanding R a M

lemma finite_landing_floor :
    ∃ A : ℝ, 0 < A ∧ ∀ N, ∀ᶠ M in atTop, ∀ R ≤ N, SampleFloor A M R := by
  obtain ⟨A,w,p,h⟩ := uniform_cells
  refine ⟨2*A,by positivity,fun N => ?_⟩
  have v (R : ℕ) : ∀ᶠ M in atTop, SampleFloor (2*A) M R := by
    refine (eventually_all_finset (unitWindow R)).mpr ?_
    intro a u
    obtain ⟨l,o,f⟩ := mem_filter.mp u
    have j := (h R a).2.2 o f (mem_Icc.mp l).2
    have t := (h R a).1.const_mul (2*A*R)
    have q : 1 < 2*A*R*w R a := by linarith only [j]
    exact (t.eventually (lt_mem_nhds q)).mono fun _ z => z.le
  filter_upwards [(eventually_all_finset (range (N+1))).mpr (fun R _ => v R)] with M z
  exact fun R r => z R (mem_range.mpr (by omega))

theorem sample_cells (p : PastTest g) (f : HoldsBack c g) (R M : ℕ) :
    ∑ a ∈ unitWindow R, c*g a * sampleLanding R a M ≤ initialMean M g := by
  simp_rw [landing_mean,← mul_div_assoc,mul_sum]
  rw [← sum_div,sum_comm,initialMean]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  by_cases u : ∃ a ∈ unitWindow R, firstOddLanding R x = some a
  · obtain ⟨a,t,q⟩ := u
    rw [sum_eq_single_of_mem a t,ite_eq_left q,mul_one]
    · exact f a x (within_window t q)
    intro b _ v
    rw [ite_eq_right (fun k => v (Option.some.inj (k.symm.trans q))),mul_zero]
  refine le_trans (b:=(0:ℝ)) (le_of_eq (sum_eq_zero fun a l => ?_)) (p.1 _)
  rw [ite_eq_right (fun k => u ⟨a,l,k⟩),mul_zero]

theorem sample_window (p : PastTest g) (f : ProductFloor c)
    (u : 0 < A) (v : SampleFloor A M R) :
    c * ∑ a ∈ unitWindow R, g a ≤ A*R*initialMean M g := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sample_cells p (p.holds f) R M) (by positivity))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun a h => ?_
  have t := mul_le_mul_of_nonneg_left (v a h) (mul_nonneg f.1.le (p.1 a))
  linarith only [t]

end CollatzConjecture.Ceiling.MaximalOccupation

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {c d A B : ℝ} {g : ℕ → ℝ}

/-!
## Encode each source by an odd unit and one of five positions

At position zero read (a-1)/4. Positions 1 through 4 are
shortcut iterates. A multiple of six is deferred to half the
sample interval. The code only needs to cover the source.
-/

def sampleDecode (a t : ℕ) := if t = 0 then a/4 else T^[t] a

lemma after_halves (x t : ℕ) : T^[t] (2^t*x) = x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc,T_even,ih]

lemma decoded_unit (f : HoldsBack c g) (u : ¬3 ∣ x) (q : x ≤ N) :
    ∃ a ∈ unitWindow (6*N), ∃ i ∈ range 5, sampleDecode a i=x ∧ c*g x ≤ g a := by
  obtain ⟨a,t,o,r,h,b,p⟩ := odd_unit_above u
  have e : T^[t] a = x := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [pow_succ',mul_assoc] at p
    have d : T a = 2^j*x := by have := T_odd o;omega
    rw [Function.iterate_succ_apply,d,after_halves]
  have z : a ≤ 6*N := by
    have w : 2^t*x ≤ 16*x := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 2) b)
    omega
  exact ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨o.pos,z⟩,o,r⟩,t,mem_range.mpr (by omega),
    by rw [sampleDecode,ite_eq_right h.ne',e],f x a ⟨t,e⟩⟩

lemma sample_code (p : PastTest g) (u : ProductFloor c)
    (r : x ∈ Icc 1 N) (d : ¬ 6 ∣ x) :
    ∃ a ∈ unitWindow (6*N), ∃ i ∈ range 5, sampleDecode a i=x ∧ c*g x ≤ g a := by
  have f := p.holds u
  obtain ⟨l,h⟩ := mem_Icc.mp r
  by_cases z : 3 ∣ x
  · have o : Odd x := Nat.odd_iff.mpr (by omega)
    have v : Odd (4*x+1) := Nat.odd_iff.mpr (by omega)
    have w : T (4*x+1) = 2*(2*T x) := by have := T_odd o;have := T_odd v;omega
    have y : Arrive (T x) (4*x+1) :=
      ⟨3,by rw [Function.iterate_succ_apply,w,Function.iterate_succ_apply,T_even,
        Function.iterate_one,T_even]⟩
    exact ⟨4*x+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨v.pos,by omega⟩,v,by omega⟩,0,by decide,
      by rw [sampleDecode,ite_eq_left rfl];omega,
      (mul_le_mul_of_nonneg_left (p.2.2 x z) u.1.le).trans (f _ _ y)⟩
  exact decoded_unit f z h

end CollatzConjecture.Ceiling.MaximalOccupation

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {c d A B : ℝ} {g : ℕ → ℝ}

noncomputable def tokenAt (b : ℝ) (i x : ℕ) := if x=i then b else 0

lemma token_nn (b : 0 ≤ d) (i x : ℕ) : 0 ≤ tokenAt d i x :=
  ite_nonneg b le_rfl

lemma token_all (b : 0 ≤ d) (i : ℕ) (S : Finset ℕ) :
    ∑ x ∈ S, tokenAt d i x ≤ d := by
  simp only [tokenAt,sum_ite_eq']
  split
  · exact le_rfl
  exact b

lemma sample_priced (p : PastTest g) (f : ProductFloor c)
    (r : x ∈ Icc 1 N) :
    c*g x ≤ (∑ k ∈ Icc 1 (N/2), tokenAt (c*g k) (2*k) x) +
    ∑ a ∈ unitWindow (6*N), ∑ t ∈ range 5, tokenAt (g a) (sampleDecode a t) x := by
  have n (k : ℕ) := token_nn (mul_nonneg f.1.le (p.1 k)) (2*k) x
  have z (a i : ℕ) := token_nn (p.1 a) (sampleDecode a i) x
  have l (a : ℕ) := sum_nonneg (s:=range 5) (fun i _ => z a i)
  by_cases q : 6 ∣ x
  · have h : x/2 ∈ Icc 1 (N/2) := by
      obtain ⟨u,v⟩ := mem_Icc.mp r
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun a _ => l a))
    refine le_trans ?_ (single_le_sum (fun k _ => n k) h)
    have a : T x = x/2 := by rw [T,ite_eq_left (Nat.even_iff.mpr (by omega))]
    rw [tokenAt,ite_eq_left (show x=2*(x/2) by omega),← a]
    exact mul_le_mul_of_nonneg_left (p.2.2 x (by omega)) f.1.le
  obtain ⟨a,v,t,u,e,b⟩ := sample_code p f r q
  refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun k _ => n k))
  refine le_trans ?_ (single_le_sum (fun a _ => l a) v)
  refine le_trans ?_ (single_le_sum (fun i _ => z a i) u)
  rwa [tokenAt,e,ite_eq_left rfl]

theorem sample_half (p : PastTest g) (f : ProductFloor c) (N : ℕ) :
    c * (∑ x ∈ Icc 1 N, g x) ≤ c * (∑ x ∈ Icc 1 (N/2), g x) +
      5 * ∑ a ∈ unitWindow (6*N), g a := by
  have v := sum_le_sum (s:=Icc 1 N) (fun _ r => sample_priced p f r)
  rw [← mul_sum,sum_add_distrib,sum_comm] at v
  refine v.trans (add_le_add ?_ ?_)
  · rw [mul_sum]
    exact sum_le_sum fun k _ => token_all (mul_nonneg f.1.le (p.1 k)) _ _
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  have w := sum_le_sum (s:=range 5) (fun i _ => token_all (p.1 a) (sampleDecode a i) (Icc 1 N))
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] using w

end CollatzConjecture.Ceiling.MaximalOccupation

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {c d A B : ℝ} {g : ℕ → ℝ}

lemma sample_nonnegative (p : PastTest g) (N : ℕ) : 0 ≤ initialMean N g :=
  div_nonneg (sum_nonneg fun x _ => p.1 x) (Nat.cast_nonneg _)

lemma uniform_sample_price (p : PastTest g) (f : ProductFloor c)
    (u : 0 < A) (v : ∀ R ≤ 6*N, SampleFloor A M R) :
    c * (c * ∑ x ∈ Icc 1 N, g x) ≤ 60*A*N*initialMean M g := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases Nat.eq_zero_or_pos N with rfl|e
    · simp
    have t := mul_le_mul_of_nonneg_left (sample_half p f N) f.1.le
    have b := ih (N/2) (by omega) (fun R h => v R (by omega))
    have q := sample_window p f u (v (6*N) le_rfl)
    have h : (2:ℝ)*(N/2:ℕ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
    have z := mul_le_mul_of_nonneg_right h (mul_nonneg u.le (sample_nonnegative p M))
    push_cast at q
    linarith only [t,b,q,z]

/-- Every sufficiently large sample dominates the given sample,
uniformly over all nonnegative tests satisfying two one-step rules. -/
theorem maximal_sample :
    ∃ B : ℝ, 0 < B ∧ ∀ N, ∀ᶠ M in atTop, ∀ g, PastTest g →
       initialMean N g ≤ B * initialMean M g := by
  obtain ⟨A,u,v⟩ := finite_landing_floor
  obtain ⟨c,l,w,h⟩ := first_product
  have f : ProductFloor c := ⟨l,w,h⟩
  refine ⟨60*A/(c*c),by positivity,fun N => ?_⟩
  filter_upwards [v (6*N)] with M z
  intro g p
  rcases Nat.eq_zero_or_pos N with rfl|e
  · have := sample_nonnegative p M
    rw [initialMean,Nat.cast_zero,div_zero]
    positivity
  have q := uniform_sample_price p f u z
  rw [initialMean,div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  linarith only [q]

/-- No limit theorem for the test family is needed for maximal_sample. -/
theorem maximal_limit :
    ∃ B : ℝ, 0 < B ∧ ∀ g, PastTest g → ∀ D,
      Tendsto (fun n => initialMean n g) atTop (𝓝 D) → ∀ N, initialMean N g ≤ B*D := by
  obtain ⟨B,h,v⟩ := maximal_sample
  refine ⟨B,h,fun g p D d N => le_of_tendsto_of_tendsto tendsto_const_nhds
    (d.const_mul B) ?_⟩
  exact (v N).mono (fun _ z => z g p)

end CollatzConjecture.Ceiling.MaximalOccupation

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {c d A B : ℝ} {g : ℕ → ℝ}

/-!
## A maximal bound for actual hitting starts at the corrected value

All positive starts are included. The same constant works for
even and periodic unit targets, as well as nonperiodic odd ones.
-/

theorem initial_first_limit (l : 0 < y) :
    Tendsto (fun n => scale * initialMean n (firstWeight y)) atTop (𝓝 (hitTrace y)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [uniform_first_weight ε e] with n a
  rw [Real.dist_eq]
  exact a _ l

theorem maximal_weight :
    ∃ B : ℝ, 0 < B ∧ ∀ y, ¬3 ∣ y → ∀ N,
      scale * initialMean N (firstWeight y) ≤ B * hitTrace y := by
  obtain ⟨B,h,v⟩ := maximal_sample
  refine ⟨B,h,fun y u N => ?_⟩
  have t := (initial_first_limit (show 0 < y by omega)).const_mul B
  apply ge_of_tendsto t
  filter_upwards [v N] with M q
  exact (mul_le_mul_of_nonneg_left (q _ (weight_past u)) scale_pos.le).trans_eq
    (mul_left_comm ..)

lemma first_flags (b : ProductFloor c) (y x : ℕ) :
    c * flag (Arrive y x) ≤ firstWeight y x ∧ firstWeight y x ≤ flag (Arrive y x) := by
  by_cases a : Arrive y x
  · rw [flag_yes a,mul_one]
    exact ⟨b.2.2 _ _ a,(first_range ..).2⟩
  rw [flag_no a,firstWeight,dite_eq_right a,mul_zero]
  exact ⟨le_rfl,le_rfl⟩

lemma sample_flag (P : ℕ → Prop) (N : ℕ) :
    initialMean N (fun x => flag (P x)) = positiveStartsFraction P N := by
  unfold initialMean
  have t : Icc 1 N = Ico 1 (N+1) := by ext;simp
  rw [t,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [flag,sum_boole,positiveStartsFraction,add_comm 1]

lemma compare_hits (b : ProductFloor c) (y N : ℕ) :
    c * positiveStartsFraction (Arrive y) N ≤ initialMean N (firstWeight y) ∧
    initialMean N (firstWeight y) ≤ positiveStartsFraction (Arrive y) N := by
  rw [← sample_flag,initialMean,initialMean,← mul_div_assoc,mul_sum]
  exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun x _ => (first_flags b y x).1)
    (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (sum_le_sum fun x _ => (first_flags b y x).2)
      (Nat.cast_nonneg _)⟩

theorem maximal_visit :
    ∃ B : ℝ, 0 < B ∧ ∀ y, ¬3 ∣ y → ∀ N,
      scale * positiveStartsFraction (Arrive y) N ≤ B * hitTrace y := by
  obtain ⟨B,h,v⟩ := maximal_weight
  obtain ⟨c,l,w,u⟩ := first_product
  refine ⟨B/c,by positivity,fun y p N => ?_⟩
  have b : ProductFloor c := ⟨l,w,u⟩
  have f := mul_le_mul_of_nonneg_left (compare_hits b y N).1 scale_pos.le
  rw [div_mul_eq_mul_div,le_div_iff₀ l]
  linarith only [f,v y p N]

end CollatzConjecture.Ceiling.MaximalOccupation

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {c d A B : ℝ} {g : ℕ → ℝ}

/-!
## Count all visits with the actual products

Dividing by the gap of one lap accounts for all returns.
The uncorrected occupation kernel has limiting initial mean
rootValue y / scale, including at a periodic target.
-/

theorem hit_floor :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℕ, ¬3 ∣ y → c ≤ (y:ℝ)*hitTrace y := by
  obtain ⟨B,h,v⟩ := maximal_weight
  have r := scale_pos
  refine ⟨scale/B,by positivity,fun y u => ?_⟩
  have l : 1 ≤ y := by omega
  have e : (0:ℝ) < y := by exact_mod_cast l
  have z : 1 ≤ ∑ x ∈ Icc 1 y, firstWeight y x :=
    (at_anchor y).ge.trans (single_le_sum (fun x _ => (first_range ..).1)
      (mem_Icc.mpr ⟨l,le_rfl⟩))
  have q := v y u y
  rw [initialMean,← mul_div_assoc,div_le_iff₀ e] at q
  rw [div_le_iff₀ h]
  linarith only [q,mul_le_mul_of_nonneg_left z r.le]

lemma lap_positive (u : ¬3 ∣ y) : 0 < lapGap y := by
  obtain ⟨c,h,v⟩ := hit_floor
  have b := h.trans_le (v _ u)
  rw [hitTrace] at b
  by_contra! p
  exact b.not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (mul_nonpos_of_nonpos_of_nonneg p (root_nonneg _)))

noncomputable def occupation (y x : ℕ) := firstWeight y x / lapGap y

lemma occupation_nn (u : ¬3 ∣ y) (x : ℕ) : 0 ≤ occupation y x :=
  div_nonneg (first_range ..).1 (lap_positive u).le

lemma occupation_step (u : ¬3 ∣ y) (x : ℕ) :
    occupation y x = flag (x=y) + factor x * occupation y (T x) := by
  rw [occupation,occupation,← mul_div_assoc,← sub_eq_iff_eq_add,← sub_div,
    div_eq_iff (lap_positive u).ne']
  by_cases q : x=y
  · subst x
    rw [at_anchor,flag_yes rfl,one_mul,lapGap]
  rw [flag_no q,hit_weight_step q,sub_self,zero_mul]

lemma occupation_mean (y N : ℕ) :
    scale * initialMean N (occupation y) =
      (scale * initialMean N (firstWeight y)) / lapGap y := by
  simp only [initialMean,occupation,← sum_div]
  ring

theorem occupation_limit (u : ¬3 ∣ y) :
    Tendsto (fun n => scale * initialMean n (occupation y)) atTop (𝓝 (rootValue y)) := by
  have v := (initial_first_limit (show 0 < y by omega)).div_const (lapGap y)
  rw [hitTrace,mul_div_cancel_left₀ _ (lap_positive u).ne'] at v
  exact v.congr fun n => (occupation_mean y n).symm

theorem maximal_occupation :
    ∃ B : ℝ, 0 < B ∧ ∀ y, ¬3 ∣ y → ∀ N,
      scale * initialMean N (occupation y) ≤ B * rootValue y := by
  obtain ⟨B,h,v⟩ := maximal_weight
  refine ⟨B,h,fun y u N => ?_⟩
  rw [occupation_mean,div_le_iff₀ (lap_positive u)]
  exact (v y u N).trans_eq (by rw [hitTrace];ring)

end CollatzConjecture.Ceiling.MaximalOccupation

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {c d A B : ℝ} {g : ℕ → ℝ}

noncomputable def visitAt (y x i : ℕ) :=
  pathWeight x i * flag (T^[i] x=y)

noncomputable def onHand (y x t : ℕ) :=
  pathWeight x t * occupation y (T^[t] x)

lemma visitAt_nn (y x t : ℕ) : 0 ≤ visitAt y x t :=
  mul_nonneg (path_range ..).1.le (flag_bounds _).1

lemma onHand_nn (u : ¬3 ∣ y) (x t : ℕ) : 0 ≤ onHand y x t :=
  mul_nonneg (path_range ..).1.le (occupation_nn u _)

lemma segment_identity (u : ¬3 ∣ y) (x t : ℕ) :
    (∑ i ∈ range t, visitAt y x i) + onHand y x t = occupation y x := by
  induction t generalizing x with
  | zero => simp [onHand,pathWeight]
  | succ t ih =>
    have e (i : ℕ) : visitAt y x (i+1) = factor x * visitAt y (T x) i := by
      rw [visitAt,visitAt,pathWeight,Function.iterate_succ_apply,mul_assoc]
    have v : onHand y x (t+1) = factor x * onHand y (T x) t := by
      rw [onHand,onHand,pathWeight,Function.iterate_succ_apply,mul_assoc]
    rw [sum_range_succ',v,occupation_step u x]
    simp_rw [e,← mul_sum]
    rw [show visitAt y x 0 = flag (x=y) by simp [visitAt,pathWeight],← ih (T x)]
    ring

lemma discounted_visit_sum (u : ¬3 ∣ y) (x : ℕ) : Summable (visitAt y x) := by
  refine summable_of_sum_le (visitAt_nn y x) (c:=occupation y x) fun s => ?_
  have h : s ⊆ range (s.sup id + 1) := fun _ h => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f:=id) h))
  exact (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => visitAt_nn ..)).trans
    ((le_add_of_nonneg_right (onHand_nn u x _)).trans_eq (segment_identity u x _))

lemma payment_later (x i m : ℕ) :
    pathWeight x (i+m) = pathWeight x i * pathWeight (T^[i] x) m := by
  induction i generalizing x with
  | zero => simp [pathWeight]
  | succ i ih =>
    rw [Nat.succ_add,pathWeight,pathWeight,Function.iterate_succ_apply,ih,mul_assoc]

lemma onHand_limit (u : ¬3 ∣ y) (x : ℕ) :
    Tendsto (onHand y x) atTop (𝓝 0) := by
  have p := lap_positive u
  have t := (discounted_visit_sum u x).tendsto_atTop_zero.div_const (lapGap y)
  rw [zero_div] at t
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨M,h⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp t ε e)
  filter_upwards [eventually_ge_atTop M] with i l
  by_cases a : Arrive y (T^[i] x)
  · let j := Nat.find a
    have q : T^[i+j] x = y := by
      rw [Nat.add_comm,Function.iterate_add_apply]
      exact Nat.find_spec a
    have w := h (i+j) (by omega)
    rw [visitAt,flag_yes q,mul_one,payment_later] at w
    rw [onHand,occupation,firstWeight,dite_eq_left a,← mul_div_assoc]
    exact w
  simpa only [onHand,occupation,firstWeight,dite_eq_right a,zero_div,mul_zero,
    dist_self] using e

theorem occupation_series (u : ¬3 ∣ y) (x : ℕ) :
    HasSum (visitAt y x) (occupation y x) := by
  have v := ((discounted_visit_sum u x).hasSum.tendsto_sum_nat).add (onHand_limit u x)
  rw [add_zero] at v
  have e := tendsto_nhds_unique v (show Tendsto
    (fun t => (∑ i ∈ range t, visitAt y x i) + onHand y x t) atTop (𝓝 (occupation y x)) from
    tendsto_const_nhds.congr (fun t => (segment_identity u x t).symm))
  rw [← e]
  exact (discounted_visit_sum u x).hasSum

end CollatzConjecture.Ceiling.MaximalOccupation

namespace CollatzConjecture.Ceiling.MaximalOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor UniformFirstWeight UniformLandingFloor
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {c d A B : ℝ} {g : ℕ → ℝ}

/-!
## A single dominating measure for all initial samples

The test need not be bounded. Integrability against rootValue
and vanishing at the multiples of three suffice. Even the sum
of absolute errors, weighted by any such fixed test, tends to zero.
-/

noncomputable def occupationColumn (N y : ℕ) :=
  scale * initialMean N (occupation y)

def VisitTest (g : ℕ → ℝ) :=
  (∀ y, 3 ∣ y → g y = 0) ∧ Summable (fun y => g y * rootValue y)

lemma column_nn (u : ¬3 ∣ y) (N : ℕ) : 0 ≤ occupationColumn N y :=
  mul_nonneg scale_pos.le (div_nonneg (sum_nonneg fun _ _ => occupation_nn u _)
    (Nat.cast_nonneg _))

theorem dominated_columns :
    ∃ B : ℝ, 0 < B ∧ ∀ g, VisitTest g → ∀ N y,
    ‖g y * occupationColumn N y‖ ≤ B * ‖g y * rootValue y‖ := by
  obtain ⟨B,h,v⟩ := maximal_occupation
  refine ⟨B,h,fun g p N y => ?_⟩
  by_cases a : 3 ∣ y
  · rw [p.1 y a,zero_mul,zero_mul,norm_zero,mul_zero]
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (column_nn a _),
    Real.norm_of_nonneg (root_nonneg _),mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (v y a N) (norm_nonneg _)

lemma visit_column_limit (p : VisitTest g) (y : ℕ) :
    Tendsto (fun n => g y * occupationColumn n y) atTop (𝓝 (g y * rootValue y)) := by
  by_cases u : 3 ∣ y
  · simp [p.1 y u]
  exact (occupation_limit u).const_mul _

lemma visit_column_sum (p : VisitTest g) (N : ℕ) :
    Summable (fun y => g y * occupationColumn N y) := by
  obtain ⟨B,_,h⟩ := dominated_columns
  exact Summable.of_norm_bounded (p.2.norm.mul_left B) (h g p N)

theorem occupation_integral (p : VisitTest g) :
    Tendsto (fun N => ∑' y, g y * occupationColumn N y) atTop
      (𝓝 (∑' y, g y * rootValue y)) := by
  obtain ⟨B,_,h⟩ := dominated_columns
  exact tendsto_tsum_of_dominated_convergence (p.2.norm.mul_left B)
    (visit_column_limit p) (Eventually.of_forall (h g p))

theorem occupation_total_variation (p : VisitTest g) :
    Tendsto (fun N => ∑' y, ‖g y * occupationColumn N y - g y * rootValue y‖) atTop (𝓝 0) := by
  obtain ⟨B,_,h⟩ := dominated_columns
  have t : Tendsto (fun N => ∑' y, ‖g y * occupationColumn N y - g y * rootValue y‖)
      atTop (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((p.2.norm.mul_left B).add p.2.norm) ?_ (Eventually.of_forall fun n y => ?_)
    · intro y
      simpa only [sub_self,norm_zero] using ((visit_column_limit p y).sub_const
        (g y * rootValue y)).norm
    rw [norm_norm]
    exact (norm_sub_le ..).trans (add_le_add_left (h _ p n y) _)
  simpa only [tsum_zero] using t

end CollatzConjecture.Ceiling.MaximalOccupation
