import Collatz.Community.Ledger.RayAccounting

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
# A single ternary table measures the common infinite event

For positive odd y below 3^k, add min(1,h k y/y)^2 and divide by k.
No trajectory labels are used. The same limit holds keeping only
L*k < y < (3/2)^k for any fixed natural L.

* pulse_transport: exact finite transport of the excess over H,
  sourced by newTrit 0 and propagated along accelerated odd paths.
* pulse_on_ray and pulse_law: limiting values on moving rows of the
  table, then a limit for every continuous bounded response.
* square_comparison: c^2 scale^2 μ(Infinite) ≤ raySquare ≤ scale^2 μ(Infinite)
  for one absolute c > 0 and every community CommonLaw μ.
* trit_square_law and middle_square_limit: both limits equal raySquare.
* square_iff and middle_iff: convergence to zero is equivalent to
  NoDivergentOrbit, independently of any nontrivial cycles.

These are comparison and convergence results. The value is open.
-/

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma shortcut_positive (l : 0 < x) (t : ℕ) : 0 < T^[t] x := by
  rw [← actual_time]
  exact iterate_collatzStep_pos l _

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A signed source for a single trit table

Subtract the physical value at the first depth where the target
fits. The difference is zero at that depth. One chronological
step turns the signed source on exactly when one spare trit is
available. No weight at an unobserved positive integer is used.
-/

noncomputable def pulse (k y : ℕ) :=
  if kk y < k then hRow k y - TaoDensity.H y else 0

noncomputable def pulseSeed (k y : ℕ) :=
  if kk y ≤ k then newTrit 0 y else 0

lemma pulse_inside (q : kk y ≤ k) :
    pulse k y = hRow k y - TaoDensity.H y := by
  rcases eq_or_lt_of_le q with e|e
  · subst k
    simp [pulse,hRow,H]
  exact ite_eq_left e

lemma pulse_out (q : k ≤ kk y) : pulse k y = 0 := ite_eq_right q.not_gt

lemma pulse_step (k y : ℕ) : pulse (k+1) y =
    pulseSeed k y + pulse (k+1) (2*y) +
    if y%3=2 then factor (inputAt y)*pulse k (inputAt y) else 0 := by
  have a : kk (2*y) = kk y ∨ kk (2*y) = kk y+1 := by
    rcases Nat.eq_zero_or_pos y with rfl|b
    · exact Or.inl rfl
    by_cases c : High y
    · exact Or.inr (upper_step c)
    exact Or.inl (lower_step b c)
  have f : y%3=2 → kk (2*y) = kk (inputAt y)+1 :=
    fun p => congrArg (· + 1) (input_scale (input_relation p).1)
  by_cases b : kk y ≤ k
  · rw [pulse_inside (by omega),pulse_inside (y:=2*y) (by omega),pulseSeed,ite_eq_left b]
    have t := incoming_base (y:=y) (show 2*y < 2*y+1 by omega)
    rw [shift_inputs _ (by omega)] at t
    have r := finite_recursion k y
    rw [rowNet] at r
    by_cases c : y%3=2
    · have := f c
      rw [ite_eq_left c] at r t ⊢
      rw [pulse_inside (by omega)]
      linarith only [r,t]
    rw [ite_eq_right c] at r t ⊢
    linarith only [r,t]
  rw [pulse_out (by omega),pulseSeed,ite_eq_right b,pulse_out (y:=2*y) (by omega)]
  split
  · rename_i c
    have := f c
    rw [pulse_out (by omega),mul_zero,add_zero,add_zero]
  simp

lemma fits_trits (a : 0 < k) : kk y ≤ k ↔ y < 3^k := by
  rcases Nat.eq_zero_or_pos y with rfl|p
  · exact iff_of_true a (by positivity)
  exact ⟨fun h => (level_top y).trans_le (Nat.pow_le_pow_right (by decide) h),
    fun h => Nat.log_lt_of_lt_pow p.ne' h⟩

lemma pulse_at_zero (k : ℕ) : pulse k 0 = 0 := by
  simp [pulse,hRow,H]

lemma pulse_boundary (v : 3^k ≤ y) : pulse k y = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl|l
  · exact pulse_out (Nat.zero_le _)
  exact pulse_out (le_of_not_ge (mt (fits_trits l).mp v.not_gt))

lemma seed_period (k y : ℕ) : pulseSeed k y =
    if y < 3^k then newTrit 0 y else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl|a
  · have f : ¬High 0 := fun p => (high_pos p).false
    rcases Nat.eq_zero_or_pos y with rfl|p
    · simp [pulseSeed,kk,newTrit_off f]
    simp [pulseSeed,kk,p.ne']
  simp only [pulseSeed,fits_trits a]

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## Sum the pulse one step back, retaining arbitrary weights

At an even source the test on the stripped odd value does not
change. An odd source spends one unit of the remaining budget.
-/

def oddAdvance (x : ℕ) := oddStem (T x)

lemma stem_even (e : Even x) : oddStem (T x) = oddStem x := by
  obtain ⟨z,rfl⟩ := e
  rw [← two_mul,T_even]
  rcases Nat.eq_zero_or_pos z with rfl|p
  · rfl
  have g : 0 < 2*z ∧ Even (2*z) := ⟨by omega,⟨z,by omega⟩⟩
  conv => rhs; rw [oddStem,ite_eq_left g,show 2*z/2 = z by omega]

lemma stem_odd (o : Odd x) : oddStem x = x := by
  rw [oddStem,ite_eq_right (fun g => (Nat.not_even_iff_odd.mpr o) g.2)]

noncomputable def emitPulse (k x : ℕ) :=
  if Odd x then pulse k x else pulse (k+1) x

lemma emit_out (q : 3^(k+1) ≤ x) : emitPulse k x = 0 := by
  have e := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ k)
  simp [emitPulse,pulse_boundary q,pulse_boundary (e.trans q)]

lemma emit_image (q : 3^(k+1) ≤ T x) : emitPulse k x = 0 := by
  rcases Nat.even_or_odd x with ⟨z,e⟩|o
  · rw [e,← two_mul,T_even] at q
    exact emit_out (by omega)
  rw [emitPulse,ite_eq_left o]
  have := T_odd o
  rw [pow_succ] at q
  exact pulse_boundary (by omega)

lemma pulse_push (l : 2*y < N) : pulse (k+1) y =
    pulseSeed k y + pushAt T factor (emitPulse k) N y := by
  rw [shift_inputs _ l,pulse_step,emitPulse,
    ite_eq_right (Nat.not_odd_iff_even.mpr (show Even (2*y) from ⟨_,two_mul _⟩)),add_assoc]
  by_cases e : y%3=2
  · rw [ite_eq_left e,ite_eq_left e,emitPulse,ite_eq_left (input_relation e).2]
  rw [ite_eq_right e,ite_eq_right e]

theorem pulse_dual (k : ℕ) (g : ℕ → ℝ) :
    (∑ y ∈ range (3^(k+1)), g y*pulse (k+1) y) =
      (∑ y ∈ range (3^k), g y*newTrit 0 y) +
      ∑ x ∈ range (3^(k+1)), g (T x)*(factor x*emitPulse k x) := by
  let N := 3^(k+1)
  let G (y : ℕ) := if y < N then g y else 0
  have p := push_pair G T factor (emitPulse k) (2*N) N
    (fun y l => ite_eq_right l.not_gt)
  have f : (∑ y ∈ range N, g y*pulseSeed k y) =
      ∑ y ∈ range (3^k), g y*newTrit 0 y := by
    have r : 3^k ≤ N := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    rw [finite_defect (g:=fun y => g y*pulseSeed k y) (a:=3^k)
      (fun y l => by rw [seed_period,ite_eq_right l.not_gt,mul_zero]) r]
    exact sum_congr rfl fun y h => by rw [seed_period,ite_eq_left (mem_range.mp h)]
  have t : (∑ x ∈ range (2*N), G (T x)*(factor x*emitPulse k x)) =
      ∑ x ∈ range N, g (T x)*(factor x*emitPulse k x) := by
    rw [finite_defect (g:=fun x => G (T x)*(factor x*emitPulse k x)) (a:=N)
      (fun x l => by rw [emit_out l,mul_zero,mul_zero]) (by omega : N ≤ 2*N)]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : T x < N
    · simp only [G,ite_eq_left h]
    rw [emit_image (k:=k) (le_of_not_gt h),mul_zero,mul_zero,mul_zero]
  rw [← f,← t,← p,← sum_add_distrib]
  refine sum_congr rfl fun y m => ?_
  have h := mem_range.mp m
  dsimp only [G]
  rw [ite_eq_left h,← mul_add,pulse_push (k:=k) (N:=2*N) (by unfold N;omega)]

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A renewal identity on the odd rows of a single table
-/

noncomputable def oddReading (k : ℕ) (g : ℕ → ℝ) :=
  ∑ y ∈ range (3^k), if Odd y then g y * pulse k y else 0

noncomputable def nextReading (g : ℕ → ℝ) (x : ℕ) :=
  factor x * g (oddAdvance x)

lemma odd_cancel (g : ℕ → ℝ) (x k : ℕ) :
    g (oddStem x)*pulse (k+1) x -
    g (oddStem (T x))*(factor x*emitPulse k x) =
    (if Odd x then g x*pulse (k+1) x else 0) -
    (if Odd x then nextReading g x*pulse k x else 0) := by
  by_cases a : Odd x
  · rw [stem_odd a,emitPulse,ite_eq_left a,ite_eq_left a,ite_eq_left a,nextReading,oddAdvance]
    ring
  have b := Nat.not_odd_iff_even.mp a
  rw [stem_even b,emitPulse,ite_eq_right a,ite_eq_right a,ite_eq_right a,
    factor,ite_eq_right a,one_mul,sub_self,sub_self]

theorem odd_renewal (k : ℕ) (g : ℕ → ℝ) :
    oddReading (k+1) g =
      (∑ y ∈ range (3^k), g (oddStem y)*newTrit 0 y) + oddReading k (nextReading g) := by
  have t := pulse_dual k (fun y => g (oddStem y))
  rw [← sub_eq_iff_eq_add,← sum_sub_distrib] at t
  simp_rw [odd_cancel] at t
  rw [sum_sub_distrib] at t
  have f : (∑ y ∈ range (3^(k+1)), if Odd y then nextReading g y*pulse k y else 0) =
      oddReading k (nextReading g) :=
    finite_defect (fun y e => by simp [pulse_boundary e])
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ k))
  rw [f] at t
  exact sub_eq_iff_eq_add.mp t

noncomputable def pulseLine (k x : ℕ) (g : ℕ → ℝ) :=
  ∑ i ∈ range (k-kk x), nextReading^[i] g (oddStem x)

lemma line_next (k x : ℕ) (g : ℕ → ℝ) :
    pulseLine (k+1) x g =
      (if kk x ≤ k then g (oddStem x) else 0) + pulseLine k x (nextReading g) := by
  by_cases b : kk x ≤ k
  · rw [pulseLine,pulseLine,ite_eq_left b,
      show k+1-kk x=k-kk x+1 by omega,sum_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,add_comm]
  simp [pulseLine,b,Nat.sub_eq_zero_of_le (by omega : k ≤ kk x),
    Nat.sub_eq_zero_of_le (by omega : k+1 ≤ kk x)]

lemma line_off (h : 3^k ≤ x) (g : ℕ → ℝ) : pulseLine k x g = 0 := by
  have t : k ≤ kk x := by
    rcases Nat.eq_zero_or_pos k with rfl|a
    · exact Nat.zero_le _
    exact le_of_not_ge (mt (fits_trits a).mp h.not_gt)
  simp [pulseLine,Nat.sub_eq_zero_of_le t]

lemma pulse_base (g : ℕ → ℝ) :
    (∑ x ∈ range (3^0), g (oddStem x)*newTrit 0 x) = 0 := by
  have z : ¬High 0 := fun p => (high_pos p).false
  simp [newTrit_off z]

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## Following the actual odd visits

Every meeting of unbounded trajectories is a meeting in this
clock. The two dates are allowed to be different.
-/

lemma stem_path (x : ℕ) :
    ∃ t, T^[t] x = oddStem x ∧ pathWeight x t = 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl|a
    · exact ⟨0,by simp [oddStem],rfl⟩
    rcases Nat.even_or_odd x with e|o
    · have h : T x < x := by
        obtain ⟨z,rfl⟩ := e
        rw [← two_mul,T_even];omega
      obtain ⟨t,q,r⟩ := ih (T x) h
      exact ⟨t+1,by rw [Function.iterate_succ_apply,q,stem_even e],
        by rw [pathWeight,r,factor,ite_eq_right (Nat.not_odd_iff_even.mpr e),mul_one]⟩
    exact ⟨0,(stem_odd o).symm,rfl⟩

lemma stem_order (x : ℕ) : ∃ t, oddAdvance^[t] x = oddStem x := by
  rcases Nat.even_or_odd x with e|o
  · exact ⟨1,stem_even e⟩
  exact ⟨0,(stem_odd o).symm⟩

lemma odd_earlier (x t : ℕ) : ∃ i, oddAdvance^[i] (oddStem x) = oddStem (T^[t] x) := by
  induction t with
  | zero => exact ⟨0,rfl⟩
  | succ t ih =>
    obtain ⟨i,f⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases Nat.even_or_odd (T^[t] x) with e|o
    · exact ⟨i,f.trans (stem_even e).symm⟩
    exact ⟨i+1,by rw [Function.iterate_succ_apply',f,stem_odd o];rfl⟩

lemma odd_both (h : (Common x y).Infinite) :
    ∃ i j, oddAdvance^[i] (oddStem x) = oddAdvance^[j] (oddStem y) := by
  obtain ⟨a,b,t⟩ := shortcut_clock.meets h
  obtain ⟨i,p⟩ := odd_earlier x a
  obtain ⟨j,q⟩ := odd_earlier y b
  exact ⟨i,j,p.trans ((congrArg oddStem t).trans q.symm)⟩

theorem odd_advance_clock : OrbitClock oddAdvance := by
  constructor
  · intro x
    obtain ⟨t,q,_⟩ := stem_path (T x)
    obtain ⟨n,f,g⟩ := clock_moves shortcut_clock x (t+1)
    exact ⟨n,by omega,by rw [g,Function.iterate_succ_apply,q];rfl⟩
  intro x y h
  obtain ⟨i,j,p⟩ := odd_both h
  obtain ⟨a,q⟩ := stem_order x
  obtain ⟨b,r⟩ := stem_order y
  exact ⟨i+a,j+b,by rw [Function.iterate_add_apply,Function.iterate_add_apply,q,r,p]⟩

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A signed sum on genuine odd paths, with the exact clock

Each source x is used k minus its ternary length times, starting
at the odd part of x. The identity is finite at every k.
-/

theorem pulse_transport (k : ℕ) (g : ℕ → ℝ) :
    oddReading k g = ∑' x, pulseLine k x g * newTrit 0 x := by
  induction k generalizing g with
  | zero =>
    have f (x : ℕ) : pulseLine 0 x g = 0 := by simp [pulseLine]
    simp [oddReading,f]
  | succ k ih =>
    rw [odd_renewal,ih]
    let B (y : ℕ) := g (oddStem y)*pulseSeed k y
    have q : ∀ x ∉ range (3^k), B x = 0 := by
      intro x m
      have l : ¬x < 3^k := mt mem_range.mpr m
      simp only [B,seed_period,ite_eq_right l,mul_zero]
    have h : (∑ x ∈ range (3^k), g (oddStem x)*newTrit 0 x) = ∑' x, B x := by
      rw [tsum_eq_sum q]
      exact sum_congr rfl fun x m => by simp only [B,seed_period,ite_eq_left (mem_range.mp m)]
    have r : Summable (fun x => pulseLine k x (nextReading g)*newTrit 0 x) := by
      apply summable_of_ne_finset_zero (s:=range (3^k))
      intro x m
      rw [line_off (le_of_not_gt (mt mem_range.mpr m)),zero_mul]
    rw [h,← (summable_of_ne_finset_zero q).tsum_add r]
    refine tsum_congr fun x => ?_
    dsimp only [B]
    rw [pulseSeed,line_next,add_mul]
    split <;> simp only [mul_zero,zero_mul]

noncomputable def oddDiscount (x i : ℕ) :=
  ∏ j ∈ range i, factor (oddAdvance^[j] x)

lemma odd_discount_range (x i : ℕ) :
    0 < oddDiscount x i ∧ oddDiscount x i ≤ 1 := by
  induction i with
  | zero => simp [oddDiscount]
  | succ i ih =>
    rw [oddDiscount,prod_range_succ]
    exact ⟨mul_pos ih.1 (factor_pos _),
      (mul_le_of_le_one_right ih.1.le (factor_le _)).trans ih.2⟩

lemma reading_weight (g : ℕ → ℝ) (i x : ℕ) :
    nextReading^[i] g x = oddDiscount x i * g (oddAdvance^[i] x) := by
  induction i generalizing g with
  | zero => simp [oddDiscount]
  | succ i ih =>
    rw [Function.iterate_succ_apply,ih,nextReading,oddDiscount,oddDiscount,
      prod_range_succ,Function.iterate_succ_apply',mul_assoc]

noncomputable def oddPath (x i : ℕ) := oddAdvance^[i] (oddStem x)

noncomputable def rowPath (x i : ℕ) := oddDiscount (oddStem x) i

lemma line_weight (k x : ℕ) (g : ℕ → ℝ) : pulseLine k x g =
    ∑ i ∈ range (k-kk x), rowPath x i * g (oddPath x i) :=
  sum_congr rfl fun i _ => reading_weight g i _

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## The product at the ith odd visit has the same limit
-/

lemma visits_odd_stem (p : 0 < x) : Odd (oddStem x) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.even_or_odd x with e|o
    · have h : T x < x := by
        obtain ⟨z,rfl⟩ := e
        rw [← two_mul,T_even];omega
      rw [← stem_even e]
      exact ih (T x) h (t_pos p)
    rwa [stem_odd o]

lemma chronological_odd (x i : ℕ) :
    ∃ t, i ≤ t ∧ T^[t] x = oddPath x i ∧ pathWeight x t = rowPath x i := by
  induction i with
  | zero =>
    obtain ⟨t,h,g⟩ := stem_path x
    exact ⟨t,Nat.zero_le _,h,by simp [g,rowPath,oddDiscount]⟩
  | succ i ih =>
    obtain ⟨t,r,u,e⟩ := ih
    obtain ⟨n,q,g⟩ := stem_path (T (oddPath x i))
    refine ⟨t+1+n,by omega,?_,?_⟩
    · rw [add_comm,Function.iterate_add_apply,Function.iterate_succ_apply',u,q,
        oddPath,oddPath,Function.iterate_succ_apply']
      rfl
    rw [path_later,path_end,e,Function.iterate_succ_apply',u,g,mul_one,rowPath,rowPath,
      oddDiscount,oddDiscount,prod_range_succ]
    rfl

lemma weight_path_limit (x : ℕ) : Tendsto (rowPath x) atTop (𝓝 (kept x)) := by
  refine Metric.tendsto_nhds.mpr fun ε l => ?_
  obtain ⟨B,h⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (path_limit x) ε l)
  filter_upwards [eventually_ge_atTop B] with i t
  obtain ⟨_,m,_,e⟩ := chronological_odd x i
  exact e ▸ h _ (le_trans t m)

lemma visits_odd (p : 0 < x) (i : ℕ) : Odd (oddPath x i) := by
  cases i with
  | zero => exact visits_odd_stem p
  | succ i =>
    obtain ⟨t,_,g,_⟩ := chronological_odd x i
    have r : 0 < oddPath x i := g ▸ shortcut_positive p t
    rw [oddPath,Function.iterate_succ_apply']
    exact visits_odd_stem (t_pos r)

lemma odd_successive (p : ¬Bounded x) : Function.Injective (oddPath x) := by
  obtain ⟨t,e,_⟩ := stem_path x
  have g : ¬Bounded (oddStem x) := e ▸ escaping_later p (clock_reach shortcut_clock x t)
  exact clock_injective odd_advance_clock g

lemma odd_reached (x i : ℕ) : reachesTarget (oddPath x i) x := by
  obtain ⟨t,_,e,_⟩ := chronological_odd x i
  exact e ▸ clock_reach shortcut_clock x t

lemma odd_high (p : ¬Bounded x) : Tendsto (oddPath x) atTop atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact (odd_successive p).tendsto_cofinite

lemma odd_relay (u : oddPath x i = oddPath y j) (n : ℕ) :
    oddPath x (n+i) = oddPath y (n+j) := by
  unfold oddPath at *
  rw [Function.iterate_add_apply,Function.iterate_add_apply,u]

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A moving row on an unbounded trajectory

Each source contributes at most once to any particular row on
that trajectory. The bound is uniform in both the position on
the trajectory and the number of unspent trits.
-/

noncomputable def markOdd (z x : ℕ) := flag (x = z)

lemma pulse_mark (o : Odd z) (k : ℕ) :
    pulse k z = ∑' x, pulseLine k x (markOdd z)*newTrit 0 x := by
  rw [← pulse_transport,oddReading]
  by_cases q : z < 3^k
  · rw [sum_eq_single_of_mem z (mem_range.mpr q),ite_eq_left o,markOdd,flag_yes rfl,one_mul]
    intro x _ h
    simp [markOdd,flag_no h]
  rw [pulse_boundary (le_of_not_gt q)]
  exact (sum_eq_zero fun x m => by
    have r : x ≠ z := fun e => q (e ▸ mem_range.mp m)
    simp [markOdd,flag_no r]).symm

lemma line_none (q : ∀ i < k-kk y, oddPath y i ≠ z) :
    pulseLine k y (markOdd z) = 0 := by
  rw [line_weight]
  exact sum_eq_zero fun i t => by rw [markOdd,flag_no (q i (mem_range.mp t)),mul_zero]

lemma line_once (p : ¬Bounded y) (m : i < k-kk y) (e : oddPath y i = z) :
    pulseLine k y (markOdd z) = rowPath y i := by
  rw [line_weight,sum_eq_single_of_mem i (mem_range.mpr m),markOdd,flag_yes e,mul_one]
  intro j _ r
  have v : oddPath y j ≠ z := fun f => r (odd_successive p (f.trans e.symm))
  rw [markOdd,flag_no v,mul_zero]

lemma infinite_mark (p : ¬Bounded x) (q : oddPath y j = oddPath x i) :
    (Common x y).Infinite :=
  common_infinite.mpr ⟨common_nonempty.mp ⟨_,odd_reached x i,q ▸ odd_reached y j⟩,p⟩

lemma line_bound (p : ¬Bounded x) (y k i : ℕ) :
    ‖pulseLine k y (markOdd (oddPath x i))‖ ≤ 1 := by
  by_cases q : ∀ j < k-kk y, oddPath y j ≠ oddPath x i
  · rw [line_none q,norm_zero];norm_num
  push Not at q
  obtain ⟨j,l,v⟩ := q
  have e := infinite_mark p v
  have r := odd_discount_range (oddStem y) j
  rw [line_once (both_escape e).2 l v,rowPath,Real.norm_eq_abs,abs_of_pos r.1]
  exact r.2

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A constant level along the interior of a moving ray

On every escaping component, all except a bounded number of
the first k odd visits lie within any prescribed tolerance of
one common level in table k. Both indices in the limit matter.
-/

noncomputable def rayLevel (x : ℕ) :=
  portion (fun y => (Common x y).Infinite) keptTrit

lemma mark_limit (p : ¬Bounded x) (y : ℕ) :
    Tendsto (fun q : ℕ × ℕ => pulseLine (q.1+q.2) y (markOdd (oddPath x q.1)))
      atTop (𝓝 (flag (Common x y).Infinite * kept y)) := by
  by_cases a : (Common x y).Infinite
  · rw [flag_yes a,one_mul]
    obtain ⟨i,j,v⟩ := odd_both a
    have d : Tendsto (fun q : ℕ × ℕ => q.1-i+j) atTop atTop := by
      refine tendsto_atTop.2 fun k => ?_
      filter_upwards [eventually_ge_atTop (k+i,0)] with q b
      have := b.1
      dsimp at this
      omega
    refine ((weight_path_limit y).comp d).congr' ?_
    filter_upwards [eventually_ge_atTop (i,kk y+j+1)] with q vq
    have u : i ≤ q.1 := vq.1
    have w : kk y+j+1 ≤ q.2 := vq.2
    have t := odd_relay (x:=x) (y:=y) (i:=i) (j:=j) v (q.1-i)
    rw [Nat.sub_add_cancel u] at t
    exact (line_once (both_escape a).2 (by omega : q.1-i+j < q.1+q.2-kk y) t.symm).symm
  rw [flag_no a,zero_mul]
  exact tendsto_const_nhds.congr fun q =>
    (line_none fun _ _ e => a (infinite_mark p e)).symm

theorem pulse_on_ray (p : ¬Bounded x) :
    Tendsto (fun q : ℕ × ℕ => pulse (q.1+q.2) (oddPath x q.1))
      atTop (𝓝 (rayLevel x)) := by
  have r := escaping_pos p
  simp_rw [fun q : ℕ × ℕ => pulse_mark (visits_odd r q.1) (q.1+q.2)]
  unfold rayLevel portion
  apply tendsto_tsum_of_dominated_convergence newTrit_first.norm
  · intro y
    simpa only [keptTrit,mul_assoc] using (mark_limit p y).mul_const (newTrit 0 y)
  exact Eventually.of_forall fun q y => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (line_bound p y _ _)

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A bounded two-index Cesaro average

The entries within bounded distance of either end of the line
are allowed to have completely different behavior.
-/

theorem interior_average (f : ℕ × ℕ → ℝ) (m : ℕ) {a : ℝ} (t : Tendsto f atTop (𝓝 a))
    (p : ∀ q, |f q| ≤ 1) :
    Tendsto (fun k : ℕ => (k⁻¹:ℝ)*(∑ i ∈ range (k-m), f (i,k-i))) atTop (𝓝 a) := by
  have c := le_of_tendsto' t.abs p
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨⟨u,v⟩,h⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp t (ε/4) (by positivity))
  let B := u+v+m+1
  let G (i : ℕ) : ℝ := if i < B then 2 else ε/4
  have g : Tendsto G atTop (𝓝 (ε/4)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop B] with i l
    exact (ite_eq_right l.not_gt).symm
  have d := (g.cesaro.add g.cesaro).eventually (gt_mem_nhds (by linarith : ε/4+ε/4 < ε))
  filter_upwards [d,eventually_gt_atTop 0] with k b l
  let F (i : ℕ) := if i < k-m then f (i,k-i) else 0
  have r : (∑ i ∈ range k, F i) = ∑ i ∈ range (k-m), f (i,k-i) := by
    rw [finite_defect (g:=F) (a:=k-m) (fun _ z => ite_eq_right z.not_gt) (Nat.sub_le _ _)]
    exact sum_congr rfl fun i a => ite_eq_left (mem_range.mp a)
  have s (i : ℕ) : |F i - a| ≤ G i + G (k-1-i) := by
    have q : |F i| ≤ 1 := by
      dsimp only [F]
      split
      · exact p _
      simp
    have z := (abs_sub ..).trans (add_le_add q c)
    by_cases w : i < B ∨ k-1-i < B
    · rcases w with w|w
      · dsimp only [G];rw [ite_eq_left w];split <;> linarith
      dsimp only [G];rw [ite_eq_left w];split <;> linarith
    push Not at w
    have a1 : i < k-m := by unfold B at w;omega
    have a2 : (u,v) ≤ (i,k-i) := by
      constructor <;> dsimp <;> unfold B at w <;> omega
    dsimp only [G,F]
    rw [ite_eq_right w.1.not_gt,ite_eq_right w.2.not_gt,ite_eq_left a1]
    have h' := h _ a2
    rw [Real.dist_eq] at h'
    linarith
  have t1 := (abs_sum_le_sum_abs (s:=range k) (fun i => F i-a)).trans
    (sum_le_sum (s:=range k) (fun i _ => s i))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,r,sum_add_distrib,
    sum_range_reflect] at t1
  have t2 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ (k⁻¹:ℝ))
  rw [← abs_of_nonneg (by positivity : 0 ≤ (k⁻¹:ℝ))] at t2
  rw [← abs_mul,mul_sub,inv_mul_cancel_left₀ (by positivity : (k:ℝ) ≠ 0),
    abs_of_nonneg (by positivity : 0 ≤ (k⁻¹:ℝ)),mul_add] at t2
  rw [Real.dist_eq]
  exact t2.trans_lt b

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A bounded continuous test of the pulse

We allow arbitrary behavior over bounded components, including
an unbounded family of cycles with no common product bound.
-/

variable {F : ℝ → ℝ}

noncomputable def response (F : ℝ → ℝ) (x : ℕ) (q : ℕ × ℕ) :=
  rowPath x q.1 * F (pulse (q.1+q.2) (oddPath x q.1))

lemma response_bound (h : ∀ a, |F a| ≤ 1) (x : ℕ) (q : ℕ × ℕ) :
    |response F x q| ≤ 1 := by
  have b := odd_discount_range (oddStem x) q.1
  rw [response,rowPath,abs_mul,abs_of_pos b.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) b.2).trans (h _)

lemma first_coord : Tendsto (fun q : ℕ × ℕ => q.1) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (k,0)] with q v
  exact v.1

theorem response_limit (f : Continuous F) (h : ∀ a, |F a| ≤ 1) (u : 0 < x) :
    Tendsto (response F x) atTop (𝓝 (kept x*F (rayLevel x))) := by
  have g := (weight_path_limit x).comp first_coord
  by_cases p : Bounded x
  · rw [bounded_discount p u] at g ⊢
    rw [zero_mul]
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [Metric.tendsto_nhds.mp g ε e] with q r
    rw [Real.dist_eq,sub_zero,response,abs_mul]
    rw [Real.dist_eq,sub_zero,Function.comp_apply] at r
    exact (mul_le_of_le_one_right (abs_nonneg _) (h _)).trans_lt r
  exact g.mul (f.continuousAt.tendsto.comp (pulse_on_ray p))

noncomputable def lineMean (F : ℝ → ℝ) (x k : ℕ) :=
  (k⁻¹:ℝ)*pulseLine k x (fun y => F (pulse k y))

lemma mean_expansion (F : ℝ → ℝ) (x k : ℕ) :
    lineMean F x k = (k⁻¹:ℝ)*(∑ i ∈ range (k-kk x), response F x (i,k-i)) := by
  rw [lineMean,line_weight]
  congr 1
  refine sum_congr rfl fun i m => ?_
  have h := mem_range.mp m
  simp only [response,Nat.add_sub_of_le (by omega : i ≤ k)]

lemma line_uniform (h : ∀ a, |F a| ≤ 1) (x k : ℕ) : |lineMean F x k| ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl|u
  · simp [lineMean]
  rw [mean_expansion,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k⁻¹:ℝ))]
  have z := (abs_sum_le_sum_abs (s:=range (k-kk x))
    (fun i => response F x (i,k-i))).trans
      (sum_le_sum (g:=fun _ => (1:ℝ)) fun _ _ => response_bound h _ _)
  rw [sum_const,nsmul_eq_mul,card_range,mul_one] at z
  exact (mul_le_mul_of_nonneg_left (z.trans (Nat.cast_le.mpr (Nat.sub_le _ _)))
    (by positivity : 0 ≤ (k⁻¹:ℝ))).trans_eq (inv_mul_cancel₀ (by positivity))

theorem line_mean_limit (f : Continuous F) (h : ∀ a, |F a| ≤ 1) (u : 0 < x) :
    Tendsto (lineMean F x) atTop (𝓝 (kept x*F (rayLevel x))) :=
  (interior_average (response F x) (kk x) (response_limit f h u)
    (response_bound h x)).congr (fun k => (mean_expansion F x k).symm)

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A limit for every bounded continuous response, with the same input

The two limits in this theorem are a single family of tests.
A constant response measures the total signed contribution.
A capped identity recovers the sum of squares.
-/

noncomputable def pulseStatistic (F : ℝ → ℝ) (k : ℕ) :=
  (k⁻¹:ℝ)*oddReading k (fun y => F (pulse k y))

noncomputable def pulseValue (F : ℝ → ℝ) :=
  ∑' x, F (rayLevel x)*keptTrit x

theorem pulse_law {F : ℝ → ℝ} (f : Continuous F) (h : ∀ a, |F a| ≤ 1) :
    Tendsto (pulseStatistic F) atTop (𝓝 (pulseValue F)) := by
  have t (k : ℕ) : pulseStatistic F k = ∑' x, lineMean F x k * newTrit 0 x := by
    rw [pulseStatistic,pulse_transport,← tsum_mul_left]
    exact tsum_congr fun x => (mul_assoc ..).symm
  rw [funext t]
  unfold pulseValue
  apply tendsto_tsum_of_dominated_convergence newTrit_first.norm
  · intro x
    rcases Nat.eq_zero_or_pos x with rfl|a
    · have r : ¬High 0 := fun p => (high_pos p).false
      simp only [keptTrit,newTrit_off r,mul_zero]
      exact tendsto_const_nhds
    rw [keptTrit,← mul_assoc,mul_comm (F _)]
    exact (line_mean_limit f h a).mul_const _
  refine Eventually.of_forall fun k x => ?_
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (line_uniform h x k)

lemma response_summable {F : ℝ → ℝ} (h : ∀ a, |F a| ≤ 1) :
    Summable (fun x => F (rayLevel x)*keptTrit x) := by
  refine Summable.of_norm_bounded keptTrit_summable.norm fun x => ?_
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (h _)

theorem signed_average :
    Tendsto (pulseStatistic (fun _ => 1)) atTop (𝓝 netLimit) := by
  simpa only [netLimit,pulseValue,one_mul] using
    (pulse_law (F:=fun _ => 1) continuous_const (fun _ => by norm_num))

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## Comparison on every nonnegative invariant test

A signed charge is nonnegative after summation over any union
of components. The same proof works with arbitrary nonnegative
bounded tests and so can be used again on the second axis.
-/

variable {F g d : ℕ → ℝ} {c : ℝ}

def RayTest (F : ℕ → ℝ) :=
  (∀ x, 0 ≤ F x ∧ F x ≤ 1) ∧ ∀ x, F (T x) = F x

lemma test_sum (q : RayTest F) (s : Summable d) :
    Summable (fun x => F x*d x) := by
  refine Summable.of_norm_bounded s.norm fun x => ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (q.1 _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (q.1 _).2

lemma test_balance (q : RayTest F) (r : Balance g d) :
    Balance (fun x => F x*g x) (fun x => F x*d x) := by
  intro y B b
  rw [← mul_add,← r y B b,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : T x=y
  · rw [← e,q.2,flag_yes rfl,one_mul,one_mul]
  rw [flag_no e,zero_mul,zero_mul,mul_zero]

lemma test_positive (q : RayTest F) (h : ∀ x, 0 ≤ g x) (r : Balance g d) (s : Summable d)
    (a : ∀ x, Tendsto (fun n => g (T^[n] x)) atTop (𝓝 0)) :
    0 ≤ ∑' x, F x*d x := by
  refine balance_positive (fun x => mul_nonneg (q.1 _).1 (h x))
    (test_balance q r) (test_sum q s) fun x => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (a x) ?_ ?_
  · exact fun _ => mul_nonneg (q.1 _).1 (h _)
  exact fun _ => mul_le_of_le_one_left (h _) (q.1 _).2

noncomputable def testPay (F d : ℕ → ℝ) := ∑' x, F x*d x

lemma pay_sub (q : RayTest F) (s : Summable g) (t : Summable d) :
    testPay F (fun y => g y-d y) = testPay F g - testPay F d := by
  simp only [testPay,mul_sub]
  exact (test_sum q s).tsum_sub (test_sum q t)

theorem sandwich_tests (q : RayTest F) (a : ∀ x, c*freeH x ≤ keptH x) :
    c * testPay F freeSupply ≤ testPay F keptTrit ∧
    testPay F keptTrit ≤ testPay F freeSupply := by
  constructor
  · have t := test_positive q (fun x => sub_nonneg.mpr (a x))
      (kept_balance.sub (free_balance.smul c))
      (keptTrit_summable.sub (freeSupply_sum.mul_left c)) (fun x => by
        simpa using (kept_fade x).sub ((free_fade x).const_mul c))
    change 0 ≤ testPay F (fun x => keptTrit x - c*freeSupply x) at t
    rw [pay_sub q keptTrit_summable (freeSupply_sum.mul_left c)] at t
    have e : testPay F (fun x => c*freeSupply x) = c*testPay F freeSupply := by
      simp only [testPay,← tsum_mul_left,mul_left_comm c]
    rw [e] at t
    exact sub_nonneg.mp t
  have t := test_positive q (fun x => sub_nonneg.mpr (keptH_le x))
    (free_balance.sub kept_balance) (freeSupply_sum.sub keptTrit_summable)
    (fun x => by simpa using (free_fade x).sub (kept_fade x))
  rw [← sub_nonneg,← pay_sub q freeSupply_sum keptTrit_summable]
  exact t

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A quantitative identification of the level on each ray

The actual mass is the probability that a second start meets
the unbounded trajectory. Its normalized discounted analogue is
exactly the level seen by looking down one trit table.
-/

noncomputable def rayTestAt (x y : ℕ) := flag (Common x y).Infinite

lemma test_at (x : ℕ) : RayTest (rayTestAt x) := by
  refine ⟨fun y => flag_bounds _,fun y => ?_⟩
  have t := infinite_class (show reachesTarget x x from ⟨0,rfl⟩) (T_collatz y)
  exact congrArg flag (propext t.symm)

noncomputable def rayMass (x : ℕ) := scale * rowValue Set.Infinite x

lemma mass_free (x : ℕ) : rayMass x = testPay (rayTestAt x) freeSupply := by
  rw [rayMass,rowValue,mul_div_cancel₀ _ scale_pos.ne',signedBill,testPay]
  refine tsum_congr fun y => ?_
  by_cases a : (Common x y).Infinite
  · rw [freeSupply,flag_yes (both_escape a).2,one_mul];rfl
  rw [rayTestAt,flag_no a,zero_mul,zero_mul]

lemma rayMass_range (x : ℕ) : 0 ≤ rayMass x ∧ rayMass x ≤ 1 := by
  obtain ⟨p,q⟩ := rowValue_bounds infinite_class x
  exact ⟨mul_nonneg scale_pos.le p,
    (mul_le_of_le_one_left p scale_small).trans q⟩

lemma ray_sandwich {c : ℝ} (a : ∀ x, c*freeH x ≤ keptH x) (x : ℕ) :
    c*rayMass x ≤ rayLevel x ∧ rayLevel x ≤ rayMass x := by
  rw [mass_free]
  exact sandwich_tests (test_at x) a

lemma rayLevel_range (x : ℕ) : 0 ≤ rayLevel x ∧ rayLevel x ≤ 1 := by
  obtain ⟨c,l,h⟩ := keptH_floor
  obtain ⟨p,q⟩ := ray_sandwich h x
  exact ⟨(mul_nonneg l.le (rayMass_range x).1).trans p,q.trans (rayMass_range x).2⟩

lemma level_test : RayTest rayLevel := by
  refine ⟨rayLevel_range,fun x => ?_⟩
  have q (z : ℕ) : rayLevel z = testPay (rayTestAt z) keptTrit := rfl
  rw [q,q]
  have h : rayTestAt (T x) = rayTestAt x := by
    funext y
    have r := infinite_class (T_collatz x) (show reachesTarget y y from ⟨0,rfl⟩)
    exact congrArg flag (propext r.symm)
  rw [h]

lemma mass_test : RayTest rayMass :=
  ⟨rayMass_range,fun x => by
    rw [rayMass,rayMass,rowValue_move infinite_class (T_collatz x)]⟩

lemma ray_off (p : Bounded x) : rayMass x = 0 := by
  rw [mass_free,testPay]
  have f (y : ℕ) : rayTestAt x y = 0 := flag_no (fun t => (both_escape t).1 p)
  simp [f]

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## Recovering the escaping pair term from signed one-point data

The two applications of the comparison are ordered. Despite the
individual signed supplies, both comparisons preserve order on
invariant tests.
-/

variable {F G : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ} {c : ℝ}

lemma free_pay_order (f : RayTest F) (g : RayTest G) (l : 0 ≤ c)
    (b : ∀ x, c*F x ≤ G x) :
    c * testPay F freeSupply ≤ testPay G freeSupply := by
  let R (x : ℕ) := G x-c*F x
  have r : RayTest R := by
    refine ⟨fun x => ⟨sub_nonneg.mpr (b x),?_⟩,fun x => by simp only [R,g.2,f.2]⟩
    exact (sub_le_self _ (mul_nonneg l (f.1 _).1)).trans (g.1 _).2
  have q := test_positive r (fun x => (keptH_nonneg x).trans (keptH_le x))
    free_balance freeSupply_sum free_fade
  rw [← sub_nonneg,testPay,testPay,← tsum_mul_left,
    ← (test_sum g freeSupply_sum).tsum_sub ((test_sum f freeSupply_sum).mul_left c)]
  simpa only [R,sub_mul,mul_assoc] using q

lemma original_square (q : CommonLaw μ) :
    testPay rayMass freeSupply = scale^2*μ Set.Infinite := by
  rw [testPay,sq,mul_assoc,← rows_flux q infinite_class,← tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases a : Bounded x
  · have u : scale*rowValue Set.Infinite x = 0 := ray_off a
    rw [ray_off a,← mul_assoc,u,zero_mul,zero_mul]
  rw [rayMass,freeSupply,flag_yes a,one_mul,mul_assoc]

noncomputable def raySquare := testPay rayLevel keptTrit

theorem square_comparison :
    ∃ c : ℝ, 0 < c ∧ ∀ μ, CommonLaw μ →
      c^2*(scale^2*μ Set.Infinite) ≤ raySquare ∧
      raySquare ≤ scale^2*μ Set.Infinite := by
  obtain ⟨c,l,h⟩ := keptH_floor
  refine ⟨c,l,fun μ q => ?_⟩
  rw [← original_square q,raySquare]
  obtain ⟨a,b⟩ := sandwich_tests level_test h
  have w := free_pay_order mass_test level_test l.le (fun x => (ray_sandwich h x).1)
  have z := free_pay_order level_test mass_test (show (0:ℝ) ≤ 1 by norm_num)
    (fun x => by rw [one_mul];exact (ray_sandwich h x).2)
  rw [one_mul] at z
  rw [sq c,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left w l.le).trans a,b.trans z⟩

noncomputable def stopOne (x : ℝ) := min 1 (max 0 x)

lemma stop_one_range (a : ℝ) : 0 ≤ stopOne a ∧ stopOne a ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

lemma stop_one_level (x : ℕ) : stopOne (rayLevel x) = rayLevel x := by
  rw [stopOne,max_eq_right (rayLevel_range x).1,min_eq_right (rayLevel_range x).2]

theorem square_law : Tendsto (pulseStatistic stopOne) atTop (𝓝 raySquare) := by
  have c : Continuous stopOne := continuous_const.min (continuous_const.max continuous_id)
  have h (a : ℝ) : |stopOne a| ≤ 1 := by
    rw [abs_of_nonneg (stop_one_range a).1];exact (stop_one_range a).2
  simpa only [pulseValue,stop_one_level,raySquare,testPay] using pulse_law c h

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A bounded square on each row, before removing the physical term
-/

noncomputable def squareResponse (a : ℝ) := stopOne a / max 1 a

lemma square_response_test (a : ℝ) : |squareResponse a| ≤ 1 := by
  have b : 0 < max (1:ℝ) a := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  rw [squareResponse,abs_div,abs_of_nonneg (stop_one_range a).1,abs_of_pos b,div_le_iff₀ b,
    one_mul]
  exact (stop_one_range a).2.trans (le_max_left ..)

lemma square_response_level (x : ℕ) : squareResponse (rayLevel x) = rayLevel x := by
  rw [squareResponse,stop_one_level,max_eq_left (rayLevel_range x).2,div_one]

lemma square_response_value (a : ℝ) : squareResponse a * a = stopOne a ^ 2 := by
  rcases le_total a 0 with l|l
  · simp [squareResponse,stopOne,max_eq_left l]
  rcases le_total a 1 with q|q
  · rw [squareResponse,stopOne,max_eq_right l,min_eq_right q,max_eq_left q,div_one,sq]
  rw [squareResponse,stopOne,max_eq_right l,min_eq_left q,max_eq_right q,
    div_mul_cancel₀ _ (by linarith : a ≠ 0),one_pow]

noncomputable def pulseEnergy (k : ℕ) :=
  (k⁻¹:ℝ)*∑ y ∈ range (3^k), if Odd y then stopOne (pulse k y)^2 else 0

theorem pulse_energy_limit : Tendsto pulseEnergy atTop (𝓝 raySquare) := by
  have f : Continuous squareResponse := by
    have c : Continuous stopOne := continuous_const.min (continuous_const.max continuous_id)
    exact c.div (continuous_const.max continuous_id) fun a =>
      ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left (1:ℝ) a))
  have t : pulseEnergy = pulseStatistic squareResponse := by
    funext k
    simp only [pulseEnergy,pulseStatistic,oddReading,square_response_value]
  rw [t]
  simpa only [pulseValue,square_response_level,raySquare,testPay] using
    pulse_law f square_response_test

lemma square_split {a b : ℝ} (l : 0 ≤ a) (g : 0 ≤ b) :
    0 ≤ stopOne a^2 - stopOne (a-b)^2 ∧
    stopOne a^2 - stopOne (a-b)^2 ≤ 2*b*stopOne a := by
  have h : stopOne (a-b) ≤ stopOne a := min_le_min le_rfl (max_le_max le_rfl (sub_le_self _ g))
  have p := (stop_one_range (a-b)).1
  have w : stopOne a - stopOne (a-b) ≤ b := by
    unfold stopOne
    rw [max_eq_right l]
    rcases le_total 1 (max 0 (a-b)) with q|q
    · rw [min_eq_left q];linarith [min_le_left (1:ℝ) a]
    rw [min_eq_right q]
    linarith only [min_le_right (1:ℝ) a,le_max_right (0:ℝ) (a-b)]
  constructor
  · exact sub_nonneg.mpr (pow_le_pow_left₀ p h _)
  rw [sq_sub_sq]
  have z : stopOne a + stopOne (a-b) ≤ 2*stopOne a := by linarith
  calc
    _ ≤ 2*stopOne a*b := mul_le_mul z w (sub_nonneg.mpr h) (by linarith)
    _ = _ := by ring

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## Remove the physical baseline from the square

The first moment is of order k. The auxiliary weight H tends
to zero, so its overlap with the capped table is o(k).
-/

noncomputable def tritSquare (k : ℕ) :=
  (k⁻¹:ℝ)*∑ y ∈ range (3^k), if Odd y then (min 1 (hRow k y))^2 else 0

noncomputable def squareError (k y : ℕ) :=
  (if Odd y then (min 1 (hRow k y))^2 else 0) -
    (if Odd y then stopOne (pulse k y)^2 else 0)

noncomputable def basePrice (B y : ℕ) :=
  if y < B then 2*TaoDensity.H y else 0

variable {B : ℕ} {ε : ℝ}

lemma base_price_nn (B y : ℕ) : 0 ≤ basePrice B y := by
  unfold basePrice
  split
  · exact mul_nonneg (by norm_num) (H_nonneg y)
  exact le_rfl

lemma square_error (l : 0 < k) (v : y < 3^k) (e : 0 ≤ ε)
    (b : ∀ i ≥ B, TaoDensity.H i ≤ ε) :
    0 ≤ squareError k y ∧ squareError k y ≤ basePrice B y + 2*ε*rowOdd k y := by
  by_cases a : Odd y
  · have c := square_split (h_row_nn k y) (H_nonneg y)
    have t : stopOne (hRow k y) = min 1 (hRow k y) := by
      rw [stopOne,max_eq_right (h_row_nn k y)]
    rw [t] at c
    rw [squareError,rowOdd,ite_eq_left a,ite_eq_left a,ite_eq_left a,
      pulse_inside ((fits_trits l).mpr v)]
    refine ⟨c.1,c.2.trans ?_⟩
    by_cases q : y < B
    · rw [basePrice,ite_eq_left q]
      exact (mul_le_of_le_one_right (mul_nonneg (by norm_num) (H_nonneg _))
        (min_le_left ..)).trans (le_add_of_nonneg_right
          (mul_nonneg (by positivity) (h_row_nn ..)))
    rw [basePrice,ite_eq_right q,zero_add]
    exact mul_le_mul (by linarith only [b y (le_of_not_gt q)]) (min_le_right ..)
      (le_min zero_le_one (h_row_nn ..)) (by positivity)
  simp only [squareError,rowOdd,ite_eq_right a,sub_zero,mul_zero,add_zero,le_refl,
    base_price_nn,and_self]

theorem square_error_estimate (l : 0 < k) (e : 0 ≤ ε)
    (b : ∀ i ≥ B, TaoDensity.H i ≤ ε) :
    0 ≤ tritSquare k - pulseEnergy k ∧
    tritSquare k - pulseEnergy k ≤ (∑ y ∈ range B, 2*TaoDensity.H y)/(k:ℝ) +
      2*ε*oddRate k := by
  have c y (m : y ∈ range (3^k)) := square_error l (mem_range.mp m) e b
  have d : tritSquare k - pulseEnergy k = (k⁻¹:ℝ)*∑ y ∈ range (3^k), squareError k y := by
    simp only [tritSquare,pulseEnergy,squareError,sum_sub_distrib,mul_sub]
  rw [d]
  have r := sum_le_sum (s:=range (3^k)) (fun y m => (c y m).2)
  rw [sum_add_distrib,← mul_sum] at r
  have h : (∑ y ∈ range (3^k), basePrice B y) ≤ ∑ y ∈ range B, 2*TaoDensity.H y := by
    simp only [basePrice,← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun i m => mem_range.mpr (mem_filter.mp m).2) ?_
    exact fun i _ _ => mul_nonneg (by norm_num) (H_nonneg _)
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun y m => (c y m).1),?_⟩
  have f := mul_le_mul_of_nonneg_left (r.trans (add_le_add_left h _))
    (by positivity : 0 ≤ (k⁻¹:ℝ))
  rw [oddRate,oddMoment]
  exact f.trans_eq (by ring)

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A squared trit table detects the shared escape term

There is no orbit test in the statistic. All odd coordinates use
the same depth, beginning with y=1 and ending before 3^k.
-/

theorem square_error_limit :
    Tendsto (fun k => tritSquare k - pulseEnergy k) atTop (𝓝 0) := by
  let L := Real.log 3/2 + netLimit
  have p : 0 ≤ L := ge_of_tendsto' odd_rate fun k => by
    refine mul_nonneg (by positivity) (sum_nonneg fun y _ => ?_)
    exact ite_nonneg (h_row_nn k y) le_rfl
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  let δ := ε/(4*(L+1))
  have a : 0 < δ := by dsimp [δ];positivity
  have s : 2*δ*L < ε := by
    dsimp [δ]
    field_simp
    nlinarith
  obtain ⟨B,h⟩ := eventually_atTop.mp (H_fade.eventually (gt_mem_nhds a))
  have z : Tendsto (fun k : ℕ => (∑ y ∈ range B, 2*TaoDensity.H y)/(k:ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := z.add (odd_rate.const_mul (2*δ))
  rw [zero_add] at t
  filter_upwards [t.eventually (gt_mem_nhds s),eventually_gt_atTop 0] with k r l
  obtain ⟨u,v⟩ := square_error_estimate l a.le (fun i m => (h i m).le)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg u]
  exact v.trans_lt r

theorem trit_square_law : Tendsto tritSquare atTop (𝓝 raySquare) := by
  have t := square_error_limit.add pulse_energy_limit
  rw [zero_add] at t
  exact t.congr fun k => sub_add_cancel _ _

theorem trit_square_zero : raySquare = 0 ↔ NoDivergentOrbit := by
  obtain ⟨μ,p⟩ := common_law
  obtain ⟨c,l,h⟩ := square_comparison
  obtain ⟨a,b⟩ := h μ p
  rw [← p.infinite_zero]
  constructor
  · intro z
    by_contra v
    have r := lt_of_le_of_ne (event_nonneg p _) (Ne.symm v)
    have := scale_pos
    exact (by positivity : 0 < c^2*(scale^2*μ Set.Infinite)).not_ge (a.trans_eq z)
  intro z
  rw [z,mul_zero,mul_zero] at a
  rw [z,mul_zero] at b
  exact le_antisymm b a

theorem square_iff : Tendsto tritSquare atTop (𝓝 0) ↔ NoDivergentOrbit := by
  rw [← trit_square_zero]
  exact ⟨fun h => tendsto_nhds_unique trit_square_law h,fun e => e ▸ trit_square_law⟩

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A much shorter interval suffices

An entire odd path from a fixed source stays below the slant
2^k y = 3^k except for boundedly many end slots of table k.
-/

lemma stem_drop (x : ℕ) : oddStem x ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [oddStem]
    split
    · rename_i h
      exact (ih (x/2) (by omega)).trans (by omega)
    exact le_rfl

lemma forward_slope (x : ℕ) : 2*(oddAdvance x+1) ≤ 3*(x+1) := by
  have g : oddAdvance x ≤ T x := stem_drop (T x)
  rcases Nat.even_or_odd x with ⟨z,e⟩|o
  · rw [e,← two_mul,T_even] at g
    rw [e,← two_mul]
    omega
  have := T_odd o
  omega

lemma along_slope (x i : ℕ) : 2^i*(oddPath x i+1) ≤ 3^i*(x+1) := by
  induction i with
  | zero => simpa [oddPath] using stem_drop x
  | succ i ih =>
    have t : oddPath x (i+1) = oddAdvance (oddPath x i) := Function.iterate_succ_apply' ..
    rw [t,pow_succ,pow_succ',mul_assoc, mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ (forward_slope _)) ?_
    rw [Nat.mul_left_comm (2^i) 3]
    exact Nat.mul_le_mul_left _ ih

lemma late_slope (x : ℕ) : ∀ᶠ j : ℕ in atTop, 2^j*(x+1) ≤ 3^j := by
  have t := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3/2)
  filter_upwards [t.eventually (eventually_ge_atTop ((x:ℝ)+1))] with j p
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm] at p
  exact_mod_cast p

lemma middle_tail (x : ℕ) :
    ∀ᶠ q : ℕ × ℕ in atTop, 2^(q.1+q.2)*oddPath x q.1 < 3^(q.1+q.2) := by
  obtain ⟨M,h⟩ := eventually_atTop.mp (late_slope x)
  filter_upwards [eventually_ge_atTop (0,M)] with q v
  have e := h _ v.2
  rw [pow_add,pow_add]
  have z := Nat.mul_le_mul_left (2^q.2) (along_slope x q.1)
  rw [Nat.mul_left_comm (2^q.2) (3^q.1)] at z
  replace z := z.trans (Nat.mul_le_mul_left _ e)
  rw [← mul_assoc,mul_comm (2^q.2)] at z
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)) z

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A bounded moving response on the off-scale rows has zero limit
-/

variable {G : ℕ → ℕ → ℝ}

lemma masked_line (h : ∀ k y, |G k y| ≤ 1) (k x : ℕ) :
    |(k⁻¹:ℝ)*pulseLine k x (G k)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl|u
  · simp
  rw [line_weight,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k⁻¹:ℝ))]
  have w (i : ℕ) : |rowPath x i * G k (oddPath x i)| ≤ 1 := by
    have r := odd_discount_range (oddStem x) i
    rw [rowPath,abs_mul,abs_of_pos r.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) r.2).trans (h ..)
  have z := (abs_sum_le_sum_abs (s:=range (k-kk x))
    (fun i => rowPath x i * G k (oddPath x i))).trans
      (sum_le_sum (g:=fun _ => (1:ℝ)) fun i _ => w i)
  rw [sum_const,nsmul_eq_mul,card_range,mul_one] at z
  exact (mul_le_mul_of_nonneg_left (z.trans (Nat.cast_le.mpr (Nat.sub_le _ _)))
    (by positivity : 0 ≤ (k⁻¹:ℝ))).trans_eq (inv_mul_cancel₀ (by positivity))

lemma far_line (h : ∀ k y, |G k y| ≤ 1)
    (b : ∀ k y, 2^k*y < 3^k → G k y = 0) (x : ℕ) :
    Tendsto (fun k : ℕ => (k⁻¹:ℝ)*pulseLine k x (G k)) atTop (𝓝 0) := by
  let f (q : ℕ × ℕ) := rowPath x q.1*G (q.1+q.2) (oddPath x q.1)
  have p : Tendsto f atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [middle_tail x] with q d
    simp only [f,b _ _ d,mul_zero]
  have z (q : ℕ × ℕ) : |f q| ≤ 1 := by
    have r := odd_discount_range (oddStem x) q.1
    dsimp only [f,rowPath]
    rw [abs_mul,abs_of_pos r.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) r.2).trans (h ..)
  refine (interior_average f (kk x) p z).congr fun k => ?_
  rw [line_weight]
  congr 1
  refine sum_congr rfl fun i m => ?_
  have := mem_range.mp m
  simp only [f,Nat.add_sub_of_le (by omega : i ≤ k)]

theorem far_average (h : ∀ k y, |G k y| ≤ 1)
    (b : ∀ k y, 2^k*y < 3^k → G k y = 0) :
    Tendsto (fun k : ℕ => (k⁻¹:ℝ)*oddReading k (G k)) atTop (𝓝 0) := by
  have t : Tendsto (fun k : ℕ =>
      ∑' x, ((k⁻¹:ℝ)*pulseLine k x (G k))*newTrit 0 x) atTop
      (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence newTrit_first.norm
    · intro x
      simpa only [zero_mul] using (far_line h b x).mul_const (newTrit 0 x)
    refine Eventually.of_forall fun k x => ?_
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (masked_line h k x)
  rw [tsum_zero] at t
  refine t.congr fun k => ?_
  rw [pulse_transport,← tsum_mul_left]
  exact tsum_congr fun _ => mul_assoc ..

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## Trimming the small positions

A linear number of initial positions contributes o(k) to the
capped sum of squares. This uses the summable uniform envelope
for the losses, even when there are infinitely many cycles.
-/

noncomputable def clippedEntry (k y : ℕ) :=
  if Odd y then (min 1 (hRow k y))^2 else 0

lemma entry_range (k y : ℕ) : 0 ≤ clippedEntry k y ∧ clippedEntry k y ≤ 1 := by
  rw [clippedEntry]
  split
  · have c := le_min zero_le_one (h_row_nn k y)
    exact ⟨sq_nonneg _,pow_le_one₀ c (min_le_left ..)⟩
  norm_num

lemma entry_small (o : Odd y) (k : ℕ) :
    clippedEntry k y ≤ (3*(y:ℝ)+1)*tableCost k y := by
  rw [clippedEntry,ite_eq_left o,tableCost,ite_eq_left o,← div_div,
    hRow]
  have p := le_min zero_le_one (div_nonneg (h_nonneg k y) (Nat.cast_nonneg (α:=ℝ) y))
  rw [mul_div_cancel₀ _ (by positivity),sq]
  exact (mul_le_of_le_one_left p (min_le_left ..)).trans (min_le_right ..)

noncomputable def nearRow (L k y : ℕ) :=
  if y < 3^k ∧ y ≤ L*k then (k⁻¹:ℝ)*clippedEntry k y else 0

lemma near_bound (l : 0 < k) (L y : ℕ) :
    ‖nearRow L k y‖ ≤ (3*(L:ℝ)+1)*paid rootEnvelope y := by
  have p := paid_nonneg rootEnvelope_nonneg y
  have g : 0 ≤ 3*(L:ℝ)+1 := by positivity
  rw [nearRow]
  split
  · rename_i h
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (entry_range k y).1)]
    by_cases o : Odd y
    · have a : tableCost k y ≤ paid rootEnvelope y := by
        rw [table_pay]
        exact cost_bound ((fits_trits l).mpr h.1)
      have v : (3*(y:ℝ)+1) ≤ (k:ℝ)*(3*L+1) := by
        have u : (y:ℝ) ≤ L*(k:ℝ) := by exact_mod_cast h.2
        have r : 1 ≤ (k:ℝ) := by exact_mod_cast l
        linarith
      rw [inv_mul_le_iff₀ (by positivity : 0 < (k:ℝ)),← mul_assoc]
      exact (entry_small o k).trans (mul_le_mul v a (table_nonneg ..) (by positivity))
    rw [clippedEntry,ite_eq_right o,mul_zero]
    exact mul_nonneg g p
  rw [norm_zero]
  exact mul_nonneg g p

lemma near_zero (L y : ℕ) : Tendsto (fun k => nearRow L k y) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))) ?_ ?_
  · intro k
    dsimp only [nearRow,Function.comp_apply]
    split
    · exact mul_nonneg (by positivity) (entry_range ..).1
    exact le_rfl
  intro k
  dsimp only [nearRow,Function.comp_apply]
  split
  · exact mul_le_of_le_one_right (by positivity) (entry_range ..).2
  positivity

theorem near_sum_zero (L : ℕ) : Tendsto (fun k => ∑' y, nearRow L k y) atTop (𝓝 0) := by
  have h : Tendsto (fun k => ∑' y, nearRow L k y) atTop (𝓝 (∑' _ : ℕ, (0:ℝ))) :=
    tendsto_tsum_of_dominated_convergence (envelope_summable.mul_left (3*L+1:ℝ))
      (near_zero L) ((eventually_gt_atTop 0).mono fun _ p y => near_bound p L y)
  simpa only [tsum_zero] using h

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A middle interval in the common trit table

The lower cutoff may have any fixed linear growth. The upper
cutoff leaves an exponentially small part of a full period.
-/

noncomputable def farRows (k y : ℕ) :=
  if 2^k*y < 3^k then 0 else squareResponse (pulse k y)

lemma far_rows_zero :
    Tendsto (fun k : ℕ => (k⁻¹:ℝ)*oddReading k (farRows k)) atTop (𝓝 0) := by
  apply far_average
  · intro k y
    rw [farRows]
    split
    · simp
    exact square_response_test _
  exact fun _ _ h => ite_eq_left h

noncomputable def innerEntry (k y : ℕ) :=
  if 2^k*y < 3^k then clippedEntry k y else 0

noncomputable def innerSquare (k : ℕ) :=
  (k⁻¹:ℝ)*∑ y ∈ range (3^k), innerEntry k y

lemma inner_interval (q : 0 < k) :
    pulseEnergy k - (k⁻¹:ℝ)*oddReading k (farRows k) ≤ innerSquare k ∧
    innerSquare k ≤ tritSquare k := by
  have f : ∀ y, 0 ≤ clippedEntry k y := fun _ => (entry_range ..).1
  constructor
  · rw [pulseEnergy,oddReading,← mul_sub,← sum_sub_distrib,innerSquare]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun y h => ?_) (by positivity)
    have r := (square_split (h_row_nn k y) (H_nonneg y)).1
    have z : stopOne (hRow k y) = min 1 (hRow k y) := by
      rw [stopOne,max_eq_right (h_row_nn k y)]
    rw [z,← pulse_inside ((fits_trits q).mpr (mem_range.mp h))] at r
    rw [innerEntry,farRows]
    by_cases o : Odd y
    · rw [ite_eq_left o,ite_eq_left o]
      by_cases a : 2^k*y < 3^k
      · rw [ite_eq_left a,ite_eq_left a,zero_mul,sub_zero]
        rw [clippedEntry,ite_eq_left o]
        exact sub_nonneg.mp r
      rw [ite_eq_right a,ite_eq_right a,square_response_value,sub_self]
    rw [ite_eq_right o,ite_eq_right o,sub_zero]
    split
    · exact f y
    exact le_rfl
  rw [innerSquare,tritSquare]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
  rw [innerEntry]
  split
  · exact le_rfl
  exact f y

theorem inner_square_limit : Tendsto innerSquare atTop (𝓝 raySquare) := by
  have t := pulse_energy_limit.sub far_rows_zero
  rw [sub_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' t trit_square_law
    ((eventually_gt_atTop 0).mono fun _ q => (inner_interval q).1)
    ((eventually_gt_atTop 0).mono fun _ q => (inner_interval q).2)

end CollatzConjecture.Ceiling.OddTableSquare

namespace CollatzConjecture.Ceiling.OddTableSquare
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open RayAccounting
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b : ℕ}

/-!
## A label-free statistic between two simultaneous moving cuts
-/

noncomputable def middleSquare (L k : ℕ) :=
  (k⁻¹:ℝ)*∑ y ∈ range (3^k),
    if Odd y ∧ L*k < y ∧ 2^k*y < 3^k then (min 1 (hRow k y))^2 else 0

lemma middle_interval (L k : ℕ) :
    innerSquare k - (∑' y, nearRow L k y) ≤ middleSquare L k ∧
    middleSquare L k ≤ innerSquare k := by
  rw [tsum_eq_sum (s:=range (3^k)) (fun y m => by
    have g : ¬y < 3^k := mt mem_range.mpr m
    simp only [nearRow,g,false_and,ite_false]),innerSquare,middleSquare,mul_sum,mul_sum,
    ← sum_sub_distrib]
  have z (y : ℕ) : 0 ≤ (k⁻¹:ℝ)*clippedEntry k y :=
    mul_nonneg (by positivity) (entry_range k y).1
  constructor
  · refine sum_le_sum fun y m => ?_
    have p := mem_range.mp m
    by_cases q : L*k < y
    · simp [nearRow,p,not_le.mpr q,innerEntry,clippedEntry,q,ite_and]; split_ifs <;> exact le_rfl
    have w := le_of_not_gt q
    rw [nearRow,ite_eq_left ⟨p,w⟩,ite_eq_right (fun g => q g.2.1),mul_zero,innerEntry]
    split
    · rw [sub_self]
    rw [mul_zero]
    exact sub_nonpos.mpr (z y)
  refine sum_le_sum fun y _ => ?_
  by_cases q : L*k < y
  · simp [innerEntry,clippedEntry,q,ite_and]; split_ifs <;> exact le_rfl
  rw [ite_eq_right (fun g => q g.2.1),mul_zero,innerEntry]
  split
  · exact z y
  rw [mul_zero]

theorem middle_square_limit (L : ℕ) :
    Tendsto (middleSquare L) atTop (𝓝 raySquare) := by
  have g := inner_square_limit.sub (near_sum_zero L)
  rw [sub_zero] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le g inner_square_limit
    (fun k => (middle_interval L k).1) (fun k => (middle_interval L k).2)

theorem middle_iff (L : ℕ) :
    Tendsto (middleSquare L) atTop (𝓝 0) ↔ NoDivergentOrbit := by
  rw [← trit_square_zero]
  exact ⟨fun h => tendsto_nhds_unique (middle_square_limit L) h,
    fun e => e ▸ middle_square_limit L⟩

end CollatzConjecture.Ceiling.OddTableSquare
