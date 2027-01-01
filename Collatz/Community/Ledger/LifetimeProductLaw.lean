import Collatz.Community.Ledger.UniformFirstWeight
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
# Survival of the actual product and uniform loss on every site test

Forward link for n-ddb13c4b8c. Use the actual shortcut. At odd z
multiply by 3z/(3z+1). At evens keep the current product. A fraction
1 - factor of the incoming product is paid out at each site.

* uniform_toll_law. Average any payoff between 0 and 1-kept with
  local payment between zero and the local loss. The error after
  scaling by ln(4/3)/2 is uniform. The comparison pairs the local
  payment with the integer trace.
* uniform_fee_trace. Mark any sites or choose an arbitrary fraction
  of the payment at each site. All such tests work simultaneously.
* retained_law. The average unspent product at infinite time,
  multiplied by the same scale, tends to netLimit.
* product_law. The same holds at finite dates, even chosen per start,
  once they exceed 12 * floor(log_2 N), including equality.

Import the fixed product facts from RayAccounting and the initial
window estimates from UniformFirstWeight. The two-step readout
requires additional phase calculations. The vanishing of the
limiting product remains open.
-/

namespace CollatzConjecture.Ceiling.LifetimeProductLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting
open scoped Classical

variable {N H R K x y u v z i j t L M n m s r : ℕ}

/-!
## A bounded toll along the entire forward trajectory

Tests need no explicit time cutoff or eventual periodicity.
The third inequality is a boundary condition on escaping
paths. It excludes a residual payoff at infinity.
-/

def Toll (g : ℕ → ℝ) :=
  (∀ x, 0 ≤ g x ∧ g x ≤ 1 - kept x) ∧
  ∀ x, 0 ≤ g x - factor x*g (T x) ∧ g x - factor x*g (T x) ≤ 1 - factor x

noncomputable def lifetime (x : ℕ) := 1-kept x

theorem lifetime_toll : Toll lifetime := by
  refine ⟨fun x => ⟨sub_nonneg.mpr (kept_range x).2,le_rfl⟩,fun x => ?_⟩
  rw [lifetime,lifetime,kept_step,show 1-factor x*kept (T x)-factor x*(1-kept (T x)) =
    1-factor x by ring]
  exact ⟨sub_nonneg.mpr (factor_le _),le_rfl⟩

lemma zero_kept : kept 0 = 1 := by
  have g : ∀ i, pathWeight 0 i = 1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [pathWeight,show T 0=0 from rfl,ih];simp [factor]
  exact tendsto_nhds_unique (to_kept 0) (tendsto_const_nhds.congr
    fun t => by rw [← return_product,g])

variable {g : ℕ → ℝ}

lemma Toll.zero (p : Toll g) : g 0 = 0 := by
  have a := (p.1 0).2
  rw [zero_kept,sub_self] at a
  exact le_antisymm a (p.1 0).1

lemma Toll.range (p : Toll g) (x : ℕ) : 0 ≤ g x ∧ g x ≤ 1 :=
  ⟨(p.1 x).1,(p.1 x).2.trans (sub_le_self _ (kept_range x).1)⟩

lemma Toll.restart (p : Toll g) (K : ℕ) : Compatible K (restartTest K g) :=
  restart_ok _ p.zero p.range

noncomputable def extraToll (K : ℕ) (g : ℕ → ℝ) (x : ℕ) :=
  g x-restartTest K g x

lemma extra_low (a : x ≤ K) (g : ℕ → ℝ) : extraToll K g x = 0 := by
  rw [extraToll,restart_low a,sub_self]

lemma extra_high (p : Toll g) (l : K < x) :
    factor x*extraToll K g (T x) ≤ extraToll K g x ∧
    extraToll K g x ≤ 1-factor x + factor x*extraToll K g (T x) := by
  rw [extraToll,extraToll,restart_high l,mul_sub]
  constructor <;> linarith only [(p.2 x).1,(p.2 x).2]

theorem extra_bounds (p : Toll g) (K x : ℕ) :
    0 ≤ extraToll K g x ∧ extraToll K g x ≤ 1-kept x := by
  refine ⟨?_,(sub_le_self _ ((p.restart K).2.1 x).1).trans (p.1 x).2⟩
  by_cases a : ∃ t, T^[t] x ≤ K
  · obtain ⟨t,w⟩ := a
    induction t generalizing x with
    | zero => exact (extra_low (show x ≤ K from w) g).ge
    | succ t ih =>
      by_cases h : x ≤ K
      · exact (extra_low h g).ge
      rw [Function.iterate_succ_apply] at w
      exact (mul_nonneg (factor_pos _).le (ih (T x) w)).trans (extra_high p (not_le.mp h)).1
  rw [extraToll,restartTest,dite_eq_right a,sub_zero]
  exact (p.1 _).1

end CollatzConjecture.Ceiling.LifetimeProductLaw

namespace CollatzConjecture.Ceiling.LifetimeProductLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting
open scoped Classical

variable {N H R K x y u v z i j t L M n m s r : ℕ}

/-!
## Bounding the cost before the next low entry, even on a last exit

Charge a unit toll above K while both the time and the
source fit inside a finite cutoff. A step reduces the
remaining cutoff by one. This produces a finitely supported
test even if the untruncated path never reaches K again.
-/

noncomputable def feeCut (K : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, x => if K < x ∧ x ≤ n then
      1-factor x + factor x * feeCut K n (T x) else 0

lemma fee_unfold (K n x : ℕ) :
    feeCut K (n+1) x = if K < x ∧ x ≤ n then
      1-factor x + factor x * feeCut K n (T x) else 0 := by rw [feeCut]

lemma fee_low (a : x ≤ K) (n : ℕ) : feeCut K n x = 0 := by
  cases n <;> simp [feeCut,not_lt.mpr a]

lemma fee_off (a : n ≤ x) (K : ℕ) : feeCut K n x = 0 := by
  cases n with
  | zero => rfl
  | succ i => rw [feeCut,ite_eq_right (by omega : ¬ (K<x ∧ x ≤ i))]

lemma fee_cut_nonneg (K n x : ℕ) : 0 ≤ feeCut K n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [feeCut]
    split
    · exact add_nonneg (sub_nonneg.mpr (factor_le _)) (mul_nonneg (factor_pos _).le (ih _))
    exact le_rfl

lemma fee_increase (K n x : ℕ) : feeCut K n x ≤ feeCut K (n+1) x := by
  induction n generalizing x with
  | zero => exact fee_cut_nonneg ..
  | succ n ih =>
    by_cases v : K < x ∧ x ≤ n
    · rw [fee_unfold K (n+1) x,fee_unfold K n x,ite_eq_left v,
        ite_eq_left (show K < x ∧ x ≤ n+1 by omega)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) (factor_pos _).le)
    rw [fee_unfold K n x,ite_eq_right v]
    exact fee_cut_nonneg ..

lemma fee_high (K n x : ℕ) :
    feeCut K n x ≤ 1-factor x + factor x * feeCut K n (T x) := by
  have a := fee_increase K n x
  rw [fee_unfold K n x] at a
  split at a
  · exact a
  exact a.trans (add_nonneg (sub_nonneg.mpr (factor_le _))
    (mul_nonneg (factor_pos _).le (fee_cut_nonneg ..)))

variable {g : ℕ → ℝ}

lemma fee_fills (p : Toll g) (K x m : ℕ) :
    ∀ᶠ n in atTop, extraToll K g x - (pathWeight x m - kept x) ≤ feeCut K n x := by
  induction m generalizing x with
  | zero =>
    exact Eventually.of_forall fun n => (sub_nonpos.mpr (extra_bounds p K x).2).trans
      (fee_cut_nonneg ..)
  | succ m ih =>
    by_cases a : x ≤ K
    · exact Eventually.of_forall fun n => by
        rw [extra_low a,fee_low a,zero_sub]
        exact neg_nonpos.mpr (sub_nonneg.mpr (retained_product ..))
    obtain ⟨B,h⟩ := eventually_atTop.mp (ih (T x))
    filter_upwards [eventually_gt_atTop (x+B)] with n v
    cases n with
    | zero => omega
    | succ i =>
      specialize h i (by omega)
      rw [feeCut,ite_eq_left (show K < x ∧ x ≤ i by omega),pathWeight,kept_step x]
      linarith only [(extra_high p (not_le.mp a)).2,mul_le_mul_of_nonneg_left h (factor_pos x).le]

end CollatzConjecture.Ceiling.LifetimeProductLaw

namespace CollatzConjecture.Ceiling.LifetimeProductLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting
open scoped Classical

variable {N H R K x y u v z i j t L M n m s r : ℕ}

/-!
## A finite bound for all the costs above a cutoff

The incoming term across the lower boundary is controlled by
the same summable tail, independently of the test or the number
of low exits. The harmonic trace is summed only on finite sets.
-/

noncomputable def feeCharge (K n x : ℕ) :=
  (feeCut K n x - factor x * feeCut K n (T x))*rootValue x

lemma fee_balance (K n : ℕ) :
    ∑ x ∈ range (2*(n+1)), feeCharge K n x = 0 := by
  have t := read_root (N:=n+1) (B:=feeCut K n) (fun _ q => fee_off (by omega) _)
  rw [← sub_eq_zero,← sum_sub_distrib] at t
  rw [← neg_zero,← t,← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [cost_eq,paid,feeCharge]
  ring

lemma fee_difference (K n x : ℕ) : 0 ≤ traceCost x - feeCharge K n x := by
  rw [cost_eq,paid,feeCharge,sub_nonneg]
  exact mul_le_mul_of_nonneg_right (by linarith only [fee_high K n x]) (root_nonneg _)

lemma finite_fee_bound (a : K ≤ n) :
    ∑ x ∈ range (K+1), factor x * feeCut K n (T x) * rootValue x ≤ highLoss K := by
  have v := sum_le_sum_of_subset_of_nonneg (f:=fun x => traceCost x-feeCharge K n x)
    (range_mono (by omega : K+1 ≤ 2*(n+1))) (fun x _ _ => fee_difference ..)
  rw [sum_sub_distrib,sum_sub_distrib,fee_balance,sub_zero] at v
  have g := v.trans (trace_cost_sum.sum_le_tsum _ (fun x _ => cost_nonneg _))
  have e : ∑ x ∈ range (K+1), feeCharge K n x =
      -(∑ x ∈ range (K+1), factor x * feeCut K n (T x) * rootValue x) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x w => ?_
    have h := Nat.le_of_lt_succ (mem_range.mp w)
    rw [feeCharge,fee_low h,zero_sub,neg_mul]
  rw [e] at g
  rw [highLoss]
  linarith only [g]

variable {g : ℕ → ℝ}

theorem extra_fee_bound (p : Toll g) (K : ℕ) :
    ∑ x ∈ range (K+1), factor x * extraToll K g (T x) * rootValue x ≤ highLoss K := by
  let d (m x : ℕ) := extraToll K g (T x) - (discount (T x) m - kept (T x))
  have h (m : ℕ) :
      ∑ x ∈ range (K+1), factor x * d m x * rootValue x ≤ highLoss K := by
    obtain ⟨n,l,u⟩ := ((eventually_ge_atTop K).and
      ((eventually_all_finset (range (K+1))).mpr (fun x _ =>
        fee_fills p K (T x) (duration (T x) m)))).exists
    refine le_trans (sum_le_sum fun x w => ?_) (finite_fee_bound l)
    have t := u x w
    rw [return_product] at t
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (factor_pos x).le)
      (root_nonneg _)
  have z : Tendsto (fun m => ∑ x ∈ range (K+1), factor x * d m x * rootValue x)
      atTop (𝓝 (∑ x ∈ range (K+1), factor x * extraToll K g (T x) * rootValue x)) := by
    refine tendsto_finsetSum _ fun x _ => ?_
    have t := ((to_kept (T x)).sub_const (kept (T x))).const_sub (extraToll K g (T x))
    rw [sub_self,sub_zero] at t
    exact (t.const_mul _).mul_const _
  exact le_of_tendsto' z h

end CollatzConjecture.Ceiling.LifetimeProductLaw

namespace CollatzConjecture.Ceiling.LifetimeProductLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting
open scoped Classical

variable {N H R K x y u v z i j t L M n m s r : ℕ}

/-!
## A single error bar for every bounded toll

Truncating the support misses some tolls above K. Restarting
can add some of them back at the last low source. Both errors
have the same upper bound and they have opposite signs.
-/

noncomputable def tollCharge (g : ℕ → ℝ) (x : ℕ) :=
  (g x - factor x*g (T x))*rootValue x

variable {g : ℕ → ℝ}

lemma toll_price (p : Toll g) (x : ℕ) :
    0 ≤ tollCharge g x ∧ tollCharge g x ≤ traceCost x := by
  rw [tollCharge,cost_eq,paid]
  exact ⟨mul_nonneg (p.2 _).1 (root_nonneg _),
    mul_le_mul_of_nonneg_right (p.2 _).2 (root_nonneg _)⟩

lemma toll_charge_sum (p : Toll g) : Summable (tollCharge g) :=
  Summable.of_nonneg_of_le (fun _ => (toll_price p _).1) (fun _ => (toll_price p _).2)
    trace_cost_sum

lemma toll_restart (g : ℕ → ℝ) (K : ℕ) :
    lowCharge K (restartTest K g) = lowCharge K g +
      ∑ x ∈ range (K+1), factor x * extraToll K g (T x) * rootValue x := by
  rw [lowCharge,lowCharge,← sum_add_distrib]
  refine sum_congr rfl fun x w => ?_
  rw [restart_low (Nat.le_of_lt_succ (mem_range.mp w)),extraToll]
  ring

theorem toll_error (p : Toll g) (K : ℕ) :
    |lowCharge K (restartTest K g) - ∑' x, tollCharge g x| ≤ highLoss K := by
  have a := (toll_charge_sum p).sum_le_tsum (range (K+1)) (fun x _ => (toll_price p _).1)
  have b := (trace_cost_sum.sub (toll_charge_sum p)).sum_le_tsum (range (K+1))
    (fun x _ => sub_nonneg.mpr (toll_price p _).2)
  rw [sum_sub_distrib,trace_cost_sum.tsum_sub (toll_charge_sum p)] at b
  have z : 0 ≤ ∑ x ∈ range (K+1), factor x * extraToll K g (T x) * rootValue x :=
    sum_nonneg fun x _ => mul_nonneg (mul_nonneg (factor_pos _).le
      (extra_bounds p K _).1) (root_nonneg _)
  have u := extra_fee_bound p K
  rw [toll_restart,abs_le]
  change lowCharge K g ≤ _ at a
  change _ - lowCharge K g ≤ _ at b
  unfold highLoss at u ⊢
  constructor <;> linarith only [a,b,z,u]

end CollatzConjecture.Ceiling.LifetimeProductLaw

namespace CollatzConjecture.Ceiling.LifetimeProductLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting
open scoped Classical

variable {N H R K x y u v z i j t L M n m s r : ℕ}

/-!
## A uniform estimate for the discarded initial toll

The ordinary low clock gives a fast entry on most of the
starting interval. Before this entry the fee per step is at
most the reciprocal of the enlarged cutoff plus one.
-/

variable {g : ℕ → ℝ} {Y C : ℕ} {ε : ℝ}

lemma extra_clock (p : Toll g) (w : T^[t] x ≤ R) :
    extraToll R g x ≤ (t:ℝ)/(R+1) := by
  induction t generalizing x with
  | zero =>
    rw [extra_low (show x ≤ R from w),Nat.cast_zero,zero_div]
  | succ t ih =>
    by_cases v : x ≤ R
    · rw [extra_low v]
      positivity
    rw [Function.iterate_succ_apply] at w
    have d := not_le.mp v
    have h := (mul_le_of_le_one_left (extra_bounds p R (T x)).1 (factor_le x)).trans (ih w)
    rw [Nat.cast_succ,add_div,add_comm]
    exact (extra_high p d).2.trans (add_le_add (factor_fee d) h)

lemma toll_sample_error (p : Toll g) (a : Y ≤ R)
    (d : 0 < N) (f : ((behind Y N C).card:ℝ) ≤ ε*N) :
    |initialMean N g - initialMean N (restartTest R g)| ≤
      ((11*Nat.log 2 N+C:ℕ):ℝ)/(R+1) + ε := by
  let t := 11*Nat.log 2 N+C
  let c := (t:ℝ)/(R+1)
  have hc : 0 ≤ c := by unfold c;positivity
  have v (x : ℕ) : g x-restartTest R g x ≤ c + flag (¬Timely Y t x) := by
    by_cases q : Timely Y t x
    · obtain ⟨i,u,r⟩ := short_when_timely q a
      rw [flag_no (not_not.mpr q),add_zero]
      exact (extra_clock p r).trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr u) (by positivity))
    rw [flag_yes q]
    exact ((extra_bounds p R x).2.trans
      (sub_le_self _ (kept_range x).1)).trans (le_add_of_nonneg_left hc)
  have z : total N (fun x => ¬Timely Y t x) = ((behind Y N C).card:ℝ) := by
    rw [total_card]
    congr 2
    ext x
    simp [behind,t]
  have ez (x : ℕ) : 0 ≤ g x-restartTest R g x := (extra_bounds p R x).1
  change |_ - _| ≤ c + ε
  rw [initialMean,initialMean,← sub_div,← sum_sub_distrib,
    abs_of_nonneg (div_nonneg (sum_nonneg (fun x _ => ez x))
      (Nat.cast_nonneg _)),div_le_iff₀ (by positivity)]
  refine le_trans (sum_le_sum (s:=Icc 1 N) fun x _ => v x) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  change N*c + total N (fun x => ¬Timely Y t x) ≤ _
  rw [z]
  linarith only [f]

end CollatzConjecture.Ceiling.LifetimeProductLaw

namespace CollatzConjecture.Ceiling.LifetimeProductLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting
open scoped Classical

variable {N H R K x y u v z i j t L M n m s r : ℕ}

/-!
## A sample law uniform over all tolls, with no orbit hypothesis

For any payoff dominated by the total fee and any running
cost between zero and the local fee, the limiting price is
the pairing of the running cost with the integer trace.
-/

theorem uniform_toll_law (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ g, Toll g →
      |scale*initialMean N g - ∑' x, tollCharge g x| < ε := by
  let δ := ε/(6*scale)
  have s := scale_pos
  have t : 0 < δ := by unfold δ;positivity
  obtain ⟨Y,C,a⟩ := low_clock δ t
  obtain ⟨L,u⟩ := initial_uniform (ε/3) (by positivity)
  obtain ⟨B,b⟩ := eventually_atTop.mp (highLoss_limit.eventually
    (gt_mem_nhds (show 0 < ε/3 by positivity)))
  obtain ⟨M,m⟩ := cut_size L Y C t
  filter_upwards [eventually_ge_atTop (M*(B+1))] with N h
  intro g p
  obtain ⟨R,d,l,r,w,z⟩ := m B N h
  have j := mul_le_mul_of_nonneg_left (toll_sample_error p r d (a N)) s.le
  rw [← abs_of_pos s,← abs_mul,mul_sub,abs_of_pos s] at j
  have f := mul_le_mul_of_nonneg_left (add_le_add_left z δ) s.le
  have q : scale * (δ+δ) = ε/3 := by unfold δ;field_simp;ring
  have v := le_trans (abs_sub_le (scale*initialMean N g)
    (scale*initialMean N (restartTest R g)) (∑' x, tollCharge g x))
    (add_le_add j (abs_sub_le _ (lowCharge R (restartTest R g)) _))
  linarith only [v,f,q,u R N w _ (p.restart R),(toll_error p R).trans_lt (b R l)]

theorem whole_toll_law {g : ℕ → ℝ} (p : Toll g) :
    Tendsto (fun N => scale * initialMean N g) atTop (𝓝 (∑' x, tollCharge g x)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [uniform_toll_law _ e] with N h
  rw [Real.dist_eq]
  exact h g p

lemma lifetime_charge (x : ℕ) : tollCharge lifetime x = traceCost x := by
  rw [tollCharge,lifetime,lifetime,kept_step x,cost_eq,paid]
  ring

theorem lifetime_law :
    Tendsto (fun N => scale*initialMean N lifetime) atTop (𝓝 (scale-netLimit)) := by
  have v := whole_toll_law lifetime_toll
  rw [funext lifetime_charge,eq_sub_of_add_eq trace_total] at v
  exact v

theorem retained_law :
    Tendsto (fun N => scale*initialMean N kept) atTop (𝓝 netLimit) := by
  have t := lifetime_law.const_sub scale
  rw [sub_sub_cancel] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N h
  rw [initialMean,initialMean]
  simp only [lifetime,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
    mul_one,sub_div,div_self (by positivity : (N:ℝ) ≠ 0)]
  ring

end CollatzConjecture.Ceiling.LifetimeProductLaw

namespace CollatzConjecture.Ceiling.LifetimeProductLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting
open scoped Classical

variable {N H R K x y u v z i j t L M n m s r : ℕ}

/-!
## Discounted occupation of arbitrary sets of states

At date t the incoming product pays out a share 1−β.
The state label F chooses any fraction of the payment.
The unused share of the initial unit may be positive.
-/

noncomputable def feeAt (F : ℕ → ℝ) (x i : ℕ) :=
  pathWeight x i * (1-factor (T^[i] x)) * F (T^[i] x)

noncomputable def fees (F : ℕ → ℝ) (x : ℕ) :=
  ∑' i, feeAt F x i

variable {F : ℕ → ℝ} (a : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
include a

lemma fee_at_price (x i : ℕ) :
    0 ≤ feeAt F x i ∧ feeAt F x i ≤ pathWeight x i - pathWeight x (i+1) := by
  have g := mul_nonneg (path_range x i).1.le (sub_nonneg.mpr (factor_le (T^[i] x)))
  rw [feeAt,path_end]
  exact ⟨mul_nonneg g (a _).1,(mul_le_of_le_one_right g (a _).2).trans_eq (by ring)⟩

lemma fee_at_bound (x n : ℕ) : ∑ i ∈ range n, feeAt F x i ≤ 1-kept x := by
  refine (sum_le_sum fun i _ => (fee_at_price a x i).2).trans ?_
  rw [sum_range_sub' (pathWeight x),pathWeight]
  exact sub_le_sub_left (retained_product ..) _

lemma fee_at_sum (x : ℕ) : Summable (feeAt F x) :=
  summable_of_sum_le (fun i => (fee_at_price a x i).1) fun s =>
    (sum_le_sum_of_subset_of_nonneg (fun _ h => mem_range.mpr
      (Nat.lt_succ_of_le (le_sup (f:=id) h))) (fun _ _ _ => (fee_at_price a x _).1)).trans
        (fee_at_bound a x (s.sup id+1))

lemma fees_step (x : ℕ) :
    fees F x = (1-factor x)*F x + factor x * fees F (T x) := by
  rw [fees,fees,(fee_at_sum a x).tsum_eq_zero_add,← tsum_mul_left]
  refine congrArg₂ (· + ·) ?_ (tsum_congr fun i => ?_)
  · simp [feeAt,pathWeight]
  rw [feeAt,feeAt,Function.iterate_succ_apply,pathWeight]
  ring

theorem fees_toll : Toll (fees F) := by
  refine ⟨fun x => ⟨tsum_nonneg (fun i => (fee_at_price a x i).1),
    le_of_tendsto' (fee_at_sum a x).hasSum.tendsto_sum_nat (fee_at_bound a x)⟩,fun x => ?_⟩
  rw [fees_step a x,add_sub_cancel_right]
  exact ⟨mul_nonneg (sub_nonneg.mpr (factor_le _)) (a _).1,
    mul_le_of_le_one_right (sub_nonneg.mpr (factor_le _)) (a _).2⟩

lemma fees_charge (x : ℕ) : tollCharge (fees F) x = F x*traceCost x := by
  rw [tollCharge,fees_step a,add_sub_cancel_right,cost_eq,paid]
  ring

omit a in
theorem uniform_fee_trace (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ F : ℕ → ℝ, (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
      |scale*initialMean N (fees F) - ∑' x, F x * traceCost x| < ε := by
  filter_upwards [uniform_toll_law _ e] with N h
  intro F v
  have w := h _ (fees_toll v)
  rwa [funext (fees_charge v)] at w

end CollatzConjecture.Ceiling.LifetimeProductLaw

namespace CollatzConjecture.Ceiling.LifetimeProductLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting
open scoped Classical

variable {N H R K x y u v z i j t L M n m s r : ℕ}

def verdictTime (K : ℕ) := 12 * Nat.log 2 K

end CollatzConjecture.Ceiling.LifetimeProductLaw

namespace CollatzConjecture.Ceiling.LifetimeProductLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting
open scoped Classical

variable {N H R K x y u v z i j t L M n m s r : ℕ}

lemma fast_product {ε : ℝ} (e : 0 < ε) (Y : ℕ) : ∃ B, ∀ m t, m+B ≤ t → ∀ x,
    Timely Y m x → pathWeight x t - kept x < ε := by
  obtain ⟨B,h⟩ := eventually_atTop.mp ((eventually_all_finset (range (Y+1))).mpr
    (fun y _ => ((path_limit y).sub_const (kept y)).eventually
      (gt_mem_nhds (show kept y - kept y < ε by simpa using e))))
  refine ⟨B,fun m t l x v => ?_⟩
  obtain ⟨i,u,q⟩ := short_when_timely v le_rfl
  have b := h (t-i) (by omega) _ (mem_range.mpr (Nat.lt_succ_of_le q))
  rw [← Nat.add_sub_of_le (by omega : i ≤ t),path_later,retained_later x i,← mul_sub]
  exact lt_of_le_of_lt (mul_le_of_le_one_left
    (sub_nonneg.mpr (retained_product ..)) (path_range ..).2) b

lemma product_error {Y C B : ℕ} {ε : ℝ} (e : 0 < ε)
    (v : ∀ m t, m+B ≤ t → ∀ x, Timely Y m x → pathWeight x t - kept x < ε)
    (l : C+B ≤ Nat.log 2 N) (d : 0 < N) (c : ((behind Y N C).card:ℝ) ≤ ε*N) :
    initialMean N (fun x => pathWeight x (verdictTime N)) - initialMean N kept ≤ ε+ε := by
  let m := 11*Nat.log 2 N+C
  have w (x : ℕ) : pathWeight x (verdictTime N)-kept x ≤ ε + flag (¬Timely Y m x) := by
    by_cases q : Timely Y m x
    · rw [flag_no (not_not.mpr q),add_zero]
      exact (v m _ (by unfold m verdictTime;omega) x q).le
    rw [flag_yes q]
    exact ((sub_le_self _ (kept_range _).1).trans (path_range ..).2).trans
      (le_add_of_nonneg_left e.le)
  have z : total N (fun x => ¬Timely Y m x) = ((behind Y N C).card:ℝ) := by
    rw [total_card]
    congr 2
    ext x
    simp [behind,m]
  rw [initialMean,initialMean,← sub_div,← sum_sub_distrib,div_le_iff₀ (by positivity)]
  refine le_trans (sum_le_sum (s:=Icc 1 N) fun x _ => w x) ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  change N*ε + total N (fun x => ¬Timely Y m x) ≤ _
  rw [z]
  linarith only [c]

end CollatzConjecture.Ceiling.LifetimeProductLaw

namespace CollatzConjecture.Ceiling.LifetimeProductLaw
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformFirstWeight RayAccounting
open scoped Classical

variable {N H R K x y u v z i j t L M n m s r : ℕ}

/-!
## A common deadline for all the fees and the unused share

Even a different stopping time for every initial point is
allowed. It only needs to be at least twelve times the
integer binary logarithm of the sample size.
-/

theorem clock_unspent (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ N in atTop, initialMean N (fun x => pathWeight x (verdictTime N)) -
      initialMean N kept < ε := by
  obtain ⟨Y,C,a⟩ := low_clock (ε/3) (by positivity)
  obtain ⟨B,h⟩ := fast_product (show 0 < ε/3 by positivity) Y
  filter_upwards [log_eventually (C+B),eventually_gt_atTop 0] with N l d
  exact lt_of_le_of_lt (product_error (by positivity) h l d (a N)) (by linarith)

lemma mean_order {f g : ℕ → ℝ} (h : ∀ x, f x ≤ g x) (N : ℕ) :
    initialMean N f ≤ initialMean N g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (Nat.cast_nonneg _)

theorem product_law {τ : ℕ → ℕ → ℕ} (a : ∀ᶠ N in atTop, ∀ x, verdictTime N ≤ τ N x) :
    Tendsto (fun N => scale * initialMean N (fun x => pathWeight x (τ N x)))
      atTop (𝓝 netLimit) := by
  have v : Tendsto (fun N => initialMean N (fun x => pathWeight x (τ N x)) -
      initialMean N kept) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [clock_unspent _ e,a] with N b l
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr (mean_order
      (fun x => retained_product x (τ N x)) N))]
    exact lt_of_le_of_lt (sub_le_sub_right
      (mean_order (fun x => path_anti x (l x)) N) _) b
  have t := (v.const_mul scale).add retained_law
  rw [mul_zero,zero_add] at t
  exact t.congr fun N => by rw [mul_sub,sub_add_cancel]

noncomputable def forwardScalar (N : ℕ) :=
  scale * initialMean N (fun x => pathWeight x (verdictTime N))

theorem forward_scalar : Tendsto forwardScalar atTop (𝓝 netLimit) :=
  product_law (τ:=fun N _ => verdictTime N) (Eventually.of_forall fun _ _ => le_rfl)

end CollatzConjecture.Ceiling.LifetimeProductLaw
