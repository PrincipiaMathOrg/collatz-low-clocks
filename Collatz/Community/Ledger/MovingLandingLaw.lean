import Collatz.Community.Ledger.UniformOddTargetLimits

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations of jtsonis's
InvariantDensity and our UniformOddTargetLimits are identified below.
-/

/-!
# Sharp sample size threshold for the first odd landing

Use starts 1 through N. For each r and a, w r a denotes the limiting
unconditional fraction whose first odd visit to [1,r] is at a.

* has_cell_law: these row limits exist.
* landing_distance_iff: for N tending to infinity, the sum of absolute
  errors over a ≤ r tends to zero exactly when r/N tends to zero.
  Both r and N may vary arbitrarily with the row.
* blank_limit_iff, uniform_with_blank: the same holds including the
  missing label. One separation factor works for every cutoff.
* odd_distance_iff: the same condition works for the first N positive
  odd starts, normalizing by N.
* moving_average: the general result for changing functions in [0,1],
  invariant under doubling everywhere and shortcut steps above r.
* late_event: for events only shortcut invariance above r is needed.
* entry_B: formula (B) of Anton Shakov's n-aaa1584b19, for the first
  shortcut entry at or below r, including even entries and misses.
  entry_iff, inner_lower: the sharp converse and a finite obstruction.
* uniform_interval: uniform also over intervals (b,b+n] with b ≤ C n.

The last two statements concern the full initial or interval sample.
No estimate on the selected Hart candidates in (A) is claimed.

Only finite-exception invariance, the fixed-shift theorem and the
community density estimates enter. No quantitative pair rate and
no termination assumption are needed.
-/

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {N H R K x y u v z a b i j t : ℕ} {d : ℝ} {w : ℕ → ℕ → ℝ} {P : ℕ → Prop}

noncomputable def flag (P : Prop) : ℝ := if P then 1 else 0

lemma flag_yes {P : Prop} (p : P) : flag P = 1 := ite_eq_left p
lemma flag_no {P : Prop} (p : ¬ P) : flag P = 0 := ite_eq_right p
lemma flag_bounds (P : Prop) : 0 ≤ flag P ∧ flag P ≤ 1 :=
  ⟨ite_nonneg zero_le_one le_rfl,ite_le_one le_rfl zero_le_one⟩

noncomputable def total (N : ℕ) (P : ℕ → Prop) : ℝ := ∑ x ∈ Icc 1 N, flag (P x)

lemma total_norm (N : ℕ) (P : ℕ → Prop) : total N P / N = positiveStartsFraction P N := by
  have d : Icc 1 N = Ico 1 (N+1) := by
    ext x
    simp only [mem_Icc,mem_Ico]
    omega
  rw [total,d,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [flag,sum_boole,positiveStartsFraction,add_comm 1]

lemma total_card (N : ℕ) (P : ℕ → Prop) :
    total N P = ((Icc 1 N).filter P).card := by simp only [total,flag,sum_boole]

lemma total_supported (N K : ℕ) (P : ℕ → Prop) (s : ∀ x, P x → x ≤ K) :
    total N P ≤ K := by
  rw [total_card,Nat.cast_le]
  refine le_trans (b:=(Icc 1 K).card) (card_le_card ?_) (by simp)
  exact fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hx).1).1,s x (mem_filter.mp hx).2⟩

def Land (R a x : ℕ) : Prop := firstOddLanding R x = some a

noncomputable def cell (R N a : ℕ) := positiveStartsFraction (Land R a) N

def CellLaw (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ R a, Tendsto (fun N => cell R N a) atTop (𝓝 (w R a))

theorem has_cell_law : ∃ w, CellLaw w := by
  have h (R a : ℕ) := odd_limit (P:=fun x => firstOddLanding R x = some a)
    cell_double R (fun _ hx => cell_late hx)
  choose d u _ using h
  exact ⟨d,u⟩

theorem Land.unique (p : Land R a x) (q : Land R b x) : a = b :=
  Option.some.inj (Eq.trans (Eq.symm p) q)

lemma landed_now (h : x ≤ R) (o : Odd x) : Land R x x :=
  cell_iff.mpr ⟨0,rfl,h,o,fun _ l => (Nat.not_lt_zero _ l).elim⟩

lemma no_odd_ancestor (ox : Odd x) (q : 3 ∣ a) (f : reachesTarget a x) : x = a := by
  obtain ⟨i,rfl⟩ := f
  have back (u : ℕ) (p : 3 ∣ collatzStep u) : 3 ∣ u ∧ Even u := by
    simp only [collatzStep,Nat.even_iff] at *
    split at p <;> omega
  have all : ∀ i : ℕ, 3 ∣ collatzStep^[i] x → i = 0 := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      intro t
      obtain ⟨g,h⟩ := back _ t
      rw [ih g,Function.iterate_zero_apply] at h
      exact (Nat.not_even_iff_odd.mpr ox h).elim
  rw [all i q,Function.iterate_zero_apply]

lemma off_unit (c : CellLaw w) (d : 3 ∣ a) (R : ℕ) : w R a = 0 := by
  obtain ⟨t,h,g⟩ := odd_limit (P:=Land R a) cell_double R (fun _ l => cell_late l)
  have e : w R a = t := tendsto_nhds_unique (c R a) h
  have f : Tendsto (fun N : ℕ => (a:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have u : t/2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto g f ?_
    filter_upwards with N
    rw [← total_norm]
    refine div_le_div_of_nonneg_right (total_supported N a _ ?_) (by positivity)
    exact fun _ p => (no_odd_ancestor p.1 d (firstOddLanding_some_spec p.2).2.2).le
  have l : 0 ≤ t := by
    refine ge_of_tendsto h ?_
    filter_upwards with N
    unfold positiveStartsFraction
    positivity
  linarith

def Tagged (K : ℕ) (S : Finset ℕ) (x : ℕ) := ∃ i ∈ S, Land K i x

lemma tagged_step (S : Finset ℕ) (l : K < x) : Tagged K S (T x) ↔ Tagged K S x :=
  exists_congr fun _ => and_congr Iff.rfl (cell_late l)

lemma tagged_sum (K : ℕ) (S : Finset ℕ) (x : ℕ) :
    flag (Tagged K S x) = ∑ i ∈ S, flag (Land K i x) := by
  by_cases a : Tagged K S x
  · rw [flag_yes a]
    obtain ⟨i,m,p⟩ := a
    rw [sum_eq_single_of_mem i m,flag_yes p]
    exact fun j _ h => flag_no fun r => h (r.unique p)
  rw [flag_no a]
  exact (sum_eq_zero fun i m => flag_no fun p => a ⟨i,m,p⟩).symm

lemma tagged_limit (p : CellLaw w) (K : ℕ) (S : Finset ℕ) :
    Tendsto (positiveStartsFraction (Tagged K S)) atTop (𝓝 (∑ i ∈ S, w K i)) := by
  refine (tendsto_finsetSum (f:=fun i n => cell K n i) S fun i _ => p K i).congr fun N => ?_
  rw [← total_norm,total,sum_congr rfl (fun x _ => tagged_sum K S x),sum_comm,sum_div]
  exact sum_congr rfl fun i _ => (total_norm N (Land K i)).symm

lemma two_regions (f : ℕ → ℝ) (S : Finset ℕ) :
    ∃ U V : Finset ℕ, U ⊆ S ∧ V ⊆ S ∧
      ∑ z ∈ S, |f z| = (∑ z ∈ U, f z) - ∑ z ∈ V, f z := by
  let P := fun z => 0 ≤ f z
  refine ⟨S.filter P,S.filter (fun z => ¬P z),filter_subset ..,filter_subset ..,?_⟩
  rw [← sum_filter_add_sum_filter_not S P,sub_eq_add_neg,← sum_neg_distrib]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun _ m => abs_of_nonneg (mem_filter.mp m).2)
    (sum_congr rfl fun _ m => abs_of_neg (not_le.mp (mem_filter.mp m).2))

/-!
## Recover the numerical normalization in the community flux proof

Here h is 3^n times the probability on *all* residues. The resulting
normalization is log(4/3)/2. Compare the unit normalization in
Anton Shakov, n-11bdcbd5b3, section 2.
-/

noncomputable def scale : ℝ := Real.log (4/3) / 2

lemma scale_pos : 0 < scale := half_pos (Real.log_pos (by norm_num))

lemma harmonic_head (l : 0 < N) :
    ∑ j ∈ range N, 1 / (j:ℝ) = (harmonic (N-1) : ℝ) := by
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ N from l),sum_range_one,Nat.cast_zero,
    div_zero,zero_add,harmonic_eq_sum_Icc]
  have h : Ico 1 N = Icc 1 (N-1) := by
    ext x;rw [mem_Ico,mem_Icc];omega
  simp only [h,one_div,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

lemma harmonic_offset (l : 0 < a) :
    Tendsto (fun n : ℕ => (∑ j ∈ range (a*n), 1 / (j:ℝ)) - Real.log n)
      atTop (𝓝 (Real.eulerMascheroniConstant + Real.log a)) := by
  have t := (Real.tendsto_harmonic_sub_log_add_one.comp
    ((tendsto_sub_atTop_nat 1).comp (tendsto_mul_nat l))).add_const (Real.log a)
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  have q := Nat.mul_pos l p
  have e : ((a*n-1:ℕ):ℝ)+1 = (a:ℝ)*n := by exact_mod_cast Nat.sub_add_cancel q
  simp only [Function.comp_apply,harmonic_head q,e,Real.log_mul
    (by positivity : (a:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
  ring

lemma harmonic_window {b : ℕ} (l : 1 ≤ a) (r : a ≤ b) :
    Tendsto (fun n => ∑ j ∈ Ico (a*n) (b*n), 1 / (j:ℝ)) atTop
      (𝓝 (Real.log b - Real.log a)) := by
  have t := (harmonic_offset (l.trans r)).sub (harmonic_offset l)
  rw [add_sub_add_left_eq_sub] at t
  refine t.congr fun n => ?_
  rw [sub_sub_sub_cancel_right,sum_Ico_eq_sub _ (Nat.mul_le_mul_right n r)]

lemma abs_window {f : ℕ → ℝ} {d : ℝ} {b : ℕ} (h : Tendsto (Av f) atTop (𝓝 d))
    (l : 1 ≤ a) (r : a ≤ b) (u : b ≤ 6) :
    Tendsto (fun n => ∑ j ∈ Ico (a*n) (b*n), f j / j) atTop
      (𝓝 (d*(Real.log b - Real.log a))) := by
  have e : Tendsto (fun n => (∑ j ∈ Ico (a*n) (b*n), f j / j) -
      d * ∑ j ∈ Ico (a*n) (b*n), 1 / (j:ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨A,p⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h (ε/9) (by positivity))
    filter_upwards [eventually_ge_atTop A,eventually_gt_atTop 0] with n m g
    rw [Real.dist_eq,sub_zero]
    refine lt_of_le_of_lt (InvariantDensity.abel d (ε/9) n (a*n) (b*n) g
      (Nat.le_mul_of_pos_left _ l) (Nat.mul_le_mul_right _ r) (Nat.mul_le_mul_right _ u)
        (fun i j _ => ?_)) (by linarith)
    exact (Real.dist_eq ..).symm.trans_le (p i (m.trans j)).le
  simpa only [sub_add_cancel,zero_add] using e.add ((harmonic_window l r).const_mul d)

lemma weighted_window {f : ℕ → ℝ} {d : ℝ} {b e : ℕ}
    (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) (e2 : ∀ x, f (2*x) = f x)
    (hd : ∀ u, Tendsto (dis f u) atTop (𝓝 0)) (h : Tendsto (Av f) atTop (𝓝 d))
    (l : 1 ≤ a) (r : a ≤ b) (u : b ≤ 6) (i : e ≤ 1) :
    Tendsto (fun n => ∑ j ∈ Ico (a*n) (b*n), f (2*j+e) * TaoDensity.H (2*j+e))
      atTop (𝓝 (1/2 * (d*(Real.log b-Real.log a)))) := by
  have s := (InvariantDensity.window f0 f1 e2 hd l r u i).add ((abs_window h l r u).const_mul ((1:ℝ)/2))
  rw [zero_add] at s
  exact s.congr (fun _ => sub_add_cancel ..)

/-- Incoming weight less present weight, in the shortcut graph. -/
noncomputable def supply (x : ℕ) : ℝ := -D x

lemma supply_bound (x : ℕ) : ‖supply x‖ ≤ E x := by
  rw [supply,norm_neg,Real.norm_eq_abs]
  exact abs_D_le x

theorem supply_summable : Summable supply := Summable.of_norm_bounded E_summable supply_bound

lemma label_summable {f : ℕ → ℝ} (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) :
    Summable fun x => f x * supply x := by
  apply Summable.of_norm_bounded E_summable
  intro x
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (f0 _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (f1 _)).trans (supply_bound _)

lemma flux_constant (d : ℝ) :
    1/2*(d*(Real.log (3:ℕ) - Real.log (2:ℕ))) -
    1/2*(d*(Real.log (6:ℕ) - Real.log (3:ℕ))) = -(scale*d) := by
  push_cast
  rw [scale,Real.log_div (by norm_num) (by norm_num),
    show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num),
    show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  ring

/-- This records the actual constant and both boundary terms in the
finite-defect density calculation of UniformOddTargetLimits. -/
theorem flux_law {f : ℕ → ℝ} {d : ℝ}
    (f0 : ∀ x, 0 ≤ f x) (f1 : ∀ x, f x ≤ 1) (e2 : ∀ x, f (2*x) = f x)
    (late : ∀ x > R, f (T x) = f x) (h : Tendsto (Av f) atTop (𝓝 d)) :
    (∑' x, f x * supply x) - ∑ s ∈ range R, correction f s = scale*d := by
  have hd := late_shift f0 f1 R late
  have l := weighted_window f0 f1 e2 hd h (a:=2) (b:=3) (e:=1)
    (by decide) (by decide) (by decide) (by decide)
  have r := weighted_window f0 f1 e2 hd h (a:=3) (b:=6) (e:=0)
    (by decide) (by decide) (by decide) (by decide)
  have g := (l.sub r).neg
  rw [flux_constant,neg_neg] at g
  have c : ∀ s ≥ R, correction f s = 0 := by
    intro s u
    have := T_odd (odd_two_mul_add_one s)
    rw [correction,diff3,← late (2*s+1) (by omega),show T (2*s+1) = 3*s+2 by omega,
      sub_self,zero_mul]
  have z := (((label_summable f0 f1).hasSum.tendsto_sum_nat).comp
    (tendsto_mul_nat (c:=6) (by decide))).sub_const (∑ s ∈ range R, correction f s)
  refine tendsto_nhds_unique (z.congr' ?_) g
  filter_upwards [eventually_ge_atTop R] with n p
  simp only [Function.comp_apply,add_zero,supply,mul_neg,sum_neg_distrib]
  rw [← finite_defect c (by omega : R ≤ 2*n),← amended_flux f e2 n]
  ring

lemma flag_mean (e : ∀ x, P (2*x) ↔ P x) (r : ∀ x > R, P (T x) ↔ P x)
    (t : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) :
    Tendsto (Av (fun x => flag (P x))) atTop (𝓝 d) := by
  obtain ⟨v,q⟩ := eventual_mean (f:=fun x => flag (P x))
    (fun x => (flag_bounds _).1) (fun x => (flag_bounds _).2)
    (fun x => if_congr (e x) rfl rfl) R (fun x h => if_congr (r x h) rfl rfl)
  have a := scaled_sum q 1 (by decide)
  simp only [Nat.div_one,Nat.cast_one,div_one,mul_one] at a
  have c : Tendsto (fun n : ℕ => flag (P 0) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have g := a.sub c
  rw [sub_zero] at g
  have h : v = d := by
    refine tendsto_nhds_unique (g.congr ?_) t
    intro n
    rw [← sub_div,sum_range_succ',add_sub_cancel_right]
    unfold positiveStartsFraction flag
    rw [sum_boole]
  exact h ▸ q

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## A sample size large compared with a moving threshold

All limits compare quantities on the same row. The threshold
and the entire labelling rule are allowed to change with the row.
-/

def Wide (R M : ℕ → ℕ) := ∀ a : ℕ, ∀ᶠ i in atTop, a * (R i + 1) ≤ M i

structure Rows (R : ℕ → ℕ) (f : ℕ → ℕ → ℝ) : Prop where
  low : ∀ i x, 0 ≤ f i x
  high : ∀ i x, f i x ≤ 1
  twice : ∀ i x, f i (2*x) = f i x
  step : ∀ i x, R i < x → f i (T x) = f i x

lemma Wide.large (w : Wide R M) : Tendsto M atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [w a] with i h
  exact (Nat.le_mul_of_pos_right _ (by omega : 0 < R i+1)).trans h

lemma Wide.positive (w : Wide R M) : ∀ᶠ i in atTop, 0 < M i :=
  w.large.eventually (eventually_gt_atTop 0)

lemma Wide.dominate (w : Wide R M) (h : ∀ᶠ i in atTop, M i ≤ Q i) : Wide R Q := by
  intro a
  filter_upwards [w a,h] with i t u
  exact t.trans u

lemma Wide.mul (w : Wide R M) (h : 0 < c) : Wide R (fun i => c*M i) :=
  w.dominate (Eventually.of_forall fun _ => Nat.le_mul_of_pos_left _ h)

lemma Wide.div (w : Wide R M) (h : 0 < d) : Wide R (fun i => M i/d) := by
  intro a
  filter_upwards [w (a*d)] with i q
  exact (Nat.le_div_iff_mul_le h).mpr (by rwa [Nat.mul_right_comm] at q)

lemma Wide.small (w : Wide R M) :
    Tendsto (fun i => ((R i:ℝ)+1)/(M i:ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨a,r⟩ := exists_nat_gt (1/ε)
  have f : (1:ℝ) < ε*a := by rw [mul_comm];exact (div_lt_iff₀ he).mp r
  filter_upwards [w a,w.positive] with i h g
  have t : (a:ℝ)*((R i:ℝ)+1) ≤ M i := by exact_mod_cast h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right f (by positivity : 0 < (R i:ℝ)+1),
    mul_le_mul_of_nonneg_left t he.le]

lemma wide_of_small (m : Tendsto M atTop atTop)
    (s : Tendsto (fun i => (R i:ℝ)/(M i:ℝ)) atTop (𝓝 0)) : Wide R M := by
  have r : Tendsto (fun i => (1:ℝ)/M i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp m)
  intro a
  have f := (s.add r).const_mul (a:ℝ)
  rw [zero_add,mul_zero] at f
  filter_upwards [f.eventually (gt_mem_nhds zero_lt_one),
    m.eventually (eventually_gt_atTop 0)] with i g v
  rw [← add_div,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at g
  exact_mod_cast g.le

lemma Wide.zero (w : Wide R M) : Tendsto (fun i => (R i:ℝ)/M i) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w.small
    (fun _ => by positivity) (fun _ =>
      div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## Fixed shifts with a moving label

The finite comparison is the one in UniformOddTargetLimits.late_shift.
Fix the meeting time before taking the limit in the moving threshold.
No rate for the pair chain is needed.
-/

lemma Rows.early (p : Rows R f) (i k x : ℕ) (u : 2^k * R i < x) :
    f i (shortcutStep^[k] x) = f i x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have l : x ≤ 2*T x := by
      rcases Nat.even_or_odd x with ⟨v,hv⟩|o
      · rw [hv,← two_mul,T_even]
      rw [T_odd o]
      omega
    rw [pow_succ',mul_assoc] at u
    have r : R i ≤ 2^k*R i := Nat.le_mul_of_pos_left _ (by positivity)
    rw [Function.iterate_succ_apply,ih (shortcutStep x) (show 2^k*R i < shortcutStep x from
      (show 2^k*R i < T x by omega))]
    exact p.step _ _ (by omega)

lemma Rows.shift_price (p : Rows R f) (i k u n : ℕ) :
    ∑ x ∈ range n, |f i (x+u)-f i x| ≤
      (((range n).filter fun x => ¬ MeetAt k u x).card:ℝ) + 2^k*((R i:ℝ)+1) := by
  let a := 2^k * R i+1
  have g : (((range n).filter (· < a)).card:ℝ) ≤ 2^k*((R i:ℝ)+1) := by
    have t : ((range n).filter (· < a)).card ≤ a := by
      exact (card_le_card (t:=range a) (fun _ m => mem_range.mpr (mem_filter.mp m).2)).trans
        (card_range a).le
    have d : a ≤ 2^k*(R i+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      have : 0 < (2:ℕ)^k := by positivity
      unfold a
      omega
    exact_mod_cast t.trans d
  refine le_trans ?_ (add_le_add le_rfl g)
  rw [card_filter,card_filter,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h : |f i (x+u)-f i x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [p.low i x,p.high i x,p.low i (x+u),p.high i (x+u)]
  by_cases c : x < a
  · rw [ite_eq_left c,Nat.cast_one]
    exact h.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  by_cases m : MeetAt k u x
  · have l : 2^k * R i < x := by unfold a at c;omega
    unfold MeetAt at m
    rw [← p.early i k (x+u) (by omega),← m,p.early i k x l,sub_self,abs_zero]
    positivity
  rw [ite_eq_left m,Nat.cast_one]
  exact h.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem Rows.shift (p : Rows R f) (w : Wide R M) (u : ℕ) :
    Tendsto (fun i => dis (f i) u (M i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨k,B,h⟩ := merged_by_fixed_time u _ (half_pos he)
  have a := w.small.const_mul ((2:ℝ)^k)
  rw [mul_zero] at a
  filter_upwards [w.large.eventually (eventually_ge_atTop B),w.positive,
    a.eventually (gt_mem_nhds (half_pos he))] with i l r t
  have e : (0:ℝ) < M i := by positivity
  rw [← mul_div_assoc,div_lt_iff₀ e] at t
  rw [Real.dist_eq,sub_zero,dis,abs_of_nonneg (by positivity),div_lt_iff₀ e]
  exact (p.shift_price i k u _).trans_lt
    ((add_lt_add_of_le_of_lt (h (M i) l) t).trans_eq (by ring))

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## The two exact comparisons used in the community proof

Adapted from InvariantDensity.dil_two and UniformOddTargetLimits.almost_three.
Here the finite error bounds are separated from the limiting arguments.
-/

lemma two_cost {f : ℕ → ℝ} (e2 : ∀ x, f (2*x) = f x) (n : ℕ) :
    ‖Av f (2*n) - Av f n‖ ≤ dis f 1 (2*n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Av, dis]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [dis, Av, Real.norm_eq_abs]
  push_cast
  have k : ∀ s : ℝ, s / (2 * n) - (∑ x ∈ Finset.range n, f x) / n =
      (s - 2 * ∑ x ∈ Finset.range n, f x) / (2 * n) := fun s => by field_simp
  rw [k, abs_div, abs_of_pos (show (0 : ℝ) < 2 * n by positivity)]
  gcongr
  rw [sum_two_mul, sum_two_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [show f (2 * s) + f (2 * s + 1) - 2 * f s = f (2 * s + 1) - f (2 * s) by rw [e2]; ring]
  exact le_add_of_nonneg_right (abs_nonneg _)

lemma three_cost {f : ℕ → ℝ} (e2 : ∀ x, f (2*x) = f x) (n : ℕ) :
    ‖Av f (3*n) - (∑ s ∈ range n, (f s + diff3 f s))/n‖ ≤
      2 * dis f 1 (3*n) + 2 * dis f 1 (2*n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Av, dis]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [dis, Av, Real.norm_eq_abs]
  push_cast
  have k : ∀ s : ℝ, s / (3 * n) - (∑ x ∈ Finset.range n, (f x + diff3 f x)) / n =
      (s - 3 * ∑ x ∈ Finset.range n, (f x + diff3 f x)) / (3 * n) := fun s => by field_simp
  have k' : ∀ s t : ℝ, 2 * (s / (3 * n)) + 2 * (t / (2 * n)) = (2 * s + 3 * t) / (3 * n) :=
    fun s t => by field_simp
  rw [k, k', abs_div, abs_of_pos (show (0 : ℝ) < 3 * n by positivity)]
  gcongr
  rw [sum_three_mul, sum_three_mul, sum_two_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have a1 := abs_le.mp (le_refl |f (3 * s + 1) - f (3 * s)|)
  have a2 := abs_le.mp (le_refl |f (3 * s + 2) - f (3 * s + 1)|)
  have a3 := abs_nonneg (f (3 * s + 2 + 1) - f (3 * s + 2))
  have a4 := abs_le.mp (le_refl |f (2 * s + 1) - f (2 * s)|)
  have a5 := abs_nonneg (f (2 * s + 1 + 1) - f (2 * s + 1))
  unfold diff3
  have a7 := e2 s
  rw [show 3 * s + 1 + 1 = 3 * s + 2 from rfl]
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a4.1, a4.2]

lemma Rows.diff_zero (p : Rows R f) (i x : ℕ) (g : R i ≤ x) : diff3 (f i) x = 0 := by
  have t := T_odd (odd_two_mul_add_one x)
  rw [diff3,← p.step i (2*x+1) (by omega),show T (2*x+1) = 3*x+2 by omega,sub_self]

lemma Rows.small_defect (p : Rows R f) (w : Wide R M) :
    Tendsto (fun i => (∑ x ∈ range (R i), diff3 (f i) x)/(M i:ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun i => ?_) w.zero
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (M i))]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans ?_) (by positivity)
  have h (x : ℕ) (_ : x ∈ range (R i)) : |diff3 (f i) x| ≤ 1 := by
    rw [diff3,abs_le]
    constructor <;> linarith only [p.low i (3*x+2),p.high i (3*x+2),p.low i (2*x+1),p.high i (2*x+1)]
  exact (sum_le_sum h).trans_eq (by simp)

theorem Rows.double (p : Rows R f) (w : Wide R M) :
    Tendsto (fun i => Av (f i) (2*M i) - Av (f i) (M i)) atTop (𝓝 0) :=
  squeeze_zero_norm (fun i => two_cost (p.twice i) (M i))
    (p.shift (w.mul (by decide : 0 < 2)) 1)

theorem Rows.triple (p : Rows R f) (w : Wide R M) :
    Tendsto (fun i => Av (f i) (3*M i) - Av (f i) (M i)) atTop (𝓝 0) := by
  have t := ((p.shift (w.mul (by decide : 0 < 3)) 1).const_mul 2).add
    ((p.shift (w.mul (by decide : 0 < 2)) 1).const_mul 2)
  rw [mul_zero,add_zero] at t
  have l : Tendsto (fun i => Av (f i) (3*M i) -
      (∑ s ∈ range (M i), (f i s + diff3 (f i) s))/(M i)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => three_cost (p.twice i) (M i)) t
  have g := l.add (p.small_defect w)
  rw [zero_add] at g
  refine g.congr' ?_
  filter_upwards [w 1] with i h
  rw [sum_add_distrib,finite_defect (p.diff_zero i) (by omega : R i ≤ M i),add_div]
  unfold Av
  ring

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## Simultaneous changes of scale

The irrationality input and the choice of near-unit multipliers
are those of InvariantDensity.ratio by jtsonis. A dilation now acts
on every large sample sequence with the same labelling family.
-/

def Dilation (R : ℕ → ℕ) (f : ℕ → ℕ → ℝ) (c : ℕ) : Prop :=
  0 < c ∧ ∀ {M : ℕ → ℕ}, Wide R M →
    Tendsto (fun i => Av (f i) (c*M i) - Av (f i) (M i)) atTop (𝓝 0)

lemma Dilation.mul (h : Dilation R f a) (g : Dilation R f b) : Dilation R f (a*b) := by
  refine ⟨Nat.mul_pos h.1 g.1,fun {M} w => ?_⟩
  have v := (h.2 (w.mul g.1)).add (g.2 w)
  rw [zero_add] at v
  exact v.congr fun i => by rw [sub_add_sub_cancel,Nat.mul_assoc]

lemma Dilation.pow (h : Dilation R f a) (n : ℕ) : Dilation R f (a^n) := by
  induction n with
  | zero =>
    refine ⟨by simp,fun {M} _ => ?_⟩
    simp
  | succ n ih => rw [pow_succ];exact ih.mul h

lemma choose_ratio (h2 : Dilation R f 2) (h3 : Dilation R f 3) (δ : ℝ) (hδ : 0 < δ) : ∃ c d : ℕ, Dilation R f c ∧ Dilation R f d ∧
    (d : ℝ) < c ∧ (c : ℝ) < (1 + δ) * d := by
  have dn := dense_addSubgroupClosure_pair_iff.mpr irr
  obtain ⟨z, hz, z1, z2⟩ := dn.exists_between (Real.log_pos (show 1 < 1 + δ by linarith))
  obtain ⟨m, n, e⟩ := AddSubgroup.mem_closure_pair.mp hz
  refine ⟨2 ^ m.toNat * 3 ^ n.toNat, 2 ^ (-m).toNat * 3 ^ (-n).toNat, (h2.pow _).mul (h3.pow _),
    (h2.pow _).mul (h3.pow _), ?_⟩
  have pc : (0 : ℝ) < 2 ^ m.toNat * 3 ^ n.toNat := by positivity
  have pd : (0 : ℝ) < 2 ^ (-m).toNat * 3 ^ (-n).toNat := by positivity
  have key : Real.log (2 ^ m.toNat * 3 ^ n.toNat) - Real.log (2 ^ (-m).toNat * 3 ^ (-n).toNat) = z := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, ← e, zsmul_eq_mul, zsmul_eq_mul]
    have hm : ((m.toNat : ℤ) : ℝ) - (((-m).toNat : ℤ) : ℝ) = m := by
      exact_mod_cast (show (m.toNat : ℤ) - (-m).toNat = m by omega)
    have hn : ((n.toNat : ℤ) : ℝ) - (((-n).toNat : ℤ) : ℝ) = n := by
      exact_mod_cast (show (n.toNat : ℤ) - (-n).toNat = n by omega)
    rw [← hm, ← hn]; push_cast; ring
  push_cast
  constructor
  · exact (Real.log_lt_log_iff pd pc).mp (by linarith)
  · refine (Real.log_lt_log_iff pc (by positivity)).mp ?_
    rw [Real.log_mul (by positivity) pd.ne']; linarith

lemma Rows.ratio_step (p : Rows R f) (w : Wide R M)
    (hc : Dilation R f c) (hd : Dilation R f d) :
    Tendsto (fun i => Av (f i) (c*M i/d) - Av (f i) (M i)) atTop (𝓝 0) := by
  have v := (w.mul hc.1).div hd.1
  have a := (hd.2 v).neg
  have b : Tendsto (fun i => Av (f i) (c*M i) - Av (f i) (d*(c*M i/d))) atTop (𝓝 0) := by
    have q : Tendsto (fun i => 2/((c*M i/d:ℕ):ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp v.large)
    refine squeeze_zero_norm' ?_ q
    filter_upwards [v.positive] with i h
    change 0 < c*M i/d at h
    have d0 : (0:ℝ) < d := by exact_mod_cast hd.1
    have p0 : (0:ℝ) < ((c*M i/d:ℕ):ℝ) := by positivity
    refine (slow (p.low i) (p.high i) (Nat.mul_pos hd.1 h) (Nat.mul_div_le _ _)).trans ?_
    have t : ((c*M i:ℕ):ℝ) - ((d*(c*M i/d):ℕ):ℝ) ≤ d := by
      have l : ((c*M i:ℕ):ℝ) < ((d*(c*M i/d+1):ℕ):ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ (c*M i) hd.1
      push_cast at l ⊢
      linarith
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hd.1 h) p0]
    push_cast at t ⊢
    nlinarith
  have t := (a.add b.neg).add (hc.2 w)
  rw [neg_zero,add_zero,add_zero] at t
  exact t.congr fun _ => by ring

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## A bounded dilation window on each row

The geometric covering is adapted from InvariantDensity.near.
Changing the sample parameter must never change the labelling rule.
-/

theorem Rows.nearby (p : Rows R f) (w : Wide R M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n, M i ≤ n → n ≤ 6*M i → |Av (f i) n - Av (f i) (M i)| ≤ ε := by
  have two : Dilation R f 2 := ⟨by decide,fun {_} g => p.double g⟩
  have three : Dilation R f 3 := ⟨by decide,fun {_} g => p.triple g⟩
  obtain ⟨c,d,hc,hd,r1,r2⟩ := choose_ratio two three (ε/3) (by positivity)
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd.1
  set φ : ℕ → ℕ := fun n => c * n / d with hφ
  set κ : ℝ := ((c : ℝ) / d - 1) / 2 with hκ
  have κ0 : 0 < κ := by rw [hκ]; have := (one_lt_div d0).mpr r1; linarith
  have up : ∀ n, (φ n : ℝ) ≤ (1 + ε / 3) * n := fun n => by
    refine (Nat.cast_div_le (α := ℝ)).trans ?_
    rw [div_le_iff₀ d0]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have lo : ∀ n : ℕ, 1 / κ ≤ n → (1 + κ) * n ≤ φ n := fun n hn => by
    have a : ((c * n : ℕ) : ℝ) < ((d * (c * n / d + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ (c * n) hd.1
    push_cast at a
    have b : (c : ℝ) / d * n < φ n + 1 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ d0]; simp only [hφ]; linarith
    have e : (c : ℝ) / d = 1 + 2 * κ := by rw [hκ]; ring
    rw [div_le_iff₀ κ0] at hn
    rw [e] at b; linarith
  obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt (6 : ℝ) (show 1 < 1 + κ by linarith)
  have it : ∀ n : ℕ, 1 / κ ≤ n → ∀ i, (1 + κ) ^ i * n ≤ (φ^[i] n : ℕ) := fun n hn i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have g : (n : ℝ) ≤ (φ^[i] n : ℕ) :=
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))).trans ih
      refine le_trans ?_ (lo _ (hn.trans g))
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by linarith)
  have wp (i : ℕ) : Wide R (fun r => φ^[i] (M r)) := by
    induction i with
    | zero => exact w
    | succ i ih =>
      simp only [Function.iterate_succ_apply']
      exact (ih.mul hc.1).div hd.1
  have ti (i : ℕ) : Tendsto (fun r => Av (f r) (φ^[i] (M r)) - Av (f r) (M r)) atTop (𝓝 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have t := (p.ratio_step (wp i) hc hd).add ih
      rw [zero_add] at t
      refine t.congr fun r => ?_
      rw [Function.iterate_succ_apply']
      exact sub_add_sub_cancel .. 
  have ev : ∀ᶠ r in atTop, ∀ i ∈ range I, |Av (f r) (φ^[i] (M r)) - Av (f r) (M r)| ≤ ε/3 := by
    refine (Filter.eventually_all_finset _).mpr fun i _ => ?_
    filter_upwards [Metric.tendsto_nhds.mp (ti i) _ (by positivity : 0 < ε/3)] with n hn
    rw [Real.dist_eq,sub_zero] at hn
    exact hn.le
  obtain ⟨N1,hN1⟩ := exists_nat_ge (1/κ)
  filter_upwards [ev,w.large.eventually (eventually_ge_atTop N1),w.positive] with r hM hM1 hM0 n h1 h2
  have M1 : 1 / κ ≤ ((M r) : ℝ) := hN1.trans (by exact_mod_cast hM1)
  have M0 : (0 : ℝ) < (M r) := by exact_mod_cast hM0
  have ex : ∃ i, n < φ^[i] (M r) := ⟨I, by
    have a := it (M r) M1 I
    have b : (6 : ℝ) * (M r) < (φ^[I] (M r) : ℕ) := (mul_lt_mul_of_pos_right hI M0).trans_le a
    have b' : 6 * (M r) < φ^[I] (M r) := by exact_mod_cast b
    omega⟩
  classical
  set j := Nat.find ex with hj
  have j1 := Nat.find_spec ex
  have jI : j ≤ I := Nat.find_min' ex (by
    have a := it (M r) M1 I
    have b : (6 : ℝ) * (M r) < (φ^[I] (M r) : ℕ) := (mul_lt_mul_of_pos_right hI M0).trans_le a
    have b' : 6 * (M r) < φ^[I] (M r) := by exact_mod_cast b
    omega)
  have j0 : j ≠ 0 := fun h => by
    rw [← hj, h] at j1; simp at j1; omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero j0
  have i1 : φ^[i] (M r) ≤ n := not_lt.mp (Nat.find_min ex (show i < j by omega))
  rw [← hj, hi, Function.iterate_succ_apply'] at j1
  have m0 : (0 : ℝ) < (φ^[i] (M r) : ℕ) :=
    (mul_pos (pow_pos (by linarith) i) M0).trans_le (it (M r) M1 i)
  have s := slow (p.low r) (p.high r) (by exact_mod_cast m0) i1
  have s' : 2 * ((n : ℝ) - (φ^[i] (M r) : ℕ)) / (φ^[i] (M r) : ℕ) ≤ 2 * (ε / 3) := by
    rw [div_le_iff₀ m0]
    have a := up (φ^[i] (M r))
    have b : (n : ℝ) < φ (φ^[i] (M r)) := by exact_mod_cast j1
    linarith
  have t := hM i (Finset.mem_range.mpr (by omega))
  have := abs_sub_le (Av (f r) n) (Av (f r) (φ^[i] (M r))) (Av (f r) (M r))
  linarith

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## Remove the trit weights on a moving window

Uses the finite inequalities of InvariantDensity.window. Hold the
coarse trit depth fixed until after taking the sample limit.
-/

theorem Rows.window (p : Rows R f) (w : Wide R M)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 6) (he : e ≤ 1) :
    Tendsto (fun r => ∑ j ∈ Ico (a*M r) (b*M r), f r (2*j+e)*TaoDensity.H (2*j+e) -
      1/2 * ∑ j ∈ Ico (a*M r) (b*M r), f r j / j) atTop (𝓝 0) := by
  obtain ⟨C, hC, osc⟩ := h_osc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨l', hl'⟩ := exists_nat_gt (18 * C / ε)
  set l := l' + 1
  have l1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have small : 9 * (C / (l : ℝ) ^ 6) < ε / 2 := by
    have a1 : (l : ℝ) ≤ (l : ℝ) ^ 6 := le_self_pow₀ l1 (by norm_num)
    have a2 : 18 * C / ε < l := hl'.trans (by simp [l])
    rw [div_lt_iff₀ hε] at a2
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have nat (c : ℕ) (u : 0 < c) (d : ℕ) :
      Tendsto (fun r => dis (f r) d (c*M r)) atTop (𝓝 0) := p.shift (w.mul u) d
  have inv (c : ℝ) : Tendsto (fun r => c/(M r:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp w.large)
  have lim : Tendsto (fun r => 3^l * (6*dis (f r) 1 (12*M r) + 6/M r) + 1/2 *
      ∑ u ∈ range (3^l), 3^l * (6*dis (f r) u (6*M r) + 7*u/M r)) atTop (𝓝 0) := by
    have t1 := ((((nat 12 (by norm_num) 1).const_mul 6).add (inv 6)).const_mul (3^l))
    have t2 := (tendsto_finsetSum (range (3^l)) fun u _ =>
      (((nat 6 (by norm_num) u).const_mul 6).add (inv (7*u))).const_mul ((3:ℝ)^l)).const_mul (1/2)
    simpa using t1.add t2
  filter_upwards [Metric.tendsto_nhds.mp lim (ε/2) (by positivity),
    w.large.eventually (eventually_ge_atTop (3^l))] with r hM hMl
  have M0 : 0 < (M r) := lt_of_lt_of_le (by positivity) hMl
  rw [Real.dist_eq, sub_zero] at hM ⊢
  have p1 : (M r) ≤ a * (M r) := Nat.le_mul_of_pos_left (M r) ha
  have p2 : a * (M r) ≤ b * (M r) := Nat.mul_le_mul_right (M r) hab
  have p3 : b * (M r) ≤ 6 * (M r) := Nat.mul_le_mul_right (M r) hb
  have s1 : |∑ j ∈ Finset.Ico (a * (M r)) (b * (M r)), f r (2 * j + e) * H (2 * j + e) -
      ∑ j ∈ Finset.Ico (a * (M r)) (b * (M r)), f r (2 * j + e) * (h l (2 * j + e) / (2 * j + e : ℕ))| ≤
      9 * (C / (l : ℝ) ^ 6) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_)
      ((sum_lin_le (fun y => |h (kk y) y - h l y| / y) (fun y => by positivity) p1 p3 he).trans
        (window_osc osc (by omega) hMl)))
    unfold H
    rw [← mul_sub, ← sub_div, abs_mul, abs_of_nonneg (p.low r _), abs_div, abs_of_nonneg
      (Nat.cast_nonneg (α := ℝ) (2 * j + e))]
    exact mul_le_of_le_one_left (by positivity) (p.high r _)
  have s2 := step_double (p.low r) (p.high r) (p.twice r) l M0 p1 p3 he
  have s3 := InvariantDensity.step_shift (p.low r) (p.high r) l e M0 p1 p2 p3
  have hM' := (le_abs_self _).trans_lt hM
  rw [abs_le] at s1 s2 s3
  rw [abs_lt]
  constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2]

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## Abel summation on the same row

The mean is allowed to move. Only the difference below converges.
-/

lemma Rows.av_range (p : Rows R f) (i n : ℕ) : 0 ≤ Av (f i) n ∧ Av (f i) n ≤ 1 := by
  refine ⟨div_nonneg (sum_nonneg fun _ _ => p.low ..) (by positivity),?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|a
  · simp [Av]
  rw [Av,div_le_iff₀ (by positivity)]
  exact (sum_le_sum (fun x (_ : x ∈ range n) => p.high i x)).trans_eq (by simp)

lemma Rows.harmonic (p : Rows R f) (w : Wide R M) (l : 1 ≤ a) (r : a ≤ b) (u : b ≤ 6) :
    Tendsto (fun i => (∑ j ∈ Ico (a*M i) (b*M i), f i j / j) -
      Av (f i) (M i) * (Real.log b - Real.log a)) atTop (𝓝 0) := by
  have v : Tendsto (fun i => (∑ j ∈ Ico (a*M i) (b*M i), f i j / j) -
      Av (f i) (M i) * ∑ j ∈ Ico (a*M i) (b*M i), 1/(j:ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [p.nearby w (ε/9) (by positivity),w.positive] with i h o
    rw [Real.dist_eq,sub_zero]
    exact (InvariantDensity.abel (Av (f i) (M i)) (ε/9) _ _ _ o
      (Nat.le_mul_of_pos_left _ l) (Nat.mul_le_mul_right _ r)
      (Nat.mul_le_mul_right _ u) h).trans_lt (by linarith)
  have z := (((harmonic_window l r).comp w.large).sub_const (Real.log b - Real.log a)).abs
  rw [sub_self,abs_zero] at z
  have t : Tendsto (fun i => Av (f i) (M i) *
      ((∑ j ∈ Ico (a*M i) (b*M i), 1/(j:ℝ)) - (Real.log b - Real.log a))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) z
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (p.av_range i _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (p.av_range ..).2
  have q := v.add t
  rw [zero_add] at q
  exact q.congr fun _ => by ring

theorem Rows.read (p : Rows R f) (w : Wide R M)
    (l : 1 ≤ a) (r : a ≤ b) (u : b ≤ 6) (he : e ≤ 1) :
    Tendsto (fun i => (∑ j ∈ Ico (a*M i) (b*M i), f i (2*j+e)*TaoDensity.H (2*j+e)) -
      1/2*(Av (f i) (M i) * (Real.log b - Real.log a))) atTop (𝓝 0) := by
  have t := (p.window w l r u he).add ((p.harmonic w l r u).const_mul (1/2:ℝ))
  rw [mul_zero,add_zero] at t
  exact t.congr fun _ => by ring

theorem Rows.normalization (p : Rows R f) (w : Wide R M) :
    Tendsto (fun i => ((∑ x ∈ range (6*M i), f i x * supply x) -
      ∑ s ∈ range (R i), correction (f i) s) - scale * Av (f i) (M i)) atTop (𝓝 0) := by
  have t := (p.read w (by decide : 1 ≤ 3) (by decide : 3 ≤ 6) le_rfl (by decide : 0 ≤ 1)).sub
    (p.read w (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (by decide) (by decide : 1 ≤ 1))
  rw [sub_self] at t
  refine t.congr' ?_
  filter_upwards [w 1] with i g
  have c (s : ℕ) (u : R i ≤ s) : correction (f i) s = 0 := by
    rw [correction,p.diff_zero i s u,zero_mul]
  have z := amended_flux (f i) (p.twice i) (M i)
  rw [finite_defect c (by omega : R i ≤ 2*M i)] at z
  simp only [supply,mul_neg,sum_neg_distrib,Nat.add_zero]
  linarith only [z,flux_constant (Av (f i) (M i))]

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## A triangular array version of the finite-defect mean theorem

Each row has its own limit. The question is whether the empirical
value on that row has approached this limit at the chosen sample size.
-/

theorem Rows.supply_error (p : Rows R f) (w : Wide R M) :
    Tendsto (fun i => (∑' x, f i x * supply x) -
      ∑ x ∈ range (6*M i), f i x * supply x) atTop (𝓝 0) := by
  let g := fun i x => if x < 6*M i then 0 else f i x * supply x
  have t : Tendsto (fun i => ∑' x, g i x) atTop (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence supply_summable.norm
    · intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [w.large.eventually (eventually_gt_atTop x)] with i l
      exact (ite_eq_left (show x < 6*M i by omega)).symm
    refine Eventually.of_forall fun i x => ?_
    unfold g
    split
    · rw [norm_zero];exact norm_nonneg _
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (p.low ..)]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.high ..)
  rw [tsum_zero] at t
  refine t.congr fun i => ?_
  have h := (label_summable (p.low i) (p.high i)).hasSum.tendsto_sum_nat
  have o : Summable (g i) := by
    refine Summable.of_norm_bounded supply_summable.norm fun x => ?_
    unfold g
    split
    · rw [norm_zero];exact norm_nonneg _
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (p.low ..)]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.high ..)
  refine tendsto_nhds_unique o.hasSum.tendsto_sum_nat
    ((h.sub_const _).congr' ?_)
  filter_upwards [eventually_ge_atTop (6*M i)] with n r
  rw [← sum_range_add_sum_Ico (fun x => f i x*supply x) r,
    ← sum_range_add_sum_Ico (g i) r,add_sub_cancel_left]
  rw [sum_eq_zero (s:=range (6*M i)) (f:=g i) (fun x m => ite_eq_left (mem_range.mp m)),zero_add]
  exact sum_congr rfl fun x m => (ite_eq_right (not_lt.mpr (mem_Ico.mp m).1)).symm

variable {v : ℕ → ℝ}

theorem moving_average (p : Rows R f) (w : Wide R M)
    (h : ∀ i, Tendsto (Av (f i)) atTop (𝓝 (v i))) :
    Tendsto (fun i => Av (f i) (M i) - v i) atTop (𝓝 0) := by
  have g := ((p.supply_error w).add (p.normalization w)).neg.div_const scale
  rw [zero_add,neg_zero,zero_div] at g
  refine g.congr fun i => ?_
  have t := flux_law (p.low i) (p.high i) (p.twice i) (p.step i) (h i)
  apply (div_eq_iff scale_pos.ne').mpr
  linarith only [t]

lemma av_endpoints (P : ℕ → Prop) (n : ℕ) :
    positiveStartsFraction P n - Av (fun x => flag (P x)) n =
      (flag (P n)-flag (P 0))/n := by
  rw [← total_norm,Av,total,← sub_div]
  have e : Icc 1 n = Ico 1 (n+1) := by ext; simp
  have h := sum_range_add_sum_Ico (fun x => flag (P x)) (show 1 ≤ n+1 by omega)
  rw [sum_range_one,sum_range_succ] at h
  rw [e]
  exact congrArg (· / (n:ℝ)) (by linarith only [h])

theorem moving_event {P : ℕ → ℕ → Prop} (w : Wide R M)
    (e : ∀ i x, P i (2*x) ↔ P i x) (q : ∀ i x, R i < x → (P i (T x) ↔ P i x))
    (h : ∀ i, Tendsto (positiveStartsFraction (P i)) atTop (𝓝 (v i))) :
    Tendsto (fun i => positiveStartsFraction (P i) (M i) - v i) atTop (𝓝 0) := by
  let f := fun i x => flag (P i x)
  have p : Rows R f := ⟨fun _ _ => (flag_bounds _).1,fun _ _ => (flag_bounds _).2,
    fun i x => by simp [f,e],fun i x l => by simp [f,q i x l]⟩
  have g := moving_average p w (v:=v) fun i => flag_mean (e i) (q i) (h i)
  have r : Tendsto (fun i => (1:ℝ)/M i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp w.large)
  have t : Tendsto (fun i => positiveStartsFraction (P i) (M i) - Av (f i) (M i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) r
    rw [Real.norm_eq_abs,av_endpoints,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (M i))]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]
    obtain ⟨x,y⟩ := flag_bounds (P i (M i))
    obtain ⟨a,b⟩ := flag_bounds (P i 0)
    constructor <;> linarith
  have a := t.add g
  rw [zero_add] at a
  exact a.congr fun _ => sub_add_sub_cancel ..

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## Simultaneous approximation of the entire landing law

A different subset of possible answers can be tested at every
sample. Apply the result to the two signs of the empirical error.
-/

variable {w : ℕ → ℕ → ℝ} {S : ℕ → Finset ℕ}

noncomputable def distance (w : ℕ → ℕ → ℝ) (r n : ℕ) :=
  ∑ a ∈ range (r+1), |cell r n a - w r a|

lemma tagged_double (r x : ℕ) (s : Finset ℕ) : Tagged r s (2*x) ↔ Tagged r s x :=
  exists_congr fun _ => and_congr Iff.rfl (cell_double x)

lemma tagged_fraction (r n : ℕ) (s : Finset ℕ) :
    positiveStartsFraction (Tagged r s) n = ∑ a ∈ s, cell r n a := by
  rw [← total_norm,total,sum_congr rfl (fun x _ => tagged_sum r s x),sum_comm,sum_div]
  exact sum_congr rfl fun _ _ => total_norm .. 

theorem event_error (p : CellLaw w) (g : Wide R M) (S : ℕ → Finset ℕ) :
    Tendsto (fun i => ∑ a ∈ S i, (cell (R i) (M i) a - w (R i) a)) atTop (𝓝 0) := by
  have t := moving_event (P:=fun i => Tagged (R i) (S i)) g
    (fun i x => tagged_double ..) (fun _ _ l => tagged_step _ l)
    (fun _ => tagged_limit p _ _)
  exact t.congr fun i => by rw [tagged_fraction,sum_sub_distrib]

theorem sublinear_limit (p : CellLaw w) (g : Wide R M) :
    Tendsto (fun i => distance w (R i) (M i)) atTop (𝓝 0) := by
  let f := fun i a => cell (R i) (M i) a - w (R i) a
  have h (i : ℕ) := two_regions (f i) (range (R i+1))
  choose U V _ _ e using h
  have t := (event_error p g U).sub (event_error p g V)
  rw [sub_self] at t
  exact t.congr fun i => (e i).symm

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## Exact threshold

Odd multiples of three are genuine labels in finite samples.
Each has limiting weight zero. This supplies a uniform lower
bound independently of any hypothetical long orbit.
-/

variable {w : ℕ → ℕ → ℝ} {r : ℕ}

lemma instant_cost (p : CellLaw w) (g : a ≤ min r n) (o : Odd a) (d : 3 ∣ a) :
    (1:ℝ)/n ≤ |cell r n a - w r a| := by
  obtain ⟨l,u⟩ := le_min_iff.mp g
  rw [off_unit p d,sub_zero,cell,← total_norm]
  refine le_trans ?_ (le_abs_self _)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [total_card]
  exact_mod_cast card_pos.mpr (show ((Icc 1 n).filter (Land r a)).Nonempty from
    ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨o.pos,u⟩,landed_now l o⟩⟩)

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## First n positive odd starts

The denominator in this section is n. The first-landing frequencies
of UniformOddTargetLimits use the total number of starts instead.
-/

variable {w : ℕ → ℕ → ℝ} {r : ℕ}

noncomputable def oddCell (r n a : ℕ) :=
  total (2*n) (fun x => Odd x ∧ Land r a x) / n

noncomputable def oddDistance (w : ℕ → ℕ → ℝ) (r n : ℕ) :=
  ∑ a ∈ range (r+1), |oddCell r n a - w r a|

lemma total_flag (n : ℕ) (P : ℕ → Prop) :
    total n P = (∑ x ∈ range (n+1), flagOf P x) - flagOf P 0 := by
  rw [sum_range_succ',add_sub_cancel_right]
  unfold total
  have t := sum_Ico_eq_sum_range (fun x => flag (P x)) 1 (n+1)
  have e : Icc 1 n = Ico 1 (n+1) := by ext;simp
  rw [e,t,Nat.add_sub_cancel]
  exact sum_congr rfl fun x _ => by rw [Nat.add_comm];rfl

theorem odd_cell (r n a : ℕ) :
    oddCell r n a = 2*cell r (2*n) a - cell r n a := by
  have h : total (2*n) (fun x => Odd x ∧ Land r a x) =
      total (2*n) (Land r a) - total n (Land r a) := by
    rw [total_flag _ (Land r a),total_flag _ (Land r a),sub_sub_sub_cancel_right]
    have s := odd_sum (Land r a) cell_double (2*n)
    rw [show 2*n/2 = n by omega] at s
    rw [← s]
    have e : Icc 1 (2*n) = Ico 1 (2*n+1) := by ext;simp
    rw [total,e,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
    simp only [flag,sum_boole,add_comm 1]

  rw [oddCell,h,sub_div,cell,cell,← total_norm,← total_norm,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  rw [← mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem odd_upper (w : ℕ → ℕ → ℝ) (r n : ℕ) :
    oddDistance w r n ≤ 2*distance w r (2*n) + distance w r n := by
  rw [oddDistance,distance,distance,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [odd_cell,show 2*cell r (2*n) i - cell r n i - w r i =
    2*(cell r (2*n) i - w r i) - (cell r n i - w r i) by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem odd_limit_wide (p : CellLaw w) (g : Wide R M) :
    Tendsto (fun i => oddDistance w (R i) (M i)) atTop (𝓝 0) := by
  have s := ((sublinear_limit p (g.mul (by decide : 0 < 2))).const_mul (2:ℝ)).add
    (sublinear_limit p g)
  rw [mul_zero,add_zero] at s
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds s
    (fun _ => sum_nonneg fun _ _ => abs_nonneg _) (fun _ => odd_upper ..)

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## Exact threshold under odd sampling

Use the same labels 6a+3 in the first half of the sample.
-/

variable {w : ℕ → ℕ → ℝ} {r : ℕ}

lemma odd_instant_cost (p : CellLaw w) (g : a ≤ min r n) (o : Odd a) (d : 3 ∣ a) :
    (1:ℝ)/n ≤ |oddCell r n a - w r a| := by
  obtain ⟨l,u⟩ := le_min_iff.mp g
  rw [off_unit p d,sub_zero,oddCell]
  refine le_trans ?_ (le_abs_self _)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have support (P : ℕ → Prop) (h : P a) : 1 ≤ total (2*n) P := by
    rw [total_card]
    exact_mod_cast card_pos.mpr (show ((Icc 1 (2*n)).filter P).Nonempty from
      ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨o.pos,by omega⟩,h⟩⟩)
  exact support _ ⟨o,landed_now l o⟩

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M : ℕ → ℕ} {g : ℕ → ℕ → ℕ → ℝ}
variable (charges : ∀ {r n a}, a ≤ min r n → Odd a → 3 ∣ a → (1:ℝ)/n ≤ |g r n a|)

noncomputable def loss (g : ℕ → ℕ → ℕ → ℝ) (r n : ℕ) :=
  ∑ a ∈ range (r+1), |g r n a|

include charges in
theorem nonunit_cost (r n : ℕ) :
    ((min r n / 6 : ℕ):ℝ)/n ≤ loss g r n := by
  let f := fun a => 6*a+3
  let A := range (min r n / 6)
  have q (a : ℕ) (u : a ∈ A) : f a ≤ min r n := by
    have := mem_range.mp u
    unfold f
    omega
  have sub : A.image f ⊆ range (r+1) := by
    intro x h
    obtain ⟨a,m,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.lt_succ_of_le (le_min_iff.mp (q a m)).1)
  have t := sum_le_sum (s:=A) fun a m => charges (r:=r) (n:=n) (q a m)
    (Nat.odd_iff.mpr (by unfold f;omega)) (by unfold f;omega)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at t
  have e : A.card = min r n / 6 := card_range _
  rw [e] at t
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (f:=fun a => |g r n a|) (fun _ _ _ => abs_nonneg _))
  rwa [sum_image (show Set.InjOn f A by intro x _ y _ h;unfold f at h;omega)]

include charges in
lemma min_ratio (r n : ℕ) :
    ((min r n:ℕ):ℝ)/n ≤ 6*(loss g r n + 1/(n:ℝ)) := by
  have a : ((min r n:ℕ):ℝ) ≤ 6*(((min r n/6:ℕ):ℝ)+1) := by
    exact_mod_cast (show min r n ≤ 6*(min r n/6+1) by omega)
  refine le_trans (div_le_div_of_nonneg_right a (Nat.cast_nonneg _)) ?_
  rw [mul_div_assoc,add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add (nonunit_cost charges r n) le_rfl) (by norm_num)

include charges in
theorem necessary (m : Tendsto M atTop atTop)
    (g : Tendsto (fun i => loss g (R i) (M i)) atTop (𝓝 0)) : Wide R M := by
  have r : Tendsto (fun i => (1:ℝ)/M i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp m)
  have v := (g.add r).const_mul (6:ℝ)
  rw [zero_add,mul_zero] at v
  have u : Wide (fun i => min (R i) (M i)) M :=
    wide_of_small m (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
      (fun _ => by positivity) (fun _ => min_ratio charges ..))
  intro a
  filter_upwards [u a,u 1] with i t h
  have s : R i ≤ M i := by omega
  rwa [min_eq_left s] at t

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M : ℕ → ℕ} {w : ℕ → ℕ → ℝ}

theorem landing_distance_iff (p : CellLaw w) (m : Tendsto M atTop atTop) :
    Tendsto (fun i => distance w (R i) (M i)) atTop (𝓝 0) ↔
      Tendsto (fun i => (R i:ℝ)/(M i:ℝ)) atTop (𝓝 0) :=
  ⟨fun g => (necessary (g:=fun r n a => cell r n a - w r a)
      (fun {_ _ _} => instant_cost p) m g).zero,fun h => sublinear_limit p (wide_of_small m h)⟩

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M : ℕ → ℕ} {w : ℕ → ℕ → ℝ}

theorem odd_distance_iff (p : CellLaw w) (m : Tendsto M atTop atTop) :
    Tendsto (fun i => oddDistance w (R i) (M i)) atTop (𝓝 0) ↔
      Tendsto (fun i => (R i:ℝ)/(M i:ℝ)) atTop (𝓝 0) :=
  ⟨fun g => (necessary (g:=fun r n a => oddCell r n a - w r a)
      (fun {_ _ _} => odd_instant_cost p) m g).zero,fun h => odd_limit_wide p (wide_of_small m h)⟩

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## A single scale separation and the missing label

The choice of separation works simultaneously for every threshold
and every set of landing labels, including the case of no such landing.
-/

variable {w : ℕ → ℕ → ℝ} {ε : ℝ} {r : ℕ}

theorem scale_separation {d : ℕ → ℕ → ℝ}
    (p : ∀ R M, Wide R M → Tendsto (fun i => d (R i) (M i)) atTop (𝓝 0))
    (e : 0 < ε) : ∃ L : ℕ, ∀ r n, L*(r+1) ≤ n → d r n < ε := by
  by_contra! h
  choose R M g u using h
  have t : Wide R M := fun a => (eventually_ge_atTop a).mono fun i b =>
    (Nat.mul_le_mul_right (R i+1) b).trans (g i)
  exact (not_lt.mpr (le_of_tendsto_of_tendsto' tendsto_const_nhds (p R M t) u)) e

theorem uniform_distance (p : CellLaw w) (e : 0 < ε) :
    ∃ L : ℕ, ∀ r n, L*(r+1) ≤ n → distance w r n < ε :=
  scale_separation (fun _ _ => sublinear_limit p) e

noncomputable def withBlank (w : ℕ → ℕ → ℝ) (r n : ℕ) :=
  distance w r n + |(1-∑ a ∈ range (r+1), cell r n a) -
    (1-∑ a ∈ range (r+1), w r a)|

lemma blank_error (w : ℕ → ℕ → ℝ) (r n : ℕ) :
    withBlank w r n ≤ 2*distance w r n := by
  rw [withBlank,two_mul,add_le_add_iff_left,sub_sub_sub_cancel_left,abs_sub_comm,
    ← sum_sub_distrib]
  exact abs_sum_le_sum_abs ..

lemma distance_nonneg (w : ℕ → ℕ → ℝ) (r n : ℕ) : 0 ≤ distance w r n :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem blank_limit_iff (p : CellLaw w) (m : Tendsto M atTop atTop) :
    Tendsto (fun i => withBlank w (R i) (M i)) atTop (𝓝 0) ↔
      Tendsto (fun i => (R i:ℝ)/(M i:ℝ)) atTop (𝓝 0) := by
  rw [← landing_distance_iff p m]
  constructor
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i => distance_nonneg ..) (fun _ => le_add_of_nonneg_right (abs_nonneg _))
  intro h
  have t := h.const_mul (2:ℝ)
  rw [mul_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => add_nonneg (distance_nonneg ..) (abs_nonneg _)) (fun _ => blank_error ..)

theorem uniform_with_blank (p : CellLaw w) (e : 0 < ε) :
    ∃ L : ℕ, ∀ r n, L*(r+1) ≤ n → withBlank w r n < ε :=
  scale_separation (fun _ _ h => (blank_limit_iff p h.large).mpr h.zero) e

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## Remove the doubling condition on an arbitrary event

For an event invariant under T above r, lift every start above r
by a common power of two. This edits only the first r positive
answers, and the edited function is invariant under every doubling.
-/

variable {r : ℕ} {P : ℕ → Prop} {d' : ℝ}

def Raised (r : ℕ) (P : ℕ → Prop) (x : ℕ) := P (2^r*x)

lemma raised_high (g : ∀ x > r, P (T x) ↔ P x) (q : r < x) :
    Raised r P x ↔ P x := by
  have a (k : ℕ) : P (2^k*x) ↔ P x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc,← g _ (q.trans_le (Nat.le_mul_of_pos_left _
        (by positivity : 0 < 2*(2:ℕ)^k) |>.trans_eq (Nat.mul_assoc ..))),T_even,ih]
  exact a r

lemma raised_double (g : ∀ x > r, P (T x) ↔ P x) (x : ℕ) :
    Raised r P (2*x) ↔ Raised r P x := by
  rcases Nat.eq_zero_or_pos x with k|k
  · simp [k]
  have h : r < 2^r*x := Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ k)
  have f : r < 2*(2^r*x) := by omega
  rw [Raised,Raised,Nat.mul_left_comm,← g _ f,T_even]

lemma raised_step (g : ∀ x > r, P (T x) ↔ P x) (l : r < x) :
    Raised r P (T x) ↔ Raised r P x := by
  rcases Nat.even_or_odd x with ⟨y,e⟩|o
  · rw [e,← two_mul,T_even,raised_double g]
  have f := T_odd o
  rw [raised_high g (by omega : r < T x),raised_high g l,g _ l]

lemma late_error {P Q : ℕ → Prop} (d : ∀ x > r, P x ↔ Q x) (N : ℕ) :
    |positiveStartsFraction P N - positiveStartsFraction Q N| ≤ (r:ℝ)/N := by
  rw [← total_norm,← total_norm,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [total,total,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (total_supported N r (fun x => x ≤ r) (fun _ q => q)))
  refine sum_le_sum fun x _ => ?_
  by_cases h : x ≤ r
  · rw [flag_yes h,abs_le]
    constructor <;> linarith [(flag_bounds (P x)).1,(flag_bounds (P x)).2,
      (flag_bounds (Q x)).1,(flag_bounds (Q x)).2]
  rw [d x (not_le.mp h),sub_self,abs_zero,flag_no h]

lemma raised_difference {R M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
    (w : Wide R M) (g : ∀ i x, R i < x → (A i (T x) ↔ A i x)) :
    Tendsto (fun i => positiveStartsFraction (A i) (M i) -
      positiveStartsFraction (Raised (R i) (A i)) (M i)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun i => ?_) w.zero
  rw [Real.norm_eq_abs]
  exact late_error (fun _ q => (raised_high (g i) q).symm) _

lemma raised_at (g : ∀ x > r, P (T x) ↔ P x) (n : ℕ) :
    |positiveStartsFraction P n - positiveStartsFraction (Raised r P) n| ≤ (r:ℝ)/n :=
  late_error (fun _ q => (raised_high g q).symm) n

lemma raised_limit (g : ∀ x > r, P (T x) ↔ P x) :
    Tendsto (fun n => positiveStartsFraction P n -
      positiveStartsFraction (Raised r P) n) atTop (𝓝 0) := by
  have b : Tendsto (fun n : ℕ => (r:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs];exact raised_at g n) b

theorem has_late_mean (g : ∀ x > r, P (T x) ↔ P x) :
    ∃ d : ℝ, Tendsto (positiveStartsFraction P) atTop (𝓝 d) := by
  obtain ⟨d,h,_⟩ := odd_limit (raised_double g) r (fun _ l => raised_step g l)
  have q := (raised_limit g).add h
  rw [zero_add] at q
  exact ⟨d,q.congr fun _ => sub_add_cancel ..⟩

theorem late_event {A : ℕ → ℕ → Prop} {v : ℕ → ℝ}
    (w : Wide R M) (g : ∀ i x, R i < x → (A i (T x) ↔ A i x))
    (p : ∀ i, Tendsto (positiveStartsFraction (A i)) atTop (𝓝 (v i))) :
    Tendsto (fun i => positiveStartsFraction (A i) (M i) - v i) atTop (𝓝 0) := by
  have h (i : ℕ) : Tendsto (positiveStartsFraction (Raised (R i) (A i))) atTop (𝓝 (v i)) := by
    have q := (p i).sub (raised_limit (g i))
    rw [sub_zero] at q
    exact q.congr fun _ => sub_sub_cancel ..
  have t := (raised_difference w g).add (moving_event (P:=fun i => Raised (R i) (A i)) w
    (fun i => raised_double (g i)) (fun i _ h => raised_step (g i) h) h)
  rw [zero_add] at t
  exact t.congr fun _ => sub_add_sub_cancel ..

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## The first shortcut entry in Anton Shakov's n-aaa1584b19, formula (B)

For positive starts the output 0 is the extra missing symbol.
This is the unconditioned uniform sample, with no restriction
to a Hart candidate set. Date zero is included.
-/

variable {r : ℕ}

noncomputable def entry (r x : ℕ) :=
  if h : ∃ t, T^[t] x ≤ r then T^[Nat.find h] x else 0

lemma entry_at (l : T^[k] x ≤ r) (g : ∀ j < k, r < T^[j] x) :
    entry r x = T^[k] x := by
  have p := show ∃ t, T^[t] x ≤ r from ⟨k,l⟩
  have a : Nat.find p = k := le_antisymm (Nat.find_min' p l)
    (le_of_not_gt fun q => (g _ q).not_ge (Nat.find_spec p))
  rw [entry,dite_eq_left p,a]

lemma immediate (h : x ≤ r) : entry r x = x :=
  entry_at (k:=0) h fun _ k => (Nat.not_lt_zero _ k).elim

lemma entry_le (r x : ℕ) : entry r x ≤ r := by
  rw [entry]
  split
  · rename_i h
    exact Nat.find_spec h
  exact Nat.zero_le _

lemma entry_above (g : r < x) : entry r (T x) = entry r x := by
  by_cases a : ∃ t, T^[t] (T x) ≤ r
  · conv => lhs; rw [entry,dite_eq_left a]
    have p : T^[Nat.find a+1] x ≤ r := by rw [Function.iterate_succ_apply];exact Nat.find_spec a
    rw [entry_at p,Function.iterate_succ_apply]
    intro j h
    cases j with
    | zero => exact g
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact not_le.mp (Nat.find_min a (by omega))
  have b : ¬∃ t, T^[t] x ≤ r := by
    rintro ⟨_|t,h⟩
    · exact g.not_ge h
    exact a ⟨t,by rwa [← Function.iterate_succ_apply]⟩
  rw [entry,entry,dite_eq_right a,dite_eq_right b]

lemma middle (g : r < x) (q : 0 < entry r x) : r < 2*entry r x := by
  rw [entry] at q ⊢
  split
  · rename_i h
    cases k : Nat.find h with
    | zero => exact (g.not_ge (by simpa only [k,Function.iterate_zero_apply] using Nat.find_spec h)).elim
    | succ i =>
      have l : r < T^[i] x := not_le.mp (Nat.find_min h (show i < Nat.find h by omega))
      rw [Function.iterate_succ_apply']
      rcases Nat.even_or_odd (T^[i] x) with ⟨v,e⟩|o
      · rw [e,← two_mul,T_even];omega
      rw [T_odd o];omega
  rename_i h
  rw [dite_eq_right h] at q
  omega

lemma entry_singleton (q : 0 < a) (l : 2*a ≤ r) : entry r x = a ↔ x = a := by
  by_cases h : x ≤ r
  · rw [immediate h]
  constructor
  · intro e
    have d := middle (not_le.mp h) (e.symm ▸ q)
    omega
  omega

noncomputable def entryCell (r n a : ℕ) := positiveStartsFraction (fun x => entry r x = a) n

def EntryLaw (π : ℕ → ℕ → ℝ) :=
  ∀ r a, Tendsto (fun n => entryCell r n a) atTop (𝓝 (π r a))

theorem has_entry_law : ∃ π, EntryLaw π := by
  have h (r a : ℕ) := has_late_mean (P:=fun x => entry r x = a) (r:=r)
    (fun x l => by rw [entry_above l])
  choose π p using h
  exact ⟨π,p⟩

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## Simultaneous convergence for arbitrary moving sets of entries

The statement includes the missing entry as a coordinate of
the probability vector. Its label 0 cannot be reached from a
positive start.
-/

variable {r : ℕ} {π : ℕ → ℕ → ℝ}

lemma entry_miss (o : 0 < x) : entry r x = 0 ↔ ¬∃ t, T^[t] x ≤ r := by
  have g : ∀ t : ℕ, 0 < T^[t] x := by
    intro t
    induction t with
    | zero => exact o
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases Nat.even_or_odd (T^[t] x) with ⟨v,e⟩|u
      · rw [e,← two_mul,T_even];omega
      have := T_odd u
      omega
  rw [entry]
  split
  · rename_i h
    exact iff_of_false (g _).ne' (not_not.mpr h)
  rename_i h
  exact iff_of_true rfl h

lemma entry_flags (r x : ℕ) (S : Finset ℕ) :
    flag (entry r x ∈ S) = ∑ a ∈ S, flag (entry r x = a) := by
  by_cases a : entry r x ∈ S
  · rw [flag_yes a,sum_eq_single_of_mem _ a,flag_yes rfl]
    exact fun _ _ h => flag_no (Ne.symm h)
  rw [flag_no a]
  symm
  refine sum_eq_zero fun z m => flag_no ?_
  intro g
  exact a (g.symm ▸ m)

lemma entry_totals (r n : ℕ) (S : Finset ℕ) :
    positiveStartsFraction (fun x => entry r x ∈ S) n = ∑ a ∈ S, entryCell r n a := by
  rw [← total_norm,total,sum_congr rfl (fun x _ => entry_flags r x S),sum_comm,sum_div]
  exact sum_congr rfl fun _ _ => total_norm ..

theorem entry_probability (p : EntryLaw π) (r : ℕ) :
    (∑ a ∈ range (r+1), π r a) = 1 := by
  have h := tendsto_finsetSum (f:=fun a n => entryCell r n a)
    (range (r+1)) (fun a _ => p r a)
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n l
  have v (x : ℕ) : entry r x ∈ range (r+1) := mem_range.mpr (Nat.lt_succ_of_le (entry_le ..))
  rw [← entry_totals]
  simp [positiveStartsFraction,v,l.ne']

theorem entry_event (p : EntryLaw π) (g : Wide R M) (S : ℕ → Finset ℕ) :
    Tendsto (fun i => ∑ a ∈ S i, (entryCell (R i) (M i) a - π (R i) a))
      atTop (𝓝 0) := by
  have a (i : ℕ) : Tendsto (positiveStartsFraction (fun x => entry (R i) x ∈ S i)) atTop
      (𝓝 (∑ z ∈ S i, π (R i) z)) :=
    (tendsto_finsetSum (f:=fun z n => entryCell (R i) n z) (S i) fun z _ => p _ z).congr
      fun _ => (entry_totals ..).symm
  have t := late_event (A:=fun i x => entry (R i) x ∈ S i) g
    (fun _ _ l => by rw [entry_above l]) a
  exact t.congr fun i => by rw [entry_totals,sum_sub_distrib]

noncomputable def entryDistance (π : ℕ → ℕ → ℝ) (r n : ℕ) :=
  ∑ a ∈ range (r+1), |entryCell r n a - π r a|

theorem entry_small (p : EntryLaw π) (g : Wide R M) :
    Tendsto (fun i => entryDistance π (R i) (M i)) atTop (𝓝 0) := by
  have h (i : ℕ) := two_regions (fun a => entryCell (R i) (M i) a - π (R i) a) (range (R i+1))
  choose U V _ _ e using h
  have t := (entry_event p g U).sub (entry_event p g V)
  rw [sub_self] at t
  exact t.congr fun i => (e i).symm

theorem uniform_entry (p : EntryLaw π) {ε : ℝ} (e : 0 < ε) :
    ∃ L : ℕ, ∀ r n, L*(r+1) ≤ n → entryDistance π r n < ε :=
  scale_separation (fun _ _ => entry_small p) e

theorem entry_B (p : EntryLaw π) {ε : ℝ} (e : 0 < ε) :
    ∃ L : ℕ, ∀ r n, 2 ≤ r → L*r ≤ n → entryDistance π r n < ε := by
  obtain ⟨L,h⟩ := uniform_entry p e
  exact ⟨L*2,fun r n v g => h r n ((Nat.mul_le_mul_left L
    (by omega : r+1 ≤ 2*r)).trans (by rwa [← Nat.mul_assoc]))⟩

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## A lower bound from the inaccessible half of the entry interval

Every positive label in the lower half can occur only at date
zero. Thus its limiting probability is zero. Since total mass
is one, every excess there costs as much again elsewhere.
-/

variable {r : ℕ} {π : ℕ → ℕ → ℝ}

lemma lower_half (r x : ℕ) :
    entry r x ∈ Icc 1 (r/2) ↔ x ∈ Icc 1 (r/2) := by
  constructor
  · intro l
    obtain ⟨a,b⟩ := mem_Icc.mp l
    have e := (entry_singleton a (by omega : 2*entry r x ≤ r) (x:=x)).mp rfl
    rwa [e]
  intro u
  have b := (mem_Icc.mp u).2
  rwa [immediate (by omega : x ≤ r)]

lemma half_sum (r n : ℕ) :
    ∑ a ∈ Icc 1 (r/2), entryCell r n a = ((min (r/2) n:ℕ):ℝ)/n := by
  rw [← entry_totals,← total_norm,total]
  simp only [lower_half,flag,sum_boole]
  have h : ((Icc 1 n).filter fun j => j ∈ Icc 1 (r/2)) = Icc 1 (min (r/2) n) := by
    ext x
    simp only [mem_filter,mem_Icc]
    omega
  rw [h]
  simp

lemma half_empty (p : EntryLaw π) (r : ℕ) : ∑ a ∈ Icc 1 (r/2), π r a = 0 := by
  have h := tendsto_finsetSum (f:=fun a n => entryCell r n a)
    (Icc 1 (r/2)) (fun a _ => p r a)
  have f : Tendsto (fun n : ℕ => ((r/2:ℕ):ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique h (f.congr' ?_)
  filter_upwards [eventually_ge_atTop (r/2)] with n l
  rw [half_sum,min_eq_left l]

lemma sample_probability (r : ℕ) (g : 0 < n) :
    (∑ a ∈ range (r+1), entryCell r n a) = 1 := by
  have v (x : ℕ) : entry r x ∈ range (r+1) := mem_range.mpr (Nat.lt_succ_of_le (entry_le ..))
  rw [← entry_totals]
  simp [positiveStartsFraction,v,g.ne']

theorem inner_lower (p : EntryLaw π) (r n : ℕ) :
    2 * (((min (r/2) n:ℕ):ℝ)/n) ≤ entryDistance π r n := by
  rcases Nat.eq_zero_or_pos n with rfl|u
  · rw [Nat.cast_zero,div_zero,mul_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  let f := fun a => entryCell r n a - π r a
  let S := Icc 1 (r/2)
  let A := range (r+1)
  have l : S ⊆ A := fun _ m => mem_range.mpr (by have := (mem_Icc.mp m).2;omega)
  have v : ∑ a ∈ A, f a = 0 := by
    simp only [A,f,sum_sub_distrib,sample_probability r u,entry_probability p r,sub_self]
  have a : ∑ i ∈ S, f i = ((min (r/2) n:ℕ):ℝ)/n := by
    simp only [f,S,sum_sub_distrib,half_sum,half_empty p,sub_zero]
  have b := sum_sdiff l (f:=f)
  rw [v] at b
  rw [← a]
  change _ ≤ ∑ i ∈ A, |f i|
  rw [← sum_sdiff l]
  linarith only [b, (abs_le.mp (abs_sum_le_sum_abs f S)).2,
    (abs_le.mp (abs_sum_le_sum_abs f (A \ S))).1]

theorem entry_iff (p : EntryLaw π) (m : Tendsto M atTop atTop) :
    Tendsto (fun i => entryDistance π (R i) (M i)) atTop (𝓝 0) ↔
      Tendsto (fun i => (R i:ℝ)/(M i:ℝ)) atTop (𝓝 0) := by
  refine ⟨fun h => ?_,fun h => entry_small p (wide_of_small m h)⟩
  have w : Wide (fun i => min (R i/2) (M i)) M :=
    wide_of_small m (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => by positivity) (fun i =>
        (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans (inner_lower p ..)))
  apply Wide.zero
  intro a
  filter_upwards [w (a*2),w 1] with i t u
  have l : min (R i/2) (M i) = R i/2 := by omega
  rw [l,mul_assoc] at t
  exact (Nat.mul_le_mul_left _ (by omega : R i+1 ≤ 2*(R i/2+1))).trans t

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## Arbitrary intervals of comparable width

Subtract two initial counts before dividing by the width. The
shorter endpoint may also be zero or comparable to the cutoff.
-/

variable {π : ℕ → ℕ → ℝ} {ε : ℝ} {r : ℕ}

noncomputable def blockCell (r b n a : ℕ) :=
  (∑ x ∈ Ioc b (b+n), flag (entry r x = a)) / n

noncomputable def blockDistance (π : ℕ → ℕ → ℝ) (r b n : ℕ) :=
  ∑ a ∈ range (r+1), |blockCell r b n a - π r a|

lemma entry_numerator (r n a : ℕ) :
    (n:ℝ) * entryCell r n a = ∑ x ∈ Ioc 0 n, flag (entry r x = a) := by
  rcases Nat.eq_zero_or_pos n with rfl|u
  · simp
  rw [entryCell,← total_norm,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),total]
  exact sum_congr (by ext;simp;omega) fun _ _ => rfl

lemma interval_error (r b n a : ℕ) (d : ℝ) (u : 0 < n) :
    (n:ℝ) * |blockCell r b n a - d| ≤
      ((b:ℝ)+n) * |entryCell r (b+n) a - d| + b * |entryCell r b a - d| := by
  have g : (n:ℝ) * (blockCell r b n a - d) =
      ((b:ℝ)+n) * (entryCell r (b+n) a - d) - b * (entryCell r b a - d) := by
    rw [← Nat.cast_add,mul_sub,mul_sub,mul_sub,entry_numerator,entry_numerator,
      ← sum_Ioc_consecutive (fun x => flag (entry r x = a)) (Nat.zero_le b)
        (Nat.le_add_right b n),blockCell,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    push_cast
    ring
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_mul,g]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)+n),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) b),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]

theorem interval_upper (π : ℕ → ℕ → ℝ) (r b : ℕ) (u : 0 < n) :
    (n:ℝ) * blockDistance π r b n ≤
      ((b:ℝ)+n) * entryDistance π r (b+n) + b * entryDistance π r b := by
  rw [blockDistance,entryDistance,entryDistance,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => interval_error _ _ _ _ _ u

lemma entry_positive (p : EntryLaw π) (r a : ℕ) : 0 ≤ π r a :=
  ge_of_tendsto (p r a) (Eventually.of_forall fun _ => by
    unfold entryCell positiveStartsFraction
    positivity)

lemma initial_allowance (p : EntryLaw π) (h : 0 < ε) : ∃ L : ℕ, ∀ r n : ℕ,
    (n:ℝ) * entryDistance π r n ≤ ε * n + 2 * L * ((r:ℝ)+1) := by
  obtain ⟨L,hL⟩ := uniform_entry p h
  refine ⟨L,fun r n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|u
  · rw [Nat.cast_zero,zero_mul];positivity
  rcases le_total (L*(r+1)) n with g|g
  · exact (mul_le_mul_of_nonneg_left (hL _ _ g).le (Nat.cast_nonneg _)).trans
      (by rw [mul_comm];exact le_add_of_nonneg_right (by positivity))
  have b : entryDistance π r n ≤ 2 := by
    refine le_trans (sum_le_sum (s:=range (r+1))
      (g:=fun a => entryCell r n a + π r a) ?_) ?_
    · intro a _
      refine (abs_sub ..).trans ?_
      rw [abs_of_nonneg (entry_positive p ..),abs_of_nonneg
        (show 0 ≤ entryCell r n a by unfold entryCell positiveStartsFraction;positivity)]
    rw [sum_add_distrib,entry_probability p,sample_probability r u]
    norm_num
  have d : (n:ℝ) ≤ L*((r:ℝ)+1) := by exact_mod_cast g
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n),d,
    mul_nonneg h.le (Nat.cast_nonneg n)]

end CollatzConjecture.Ceiling.MovingLanding

namespace CollatzConjecture.Ceiling.MovingLanding
open Finset Filter Topology InvariantDensity TaoDensity
open scoped Classical

variable {R M Q : ℕ → ℕ} {f : ℕ → ℕ → ℝ} {a b c d e i j k l n m u x : ℕ}

/-!
## A common onset for all intervals with left endpoint at most C times the width

For example take b = 2^k-1, n = 2^k to sample the original
interval [2^k, 2^(k+1)) before any candidate selection.
-/

theorem uniform_interval {π : ℕ → ℕ → ℝ} (p : EntryLaw π) (C : ℕ)
    {ε : ℝ} (e : 0 < ε) : ∃ L : ℕ, ∀ r b n : ℕ, b ≤ C*n →
      L*(r+1) ≤ n → blockDistance π r b n < ε := by
  let δ := ε / (2*(2*(C:ℝ)+1))
  have z : 0 < δ := by unfold δ;positivity
  have g : δ*(2*(C:ℝ)+1) = ε/2 := by
    unfold δ
    field_simp
  obtain ⟨A,h⟩ := initial_allowance p z
  obtain ⟨L,q⟩ := exists_nat_gt ((8:ℝ)*A/ε)
  rw [div_lt_iff₀ e] at q
  refine ⟨L,fun r b n v l => ?_⟩
  have f : 0 < L := Nat.cast_pos (α:=ℝ) |>.mp
    (pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) q) e.le)
  have w : 0 < n := (Nat.mul_pos f (Nat.succ_pos r)).trans_le l
  have B : (b:ℝ) ≤ C*(n:ℝ) := by exact_mod_cast v
  have D : (L:ℝ) * ((r:ℝ)+1) ≤ n := by exact_mod_cast l
  have a := h r (b+n)
  rw [Nat.cast_add] at a
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg n)
  refine (interval_upper π r b w).trans_lt ((add_le_add a (h r b)).trans_lt ?_)
  linarith only [mul_lt_mul_of_pos_right q (by positivity : 0 < (r:ℝ)+1),
    mul_le_mul_of_nonneg_right D e.le,congrArg (· * (n:ℝ)) g,
    mul_le_mul_of_nonneg_left B z.le]

end CollatzConjecture.Ceiling.MovingLanding
