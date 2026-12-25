import Collatz.Community.Ledger.UniformOddTargetLimits
import Collatz.Ledger.MazurPredecessorDensity

/-!
# Inverse shortcut levels at 4 and finite boundary mass

Uses the TaoNaturalDensity / InvariantDensity proof by jtsonis,
the finite-defect calculation of UniformOddTargetLimits and
Lech Mazur's positive predecessor theorem. Compare Anton Shakov's
Findings n-11bdcbd5b3 on signed flux. Here h is normalized on all
residues. Its flux constant is log(4/3)/2.

* level_limit, summable_jumps: the H-mass of the inverse t-th
  shortcut level of 4 has bounded total variation and converges to
  the flux constant times the natural density of the basin of 1.
* crossing_le, crossing_eq, surplus_limit: the maximum net inflow
  disjoint from the marked component tends to the complementary mass.
* lower_all_mono, lower_all_bound, lower_all_limit: a monotone
  finite lower bound converges to the first limit. The available
  explicit error constant is large.
* fourth_exact and surplus_test are equivalences. The needed
  estimate on the limiting mass remains open.
-/

namespace CollatzConjecture.FourthLevelFlux
open Finset Filter Topology Ceiling InvariantDensity TaoDensity
open scoped Classical

variable {N H R K x y u v z a i j t : ℕ} {d : ℝ}

noncomputable def flag (P : Prop) : ℝ := if P then 1 else 0

lemma flag_yes {P : Prop} (p : P) : flag P = 1 := ite_eq_left p
lemma flag_no {P : Prop} (p : ¬ P) : flag P = 0 := ite_eq_right p
lemma flag_bounds (P : Prop) : 0 ≤ flag P ∧ flag P ≤ 1 :=
  ⟨ite_nonneg zero_le_one le_rfl,ite_le_one le_rfl zero_le_one⟩

abbrev BasinLaw (d : ℝ) := Tendsto basinOneFraction atTop (𝓝 d)

lemma shortcut_one (x t : ℕ) : ReachesOne x ↔ ReachesOne (T^[t] x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨k,_,e⟩ := shortcut_ordinary (T^[t] x)
    rw [Function.iterate_succ_apply',← e,reachesOne_iff_iterate]
    exact ih

theorem basin_law : ∃ d, BasinLaw d := by
  have g : ∀ x, ReachesOne (T x) ↔ ReachesOne x :=
    fun x => (shortcut_one x 1).symm
  have u : ∀ x, ReachesOne (2*x) ↔ ReachesOne x :=
    fun x => (g (2*x)).symm.trans (by rw [T_even])
  obtain ⟨d,p,_⟩ := odd_limit u 0 (fun _ _ => g _)
  exact ⟨d,p⟩

theorem full_basin (p : BasinLaw d) :
    d = 1 ↔ ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  have e : Tendsto badStartFraction atTop (𝓝 (1-d)) := by
    refine (p.const_sub 1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n l
    exact sub_eq_of_eq_add (by rw [add_comm,basinOneFraction_add_badStartFraction l])
  constructor
  · intro l
    rw [l,sub_self] at e
    exact collatz_of_badStartFraction_tendsto_zero positiveUnitPredecessorMass_fromMazur e
  intro u
  have s : Tendsto badStartFraction atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun N => ?_
    have a : ∀ i : ℕ, ReachesOne (i+1) := fun i => u _ (by omega)
    simp [badStartFraction,positiveStartsFraction,a]
  exact (sub_eq_zero.mp (tendsto_nhds_unique e s)).symm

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

theorem supply_total : ∑' x, supply x = scale := by
  have h : Tendsto (Av (fun _ => 1)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n l
    simp [Av,l.ne']
  simpa using flux_law (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => rfl)
    (R:=0) (fun _ _ => rfl) h

variable {P : ℕ → Prop}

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

theorem label_formula (e : ∀ x, P (2*x) ↔ P x) (r : ∀ x > R, P (T x) ↔ P x)
    (t : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) :
    (∑' x, flag (P x) * supply x) - ∑ s ∈ range R, correction (fun x => flag (P x)) s =
      scale * d :=
  flux_law (fun _ => (flag_bounds _).1) (fun _ => (flag_bounds _).2)
    (fun x => if_congr (e x) rfl rfl) (fun x h => if_congr (r x h) rfl rfl) (flag_mean e r t)

theorem invariant_formula (g : ∀ x, P (T x) ↔ P x)
    (t : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) :
    (∑' x, flag (P x) * supply x) = scale*d := by
  have e : ∀ x, P (2*x) ↔ P x := fun x => (g (2*x)).symm.trans (by rw [T_even])
  simpa only [range_zero,sum_empty,sub_zero] using
    label_formula e (R:=0) (fun _ _ => g _) t

theorem good_formula (p : BasinLaw d) :
    (∑' x, flag (ReachesOne x) * supply x) = scale * d :=
  invariant_formula (fun x => (shortcut_one x 1).symm) p

lemma lower_clock (x t : ℕ) : x ≤ 2^t * T^[t] x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (ih (T x)))
    rcases Nat.even_or_odd x with ⟨v,hv⟩|o
    · rw [hv,← two_mul,T_even]
    rw [T_odd o]
    omega

lemma to_gate (x y : ℕ) :
    T x = y ↔ x = 2*y ∨ (y%3 = 2 ∧ x = (2*y-1)/3) := by
  rcases Nat.even_or_odd x with ⟨v,hv⟩|o
  · rw [hv,← two_mul,T_even]
    omega
  have g := T_odd o
  have d := Nat.odd_iff.mp o
  omega

lemma in_sum (y : ℕ) (u : 2*y < N) :
    ∑ x ∈ range N, flag (T x = y) * TaoDensity.H x = supply y + TaoDensity.H y := by
  have t : ∑ x ∈ range N, flag (x = 2*y) * TaoDensity.H x = TaoDensity.H (2*y) := by
    rw [sum_eq_single_of_mem (2*y) (mem_range.mpr u),flag_yes rfl,one_mul]
    exact fun _ _ g => by rw [flag_no g,zero_mul]
  have r : ∑ x ∈ range N, flag (y%3=2 ∧ x=(2*y-1)/3) * TaoDensity.H x =
      if y%3=2 then TaoDensity.H ((2*y-1)/3) else 0 := by
    by_cases h : y%3=2
    · rw [ite_eq_left h,sum_eq_single_of_mem ((2*y-1)/3) (mem_range.mpr (by omega)),
        flag_yes ⟨h,rfl⟩,one_mul]
      exact fun _ _ g => by rw [flag_no (fun p => g p.2),zero_mul]
    simp [h,flag]
  have a (x : ℕ) : flag (T x = y) = flag (x=2*y)+flag (y%3=2 ∧ x=(2*y-1)/3) := by
    rw [to_gate]
    unfold flag
    split_ifs <;> first | omega | norm_num
  simp only [a,add_mul,sum_add_distrib,t,r,supply,D]
  ring

/-- Finite summation by parts. Multiplying by the (generally
non-summable) H over an infinite range is never needed. -/
theorem finite_transport {f : ℕ → ℝ} (g : ∀ x ≥ R, f x = 0) (l : 2*R ≤ N) :
    ∑ y ∈ range R, f y * supply y =
      ∑ x ∈ range N, (f (T x) - f x) * TaoDensity.H x := by
  have u : ∑ x ∈ range N, f (T x) * TaoDensity.H x =
      ∑ y ∈ range R, f y * (supply y + TaoDensity.H y) := by
    have q : ∀ x, f (T x) = ∑ y ∈ range R, f y * flag (T x = y) := by
      intro x
      by_cases h : T x < R
      · rw [sum_eq_single_of_mem (T x) (mem_range.mpr h),flag_yes rfl,mul_one]
        exact fun _ _ k => by rw [flag_no (Ne.symm k),mul_zero]
      rw [g _ (le_of_not_gt h)]
      exact (sum_eq_zero fun y m => by rw [flag_no (by
        have := mem_range.mp m
        omega : T x ≠ y),mul_zero]).symm
    simp only [q,sum_mul,mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun y m => ?_
    have := mem_range.mp m
    rw [← mul_sum,in_sum y (by omega : 2*y < N)]
  simp only [sub_mul,sum_sub_distrib,u,mul_add,sum_add_distrib]
  rw [finite_defect (g:=fun x => f x * TaoDensity.H x)
    (fun x (h : R ≤ x) => by rw [g x h,zero_mul]) (by omega : R ≤ N)]
  ring

def Settled (t x : ℕ) := T^[t] x = 1 ∨ T^[t] x = 2

def InLevel (t x : ℕ) := T^[t] x = 4

/-- This 4 is a shortcut input. Its ordinary arrow is 4 → 2.
In the ordinary graph the reference balance is at 4, with inputs
1 (on the cycle) and 8 (off the cycle). -/
noncomputable def fourthLevel (t : ℕ) :=
  ∑ x ∈ range (2*(2^t*2+1)), flag (InLevel t x) * TaoDensity.H x

lemma settled_step (t x : ℕ) :
    Settled (t+1) x ↔ Settled t x ∨ InLevel t x := by
  unfold Settled InLevel
  rw [Function.iterate_succ_apply',to_gate,to_gate]
  omega

lemma settled_next (p : Settled t x) : Settled (t+1) x :=
  (settled_step ..).mpr (Or.inl p)

lemma settled_disjoint (p : Settled t x) : ¬ InLevel t x := by
  unfold Settled at p
  unfold InLevel
  omega

lemma settled_delta (t x : ℕ) :
    flag (Settled t (T x)) - flag (Settled t x) = flag (InLevel t x) := by
  have r : Settled t (T x) ↔ Settled (t+1) x := by
    unfold Settled
    rw [Function.iterate_succ_apply]
  by_cases h : Settled t x
  · rw [flag_yes (r.mpr (settled_next h)),flag_yes h,flag_no (settled_disjoint h),sub_self]
  rw [r,settled_step,or_iff_right h,flag_no h,sub_zero]

lemma settled_small (p : Settled t x) : x < 2^t*2+1 := by
  have l := lower_clock x t
  exact Nat.lt_succ_of_le (l.trans (Nat.mul_le_mul_left _ (by unfold Settled at p;omega)))

theorem level_sum (t : ℕ) :
    fourthLevel t = ∑' x, flag (Settled t x) * supply x := by
  have g : ∀ x ≥ 2^t*2+1, flag (Settled t x) = 0 :=
    fun x r => flag_no (fun p => (settled_small p).not_ge r)
  have f := finite_transport g (le_refl _)
  simp only [settled_delta] at f
  rw [fourthLevel,← f]
  exact (tsum_eq_sum (s:=range (2^t*2+1)) fun x h =>
    by rw [g x (le_of_not_gt (fun r => h (mem_range.mpr r))),zero_mul]).symm

lemma settled_one (p : Settled t x) : ReachesOne x := by
  apply (shortcut_one x t).mpr
  rcases p with q|q
  · exact ⟨0,q⟩
  rw [q]
  exact ⟨1,rfl⟩

lemma settled_eventually (x : ℕ) : ∀ᶠ t : ℕ in atTop, Settled t x ↔ ReachesOne x := by
  by_cases p : ReachesOne x
  · obtain ⟨j,(r : T^[j] x = 1)⟩ := (reachesOne_iff_shortcut x).mp p
    filter_upwards [eventually_ge_atTop j] with t h
    refine ⟨settled_one,fun _ => ?_⟩
    induction t,h using Nat.le_induction with
    | base => exact Or.inl r
    | succ t _ ih => exact settled_next ih
  exact Eventually.of_forall fun _ => ⟨settled_one,fun g => (p g).elim⟩

theorem level_limit (p : BasinLaw d) :
    Tendsto fourthLevel atTop (𝓝 (scale*d)) := by
  rw [← good_formula p]
  simp_rw [funext level_sum]
  apply tendsto_tsum_of_dominated_convergence E_summable
  · intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [settled_eventually x] with t e
    rw [e]
  refine Eventually.of_forall fun n x => ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (flag_bounds _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2).trans (supply_bound x)

theorem fourth_exact :
    Tendsto fourthLevel atTop (𝓝 scale) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨d,p⟩ := basin_law
  rw [← full_basin p]
  constructor
  · intro g
    apply mul_left_cancel₀ scale_pos.ne'
    rw [mul_one]
    exact tendsto_nhds_unique (level_limit p) g
  intro h
  simpa only [h,mul_one] using level_limit p

/-- Weighted mass already settled by t. -/
noncomputable def captured (f : ℕ → ℝ) (t : ℕ) :=
  ∑' x, flag (Settled t x) * f x

lemma masked_sum {f : ℕ → ℝ} (g : Summable f) (P : ℕ → Prop) :
    Summable fun x => flag (P x) * f x := by
  apply Summable.of_norm_bounded g.norm
  intro x
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (flag_bounds _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2

lemma captured_add {f g : ℕ → ℝ} (a : Summable f) (b : Summable g) (t : ℕ) :
    captured (fun x => f x + g x) t = captured f t + captured g t := by
  simp only [captured,mul_add]
  exact (masked_sum a _).tsum_add (masked_sum b _)

lemma settled_jump (t x : ℕ) :
    flag (Settled (t+1) x) - flag (Settled t x) = flag (InLevel t x) := by
  simpa only [Settled,Function.iterate_succ_apply] using settled_delta t x

theorem captured_step {f : ℕ → ℝ} (g : Summable f) (t : ℕ) :
    captured f (t+1) - captured f t = ∑' x, flag (InLevel t x) * f x := by
  rw [captured,captured,← (masked_sum g _).tsum_sub (masked_sum g _)]
  exact tsum_congr fun x => by rw [← sub_mul,settled_jump]

theorem captured_mono {f : ℕ → ℝ} (g : Summable f) (f0 : ∀ x, 0 ≤ f x) :
    Monotone (captured f) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [← sub_nonneg,captured_step g t]
  exact tsum_nonneg fun x => mul_nonneg (flag_bounds _).1 (f0 x)

lemma captured_le {f : ℕ → ℝ} (g : Summable f) (f0 : ∀ x, 0 ≤ f x) (t : ℕ) :
    captured f t ≤ ∑' x, f x := by
  exact Summable.tsum_le_tsum (fun x => mul_le_of_le_one_left (f0 x)
    (flag_bounds _).2) (masked_sum g _) g

theorem level_jump (t : ℕ) :
    fourthLevel (t+1) - fourthLevel t = ∑' x, flag (InLevel t x) * supply x := by
  rw [level_sum,level_sum]
  exact captured_step supply_summable t

theorem level_variation (t : ℕ) :
    ∑ i ∈ range t, |fourthLevel (i+1) - fourthLevel i| ≤ ∑' x, |supply x| := by
  let f := fun x => |supply x|
  have a : ∑ i ∈ range t, |fourthLevel (i+1) - fourthLevel i| ≤
      ∑ i ∈ range t, (captured f (i+1) - captured f i) := by
    refine sum_le_sum fun i _ => ?_
    have h := norm_tsum_le_tsum_norm (masked_sum supply_summable (InLevel i)).norm
    rw [level_jump,captured_step supply_summable.abs]
    simpa only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg (flag_bounds _).1] using h
  rw [sum_range_sub] at a
  exact a.trans ((sub_le_self _ (tsum_nonneg fun x => mul_nonneg (flag_bounds _).1
    (abs_nonneg _))).trans (captured_le supply_summable.abs (fun _ => abs_nonneg _) _))

theorem summable_jumps : Summable fun t => fourthLevel (t+1) - fourthLevel t := by
  apply Summable.of_norm
  refine summable_of_sum_range_le (c:=∑' x, |supply x|) (fun _ => norm_nonneg _) (fun t => ?_)
  simpa only [Real.norm_eq_abs] using level_variation t

/-- The nonnegative part coming from the added one at an odd step.
This is separate from the change in ternary resolution. -/
noncomputable def unitGain (y : ℕ) := if y%3=2 then
  TaoDensity.H ((2*y-1)/3) / (2*(y:ℝ)) else 0

noncomputable def changeAt (y : ℕ) := (h (kk (2*y)) y - h (kk y) y) / (y:ℝ)

lemma unitGain_nonneg (y : ℕ) : 0 ≤ unitGain y := by
  rw [unitGain]
  split
  · exact div_nonneg (H_nonneg _) (by positivity)
  exact le_rfl

lemma input_scale (u : 2*y = 3*x+1) : Nat.log 3 (2*y) = kk x := by
  have v : 0 < x := by omega
  have l := Nat.pow_log_le_self 3 v.ne'
  have r := Nat.lt_pow_succ_log_self (by decide : 1 < 3) x
  unfold kk
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_succ];omega
  rw [pow_succ]
  omega

/-- The two incoming resolutions match *exactly*. Thus only the
change at the output y can have either sign. -/
theorem source_split (y : ℕ) : supply y = changeAt y + unitGain y := by
  rcases Nat.eq_zero_or_pos y with rfl|p
  · simp [supply,D,changeAt,unitGain,TaoDensity.H]
  have r := h_exact (Nat.log 3 (2*y)) y
    ((show y ≤ 2*y by omega).trans_lt (Nat.lt_pow_succ_log_self (by decide) _))
  have p' : 0 < (y:ℝ) := by exact_mod_cast p
  unfold supply D unitGain changeAt TaoDensity.H
  change h (kk (2*y)) y = 1/2*h (kk (2*y)) (2*y) + _ at r
  by_cases a : y%3=2
  · let x := (2*y-1)/3
    have e : 2*y = 3*x+1 := by dsimp [x];omega
    have q : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
    rw [ite_eq_left a,input_scale e] at r
    rw [ite_eq_left a,ite_eq_left a,r]
    have w : 2 * (y:ℝ) = 3*(x:ℝ)+1 := by exact_mod_cast e
    change -(h (kk y) y / y - h (kk (2*y)) (2*y) / ((2*y:ℕ):ℝ) -
        h (kk x) x / x) =
      (1/2*h (kk (2*y)) (2*y)+3/2*h (kk x) x-h (kk y) y) /
        y + h (kk x) x / x / (2*y)
    push_cast
    field_simp
    linear_combination h (kk x) x * w
  rw [ite_eq_right a] at r
  rw [ite_eq_right a,ite_eq_right a,r]
  push_cast
  field_simp
  ring

lemma lower_half (u : 2*y < 3^(kk y)) : changeAt y = 0 := by
  rcases Nat.eq_zero_or_pos y with rfl|p
  · simp [changeAt]
  have r := Nat.log_lt_of_lt_pow (by omega : 2*y≠0) u
  have l := Nat.log_mono_right (b:=3) (by omega : y ≤ 2*y)
  have e : kk (2*y) = kk y := by unfold kk at *;omega
  simp [changeAt,e]

lemma upper_half (u : 3^(kk y) ≤ 2*y) :
    changeAt y = (h (kk y+1) y - h (kk y) y) / (y:ℝ) := by
  have v : y < 3^(kk y) := Nat.lt_pow_succ_log_self (by decide) _
  have g : kk (2*y) = kk y+1 :=
    congrArg (· + 1) (Nat.log_eq_of_pow_le_of_lt_pow u (by rw [pow_succ];omega))
  rw [changeAt,g]

theorem loss_location (u : supply y < 0) :
    3^(kk y) ≤ 2*y ∧ h (kk y+1) y < h (kk y) y := by
  rw [source_split] at u
  have a : changeAt y < 0 := by linarith [unitGain_nonneg y]
  have r : 3^(kk y) ≤ 2*y := le_of_not_gt fun q => (lower_half q).not_lt a
  refine ⟨r,lt_of_not_ge fun f => a.not_ge ?_⟩
  rw [upper_half r]
  exact div_nonneg (sub_nonneg.mpr f) (by positivity)

/-- Only variation in the expensive direction can lower a future level. -/
noncomputable def fall (y : ℕ) := max (-supply y) 0

lemma fall_nonneg (y : ℕ) : 0 ≤ fall y := le_max_right ..

lemma fall_le (y : ℕ) : fall y ≤ |supply y| :=
  max_le (neg_le_abs _) (abs_nonneg _)

lemma fall_sum : Summable fall :=
  Summable.of_nonneg_of_le fall_nonneg fall_le supply_summable.abs

noncomputable def tritDrop (k y : ℕ) := max (h k y - h (k+1) y) 0

lemma tritDrop_nonneg (k y : ℕ) : 0 ≤ tritDrop k y := le_max_right ..

lemma h_three_blocks (k : ℕ) :
    ∑ y ∈ range (3^(k+1)), h k y = 3^(k+1) := by
  have p (i : ℕ) :
      ∑ y ∈ range (3^k * i), h k y = (3:ℝ)^k * i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have t : ∑ y ∈ range (3^k), h k (3^k*i + y) = 3^k := by
        refine (sum_congr rfl fun y _ => ?_).trans (h_sum k)
        apply h_congr
        rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mul_add_mod]
      rw [Nat.mul_succ,sum_range_add,ih,t]
      push_cast
      ring
  simpa only [pow_succ,Nat.cast_ofNat] using p 3

/-- Count the downward half of the total variation only. -/
lemma half_variation (k : ℕ) :
    2 * ∑ y ∈ range (3^(k+1)), tritDrop k y =
      ∑ y ∈ range (3^(k+1)), |h (k+1) y - h k y| := by
  have g (y : ℕ) : 2 * tritDrop k y = |h (k+1) y - h k y| + (h k y - h (k+1) y) := by
    unfold tritDrop
    rcases le_total (h k y) (h (k+1) y) with l|l
    · rw [max_eq_right (sub_nonpos.mpr l),abs_of_nonneg (sub_nonneg.mpr l)]
      ring
    rw [max_eq_left (sub_nonneg.mpr l),abs_of_nonpos (sub_nonpos.mpr l)]
    ring
  simp only [mul_sum,g,sum_add_distrib,sum_sub_distrib,h_three_blocks,h_sum,sub_self,add_zero]

lemma one_fall {k : ℕ} (u : kk y = k) :
    fall y ≤ 2/(3:ℝ)^k * tritDrop k y := by
  by_cases a : supply y < 0
  · obtain ⟨p,q⟩ := loss_location a
    have r := source_split y
    rw [upper_half p] at r
    rw [u] at p q r
    have e : (3:ℝ)^k ≤ 2*(y:ℝ) := by exact_mod_cast p
    have d : 0 < (y:ℝ) := by
      have : (0:ℝ) < 3^k := by positivity
      linarith
    rw [fall,max_eq_left (by linarith : 0 ≤ -supply y)]
    calc
      _ ≤ (h k y - h (k+1) y) / (y:ℝ) := by
        rw [← neg_sub (h (k+1) y),neg_div]
        linarith [unitGain_nonneg y]
      _ = 1 / (y:ℝ) * tritDrop k y := by
        rw [tritDrop,max_eq_left (sub_nonneg.mpr q.le)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_div_iff₀ d (by positivity)).mpr
        (by rwa [one_mul])) (tritDrop_nonneg ..)
  rw [fall,max_eq_right (neg_nonpos.mpr (le_of_not_gt a))]
  exact mul_nonneg (by positivity) (tritDrop_nonneg ..)

/-- Only adjacent resolutions are requested here. -/
def AdjacentBound (C : ℝ) :=
  0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ∑ y ∈ range (3^(k+1)), |h (k+1) y - h k y| ≤ (3:ℝ)^(k+1) * (C / (k:ℝ)^6)

theorem some_bound : ∃ C, AdjacentBound C := by
  obtain ⟨C,p,g⟩ := h_osc
  exact ⟨C,p,fun k l => g _ _ l (by omega)⟩

noncomputable def allowance (C : ℝ) (L : ℕ) := 3*C/(5 * (L:ℝ)^5)

variable {C : ℝ} {L : ℕ}

theorem shell_fall (c : AdjacentBound C) (L : ℕ) :
    ∑ y ∈ Ico (3^L) (3^(L+1)), fall y ≤ 3 * C / ((L+1:ℕ):ℝ)^6 := by
  let k := L+1
  have p := c.2 k (by dsimp [k];omega)
  rw [← half_variation] at p
  have s : Ico (3^L) (3^(L+1)) ⊆ range (3^(k+1)) := by
    intro y m
    exact mem_range.mpr ((mem_Ico.mp m).2.trans_le (Nat.pow_le_pow_right (by decide)
      (by dsimp [k];omega)))
  have a : ∑ y ∈ Ico (3^L) (3^(L+1)), fall y ≤
      2/(3:ℝ)^k * ∑ y ∈ range (3^(k+1)), tritDrop k y := by
    rw [mul_sum]
    refine le_trans (sum_le_sum (fun y m => ?_))
      (sum_le_sum_of_subset_of_nonneg s (fun y _ _ =>
        mul_nonneg (by positivity) (tritDrop_nonneg ..)))
    have q := mem_Ico.mp m
    exact one_fall (congrArg (· + 1) (shell_kk q.1 q.2))
  refine a.trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact p.trans_eq (by rw [pow_succ];dsimp [k];ring)

lemma drop_power {t : ℝ} (p : 0 < t) :
    1 / (t+1)^6 ≤ 1/(5*t^5) - 1/(5*(t+1)^5) := by
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma allowance_drop (c : AdjacentBound C) (l : 1 ≤ L) :
    3 * C / ((L+1:ℕ):ℝ)^6 ≤ allowance C L - allowance C (L+1) := by
  have r := mul_le_mul_of_nonneg_left (drop_power (show (0:ℝ) < L by exact_mod_cast l))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) c.1.le)
  unfold allowance
  push_cast
  simpa only [mul_sub,mul_one_div] using r

theorem finite_fall (c : AdjacentBound C) (l : 1 ≤ L) (n : ℕ) :
    (∑ y ∈ range (3^(L+n)), fall y) + allowance C (L+n) ≤
      (∑ y ∈ range (3^L), fall y) + allowance C L := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [← Nat.add_assoc,← sum_range_add_sum_Ico fall
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ (L+n)))]
    linarith [(shell_fall c (L+n)).trans (allowance_drop c (by omega))]

theorem total_fall (c : AdjacentBound C) (l : 1 ≤ L) :
    (∑' y, fall y) ≤ (∑ y ∈ range (3^L), fall y) + allowance C L := by
  have a : Tendsto (fun n : ℕ => L+n) atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    filter_upwards [eventually_ge_atTop t] with n v
    omega
  have u : Tendsto (fun n : ℕ => 3^(L+n)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 3)).comp a
  refine le_of_tendsto' (fall_sum.hasSum.tendsto_sum_nat.comp u) fun n => ?_
  have h := c.1
  exact (le_add_of_nonneg_right (by unfold allowance;positivity)).trans (finite_fall c l n)

open Erdos1135.Tao
open Erdos1135.ND.PositiveDensity

/-- An available constant, **not** intended as a practical numerical
estimate at the depths of the example tables. -/
noncomputable def ledgerC : ℝ := explicitSyracuseMixingCoefficient + 1

/-- Specialization of jtsonis, TaoNaturalDensity.h_osc, at adjacent
depths, keeping Lech Mazur's explicit constant in the statement. -/
theorem ledger_bound : AdjacentBound ledgerC := by
  refine ⟨by unfold ledgerC;positivity,fun k p => ?_⟩
  have r := explicitSyracuseMixing_six (k+1) k p (Nat.le_succ k)
  have f : ∑ y ∈ range (3^(k+1)), |h (k+1) y - h k y| =
      3^(k+1) * syracFineScaleOscillation k (k+1) := by
    unfold syracFineScaleOscillation taoZModPowOscillation
    rw [← sum_range_zmod (k+1),mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [zmodPowFiberSum_syracPMFMassVector_eq_projection (Nat.le_succ k),
      taoZModThreeProjection_natCast]
    unfold h zmodPowFiberAverageScale
    rw [← abs_of_pos (show (0:ℝ) < 3^(k+1) by positivity),← abs_mul,
      abs_of_pos (show (0:ℝ) < 3^(k+1) by positivity)]
    congr 1
    push_cast
    field_simp
  rw [f]
  exact mul_le_mul_of_nonneg_left (r.trans (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity))) (by positivity)

noncomputable def cost (C : ℝ) (L : ℕ) := (∑ y ∈ range (3^L), fall y) + allowance C L

theorem cost_anti (c : AdjacentBound C) (l : 1 ≤ L) (r : L ≤ R) :
    cost C R ≤ cost C L := by
  have t := finite_fall c l (R-L)
  rw [Nat.add_sub_of_le r] at t
  exact t

/-!
## A lower estimate that combines signs *before* paying for losses

Colour each integer by one bit. Equalities are required only on the
arrows with source below M. In a finite computation this amounts to
joining the endpoints of each such arrow. At most 2*M+1 entries of
the function are read.
-/

abbrev Colour := ℕ → Bool

def Consistent (M : ℕ) (f : Colour) : Prop :=
  f 1 = true ∧ ∀ x < M, f (T x) = f x

def StableColour (f : Colour) := f 1 = true ∧ ∀ x, f (T x) = f x

noncomputable def colourValue (f : Colour) (x : ℕ) := flag (f x = true) * supply x

noncomputable def finiteBill (M : ℕ) (f : Colour) := ∑ x ∈ range M, colourValue f x

noncomputable def bill (f : Colour) := ∑' x, colourValue f x

noncomputable def basin : Colour := fun x => decide (ReachesOne x)

lemma basin_eq (x : ℕ) : basin x = true ↔ ReachesOne x := by simp [basin]

lemma basin_stable : StableColour basin := by
  refine ⟨(basin_eq 1).mpr ⟨0,rfl⟩,fun x => ?_⟩
  have g : ReachesOne (T x) ↔ ReachesOne x := (shortcut_one x 1).symm
  simp [basin,g]

lemma smaller_cut {f : Colour} (r : R ≤ N) (a : Consistent N f) :
    Consistent R f := ⟨a.1,fun x m => a.2 x (m.trans_le r)⟩

lemma consistent_basin (N : ℕ) : Consistent N basin :=
  ⟨basin_stable.1,fun x _ => basin_stable.2 x⟩

lemma reads_finite {f g : Colour} (a : 1 ≤ N) (e : ∀ i ≤ 2*N, f i = g i) :
    (Consistent N f ↔ Consistent N g) ∧ finiteBill N f = finiteBill N g := by
  have h (x : ℕ) (m : x < N) : T x ≤ 2*N := by
    rcases Nat.even_or_odd x with ⟨v,q⟩|o
    · rw [q,← two_mul,T_even];omega
    have := T_odd o
    omega
  constructor
  · have u (x : ℕ) (m : x < N) : (f (T x) = f x) ↔ (g (T x) = g x) := by
      rw [e _ (h _ m),e x (by omega)]
    rw [Consistent,Consistent,e 1 (by omega)]
    exact and_congr_right fun _ => forall_congr' fun x =>
      forall_congr' fun m => u x m
  refine sum_congr rfl fun x m => ?_
  unfold colourValue
  rw [e x (by have := mem_range.mp m;omega)]

variable {f : Colour}

lemma basin_bill (p : BasinLaw d) : bill basin = scale*d := by
  simp only [bill,colourValue,basin_eq]
  exact good_formula p

lemma stable_includes (e : StableColour f) (p : ReachesOne x) : f x = true := by
  obtain ⟨j,(h : T^[j] x = 1)⟩ := (reachesOne_iff_shortcut x).mp p
  have q : ∀ j, f (T^[j] x) = f x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',e.2,ih]
  rw [← q j,h,e.1]

theorem stable_bill (p : BasinLaw d) (e : StableColour f) : scale*d ≤ bill f := by
  let P := fun x => f x = true
  have g (x : ℕ) : P (T x) ↔ P x := by dsimp [P];rw [e.2]
  have u (x : ℕ) : P (2*x) ↔ P x := (g (2*x)).symm.trans (by rw [T_even])
  obtain ⟨u0,r,_⟩ := odd_limit u 0 (fun _ _ => g _)
  have w : d ≤ u0 := le_of_tendsto_of_tendsto p r (Eventually.of_forall
    (positiveStartsFraction_mono (P:=ReachesOne) (Q:=P) (fun _ h => stable_includes e h)))
  exact (mul_le_mul_of_nonneg_left w scale_pos.le).trans_eq (invariant_formula g r).symm

variable {f : Colour} {F : ℕ → Colour} {q : ℕ → ℕ}

lemma at_bit (a : Tendsto F atTop (𝓝 f)) (x : ℕ) :
    ∀ᶠ n in atTop, F n x = f x := by
  have t := tendsto_pi_nhds.mp a x
  rwa [nhds_discrete,tendsto_pure] at t

lemma cluster_stable (a : Tendsto F atTop (𝓝 f)) (g : Tendsto q atTop atTop)
    (u : ∀ i, Consistent (q i) (F i)) : StableColour f := by
  constructor
  · obtain ⟨i,r⟩ := (at_bit a 1).exists
    exact r.symm.trans (u i).1
  intro x
  obtain ⟨i,⟨r,p⟩,m⟩ := (((at_bit a x).and (at_bit a (T x))).and
    (g.eventually (eventually_gt_atTop x))).exists
  exact p.symm.trans (((u i).2 x m).trans r)

lemma finite_series (N : ℕ) (f : Colour) :
    finiteBill N f = ∑' x, if x < N then colourValue f x else 0 := by
  rw [tsum_eq_sum (s:=range N) fun x e =>
    ite_eq_right (fun g => e (mem_range.mpr g))]
  exact sum_congr rfl fun _ m => (ite_eq_left (mem_range.mp m)).symm

lemma cluster_bill (a : Tendsto F atTop (𝓝 f)) (g : Tendsto q atTop atTop) :
    Tendsto (fun n => finiteBill (q n) (F n)) atTop (𝓝 (bill f)) := by
  simp_rw [finite_series]
  apply tendsto_tsum_of_dominated_convergence supply_summable.norm
  · intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [at_bit a x,g.eventually (eventually_gt_atTop x)] with n r m
    rw [ite_eq_left m,colourValue,colourValue,r]
  refine Eventually.of_forall fun i x => ?_
  split
  · rw [colourValue,norm_mul,Real.norm_eq_abs,abs_of_nonneg (flag_bounds _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (flag_bounds _).2
  rw [norm_zero]
  exact norm_nonneg _

/-- All feasible finite colourings eventually give a score at least
the true basin mass, up to arbitrary error, even with no conjecture. -/
theorem uniform_bill (p : BasinLaw d) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ f, Consistent N f → scale*d - ε < finiteBill N f := by
  by_contra v
  rw [eventually_atTop] at v
  push Not at v
  choose q m F h u using v
  have e : Tendsto q atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [eventually_ge_atTop A] with i t
    exact t.trans (m i)
  obtain ⟨f,φ,g,t⟩ := CompactSpace.tendsto_subseq F
  have a := e.comp g.tendsto_atTop
  have r := cluster_stable t a (fun i => h (φ i))
  have w := le_of_tendsto' (cluster_bill t a) (fun i => u (φ i))
  linarith [stable_bill p r]

theorem basin_series (p : BasinLaw d) :
    Tendsto (fun N => finiteBill N basin) atTop (𝓝 (scale*d)) := by
  rw [← basin_bill p]
  exact cluster_bill (F:=fun _ => basin) (q:=id) tendsto_const_nhds tendsto_id

/-- Only indices at most 2*N can appear on either end of a read arrow. -/
def extendRow (N : ℕ) (g : Fin (2*N+1) → Bool) : Colour :=
  fun x => if l : x < 2*N+1 then g ⟨x,l⟩ else true

noncomputable def rows (N : ℕ) :=
  (univ.image (extendRow N)).filter (Consistent N)

lemma row_of {f : Colour} (a : 1 ≤ N) (p : Consistent N f) :
    ∃ g ∈ rows N, finiteBill N g = finiteBill N f := by
  let v : Fin (2*N+1) → Bool := fun x => f x
  have e : ∀ i ≤ 2*N, extendRow N v i = f i := by
    intro i r
    simp [extendRow,v,show i < 2*N+1 by omega]
  have u := reads_finite a e
  exact ⟨extendRow N v,mem_filter.mpr ⟨mem_image.mpr ⟨v,mem_univ _,rfl⟩,u.1.mpr p⟩,u.2⟩

lemma rows_nonempty (N : ℕ) : (rows N).Nonempty := by
  by_cases e : N = 0
  · subst N
    exact ⟨extendRow 0 (fun _ => true),mem_filter.mpr
      ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,by simp [Consistent,extendRow]⟩⟩
  obtain ⟨g,m,_⟩ := row_of (by omega : 1 ≤ N) (consistent_basin N)
  exact ⟨g,m⟩

noncomputable def leastBill (N : ℕ) := (rows N).inf' (rows_nonempty N) (finiteBill N)

theorem minimum_attained (N : ℕ) :
    ∃ f, Consistent N f ∧ leastBill N = finiteBill N f := by
  obtain ⟨f,m,q⟩ := Finset.exists_mem_eq_inf' (rows_nonempty N) (finiteBill N)
  exact ⟨f,(mem_filter.mp m).2,q⟩

theorem minimum_le {f : Colour} (a : 1 ≤ N) (p : Consistent N f) :
    leastBill N ≤ finiteBill N f := by
  obtain ⟨g,m,q⟩ := row_of a p
  rw [← q]
  exact Finset.inf'_le _ m

/-- This limit holds even if some positive integer never reaches 1. -/
theorem minimum_limit (p : BasinLaw d) :
    Tendsto leastBill atTop (𝓝 (scale*d)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [uniform_bill p _ he, (Metric.tendsto_nhds.mp (basin_series p)) _ he,
      eventually_ge_atTop 1] with N l h u
  obtain ⟨f,m,q⟩ := minimum_attained N
  rw [Real.dist_eq,abs_lt] at h ⊢
  constructor
  · rw [q]
    linarith [l f m]
  linarith [h.2,minimum_le u (consistent_basin N)]

lemma colour_le (f : Colour) (x : ℕ) : -fall x ≤ colourValue f x := by
  unfold colourValue
  by_cases a : f x = true
  · rw [flag_yes a,one_mul]
    linarith [show -supply x ≤ fall x from le_max_left ..]
  rw [flag_no a,zero_mul]
  exact neg_nonpos.mpr (fall_nonneg _)

lemma finite_monotone (f : Colour) (u : N ≤ R) :
    finiteBill N f + ∑ x ∈ range N, fall x ≤
      finiteBill R f + ∑ x ∈ range R, fall x := by
  simp only [finiteBill,← sum_add_distrib]
  exact sum_le_sum_of_subset_of_nonneg (range_mono u)
    fun x _ _ => by linarith [colour_le f x]

theorem minimum_monotone (a : 1 ≤ N) (u : N ≤ R) :
    leastBill N + ∑ x ∈ range N, fall x ≤
      leastBill R + ∑ x ∈ range R, fall x := by
  obtain ⟨f,p,e⟩ := minimum_attained R
  rw [e]
  exact (add_le_add (minimum_le a (smaller_cut u p)) le_rfl).trans (finite_monotone f u)

/-- The minimum over all assignments satisfying the finitely many
shortcut equations, less a uniform allowance for the unseen terms. -/
noncomputable def lowerAll (C : ℝ) (L : ℕ) :=
  leastBill (3^L) - allowance C L

theorem lower_all_mono (c : AdjacentBound C) (l : 1 ≤ L) (r : L ≤ R) :
    lowerAll C L ≤ lowerAll C R := by
  have q := minimum_monotone (Nat.one_le_pow L 3 (by decide)) (Nat.pow_le_pow_right (by decide) r)
  have f := cost_anti c l r
  unfold cost at f
  unfold lowerAll
  linarith

theorem lower_all_limit (p : BasinLaw d) (C : ℝ) :
    Tendsto (lowerAll C) atTop (𝓝 (scale*d)) := by
  have a : Tendsto (fun n : ℕ => 3^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have f : Tendsto (allowance C) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have t := ((minimum_limit p).comp a).sub f
  rw [sub_zero] at t
  exact t

theorem lower_all_bound (p : BasinLaw d) (c : AdjacentBound C) (l : 1 ≤ L) :
    lowerAll C L ≤ scale*d := by
  refine ge_of_tendsto (lower_all_limit p C) ?_
  filter_upwards [eventually_ge_atTop L] with n a
  exact lower_all_mono c l a

/-!
## A finite optimization using only the two crossing windows

At source cutoff N the only incoming crossings are even. The only
outgoing crossings are odd. No unknown limiting frequency occurs.
-/

def Free (N : ℕ) (g : Colour) : Prop :=
  g 1 = false ∧ ∀ x < N, g (T x) = g x

def flipColour (f : Colour) : Colour := fun x => !(f x)

lemma flip_colour (g : Colour) : Consistent N (flipColour g) ↔ Free N g := by
  simp [Consistent,Free,flipColour]

lemma flip_free (f : Colour) : Free N (flipColour f) ↔ Consistent N f := by
  simp [Consistent,Free,flipColour]

noncomputable def inward (N : ℕ) (f : Colour) :=
  ∑ x ∈ Ico N (2*N), if T x < N then flag (f (T x) = true) * TaoDensity.H x else 0

noncomputable def outward (N : ℕ) (f : Colour) :=
  ∑ x ∈ range N, if N ≤ T x then flag (f x = true) * TaoDensity.H x else 0

theorem crossing {f : Colour} (h : ∀ x < N, f (T x) = f x) :
    finiteBill N f = inward N f - outward N f := by
  let g : ℕ → ℝ := fun x => if x < N then flag (f x = true) else 0
  have e : finiteBill N f = ∑ x ∈ range N, g x * supply x := by
    refine sum_congr rfl fun x m => ?_
    simp only [colourValue,g,ite_eq_left (mem_range.mp m)]
  rw [e,finite_transport (fun x (r : N ≤ x) => ite_eq_right (not_lt.mpr r)) (le_refl _)]
  rw [← sum_range_add_sum_Ico _ (by omega : N ≤ 2*N),add_comm,sub_eq_add_neg]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x m => ?_) ?_
  · have := (mem_Ico.mp m).1
    simp only [ite_eq_right (not_lt.mpr this),sub_zero,ite_mul,zero_mul]
  unfold outward
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun x m => ?_
  have l := mem_range.mp m
  rw [ite_eq_left l,h x l]
  by_cases a : T x < N
  · rw [ite_eq_left a,sub_self,zero_mul,ite_eq_right (not_le.mpr a),neg_zero]
  rw [ite_eq_right a,zero_sub,neg_mul,ite_eq_left (le_of_not_gt a)]

theorem in_window (l : N ≤ x) (q : T x < N) : x = 2*T x ∧ N ≤ 2*T x := by
  have g := (to_gate x (T x)).mp rfl
  omega

theorem out_window (l : x < N) (q : N ≤ T x) : Odd x ∧ 2*N ≤ 3*x+1 := by
  rcases Nat.even_or_odd x with ⟨v,e⟩|o
  · rw [e,← two_mul,T_even] at q
    omega
  have r := T_odd o
  exact ⟨o,by omega⟩

/-- Largest net inward weight on any union of components disjoint
from the marked component. In particular no first-landing search is
needed beyond the boundary. -/
noncomputable def surplus (N : ℕ) := (∑ x ∈ range N, supply x) - leastBill N

lemma flip_bill (N : ℕ) (g : Colour) :
    finiteBill N (flipColour g) = (∑ x ∈ range N, supply x) - finiteBill N g := by
  unfold finiteBill
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases q : g x <;> simp [colourValue,flipColour,q,flag]

theorem crossing_le {g : Colour} (l : 1 ≤ N) (p : Free N g) :
    inward N g - outward N g ≤ surplus N := by
  rw [← crossing p.2,surplus]
  have z := minimum_le l ((flip_colour g).mpr p)
  rw [flip_bill] at z
  linarith

theorem crossing_eq (N : ℕ) :
    ∃ g, Free N g ∧ inward N g - outward N g = surplus N := by
  obtain ⟨f,p,e⟩ := minimum_attained N
  have q := (flip_free f).mpr p
  refine ⟨_,q,?_⟩
  rw [← crossing q.2,flip_bill,e.symm]
  rfl

theorem surplus_nonneg (l : 1 ≤ N) : 0 ≤ surplus N := by
  have r := crossing_le (g:=fun _ => false) l ⟨rfl, fun _ _ => rfl⟩
  simpa [inward,outward,flag] using r

/-- No power-law variation bound or effective modulus enters this limit. -/
theorem surplus_limit (p : BasinLaw d) :
    Tendsto surplus atTop (𝓝 (scale * (1-d))) := by
  have a := supply_summable.hasSum.tendsto_sum_nat
  rw [supply_total] at a
  rw [mul_sub,mul_one]
  exact a.sub (minimum_limit p)

theorem surplus_test :
    Tendsto surplus atTop (𝓝 0) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨d,p⟩ := basin_law
  rw [← full_basin p]
  constructor
  · intro l
    have e := tendsto_nhds_unique (surplus_limit p) l
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left scale_pos.ne')).symm
  intro l
  simpa only [l,sub_self,mul_zero] using surplus_limit p

end CollatzConjecture.FourthLevelFlux
