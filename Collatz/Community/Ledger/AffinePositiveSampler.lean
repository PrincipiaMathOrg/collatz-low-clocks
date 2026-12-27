import Collatz.Community.Ledger.ShortcutBasics
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CollatzConjecture.Pulse
open Finset Filter Topology

noncomputable def rat (t k : ℕ) : ℝ := (t : ℝ) / (max t k : ℕ)
noncomputable def K (t n : ℕ) : ℝ :=
  2 * rat t (3*n) - rat t (6*n) - rat t (2*n)
noncomputable def S (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ n ∈ range (t+1), f n / n * K t n
noncomputable def tick (t k : ℕ) : ℝ := if k ≤ t then 1 else 0
noncomputable def sign (t n : ℕ) : ℝ :=
  2 * tick t (3*n) - tick t (6*n) - tick t (2*n)
noncomputable def F (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ n ∈ range (t+1), f n / n * sign t n

end CollatzConjecture.Pulse

namespace CollatzConjecture.Pulse
open Finset

/-- Outside the open window the three rational terms cancel. -/
theorem K_off (t n : ℕ) (ht : 0 < t) (h : 6*n ≤ t ∨ t ≤ 2*n) : K t n = 0 := by
  unfold K rat
  rcases h with lo | hi
  · have pos : (t : ℝ) ≠ 0 := by positivity
    rw [max_eq_left (by omega : 3*n ≤ t), max_eq_left lo, max_eq_left (by omega : 2*n ≤ t),
      div_self pos]
    ring
  · have hn : 0 < n := by omega
    rw [max_eq_right (by omega : t ≤ 3*n), max_eq_right (by omega : t ≤ 6*n),
      max_eq_right hi]
    push_cast
    field_simp
    ring

theorem K_bounds (t n : ℕ) (ht : 0 < t) : 0 ≤ K t n ∧ K t n ≤ 1 := by
  by_cases off : 6*n ≤ t ∨ t ≤ 2*n
  · rw [K_off t n ht off]
    exact ⟨le_rfl,zero_le_one⟩
  push Not at off
  have hn : 0 < n := by omega
  have low : 2*(n:ℝ) < t := by exact_mod_cast off.2
  have high : (t:ℝ) < 6*n := by exact_mod_cast off.1
  unfold K rat
  rw [max_eq_right off.1.le, max_eq_left off.2.le, div_self (by positivity : (t:ℝ) ≠ 0)]
  rcases le_total t (3*n) with left | right
  · have mid : (t:ℝ) ≤ 3*n := by exact_mod_cast left
    rw [max_eq_right left]
    push_cast
    constructor <;> field_simp <;> linarith
  · rw [max_eq_left right, div_self (by positivity : (t:ℝ) ≠ 0)]
    push_cast
    constructor <;> field_simp <;> linarith

theorem S_bound (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1)
    (t : ℕ) (ht : 0 < t) : |S f t| ≤ 12 := by
  have term (n : ℕ) : |f n / n * K t n| ≤ 6 / (t:ℝ) := by
    obtain ⟨lo,hi⟩ := K_bounds t n ht
    have pos : 0 ≤ f n / n := div_nonneg (hf n).1 (Nat.cast_nonneg _)
    rw [abs_of_nonneg (mul_nonneg pos lo)]
    by_cases small : 6*n ≤ t
    · rw [K_off t n ht (.inl small),mul_zero]
      positivity
    have hn : 0 < n := by omega
    have le : (t:ℝ) ≤ 6*n := by exact_mod_cast (show t ≤ 6*n by omega)
    calc
      _ ≤ f n / n := mul_le_of_le_one_right pos hi
      _ ≤ 1 / (n:ℝ) := div_le_div_of_nonneg_right (hf n).2 (Nat.cast_nonneg _)
      _ ≤ 6 / (t:ℝ) := by field_simp; linarith
  unfold S
  have one : (1:ℝ) ≤ t := by exact_mod_cast ht
  calc
    _ ≤ ∑ n ∈ range (t+1), |f n / n * K t n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ range (t+1), 6 / (t:ℝ) := sum_le_sum (fun n _ => term n)
    _ ≤ 12 := by
      rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      field_simp
      linarith

#print axioms K_bounds
#print axioms K_off
#print axioms S_bound
end CollatzConjecture.Pulse

namespace CollatzConjecture.Pulse
open Finset

private theorem sampler_rat (t k : ℕ) (ht : 0 < t) :
    rat t k - (t : ℝ) / (t+1 : ℝ) * rat (t+1) k = (1 / (t+1 : ℝ)) * tick t k := by
  by_cases h : k ≤ t
  · simp only [rat, tick, ite_eq_left h, max_eq_left h, max_eq_left (show k ≤ t+1 by omega),
      Nat.cast_add, Nat.cast_one]
    have hp : (0:ℝ) < t := by exact_mod_cast ht
    field_simp
    ring
  · have hk : t+1 ≤ k := by omega
    have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    simp only [rat, tick, ite_eq_right h, max_eq_right hk, max_eq_right (Nat.le_of_lt (lt_of_not_ge h)),
      Nat.cast_add, Nat.cast_one]
    field_simp
    ring

private theorem sampler_last (t : ℕ) (ht : 0 < t) : K t t = 0 := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  simp only [K,rat,max_eq_right (show t ≤ 3*t by omega),max_eq_right (show t ≤ 6*t by omega),
    max_eq_right (show t ≤ 2*t by omega)]
  push_cast
  field_simp
  ring

theorem sampler_step (f : ℕ → ℝ) (t : ℕ) (ht : 0 < t) :
    S f t - (t : ℝ) / (t+1 : ℝ) * S f (t+1) = (1 / (t+1 : ℝ)) * F f t := by
  have last : S f (t+1) = ∑ n ∈ range (t+1), f n / n * K (t+1) n := by
    rw [S, sum_range_succ, sampler_last _ (Nat.succ_pos _), mul_zero, add_zero]
  rw [last, S, F, mul_sum, mul_sum, ←sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold K sign
  linear_combination
    (2 * (f n / n)) * sampler_rat t (3*n) ht -
    (f n / n) * sampler_rat t (6*n) ht -
    (f n / n) * sampler_rat t (2*n) ht

#print axioms sampler_step
end CollatzConjecture.Pulse

namespace CollatzConjecture.Pulse
open Finset

noncomputable def shell (f : ℕ → ℝ) (k t : ℕ) : ℝ :=
  ∑ n ∈ range (2*t+1), if t < k*n ∧ k*n ≤ 2*t then f n / n else 0

private theorem shell_pad (f : ℕ → ℝ) (t : ℕ) :
    F f t = ∑ n ∈ range (2*t+1), f n / n * sign t n := by
  unfold F
  apply sum_subset (range_mono (by omega : t+1 ≤ 2*t+1))
  intro n _ hn
  rw [mem_range] at hn
  simp only [sign, tick, ite_eq_right (show ¬3*n ≤ t by omega),
    ite_eq_right (show ¬6*n ≤ t by omega), ite_eq_right (show ¬2*n ≤ t by omega),
    mul_zero, sub_zero]

private theorem shell_tick (t x : ℕ) (a : ℝ) :
    (if t < x ∧ x ≤ 2*t then a else 0) = a * (tick (2*t) x - tick t x) := by
  unfold tick
  split_ifs <;> first | omega | ring

theorem flux_difference (f : ℕ → ℝ) (t : ℕ) :
    F f (2*t) - F f t = 2 * shell f 3 t - shell f 6 t - shell f 2 t := by
  rw [shell_pad f t,F,shell,shell,shell,mul_sum,
    ←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [shell_tick,shell_tick,shell_tick]
  unfold sign
  ring

#print axioms flux_difference
end CollatzConjecture.Pulse

namespace CollatzConjecture.Pulse
open Finset

noncomputable def oddSide (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ n ∈ range (2*t+1),
    if t < 3*n ∧ 3*n ≤ 2*t ∧ n%2=1 then 2 * f ((3*n+1)/2) / n else 0

private theorem double_shell (f : ℕ → ℝ) (t : ℕ)
    (he : ∀ m : ℕ, t < 6*m → f (2*m) = f m) :
    shell f 6 t = ∑ n ∈ range (2*t+1),
      if t < 3*n ∧ 3*n ≤ 2*t ∧ n%2=0 then 2 * f n / n else 0 := by
  unfold shell
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun m _ => 2*m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter,mem_range] at hm ⊢
    omega
  · intro a _ b _ eq
    omega
  · intro n hn
    simp only [mem_filter,mem_range] at hn
    refine ⟨n/2,?_,by omega⟩
    simp only [mem_filter,mem_range]
    omega
  · intro m hm
    rw [he m (mem_filter.mp hm).2.1,Nat.cast_mul,Nat.cast_ofNat,
      mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- The even terms cancel exactly after halving their indices. -/
theorem parity_split (f : ℕ → ℝ) (t : ℕ)
    (he : ∀ m : ℕ, t < 6*m → f (2*m) = f m)
    (ho : ∀ n : ℕ, t < 3*n → n%2=1 → f n = f ((3*n+1)/2)) :
    2 * shell f 3 t - shell f 6 t = oddSide f t := by
  rw [double_shell f t he,shell,mul_sum,← sum_sub_distrib,oddSide]
  apply sum_congr rfl
  intro n _
  by_cases hit : t < 3*n ∧ 3*n ≤ 2*t
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [hit.1,hit.2,h,mul_div_assoc]
    · simp [hit.1,hit.2,h,ho n hit.1 h,mul_div_assoc]
  · simp [← and_assoc,hit]

#print axioms parity_split
end CollatzConjecture.Pulse

namespace CollatzConjecture.Pulse
open Filter Topology

private theorem inc (f : ℕ → ℝ) (p ε : ℝ) {t : ℕ} (ht : 0 < t)
    (h : |F f t - p| ≤ ε) :
    (|S f t - p| - ε) / (t:ℝ) ≤ (|S f (t+1) - p| - ε) / ((t:ℝ)+1) := by
  have tp : (0:ℝ) < t := by exact_mod_cast ht
  have eq := sampler_step f t ht
  field_simp at eq
  have e : ((t:ℝ)+1) * (S f t - p) = (t:ℝ) * (S f (t+1)-p) + (F f t-p) := by
    linarith
  have a := abs_add_le ((t:ℝ) * (S f (t+1)-p)) (F f t-p)
  rw [← e,abs_mul,abs_mul,abs_of_pos tp,abs_of_pos (show 0 < (t:ℝ)+1 by positivity)] at a
  rw [div_le_div_iff₀ tp (by positivity)]
  linarith

theorem sampler_envelope (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1)
    {p ε : ℝ} {t : ℕ} (ht : 0 < t) (h : ∀ u ≥ t, |F f u - p| ≤ ε) :
    |S f t - p| ≤ ε := by
  let g (u : ℕ) := (|S f u - p| - ε) / (u:ℝ)
  have mono : ∀ u ≥ t, g t ≤ g u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact le_rfl
    | succ u hu ih =>
      apply ih.trans
      simp only [g,Nat.cast_succ]
      exact inc f p ε (ht.trans_le hu) (h u hu)
  have lim : Tendsto (fun u : ℕ => (12 + |p| - ε) / (u:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop.2 fun b => by
      obtain ⟨N,hN⟩ := exists_nat_gt b
      exact (eventually_ge_atTop N).mono fun n hn => hN.le.trans (by exact_mod_cast hn))
  have neg : g t ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop t] with u hu
    apply (mono u hu).trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sub_le_sub ((abs_sub _ _).trans
      (add_le_add (S_bound f hf u (ht.trans_le hu)) le_rfl)) le_rfl
  have tp : (0:ℝ) < t := by exact_mod_cast ht
  have hh := (div_le_iff₀ tp).mp neg
  linarith

private theorem flux_bound (f : ℕ → ℝ) {p ε : ℝ} {t : ℕ} (ht : 0 < t)
    (d : ℕ → ℝ) (hd : ∀ u ≥ t, 0 ≤ d u ∧ d u ≤ ε)
    (hlim : Tendsto (F f) atTop (𝓝 p))
    (herr : ∀ u ≥ t, |F f (2*u) - F f u| ≤ d u - d (2*u)) :
    |F f t - p| ≤ ε := by
  let u (j : ℕ) := 2^j * t
  have hu (j : ℕ) : t ≤ u j := Nat.le_mul_of_pos_left _ (by positivity)
  have law (j : ℕ) : u (j+1) = 2 * u j := by simp [u,pow_succ]; ring
  have go (j : ℕ) : |F f t - F f (u j)| ≤ d t - d (u j) := by
    induction j with
    | zero => simp [u]
    | succ j ih =>
      rw [law]
      refine (abs_sub_le _ (F f (u j)) _).trans ?_
      rw [abs_sub_comm (F f (u j))]
      linarith [herr (u j) (hu j)]
  have mono : StrictMono u := strictMono_nat_of_lt_succ (fun j => by
    rw [law]; have := hu j; omega)
  have lim : Tendsto (fun j => |F f t - F f (u j)|) atTop (𝓝 |F f t - p|) :=
    (tendsto_const_nhds.sub (hlim.comp mono.tendsto_atTop)).abs
  exact le_of_tendsto lim (Eventually.of_forall fun j =>
    (go j).trans ((sub_le_self _ (hd _ (hu j)).1).trans (hd t le_rfl).2))

theorem sampler_of_flux (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1)
    {p ε : ℝ} {t : ℕ} (ht : 0 < t)
    (d : ℕ → ℝ) (hd : ∀ u ≥ t, 0 ≤ d u ∧ d u ≤ ε)
    (hlim : Tendsto (F f) atTop (𝓝 p))
    (herr : ∀ u ≥ t, |F f (2*u) - F f u| ≤ d u - d (2*u)) :
    |S f t - p| ≤ ε :=
  sampler_envelope f hf ht fun _ hu => flux_bound f (ht.trans_le hu) d
    (fun v hv => hd v (hu.trans hv)) hlim (fun v hv => herr v (hu.trans hv))

#print axioms sampler_of_flux
end CollatzConjecture.Pulse

namespace CollatzConjecture.Pulse
open Filter Topology

/-- The surviving analytic input is the discrepancy on class 2 modulo 3.
At t = 3X, the sampler uses n in (X/2,3X/2). The limiting flux p already
includes the factor log(4/3). -/
theorem sampler_of_odd (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1)
    {p ε : ℝ} {t : ℕ} (ht : 0 < t)
    (he : ∀ m : ℕ, t < 6*m → f (2*m) = f m)
    (ho : ∀ n : ℕ, t < 3*n → n%2=1 → f n = f ((3*n+1)/2))
    (d : ℕ → ℝ) (hd : ∀ u ≥ t, 0 ≤ d u ∧ d u ≤ ε)
    (hlim : Tendsto (F f) atTop (𝓝 p))
    (herr : ∀ u ≥ t, |oddSide f u - shell f 2 u| ≤ d u - d (2*u)) :
    |S f t - p| ≤ ε := by
  apply sampler_of_flux f hf ht d hd hlim
  intro u hu
  rw [flux_difference,parity_split f u (fun m h => he m (hu.trans_lt h))
    (fun n h => ho n (hu.trans_lt h))]
  exact herr u hu

#print axioms sampler_of_odd
end CollatzConjecture.Pulse
