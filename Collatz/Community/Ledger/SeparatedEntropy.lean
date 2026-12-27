
import Mathlib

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
# Supporting lines for the two-level projection argument

Based on Alfred Rossi, Principia n-0ae1491b6a, sections 3-5, and
Anton Shakov n-1817f3c046. All logs are natural. This file sharpens
the entropy bound used in (5) and gives an abstract certificate
for combining the estimates (5) and (8) of the former note.

* reed_support_two and reed_support_three give a family of affine
  upper bounds for entropy as a function of mismatch probability.
  The parameter is a ratio r >= 1 in the binary case or r >= 4
  in the ternary case. They hold on the entire closed simplex.
* reed_conjugate bounds the signed-record entropy plus a linear
  term. reed_contradiction sums the inequalities with arbitrary
  nonnegative weights. It allows a different supporting line at
  every index and coordinate, with rounding upwards in the tilt.
* reed_delete treats the deletion iteration of n-7b4253fed3,
  also due to Alfred Rossi. The old and new charges may differ.
* reed_groups, reed_moving and reed_climbs check scalar inequalities
  in the window and climb argument n-b4d01438ad with six rounds of
  updated charges. No claim of an effective starting period.
* reed_rate proves the conversion from the rational charges
  0.54848 and 0.82990 to an exponent strictly below 1/2.51.

The geometric projection, information-theoretic reduction to (5)
and (8), and finite verification of the array of charges remain
external inputs. There is no claim to a formalized cycle bound.
-/

namespace CollatzConjecture.Ceiling.SeparatedEntropy
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {A B C D E G X Y Q p b w h c : ℝ} {ι : Type*}

/-- The nonblank symbols carry total multiplicity Q. -/
noncomputable def reedD (Q p : ℝ) :=
  -p * Real.log (p/Q) - (1-p)*Real.log (1-p)

noncomputable def reedSoft (Q Y : ℝ) := Real.log (1+Q*Real.exp Y)

lemma reed_kl (x y : ℝ) (u : 0 ≤ x) (v : 0 < y) :
    x*(Real.log y-Real.log x) ≤ y-x := by
  rcases u.eq_or_lt with rfl|a
  · simpa only [zero_mul,sub_zero] using v.le
  rw [← Real.log_div v.ne' a.ne']
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos v a)) a.le).trans_eq ?_
  rw [mul_sub,mul_one,mul_div_cancel₀ _ a.ne']

theorem reed_conjugate (q : 0 < Q) (u : 0 ≤ p) (v : p ≤ 1) (Y : ℝ) :
    reedD Q p + Y*p ≤ reedSoft Q Y := by
  let Z := 1+Q*Real.exp Y
  have g : 0 < Z := by unfold Z;positivity
  have z : Q*Real.exp Y/Z + 1/Z = 1 := by rw [← add_div,add_comm];exact div_self g.ne'
  have r := reed_kl p (Q*Real.exp Y/Z) u (by positivity)
  have f := reed_kl (1-p) (1/Z) (sub_nonneg.mpr v) (by positivity)
  rw [Real.log_div (by positivity) g.ne',Real.log_mul q.ne' (by positivity),Real.log_exp] at r
  rw [Real.log_div one_ne_zero g.ne',Real.log_one] at f
  change reedD Q p + Y*p ≤ Real.log Z
  rcases u.eq_or_lt with e|e
  · subst p
    simp only [reedD,neg_zero,zero_mul,sub_zero,Real.log_one,mul_zero]
    rw [add_zero]
    exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [reedD,Real.log_div e.ne' q.ne']
  linarith only [r,f,z]

lemma reed_line (q : 0 < Q) (u : 0 ≤ p) (v : p ≤ 1)
    (b0 : 0 ≤ b) (l : X ≤ b*Y) :
    b*reedD Q p + X*p ≤ b*reedSoft Q Y := by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right l u)) ?_
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (reed_conjugate q u v Y) b0

end CollatzConjecture.Ceiling.SeparatedEntropy

namespace CollatzConjecture.Ceiling.SeparatedEntropy
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {A B C D E G X Y Q p b w h c : ℝ} {ι : Type*}

noncomputable def reedLater (N : ℕ) (W : ℕ → ℝ) (i : ℕ) :=
  ∑ t ∈ range N, if i < t then W t else 0

lemma reed_later_nn {W : ℕ → ℝ} (f : ∀ t ∈ range N, 0 ≤ W t) (i : ℕ) :
    0 ≤ reedLater N W i :=
  sum_nonneg fun _ m => ite_nonneg (f _ m) le_rfl

/-- Only weights strictly after i pay the i-th increment. -/
theorem reed_later (N : ℕ) (W F : ℕ → ℝ) (h : F 0=0) :
    ∑ t ∈ range N, W t*F t =
      ∑ i ∈ range N, reedLater N W i * (F (i+1)-F i) := by
  simp only [reedLater,sum_mul]
  rw [sum_comm (s:=range N) (t:=range N)
    (f:=fun i t => (if i < t then W t else 0) * (F (i+1)-F i))]
  refine sum_congr rfl fun t m => ?_
  have g : (range N).filter (fun i => i < t) = range t := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    have := mem_range.mp m
    omega
  simp only [ite_mul,zero_mul,← sum_filter,g,← mul_sum,sum_range_sub F,h,sub_zero]

lemma reed_accrue (N : ℕ) (W F : ℕ → ℝ) (h : F 0=0) (v : ∀ t ∈ range N, 0 ≤ W t)
    (G : ℕ → ℝ) (u : ∀ i ∈ range N, F (i+1) - F i ≤ G i) :
    ∑ t ∈ range N, W t*F t ≤
      ∑ i ∈ range N, reedLater N W i * G i := by
  rw [reed_later N W F h]
  exact sum_le_sum fun i m => mul_le_mul_of_nonneg_left (u _ m) (reed_later_nn v i)

end CollatzConjecture.Ceiling.SeparatedEntropy

namespace CollatzConjecture.Ceiling.SeparatedEntropy
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {A B C D E G X Y Q p b w h c : ℝ} {ι : Type*}

/-- Weighted versions of the two chain-rule bounds. No sign
assumption is needed on the trial increments G. -/
theorem reed_budget (N : ℕ) (S : Finset ι) (W F : ℕ → ℝ)
    (G J : ℕ → ι → ℝ) (A : ι → ℝ)
    (w : ∀ i ∈ range N, 0 ≤ W i) (z : F 0=0)
    (g : ∀ i ∈ range N, F (i+1)-F i ≤ ∑ j ∈ S, G i j)
    (v : ∀ i ∈ range N, ∑ j ∈ S, A j ≤ F i + ∑ j ∈ S, J i j) :
    (∑ i ∈ range N, W i)*(∑ j ∈ S, A j) ≤
      ∑ j ∈ S, ∑ i ∈ range N, (reedLater N W i * G i j + W i * J i j) := by
  have b := reed_accrue N W F z w _ g
  have d := sum_le_sum (s:=range N) fun i m => mul_le_mul_of_nonneg_left (v i m) (w i m)
  simp only [← sum_mul] at d
  simp only [mul_add,sum_add_distrib] at d
  refine d.trans ((add_le_add_left b _).trans_eq ?_)
  rw [sum_comm]
  simp only [mul_sum,sum_add_distrib]

lemma reed_single (q : 0 < Q) (g : 0 ≤ p) (e : p ≤ 1) (u : 0 ≤ w*D)
    (l : X*c - w*E*A ≤ w*D*Y) :
    X*(B+c*p) + w*(D*reedD Q p - E*A*p) ≤ X*B + w*D*reedSoft Q Y := by
  linarith only [reed_line q g e u l]

/-- A certificate against the family of inequalities. In the
application F and A are scaled by M/h relative to (8), and G by
the same scaling relative to (5). D is 1-i/h and E is 1-i/M. -/
theorem reed_contradiction (N : ℕ) (S : Finset ι) (vS : S.Nonempty)
    (W F D E : ℕ → ℝ) (B C P Y : ℕ → ι → ℝ) (Q A : ι → ℝ) (h : ℝ)
    (w : ∀ i ∈ range N, 0 ≤ W i) (z : F 0=0)
    (q : ∀ j ∈ S, 0 < Q j) (d : ∀ i ∈ range N, 0 ≤ D i)
    (p : ∀ i ∈ range N, ∀ j ∈ S, P i j ∈ Set.Icc (0:ℝ) 1)
    (g : ∀ i ∈ range N, F (i+1)-F i ≤
      ∑ j ∈ S, (B i j + C i j * P i j) / h)
    (u : ∀ i ∈ range N, ∑ j ∈ S, A j ≤ F i +
      ∑ j ∈ S, (D i * reedD (Q j) (P i j) - E i*A j*P i j))
    (l : ∀ i ∈ range N, ∀ j ∈ S, reedLater N W i / h*C i j - W i*E i*A j ≤
      W i*D i*Y i j)
    (a : ∀ j ∈ S, (∑ i ∈ range N, (reedLater N W i / h*B i j +
      W i*D i*reedSoft (Q j) (Y i j))) < (∑ i ∈ range N, W i)*A j) :
    False := by
  have t := reed_budget N S W F
    (fun i j => (B i j+C i j*P i j)/h)
    (fun i j => D i*reedD (Q j) (P i j) - E i*A j*P i j) A w z g u
  rw [mul_sum] at t
  refine t.not_gt (sum_lt_sum_of_nonempty vS fun j m => ?_)
  refine lt_of_le_of_lt (sum_le_sum fun i k => ?_) (a j m)
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  exact reed_single (q j m) (p i k j m).1 (p i k j m).2
    (mul_nonneg (w i k) (d i k)) (l i k j m)

end CollatzConjecture.Ceiling.SeparatedEntropy

namespace CollatzConjecture.Ceiling.SeparatedEntropy
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {A B C D E G X Y Q p b w h c : ℝ} {ι : Type*}

/-- The factor 1.0001 is the guard on the total projection length.
This last conversion from the two charges needs no numerical data
outside the kernel. -/
theorem reed_251 :
    let β := Real.log 3 / Real.log 2
    let a₂ : ℝ := 54848/100000
    let a₃ : ℝ := 82990/100000
    10001/10000*((2*β-3)*a₂ + (2-β)*a₃) < 100/251 * Real.log 3 := by
  dsimp only
  have p := Real.log_two_gt_d9
  have u : Real.log 3 / Real.log 2 < 158496251/100000000 := by
    rw [div_lt_iff₀ (by linarith : 0 < Real.log 2)]
    linarith only [p,Real.log_three_lt_d9]
  linarith only [u,Real.log_three_gt_d9]

/-- A rational rate strictly below 1/2.51. -/
theorem reed_rate :
    10001/10000*((2*(Real.log 3/Real.log 2)-3)*(54848/100000) +
      (2-Real.log 3/Real.log 2)*(82990/100000)) / Real.log 3 <
        398398/1000000 ∧ (398398/1000000:ℝ)*(251/100) < 1 := by
  constructor
  · have p := Real.log_two_gt_d9
    have u : Real.log 3 / Real.log 2 < 158496251/100000000 := by
      rw [div_lt_iff₀ (by linarith : 0 < Real.log 2)]
      linarith only [p,Real.log_three_lt_d9]
    rw [div_lt_iff₀ (by linarith [Real.log_three_gt_d9] : 0 < Real.log 3)]
    linarith only [u,Real.log_three_gt_d9]
  norm_num

end CollatzConjecture.Ceiling.SeparatedEntropy

namespace CollatzConjecture.Ceiling.SeparatedEntropy
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {A B C D E G X Y Q p b w h c : ℝ} {ι : Type*}

open Real Set
variable {x y z a t r s d : ℝ}

noncomputable def reedLog (t : ℝ) := log t - log (1-t)
noncomputable def reedSlope (t : ℝ) := 1/(t*(1-t))

lemma reed_log_deriv (p : 0 < t) (u : t < 1) :
    HasDerivAt reedLog (reedSlope t) t := by
  have v := sub_pos.mpr u
  have a := (Real.hasDerivAt_log p.ne').sub
    (((hasDerivAt_id' t).const_sub (1:ℝ)).log v.ne')
  convert a using 1
  · rfl
  unfold reedSlope
  field_simp
  ring

lemma reed_mvt (p : 0 < x) (q : x < y) (u : y < 1) :
    ∃ t ∈ Ioo x y, reedLog y - reedLog x = reedSlope t * (y-x) := by
  have c : ContinuousOn reedLog (Icc x y) :=
    fun t h => (reed_log_deriv (p.trans_le h.1) (h.2.trans_lt u)).continuousAt.continuousWithinAt
  obtain ⟨t,h,v⟩ := exists_hasDerivAt_eq_slope reedLog reedSlope q c
    (fun t h => reed_log_deriv (p.trans h.1) (h.2.trans u))
  exact ⟨t,h,((eq_div_iff (sub_pos.mpr q).ne').mp v).symm⟩

lemma reed_slope_mono (p : 1/2 ≤ x) (q : x ≤ y) (u : y < 1) :
    reedSlope x ≤ reedSlope y := by
  have v : 0 < y := by linarith
  exact one_div_le_one_div_of_le (mul_pos v (sub_pos.mpr u))
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr q) (show 0 ≤ x+y-1 by linarith)])

lemma reed_half : reedLog (1/2) = 0 := by
  rw [reedLog,show (1:ℝ)-1/2=1/2 by norm_num,sub_self]

lemma reed_tilt (p : 1/2 < x) (q : x < y) (u : y < 1) :
    reedLog x * (2*y-1) ≤ reedLog y * (2*x-1) := by
  obtain ⟨a,g,b⟩ := reed_mvt (by norm_num : (0:ℝ)<1/2) p (q.trans u)
  obtain ⟨t,h,w⟩ := reed_mvt (by linarith : 0 < x) q u
  have l := reed_slope_mono g.1.le (g.2.trans h.1).le (h.2.trans u)
  rw [reed_half,sub_zero] at b
  have z := mul_le_mul_of_nonneg_right l (mul_nonneg
    (sub_nonneg.mpr p.le) (sub_nonneg.mpr q.le))
  linear_combination 2*z + (2*y-2*x)*b - (2*x-1)*w

lemma reed_lower (p : 1/2 < x) (q : x < 1) :
    2*(2*x-1) ≤ reedLog x := by
  obtain ⟨t,h,b⟩ := reed_mvt (by norm_num : (0:ℝ)<1/2) p q
  have l := reed_slope_mono (by norm_num : (1/2:ℝ) ≤ 1/2) h.1.le (h.2.trans q)
  rw [reed_half,sub_zero] at b
  have z := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr p.le)
  rw [show reedSlope (1/2) = 4 by norm_num [reedSlope]] at z
  linarith only [b,z]

end CollatzConjecture.Ceiling.SeparatedEntropy

namespace CollatzConjecture.Ceiling.SeparatedEntropy
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {A B C D E G X Y Q p b w h c : ℝ} {ι : Type*}

open Real Set
variable {x y z a t r s d : ℝ}

/-- s is the slope of log odds against 2t-1. The endpoint s=2
at x=1/2 is included. -/
def ReedRef (x s : ℝ) :=
  x = 1/2 ∧ s=2 ∨ 1/2 < x ∧ x < 1 ∧ s*(2*x-1) = reedLog x

lemma ReedRef.range (g : ReedRef x s) : 1/2 ≤ x ∧ x < 1 := by
  rcases g with ⟨rfl,_⟩|h
  · norm_num
  exact ⟨h.1.le,h.2.1⟩

lemma ReedRef.line (g : ReedRef x s) : s*(2*x-1) = reedLog x := by
  rcases g with ⟨rfl,rfl⟩|h
  · rw [reed_half]
    norm_num
  exact h.2.2

lemma ReedRef.up (g : ReedRef x s) (l : 1/2 < t) (u : t < x) :
    reedLog t ≤ s*(2*t-1) := by
  apply le_of_mul_le_mul_right _ (show 0 < 2*x-1 by linarith)
  refine (reed_tilt l u g.range.2).trans_eq ?_
  rw [← g.line]
  ring

lemma ReedRef.down (g : ReedRef x s) (l : x < t) (u : t < 1) :
    s*(2*t-1) ≤ reedLog t := by
  rcases g with ⟨rfl,rfl⟩|⟨p,_,q⟩
  · exact reed_lower l u
  apply le_of_mul_le_mul_right _ (show 0 < 2*x-1 by linarith)
  rw [mul_right_comm,q]
  exact reed_tilt p l u

noncomputable def reedBinary (s t : ℝ) := binEntropy t+s*(t^2-t)

lemma reed_binary_deriv (s : ℝ) (p : 0 < t) (q : t < 1) :
    HasDerivAt (reedBinary s) (s*(2*t-1) - reedLog t) t := by
  have g := (hasDerivAt_binEntropy p.ne' q.ne).add
    ((((hasDerivAt_id' t).pow 2).sub (hasDerivAt_id' t)).const_mul s)
  convert g using 1
  · rfl
  unfold reedLog
  norm_num
  ring

lemma reed_between (s : ℝ) (p : 1/2 ≤ x) (q : x < y) (u : y ≤ 1) :
    ∃ t ∈ Ioo x y, reedBinary s y - reedBinary s x = (s*(2*t-1)-reedLog t)*(y-x) := by
  have c : Continuous (reedBinary s) := by unfold reedBinary;fun_prop
  obtain ⟨t,h,v⟩ := exists_hasDerivAt_eq_slope (reedBinary s) (fun t => s*(2*t-1)-reedLog t)
    q c.continuousOn (fun t h => reed_binary_deriv s (by linarith [h.1]) (h.2.trans_le u))
  exact ⟨t,h,((eq_div_iff (sub_pos.mpr q).ne').mp v).symm⟩

lemma reed_binary_right (g : ReedRef x s) (p : 1/2 ≤ t) (u : t ≤ 1) :
    reedBinary s t ≤ reedBinary s x := by
  rcases lt_trichotomy t x with r|rfl|r
  · obtain ⟨a,h,v⟩ := reed_between s p r g.range.2.le
    exact sub_nonneg.mp (v.trans_ge (mul_nonneg
      (sub_nonneg.mpr (g.up (p.trans_lt h.1) h.2)) (sub_nonneg.mpr r.le)))
  · exact le_rfl
  obtain ⟨a,h,v⟩ := reed_between s g.range.1 r u
  exact sub_nonpos.mp (v.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (g.down h.1 (h.2.trans_le u))) (sub_nonneg.mpr r.le)))

theorem reed_binary (g : ReedRef x s) (p : 0 ≤ t) (u : t ≤ 1) :
    binEntropy t ≤ binEntropy x + reedLog x*(x-t)-s*(x-t)^2 := by
  have v : reedBinary s t ≤ reedBinary s x := by
    rcases le_total (1/2) t with h|h
    · exact reed_binary_right g h u
    have d := reed_binary_right g (show 1/2 ≤ 1-t by linarith) (by linarith)
    rw [reedBinary,binEntropy_one_sub,show (1-t)^2-(1-t) = t^2-t by ring] at d
    exact d
  rw [← g.line]
  unfold reedBinary at v
  linarith only [v]

end CollatzConjecture.Ceiling.SeparatedEntropy

namespace CollatzConjecture.Ceiling.SeparatedEntropy
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {A B C D E G X Y Q p b w h c : ℝ} {ι : Type*}

open Real Set
variable {x y z a t r s d : ℝ}

theorem reed_two (g : ReedRef x (2*c)) (p : 0 ≤ t) (u : t ≤ 1) :
    binEntropy t - c*(1-t^2-(1-t)^2) ≤ binEntropy x - c*(1-x^2-(1-x)^2) := by
  have v := reed_binary g p u
  rw [← g.line] at v
  linarith only [v]

lemma reed_third : reedLog (2/3) = log 2 := by
  rw [reedLog,← log_div (by norm_num) (by norm_num)]
  norm_num

lemma reed_strong (g : ReedRef x s) (h : 2/3 ≤ x) :
    3*log 2 ≤ s := by
  rcases h.eq_or_lt with rfl|e
  · have l := g.line
    rw [reed_third] at l
    linarith
  have l := g.up (by norm_num : (1/2:ℝ) < 2/3) e
  rw [reed_third] at l
  linarith

lemma reed_three_c (g : ReedRef x s) (h : 2/3 ≤ x)
    (l : c*(3*x-1) = reedLog x + log 2) :
    0 ≤ s - 3*c/2 := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 3*x-1 by linarith)
  linarith only [reed_strong g h,g.line,l]

noncomputable def reedTail (c x : ℝ) :=
  binEntropy x+(1-x)*log 2 - c*(1-x^2-(1-x)^2/2)

lemma reed_three_tail (g : ReedRef x s) (h : 2/3 ≤ x)
    (l : c*(3*x-1) = reedLog x + log 2) (p : 0 ≤ t) (u : t ≤ 1) :
    reedTail c t ≤ reedTail c x := by
  have v := reed_binary g p u
  have z := mul_nonneg (reed_three_c g h l) (sq_nonneg (x-t))
  rw [show reedLog x = c*(3*x-1) - log 2 by linarith only [l]] at v
  unfold reedTail
  linarith only [v,z]

noncomputable def reedF (c x : ℝ) := negMulLog x+c*x^2

lemma reed_formula (c t : ℝ) :
    reedTail c t = reedF c t + 2 * reedF c ((1-t)/2) - c := by
  have d := negMulLog_mul ((1-t)/2) 2
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at d
  rw [reedTail,binEntropy_eq_negMulLog_add_negMulLog_one_sub,d,reedF,reedF]
  rw [show negMulLog 2 = -2 * log 2 by rw [negMulLog_eq_neg];ring]
  ring

end CollatzConjecture.Ceiling.SeparatedEntropy

namespace CollatzConjecture.Ceiling.SeparatedEntropy
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {A B C D E G X Y Q p b w h c : ℝ} {ι : Type*}

open Real Set
variable {x y z a t r s d : ℝ}

noncomputable def reedG (c t : ℝ) := -log t - 1 + 2*c*t

lemma reed_f_deriv (c : ℝ) (p : 0 < t) : HasDerivAt (reedF c) (reedG c t) t := by
  have g := (hasDerivAt_negMulLog p.ne').add (((hasDerivAt_id' t).pow 2).const_mul c)
  convert g using 1
  · rfl
  unfold reedG
  norm_num
  ring

lemma reed_slope (c : ℝ) (p : 0 ≤ x) (q : x < y) :
    ∃ t ∈ Ioo x y, reedF c y - reedF c x = reedG c t * (y-x) := by
  have f : Continuous (reedF c) := by unfold reedF;fun_prop
  obtain ⟨t,h,v⟩ := exists_hasDerivAt_eq_slope (reedF c) (reedG c) q f.continuousOn
    (fun t h => reed_f_deriv c (p.trans_lt h.1))
  exact ⟨t,h,((eq_div_iff (sub_pos.mpr q).ne').mp v).symm⟩

lemma reed_large (p : 0 < y) (q : y ≤ x) (u : 1 ≤ 2*c*y) :
    reedG c y ≤ reedG c x := by
  apply le_of_mul_le_mul_left _ p
  unfold reedG
  linarith only [reed_kl y x p.le (p.trans_le q),
    mul_le_mul_of_nonneg_right u (sub_nonneg.mpr q)]

lemma reed_small (p : 0 < y) (q : y ≤ x) (u : 2*c*x ≤ 1) :
    reedG c x ≤ reedG c y := by
  apply le_of_mul_le_mul_left _ (p.trans_le q)
  unfold reedG
  linarith only [reed_kl x y (p.trans_le q).le p,
    mul_le_mul_of_nonneg_right u (sub_nonneg.mpr q)]

lemma reed_transfer (l : 0 < c) (p : 0 ≤ r) (q : 1 ≤ 2*c*r)
    (u : r ≤ b) (v : b ≤ a) :
    reedF c a + reedF c b ≤ reedF c (a+(b-r)) + reedF c r := by
  rcases u.eq_or_lt with rfl|e
  · simp
  obtain ⟨x,h,g⟩ := reed_slope c (p.trans (u.trans v)) (show a < a+(b-r) by linarith)
  obtain ⟨y,k,f⟩ := reed_slope c p e
  have z := reed_large (p.trans_lt k.1) ((k.2.trans_le v).trans h.1).le
    (q.trans (mul_le_mul_of_nonneg_left k.1.le (by positivity)))
  linarith only [g,f,mul_le_mul_of_nonneg_right z (sub_nonneg.mpr u)]

lemma reed_balance (l : 0 < c) (p : 0 ≤ d) (q : d ≤ b) (u : 2*c*b ≤ 1) :
    reedF c b + reedF c d ≤ 2*reedF c ((b+d)/2) := by
  rcases q.eq_or_lt with rfl|e
  · rw [show (d+d)/2 = d by ring,two_mul]
  obtain ⟨x,h,g⟩ := reed_slope c (show 0 ≤ (b+d)/2 by linarith)
    (show (b+d)/2 < b by linarith)
  obtain ⟨y,k,f⟩ := reed_slope c p (show d < (b+d)/2 by linarith)
  have z := reed_small (p.trans_lt k.1) (k.2.trans h.1).le
    ((mul_le_mul_of_nonneg_left h.2.le (by positivity : 0 ≤ 2*c)).trans u)
  linarith only [g,f,mul_le_mul_of_nonneg_right z (sub_nonneg.mpr q)]

end CollatzConjecture.Ceiling.SeparatedEntropy

namespace CollatzConjecture.Ceiling.SeparatedEntropy
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {A B C D E G X Y Q p b w h c : ℝ} {ι : Type*}

open Real Set
variable {x y z a t r s d : ℝ}

lemma reed_cap (l : 0 < c) (p : 0 ≤ b) (v : b ≤ a) :
    ∃ x y, a ≤ x ∧ 0 ≤ y ∧ 2*c*y ≤ 1 ∧ a+b=x+y ∧
      reedF c a + reedF c b ≤ reedF c x + reedF c y := by
  by_cases q : 2*c*b ≤ 1
  · exact ⟨a,b,le_rfl,p,q,rfl,le_rfl⟩
  let r := 1/(2*c)
  have e : 2*c*r = 1 := mul_div_cancel₀ _ (by positivity)
  have w : r ≤ b := by
    unfold r
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨a+(b-r),r,by linarith,by unfold r;positivity,e.le,by ring,
    reed_transfer l (by unfold r;positivity) e.ge w v⟩

lemma reed_merge (l : 0 < c) (p : 0 ≤ d) (q : 0 ≤ b) (u : 2*c*b ≤ 1)
    (v : 2*c*d ≤ 1) : reedF c b + reedF c d ≤ 2*reedF c ((b+d)/2) := by
  rcases le_total d b with h|h
  · exact reed_balance l p h u
  rw [add_comm,add_comm b]
  exact reed_balance l q h v

lemma reed_max (g : ReedRef x s) (h : 2/3 ≤ x) (lc : 0 < c)
    (l : c*(3*x-1) = reedLog x + log 2)
    (p : 0 ≤ b) (q : 0 ≤ d) (u : b ≤ a) (v : d ≤ a) (z : a+b+d=1) :
    reedF c a + reedF c b + reedF c d - c ≤ reedTail c x := by
  obtain ⟨t,y,w,f,k,e,m⟩ := reed_cap lc p u
  obtain ⟨r,j,i,n,o,s',g'⟩ := reed_cap lc q (v.trans w)
  have t' := reed_three_tail g h l (show 0 ≤ r by linarith) (by linarith)
  rw [reed_formula c r,show 1-r=y+j by linarith] at t'
  linarith only [m,g',t',reed_merge lc n f k o]

/-- The ternary supporting line, valid also on the boundary.
The three probabilities need not be sorted. -/
theorem reed_three (g : ReedRef x s) (h : 2/3 ≤ x) (lc : 0 < c)
    (l : c*(3*x-1) = reedLog x + log 2)
    (p : 0 ≤ a) (q : 0 ≤ b) (v : 0 ≤ d) (z : a+b+d=1) :
    negMulLog a + negMulLog b + negMulLog d - c*(1-a^2-b^2-d^2) ≤ reedTail c x := by
  have e : reedF c a + reedF c b + reedF c d - c ≤ reedTail c x := by
    rcases le_total b a with u|u
    · rcases le_total d a with w|w
      · exact reed_max g h lc l q v u w z
      linarith only [reed_max g h lc l p q w (u.trans w) (by linarith)]
    rcases le_total d b with w|w
    · linarith only [reed_max g h lc l p v u w (by linarith)]
    linarith only [reed_max g h lc l p q (u.trans w) w (by linarith)]
  unfold reedF at e
  linarith only [e]

end CollatzConjecture.Ceiling.SeparatedEntropy

namespace CollatzConjecture.Ceiling.SeparatedEntropy
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {A B C D E G X Y Q p b w h c : ℝ} {ι : Type*}

open Real Set
variable {x y z a t r s d : ℝ}

noncomputable def reedX (r d : ℝ) := r/(r+d)
noncomputable def reedC (r d : ℝ) :=
  if r=1 then 1 else log r*(r+d)/(2*(r-1))
noncomputable def reedB (r d : ℝ) :=
  let x := reedX r d
  log (r+d)-x*log r-reedC r d*(1-x^2-(1-x)^2/d)

lemma reed_x (p : 0 < r) (q : 0 < d) :
    0 < reedX r d ∧ reedX r d < 1 ∧ 1-reedX r d = d/(r+d) := by
  unfold reedX
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith),?_⟩
  field_simp
  ring

lemma reed_logits (p : 0 < r) (q : 0 < d) :
    reedLog (reedX r d) + log d = log r := by
  rw [reedLog,(reed_x p q).2.2,reedX,log_div p.ne' (by positivity),log_div q.ne' (by positivity)]
  ring

lemma reed_entropy (p : 0 < r) (q : 0 < d) :
    binEntropy (reedX r d) + (1-reedX r d)*log d =
      log (r+d) - reedX r d*log r := by
  have t : log (1-reedX r d) = log d - log (r+d) := by
    rw [(reed_x p q).2.2,log_div q.ne' (by positivity)]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  dsimp only
  rw [t,reedX,log_div p.ne' (by positivity)]
  ring

lemma reed_c_line (q : 0 < d) (u : 1 < r) :
    reedC r d * (2*((1+1/d)*reedX r d - 1/d)) = log r := by
  have p : 0 < r := by linarith
  rw [reedC,ite_eq_right u.ne',reedX]
  have z : 0 < r-1 := by linarith
  field_simp
  ring

lemma reed_c_pos (q : 0 < d) (u : 1 < r) : 0 < reedC r d := by
  rw [reedC,ite_eq_right u.ne']
  exact div_pos (mul_pos (log_pos u) (by linarith)) (by linarith)

lemma reed_ref_two (u : 1 ≤ r) : ReedRef (reedX r 1) (2*reedC r 1) := by
  rcases u.eq_or_lt with rfl|e
  · left
    norm_num [reedC,reedX]
  have p : 0 < r := by linarith
  have v := reed_logits p zero_lt_one
  rw [log_one,add_zero] at v
  refine Or.inr ⟨?_,(reed_x p zero_lt_one).2.1,?_⟩
  · rw [reedX,lt_div_iff₀ (by positivity)]
    linarith
  linarith only [v,reed_c_line zero_lt_one e]

lemma reed_ref_three (u : 4 ≤ r) :
    2/3 ≤ reedX r 2 ∧ (∃ s, ReedRef (reedX r 2) s) ∧
    reedC r 2*(3*reedX r 2 - 1) = reedLog (reedX r 2) + log 2 := by
  have q : (0:ℝ) < 2 := by norm_num
  have p : 0 < r := by linarith
  have h : 2/3 ≤ reedX r 2 := by
    rw [reedX,le_div_iff₀ (by positivity)]
    linarith
  refine ⟨h,⟨reedLog (reedX r 2)/(2*reedX r 2-1),Or.inr
    ⟨by linarith,(reed_x p q).2.1,div_mul_cancel₀ _ (by linarith)⟩⟩,?_⟩
  rw [reed_logits p q]
  linarith only [reed_c_line q (show 1 < r by linarith)]

end CollatzConjecture.Ceiling.SeparatedEntropy

namespace CollatzConjecture.Ceiling.SeparatedEntropy
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {A B C D E G X Y Q p b w h c : ℝ} {ι : Type*}

open Real Set
variable {x y z a t r s d : ℝ}

/-- Binary alphabet. The ratio r=1 includes the tangent at equality. -/
theorem reed_support_two (u : 1 ≤ r) (p : 0 ≤ a) (q : 0 ≤ b) (z : a+b=1) :
    negMulLog a + negMulLog b ≤ reedB r 1 + reedC r 1*(1-a^2-b^2) := by
  have v := reed_two (reed_ref_two u) p (by linarith)
  have f := reed_entropy (show 0 < r by linarith) zero_lt_one
  rw [log_one,mul_zero,add_zero] at f
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub a,show 1-a = b by linarith,f] at v
  unfold reedB
  dsimp only
  rw [div_one]
  linarith only [v]

/-- Ternary alphabet, valid for every ratio at least 4. -/
theorem reed_support_three (u : 4 ≤ r)
    (p : 0 ≤ a) (q : 0 ≤ b) (v : 0 ≤ d) (z : a+b+d=1) :
    negMulLog a + negMulLog b + negMulLog d ≤
      reedB r 2 + reedC r 2*(1-a^2-b^2-d^2) := by
  obtain ⟨h,⟨s,w⟩,l⟩ := reed_ref_three u
  have f := reed_three w h
    (reed_c_pos (by norm_num : (0:ℝ)<2) (by linarith : 1 < r)) l p q v z
  rw [reedTail,reed_entropy (by linarith : 0 < r) (by norm_num)] at f
  exact sub_le_iff_le_add.mp f

end CollatzConjecture.Ceiling.SeparatedEntropy

namespace CollatzConjecture.Ceiling.SeparatedEntropy
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {A B C D E G X Y Q p b w h c : ℝ} {ι : Type*}

/-- One step of the deletion iteration in n-7b4253fed3. Here U is
(M/h) times the original entropy, A the preceding charges and L the
proposed new charges. There is no 1-i/M factor after deletion. -/
theorem reed_delete (N : ℕ) (S : Finset ι) (W F D : ℕ → ℝ)
    (B C P Y : ℕ → ι → ℝ) (Q A L : ι → ℝ) (h U : ℝ)
    (w : ∀ i ∈ range N, 0 ≤ W i) (v : 0 < ∑ i ∈ range N, W i) (z : F 0=0)
    (q : ∀ j ∈ S, 0 < Q j) (d : ∀ i ∈ range N, 0 ≤ D i)
    (p : ∀ i ∈ range N, ∀ j ∈ S, P i j ∈ Set.Icc (0:ℝ) 1)
    (g : ∀ i ∈ range N, F (i+1)-F i ≤
      ∑ j ∈ S, (B i j + C i j * P i j) / h)
    (u : ∀ i ∈ range N, 2*U ≤ F i +
      ∑ j ∈ S, (D i * reedD (Q j) (P i j) + A j*(1-P i j)))
    (l : ∀ i ∈ range N, ∀ j ∈ S, reedLater N W i / h*C i j - W i*A j ≤
      W i*D i*Y i j)
    (a : ∀ j ∈ S, (∑ i ∈ range N, (reedLater N W i / h*B i j +
      W i*D i*reedSoft (Q j) (Y i j))) ≤ (∑ i ∈ range N, W i)*(2*L j-A j)) :
    U ≤ ∑ j ∈ S, L j := by
  let J := fun i j => D i * reedD (Q j) (P i j) + A j*(1-P i j)
  let G := fun i j => (B i j + C i j * P i j) / h
  have b := reed_accrue N W F z w (fun i => ∑ j ∈ S, G i j) g
  have t := sum_le_sum (s:=range N) fun i m => mul_le_mul_of_nonneg_left (u i m) (w i m)
  simp only [← sum_mul] at t
  change _ ≤ ∑ i ∈ range N, W i * (F i + ∑ j ∈ S, J i j) at t
  simp only [mul_add,sum_add_distrib] at t
  have k := t.trans (add_le_add_left b _)
  have f : (∑ i ∈ range N, W i)*(2*U) ≤
      ∑ j ∈ S, ∑ i ∈ range N, (reedLater N W i * G i j + W i * J i j) := by
    refine k.trans_eq ?_
    rw [sum_comm]
    simp only [mul_sum,sum_add_distrib]
  apply le_of_mul_le_mul_left _ (mul_pos v (by norm_num : (0:ℝ)<2))
  rw [mul_assoc,mul_assoc,mul_sum,mul_sum]
  refine f.trans (sum_le_sum fun j m => ?_)
  have dj := a j m
  rw [mul_sub] at dj
  have e := le_sub_iff_add_le.mp dj
  refine le_trans ?_ e
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i k' => ?_
  unfold G J
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  have z' := reed_single (q j m) (p i k' j m).1 (p i k' j m).2
    (mul_nonneg (w i k') (d i k')) (E:=(1:ℝ)) (B:=B i j)
    (show reedLater N W i / h*C i j - W i*1*A j ≤ W i*D i*Y i j by
      rw [mul_one]
      exact l i k' j m)
  linarith only [z']

end CollatzConjecture.Ceiling.SeparatedEntropy

namespace CollatzConjecture.Ceiling.SeparatedEntropy
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {A B C D E G X Y Q p b w h c : ℝ} {ι : Type*}

open Real Set
variable {x y z a t r s d : ℝ}

/-- Check the five charges quoted for iteration six of the
deletion scheme, in the grouping rule of n-b4d01438ad.
The finite array giving the charges is external. -/
theorem reed_groups :
    let a : ℝ := 54879190/100000000
    let b : ℝ := 83037620/100000000
    let g := 2*a-b
    let u := b-a
    0 < g ∧ 4*g < 2*a ∧ a=u+g ∧ b=2*u+g ∧
      109987982/100000000 ≤ 3*u+g ∧ 126686866/100000000 ≤ 4*u+g ∧
      140307798/100000000 ≤ 5*u := by
  norm_num

theorem reed_moving :
    10001/10000*((2*(log 3/log 2)-3)*(54879190/100000000) +
      (2-log 3/log 2)*(83037620/100000000)) / log 3 < 398626/1000000 ∧
    (398626/1000000:ℝ)*(5/2) < 1-34/10000 ∧
    (6544/1000)*(10001/10000)*(5/2)/log 3 < 14894/1000 := by
  have p := log_two_gt_d9
  have u : log 3 / log 2 < 158496251/100000000 := by
    rw [div_lt_iff₀ (by linarith : 0 < log 2)]
    linarith only [p,log_three_lt_d9]
  have v : 0 < log 3 := by linarith [log_three_gt_d9]
  refine ⟨?_,by norm_num,?_⟩ <;> rw [div_lt_iff₀ v] <;> linarith only [u,log_three_gt_d9]

lemma reed_log_window : log 52000 ≤ 3*log 2 + 8*log 3 := by
  have v := log_le_log (by norm_num : (0:ℝ)<52000)
    (by norm_num : (52000:ℝ) ≤ 2^3*3^8)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at v
  norm_num at v
  exact v

/-- A binary change fraction at most 1/52000 cannot give
the required entropy of the moving-window process. -/
theorem reed_climbs (l : 0 ≤ p) (h : p ≤ 1/52000) :
    (14894/1000)*binEntropy p < 34/10000 := by
  have u := reed_kl p (1/52000) l (by norm_num)
  rw [log_div one_ne_zero (by norm_num),log_one] at u
  have v := reed_kl (1-p) 1 (by linarith) zero_lt_one
  rw [log_one] at v
  have t := mul_le_mul_of_nonneg_left reed_log_window l
  have q := mul_le_mul_of_nonneg_right h
    (show (0:ℝ) ≤ 3*log 2 + 8*log 3 by linarith [log_two_gt_d9,log_three_gt_d9])
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  dsimp only
  linarith only [u,v,t,q,log_two_lt_d9,log_three_lt_d9]

end CollatzConjecture.Ceiling.SeparatedEntropy
