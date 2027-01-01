import Collatz.Community.Ledger.ArithmeticOpening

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
# Weighted square loss and slow starts

Formalizes the positive-map comparisons (1) and (2) in
n-55c7feadee for Anton's depth-zero opening. For b >= 2 take
all positive starts through 2^L. Initial mass 1/x, multiplied
on each odd departure y by 1 - 2/(b*(3*y+1)^2). No stopping.
Use k = 50*b*j where L <= b*j.

* organdy_absolute. A0(k,k) <= 600*rho^L + 5*(121/96)^j*H(k).
* organdy_lower, organdy_upper. Sandwich H(k) between scaled
  harmonic sums on starts missing 1. The lower uses date k+5,
  the upper 18*b*j with an additional (L+1)/4^j.
* organdy_signed_upper. Mean weighted loss at least 1/64 gives
  H(k) <= (L+1)/4^j. Here the local loss is 1/(3*y+1)^2 at odd
  y and zero at even y, normalized each date by remaining mass.
* organdy_signed_iff, organdy_iff. With L = 2^j and b freely
  chosen for arbitrarily large j, each estimate (mean loss
  at least 1/64 or H(k) <= 3/L) is equivalent to both steps.
  The free-clock converse uses the whole sample having hit 1.
  The short clock with the least admissible b remains open.

The signed controls for the edited maps are on paper only.
-/

namespace CollatzConjecture.Ceiling.SquaredDiscount
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

/-- Square of the relative correction on a shortcut departure. -/
noncomputable def organdyLoss (x : ℕ) : ℝ :=
  if x % 2 = 1 then 1/(3*(x:ℝ)+1)^2 else 0

noncomputable def organdyFactor (b x : ℕ) : ℝ :=
  1 - 2*organdyLoss x/(b:ℝ)

noncomputable def organdyW (b t x : ℕ) : ℝ :=
  ∏ i ∈ range t, organdyFactor b (T^[i] x)

noncomputable def organdyH (L b t : ℕ) : ℝ :=
  ∑ x ∈ Icc 1 (2^L), organdyW b t x/(x:ℝ)

noncomputable def organdyE (L b t : ℕ) : ℝ :=
  (∑ x ∈ Icc 1 (2^L), organdyW b t x/(x:ℝ)*organdyLoss (T^[t] x)) /
    organdyH L b t

lemma organdy_loss_nonneg (x : ℕ) : 0 ≤ organdyLoss x := by
  unfold organdyLoss
  split <;> positivity

lemma organdy_loss_small (x : ℕ) : organdyLoss x ≤ 1/16 := by
  unfold organdyLoss
  split
  · have h : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · norm_num

lemma organdy_loss_high (p : 7 ≤ x) : organdyLoss x ≤ 1/484 := by
  unfold organdyLoss
  split
  · have h : (7:ℝ) ≤ x := by exact_mod_cast p
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · norm_num

lemma organdy_factor_pos (p : 2 ≤ b) (x : ℕ) : 0 < organdyFactor b x := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast p
  rw [organdyFactor,sub_pos,div_lt_iff₀ (by linarith : 0 < (b:ℝ))]
  linarith [organdy_loss_small x]

lemma organdy_factor_le (b x : ℕ) : organdyFactor b x ≤ 1 :=
  sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (organdy_loss_nonneg _))
    (by positivity))

lemma organdy_pos (p : 2 ≤ b) (t x : ℕ) : 0 < organdyW b t x :=
  prod_pos fun _ _ => organdy_factor_pos p _

lemma organdy_succ (b t x : ℕ) :
    organdyW b (t+1) x = organdyW b t x * organdyFactor b (T^[t] x) :=
  prod_range_succ _ _

lemma organdy_le (p : 2 ≤ b) (t x : ℕ) : organdyW b t x ≤ 1 := by
  induction t with
  | zero => simp [organdyW]
  | succ t ih =>
    rw [organdy_succ]
    exact (mul_le_of_le_one_right (organdy_pos p _ _).le (organdy_factor_le _ _)).trans ih

lemma organdy_total_pos (p : 2 ≤ b) (L t : ℕ) : 0 < organdyH L b t := by
  refine sum_pos (fun x hx => div_pos (organdy_pos p t x) ?_) ?_
  · exact_mod_cast (show 0 < x from (mem_Icc.mp hx).1)
  · exact ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.one_le_pow L 2 (by decide)⟩⟩

end CollatzConjecture.Ceiling.SquaredDiscount

namespace CollatzConjecture.Ceiling.SquaredDiscount
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

lemma organdy_floor (p : 2 ≤ b) (h : ∀ i < t, organdyLoss (T^[i] x) ≤ 1/484) :
    (1-2*(1/484)/(b:ℝ))^t ≤ organdyW b t x := by
  have v : (2:ℝ) ≤ b := by exact_mod_cast p
  have u : 0 < (b:ℝ) := by linarith
  have z : 0 ≤ 1-2*(1/484)/(b:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ u]
    linarith
  induction t with
  | zero => simp [organdyW]
  | succ t ih =>
    rw [pow_succ,organdy_succ]
    exact mul_le_mul (ih (fun i a => h i (by omega)))
      (sub_le_sub_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h t (by omega)) (by norm_num)) u.le) 1)
      z (organdy_pos p _ _).le

lemma organdy_block (p : 2 ≤ b) :
    (96:ℝ)/121 ≤ (1-2*(1/484)/(b:ℝ))^(50*b) := by
  have v : (2:ℝ) ≤ b := by exact_mod_cast p
  have u : 0 < (b:ℝ) := by linarith
  have h : -2 ≤ -(2*(1/484)/(b:ℝ)) := by
    rw [neg_le_neg_iff,div_le_iff₀ u]
    linarith
  rw [sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow h (50*b))
  push_cast
  field_simp
  linarith

theorem organdy_keep (p : 2 ≤ b)
    (h : ∀ i < 50*b*j, organdyLoss (T^[i] x) ≤ 1/484) :
    (96/121:ℝ)^j ≤ organdyW b (50*b*j) x := by
  apply le_trans _ (organdy_floor p h)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (organdy_block p) j

lemma organdy_living (p : 2 ≤ b) (q : 1 ≤ j) (u : x ∈ dimitySet L (50*b*j)) :
    (96/121:ℝ)^j ≤ organdyW b (50*b*j) x := by
  obtain ⟨_,v,h⟩ := dimity_mem.mp u
  have f : 7 ≤ x := by
    by_contra l
    have d : x = 3 := by omega
    subst x
    have i : T^[4] 3 = 2 := by decide
    have c := h.1 4 (by nlinarith)
    rw [i] at c
    omega
  apply organdy_keep p
  exact fun i a => organdy_loss_high (f.trans (h.1 i a.le))

end CollatzConjecture.Ceiling.SquaredDiscount

namespace CollatzConjecture.Ceiling.SquaredDiscount
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

lemma organdy_price (p : 2 ≤ b) (q : 1 ≤ j) (u : x ∈ dimitySet L (50*b*j)) :
    dimityFee x * (96/121:ℝ)^j ≤ 5*(organdyW b (50*b*j) x/(x:ℝ)) := by
  have v := (dimity_mem.mp u).2.1
  have f : 0 < (x+4)/5 := by omega
  have e : 0 < x := by omega
  have d : dimityFee x ≤ 5/(x:ℝ) := by
    rw [dimityFee,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (show x ≤ 5*((x+4)/5) by omega)
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul d (organdy_living p q u) (by positivity) (by positivity)

lemma organdy_prefix (p : 2 ≤ b) (q : 1 ≤ j) (L : ℕ) :
    dimityA L (50*b*j)*(96/121:ℝ)^j ≤ 5*organdyH L b (50*b*j) := by
  rw [dimityA,organdyH,sum_mul,mul_sum]
  apply le_trans (sum_le_sum fun _ u => organdy_price p q u)
  apply sum_le_sum_of_subset_of_nonneg
  · intro x u
    obtain ⟨l,r,_⟩ := dimity_mem.mp u
    exact mem_Icc.mpr ⟨by omega,l.le⟩
  · exact fun _ _ _ => mul_nonneg (by norm_num)
      (div_nonneg (organdy_pos p _ _).le (by positivity))

theorem organdy_absolute (p : 2 ≤ b) (q : 1 ≤ j) (a : L ≤ b*j) :
    dimityA (50*b*j) (50*b*j) ≤
      600*cassiaRatio^L + 5*(121/96:ℝ)^j*organdyH L b (50*b*j) := by
  have t := dimity_tail (k:=50*b*j) (L:=L) (by rw [mul_assoc]; omega) le_rfl
  have h := (le_div_iff₀ (by positivity : 0 < (96/121:ℝ)^j)).mpr (organdy_prefix p q L)
  rw [div_eq_mul_inv,← inv_pow,inv_div] at h
  linarith only [t,h,pow_nonneg cassia_pos.le (50*b*j)]

end CollatzConjecture.Ceiling.SquaredDiscount

namespace CollatzConjecture.Ceiling.SquaredDiscount
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

theorem organdy_small (p : 2 ≤ b) (q : 1 ≤ j) (a : 2^j ≤ b*j)
    (u : organdyH (2^j) b (50*b*j) ≤ 3/2^j) :
    dimityA (50*b*j) (50*b*j) ≤
      600*cassiaRatio^(2^j) + 15*(121/192:ℝ)^j := by
  apply (organdy_absolute p q a).trans
  apply add_le_add_right
  apply le_trans (mul_le_mul_of_nonneg_left u (by positivity))
  rw [← mul_div_assoc,mul_assoc, mul_comm ((121/96:ℝ)^j),← mul_assoc,
    mul_div_assoc,← div_pow]
  norm_num

def OrgandyTest : Prop :=
  ∀ K : ℕ, ∃ j ≥ K, ∃ b ≥ 2, 2^j ≤ b*j ∧ organdyH (2^j) b (50*b*j) ≤ 3/2^j

theorem organdy_test (h : OrgandyTest) : NoNontrivialCycle ∧ NoDivergentOrbit := by
  apply dimity_absolute
  intro ε e K
  have v := tendsto_pow_atTop_nhds_zero_of_lt_one cassia_pos.le
    (cassia_le.trans_lt (by norm_num : (96593:ℝ)/100000 < 1))
  have g : Tendsto (fun n : ℕ => 600*cassiaRatio^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using v.const_mul 600
  have w : Tendsto (fun n : ℕ => 15*(121/192:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 121/192) (by norm_num)).const_mul 15
  have z : 0 < ε/2 := by linarith
  obtain ⟨M,p⟩ := eventually_atTop.1 (g.eventually (gt_mem_nhds z))
  obtain ⟨N,r⟩ := eventually_atTop.1 (w.eventually (gt_mem_nhds z))
  obtain ⟨j,l,b,u,a,d⟩ := h (K+M+N+1)
  have f : j < 2^j := Nat.lt_two_pow_self
  have h₁ : 600*cassiaRatio^(2^j) < ε/2 := p (2^j) (by omega)
  have h₂ : 15*(121/192:ℝ)^j < ε/2 := r j (by omega)
  refine ⟨50*b*j,by rw [mul_assoc]; omega,?_⟩
  exact (organdy_small u (by omega) a d).trans (by linarith only [h₁,h₂])

end CollatzConjecture.Ceiling.SquaredDiscount

namespace CollatzConjecture.Ceiling.SquaredDiscount
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

lemma organdy_initial (L b : ℕ) : organdyH L b 0 ≤ L+1 := by
  have f := harmonic_le_one_add_log (2^L)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at f
  simp only [organdyH,organdyW,range_zero,prod_empty,one_div]
  refine f.trans ?_
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  nlinarith [Nat.cast_nonneg (α:=ℝ) L]

lemma organdy_e_nonneg (p : 2 ≤ b) (L t : ℕ) : 0 ≤ organdyE L b t :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg
    (div_nonneg (organdy_pos p _ _).le (by positivity)) (organdy_loss_nonneg _))
    (organdy_total_pos p _ _).le

theorem organdy_ratio (p : 2 ≤ b) (L t : ℕ) :
    organdyH L b (t+1) / organdyH L b t = 1 - 2*organdyE L b t/(b:ℝ) := by
  have h : organdyH L b (t+1) = organdyH L b t - 2*
      (∑ x ∈ Icc 1 (2^L), organdyW b t x/(x:ℝ)*organdyLoss (T^[t] x))/(b:ℝ) := by
    unfold organdyH
    rw [mul_sum,sum_div,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [organdy_succ,organdyFactor]
    ring
  rw [h,sub_div,div_self (organdy_total_pos p L t).ne',organdyE]
  ring

lemma organdy_log (p : 2 ≤ b) (L t : ℕ) :
    Real.log (organdyH L b (t+1)) - Real.log (organdyH L b t) ≤
      -(2/(b:ℝ))*organdyE L b t := by
  have r := organdy_total_pos p L t
  have u := organdy_total_pos p L (t+1)
  have f := Real.log_le_sub_one_of_pos (div_pos u r)
  rw [Real.log_div u.ne' r.ne',organdy_ratio p] at f
  exact f.trans_eq (by ring)

lemma organdy_log_bound (p : 2 ≤ b)
    (h : ((50*b*j:ℕ):ℝ)/64 ≤ ∑ t ∈ range (50*b*j), organdyE L b t) :
    Real.log (organdyH L b (50*b*j)) - Real.log (organdyH L b 0) ≤ -(25/16)*(j:ℝ) := by
  have s := sum_le_sum (s:=range (50*b*j)) fun t _ => organdy_log p L t
  rw [sum_range_sub (fun t => Real.log (organdyH L b t)),← mul_sum] at s
  apply s.trans
  have z : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  apply (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (by positivity : 0 ≤ 2/(b:ℝ)))).trans
  push_cast
  field_simp
  linarith

end CollatzConjecture.Ceiling.SquaredDiscount

namespace CollatzConjecture.Ceiling.SquaredDiscount
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

theorem organdy_signed_upper (p : 2 ≤ b)
    (h : ((50*b*j:ℕ):ℝ)/64 ≤ ∑ t ∈ range (50*b*j), organdyE L b t) :
    organdyH L b (50*b*j) ≤ ((L:ℝ)+1)/4^j := by
  apply (Real.log_le_log_iff (organdy_total_pos p _ _) (by positivity)).mp
  have v := Real.log_le_log (organdy_total_pos p _ _) (organdy_initial L b)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow]
  have z : Real.log 4 ≤ 25/16 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  linarith only [v,organdy_log_bound p h,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg j)]

lemma organdy_power (j : ℕ) : (((2^j:ℕ):ℝ)+1)/4^j ≤ 2/2^j := by
  have v := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity),show (4:ℝ)=2*2 by norm_num,mul_pow]
  nlinarith only [v,mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ (2:ℝ)^j)]

def OrgandySigned : Prop :=
  ∀ K : ℕ, ∃ j ≥ K, ∃ b ≥ 2, 2^j ≤ b*j ∧
    ((50*b*j:ℕ):ℝ)/64 ≤ ∑ t ∈ range (50*b*j), organdyE (2^j) b t

theorem organdy_signed (h : OrgandySigned) : OrgandyTest := by
  intro K
  obtain ⟨j,l,b,p,a,u⟩ := h K
  refine ⟨j,l,b,p,a,(organdy_signed_upper p u).trans ((organdy_power j).trans ?_)⟩
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem organdy_signed_test (h : OrgandySigned) : NoNontrivialCycle ∧ NoDivergentOrbit :=
  organdy_test (organdy_signed h)

end CollatzConjecture.Ceiling.SquaredDiscount

namespace CollatzConjecture.Ceiling.SquaredDiscount
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

def OrgandyMiss (s x : ℕ) := ∀ i ≤ s, T^[i] x ≠ 1

noncomputable def organdyR (L s : ℕ) : ℝ :=
  ∑ x ∈ Icc 1 (2^L), if OrgandyMiss s x then 1/(x:ℝ) else 0

lemma organdy_missing (q : OrgandyMiss (t+5) x) (h : i < t) :
    organdyLoss (T^[i] x) ≤ 1/484 := by
  by_cases a : 7 ≤ T^[i] x
  · exact organdy_loss_high a
  by_cases e : T^[i] x % 2 = 1
  · have u : T^[i] x = 1 ∨ T^[i] x = 3 ∨ T^[i] x = 5 := by omega
    rcases u with g|g|g
    · exact (q i (by omega) g).elim
    · exfalso
      apply q (5+i) (by omega)
      rw [Function.iterate_add_apply,g]
      decide
    · exfalso
      apply q (4+i) (by omega)
      rw [Function.iterate_add_apply,g]
      decide
  · rw [organdyLoss,ite_eq_right e]
    norm_num

theorem organdy_lower (p : 2 ≤ b) (j L : ℕ) :
    (96/121:ℝ)^j * organdyR L (50*b*j+5) ≤ organdyH L b (50*b*j) := by
  rw [organdyR,organdyH,mul_sum]
  apply sum_le_sum
  intro x _
  split
  next h =>
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right
      (organdy_keep p (fun _ q => organdy_missing h q)) (by positivity)
  next =>
    rw [mul_zero]
    exact div_nonneg (organdy_pos p _ _).le (by positivity)

end CollatzConjecture.Ceiling.SquaredDiscount

namespace CollatzConjecture.Ceiling.SquaredDiscount
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

lemma organdy_orbit (h : T^[i] x = 1) (u : i ≤ t) :
    T^[t] x = 1 ∨ T^[t] x = 2 := by
  induction t, u using Nat.le_induction with
  | base => exact Or.inl h
  | succ t _ ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with v|v
    · rw [v]
      exact Or.inr rfl
    · rw [v]
      exact Or.inl rfl

noncomputable def organdyHome (b : ℕ) : ℝ := 1-1/(8*(b:ℝ))

lemma organdy_pair (b : ℕ) (h : T^[i] x = 1) (u : i ≤ t) :
    organdyW b (t+2) x = organdyW b t x * organdyHome b := by
  rw [organdy_succ,organdy_succ,mul_assoc,Function.iterate_succ_apply']
  apply congrArg (fun z => organdyW b t x * z)
  rcases organdy_orbit h u with v|v
  · rw [v,show T 1 = 2 from rfl]
    norm_num [organdyFactor,organdyLoss,organdyHome]
    ring
  · rw [v,show T 2 = 1 from rfl]
    norm_num [organdyFactor,organdyLoss,organdyHome]
    ring

lemma organdy_many (b n : ℕ) (h : T^[i] x = 1) (u : i ≤ t) :
    organdyW b (t+2*n) x = organdyW b t x * organdyHome b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← add_assoc,organdy_pair b h (by omega : i ≤ t+2*n),
      ih,pow_succ,mul_assoc]

lemma organdy_half (p : 2 ≤ b) : organdyHome b^(8*b) ≤ 1/2 := by
  have v : (2:ℝ) ≤ b := by exact_mod_cast p
  have w : 0 < (b:ℝ) := by linarith
  have r : 1+1/(8*(b:ℝ)) ≤ (organdyHome b)⁻¹ := by
    have d : 0 < 1-1/(8*(b:ℝ)) := by
      rw [sub_pos,div_lt_iff₀ (by positivity)]
      linarith
    rw [organdyHome,← one_div (1-1/(8*(b:ℝ))),le_div_iff₀ d]
    nlinarith only [sq_nonneg (1/(8*(b:ℝ)))]
  have t := (one_add_mul_le_pow (by linarith [show 0 < 1/(8*(b:ℝ)) by positivity] :
    -2 ≤ 1/(8*(b:ℝ))) (8*b)).trans (pow_le_pow_left₀ (by positivity) r (8*b))
  rw [inv_pow,Nat.cast_mul,Nat.cast_ofNat,mul_one_div,div_self (by positivity)] at t
  have d : 0 < organdyHome b := by
    rw [organdyHome,sub_pos,div_lt_iff₀ (by positivity)]
    linarith
  rw [← one_div,le_div_iff₀ (by positivity)] at t
  linarith

end CollatzConjecture.Ceiling.SquaredDiscount

namespace CollatzConjecture.Ceiling.SquaredDiscount
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

lemma organdy_quarter (p : 2 ≤ b) (j : ℕ) :
    organdyHome b^(8*b*(2*j)) ≤ 1/4^j := by
  have v : (2:ℝ) ≤ b := by exact_mod_cast p
  have w : 0 < (b:ℝ) := by linarith
  have d : 0 ≤ organdyHome b := by
    rw [organdyHome,sub_nonneg,div_le_iff₀ (by positivity)]
    linarith
  rw [pow_mul]
  apply (pow_le_pow_left₀ (pow_nonneg d (8*b)) (organdy_half p) (2*j)).trans
  rw [pow_mul,show ((1:ℝ)/2)^2=1/4 by norm_num,div_pow,one_pow]

lemma organdy_return (p : 2 ≤ b) (h : ¬ OrgandyMiss (18*b*j) x) :
    organdyW b (50*b*j) x ≤ 1/4^j := by
  unfold OrgandyMiss at h
  push Not at h
  obtain ⟨i,u,v⟩ := h
  rw [show 50*b*j=18*b*j+2*(8*b*(2*j)) by ring,organdy_many b _ v u]
  have z : 0 ≤ organdyHome b ^ (8*b*(2*j)) := by
    rw [pow_mul, pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  exact (mul_le_of_le_one_left z (organdy_le p _ _)).trans (organdy_quarter p j)

theorem organdy_upper (p : 2 ≤ b) (j L : ℕ) :
    organdyH L b (50*b*j) ≤ organdyR L (18*b*j) + ((L:ℝ)+1)/4^j := by
  apply le_trans _ (add_le_add_right
    (div_le_div_of_nonneg_right (organdy_initial L b) (by positivity)) _)
  rw [organdyH,organdyR,organdyH,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  simp only [organdyW,range_zero,prod_empty]
  change organdyW b (50*b*j) x / (x:ℝ) ≤ _
  split
  next =>
    exact (div_le_div_of_nonneg_right (organdy_le p _ _) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  next h =>
    rw [zero_add,div_right_comm]
    exact div_le_div_of_nonneg_right (organdy_return p h) (by positivity)

end CollatzConjecture.Ceiling.SquaredDiscount

namespace CollatzConjecture.Ceiling.SquaredDiscount
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

def OrgandyBy (L s : ℕ) := ∀ x ∈ Icc 1 (2^L), ∃ i ≤ s, T^[i] x = 1

lemma organdy_by (h : NoNontrivialCycle ∧ NoDivergentOrbit) (L : ℕ) :
    ∃ s, OrgandyBy L s := by
  have v : ∀ x ∈ Icc 1 (2^L), ∃ i, T^[i] x = 1 := fun x a =>
    (reachesOne_iff_shortcut x).mp (collatz_of_open_steps h.1 h.2 x (mem_Icc.mp a).1)
  choose! i f using v
  exact ⟨(Icc 1 (2^L)).sup i,fun x a => ⟨i x,le_sup a,f x a⟩⟩

lemma organdy_double (b : ℕ) (h : OrgandyBy L s) (a : s ≤ t) :
    organdyH L b (t+2) = organdyH L b t * organdyHome b := by
  rw [organdyH,organdyH,sum_mul]
  apply sum_congr rfl
  intro x u
  obtain ⟨i,l,v⟩ := h x u
  rw [organdy_pair b v (l.trans a),div_mul_eq_mul_div]

lemma organdy_cash (p : 2 ≤ b) (h : OrgandyBy L s) (a : s ≤ t) :
    1/16 ≤ organdyE L b t + organdyE L b (t+1) := by
  have c := div_mul_div_cancel₀ (a:=organdyH L b (t+2)) (c:=organdyH L b t)
    (organdy_total_pos p L (t+1)).ne'
  rw [organdy_ratio p,organdy_ratio p,organdy_double b h a,mul_comm (organdyH L b t),
    mul_div_cancel_right₀ _ (organdy_total_pos p L t).ne',organdyHome] at c
  have r : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  field_simp at c
  have z := mul_nonneg (organdy_e_nonneg p L t) (organdy_e_nonneg p L (t+1))
  apply le_of_mul_le_mul_left _ r
  linarith only [c,z]

lemma organdy_many_cash (p : 2 ≤ b) (h : OrgandyBy L s) (a : s ≤ t) (n : ℕ) :
    (n:ℝ)/16 ≤ ∑ i ∈ range (t+2*n), organdyE L b i := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_div]
    exact sum_nonneg fun _ _ => organdy_e_nonneg p _ _
  | succ n ih =>
    rw [Nat.mul_succ,← add_assoc,sum_range_succ,sum_range_succ,Nat.cast_succ]
    linarith only [ih,organdy_cash p h (show s ≤ t+2*n by omega)]

end CollatzConjecture.Ceiling.SquaredDiscount

namespace CollatzConjecture.Ceiling.SquaredDiscount
open Finset Filter Topology InvariantDensity TaoDensity PermanentComponentFees ArithmeticOpening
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

theorem organdy_early (p : 2 ≤ b) (h : OrgandyBy L s) (a : s ≤ 24*b*j) :
    ((50*b*j:ℕ):ℝ)/64 ≤ ∑ t ∈ range (50*b*j), organdyE L b t := by
  have v := organdy_many_cash p h a (13*b*j)
  rw [show 24*b*j+2*(13*b*j)=50*b*j by ring] at v
  apply le_trans _ v
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (Nat.cast_nonneg (α:=ℝ) j)]

theorem organdy_signed_iff : OrgandySigned ↔ NoNontrivialCycle ∧ NoDivergentOrbit := by
  refine ⟨organdy_signed_test,?_⟩
  intro h K
  let j := K+1
  obtain ⟨s,u⟩ := organdy_by h (2^j)
  let b := s+2^j+2
  have z : 2 ≤ b := Nat.le_add_left _ _
  have t : b ≤ b*j := Nat.le_mul_of_pos_right b (show 0 < j by unfold j; omega)
  refine ⟨j,by unfold j; omega,b,z,?_,organdy_early z u ?_⟩
  · unfold b at *
    omega
  · rw [mul_assoc]
    have r : s ≤ b := (Nat.le_add_right s (2^j)).trans (Nat.le_add_right _ _)
    omega

theorem organdy_iff : OrgandyTest ↔ NoNontrivialCycle ∧ NoDivergentOrbit :=
  ⟨organdy_test,fun h => organdy_signed (organdy_signed_iff.mpr h)⟩

theorem organdy_from_missing (p : 2 ≤ b) (h : organdyR (2^j) (18*b*j) ≤ 1/2^j) :
    organdyH (2^j) b (50*b*j) ≤ 3/2^j := by
  apply (organdy_upper p _ _).trans
  apply (add_le_add h (organdy_power j)).trans
  rw [← add_div]
  norm_num

end CollatzConjecture.Ceiling.SquaredDiscount
