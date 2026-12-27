import Collatz.Community.Ledger.CallerMinimumCharge
import Collatz.Community.Ledger.SquareRootClock
import Collatz.Community.Ledger.BulkComponentLaw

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
# The exact limit of the component charge

For the unshifted n versus 9n-1 induction of Anton, Findings
n-9dee0c0f3f and n-2f8cc9159b. Uses the finite charge identity of
CallerMinimumCharge. Alfred Rossi suggested the square-root tilt and
a tighter prefix count in #general on 27 December. Here a simpler
all-words estimate suffices.

* cassia_increment, cassia_tail. At fixed closing stage j, extending
  eligibility from L to L+1 adds at most 18*rho^L where
  rho = (1+sqrt 3)/(2*sqrt 2). Thus R_L=530*rho^L suffices,
  and R_(20L) <= 530/2^L.
* caper_stable, caper_fixed. Every fixed free label eventually
  equals the actual minimum. Resolve a finite prefix first.
* caper_window, caper_uniform. For each fixed L and all sufficiently
  large k, every j >= k gives C(k,j) between the permanent fees at L
  and those fees plus R_L. This holds uniformly in the closing stage.
* caper_series, caper_identity. D_k tends to the sum of 4/(a+1)
  over actual least representatives a > 1, each counted once.
  A moving residual gap is harmless if the least unresolved caller
  tends to infinity. A single fixed surviving minimum defeats that
  hypothesis. No rate of resolution for a fixed prefix is asserted.
-/

namespace CollatzConjecture.Ceiling.PermanentComponentFees
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw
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

/-- A looser constant with the square-root tilt proposed by Alfred
Rossi in #general. Summing all words avoids an initial cylinder. -/
noncomputable def cassiaRatio : ℝ := (1+Real.sqrt 3)/(2*Real.sqrt 2)
noncomputable def cassiaReserve (L : ℕ) := 530*cassiaRatio^L

lemma cassia_pos : 0 < cassiaRatio := by
  unfold cassiaRatio
  positivity

lemma cassia_le : cassiaRatio ≤ 96593/100000 := by
  have p : Real.sqrt 3 ≤ 1732051/1000000 := Real.sqrt_le_iff.mpr (by norm_num)
  have f : (1414213:ℝ)/1000000 ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [cassiaRatio,div_le_iff₀ (by positivity)]
  linarith

lemma cassia_small : cassiaRatio^20 ≤ 1/2 :=
  (pow_le_pow_left₀ cassia_pos.le cassia_le _).trans (by norm_num)

lemma cassia_limit : Tendsto cassiaReserve atTop (𝓝 0) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one cassia_pos.le
    (cassia_le.trans_lt (by norm_num : (96593:ℝ)/100000 < 1))
  unfold cassiaReserve
  simpa only [mul_zero] using t.const_mul 530

noncomputable def cassiaNew (L j : ℕ) :=
  cardamomClasses (L+1) j \ cardamomClasses L j

lemma cassia_new (s : L+1 ≤ j) (p : a ∈ cassiaNew L j) :
    1 < a ∧ a < 2^L ∧ 2^L ≤ 3*a ∧ 4*2^L < 9*(a+1) ∧ a ≤ T^[L] a := by
  obtain ⟨m,n⟩ := Finset.mem_sdiff.mp p
  obtain ⟨l,h,u⟩ := (cardamom_spec s).mp m
  rw [pow_succ] at u
  rw [cardamom_spec (show L ≤ j by omega)] at n
  have e := Nat.pow_le_pow_right (n:=2) (by decide) (show L ≤ j by omega)
  have w := cardamom_le (cardamom_segment (x:=a) (j:=j) (by omega) (i:=L) (by omega))
  rw [h] at w
  exact ⟨l,by omega,by omega,by omega,w⟩

lemma cassia_weight (s : L+1 ≤ j) (p : a ∈ cassiaNew L j) :
    (Real.sqrt 2)^L ≤ 2*(Real.sqrt 3)^shortcutOddCount L a := by
  obtain ⟨l,_,u,_,b⟩ := cassia_new s p
  have t := (shortcut_affine_bounds a L).2
  rw [odds_count] at t
  have w : 2^L ≤ 4*3^shortcutOddCount L a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
    rw [mul_comm 4,mul_assoc]
    exact (Nat.mul_le_mul_left _ b).trans (t.trans (Nat.mul_le_mul_left _ (by omega)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [pow_right_comm,mul_pow,pow_right_comm (Real.sqrt 3),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
  exact_mod_cast w

end CollatzConjecture.Ceiling.PermanentComponentFees

namespace CollatzConjecture.Ceiling.PermanentComponentFees
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw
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

lemma cassia_card (s : L+1 ≤ j) :
    ((cassiaNew L j).card:ℝ)*(Real.sqrt 2)^L ≤ 2*(1+Real.sqrt 3)^L := by
  calc
    _ = ∑ _a ∈ cassiaNew L j, (Real.sqrt 2)^L := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ cassiaNew L j, 2*(Real.sqrt 3)^shortcutOddCount L a :=
      sum_le_sum fun _ p => cassia_weight s p
    _ ≤ ∑ a ∈ range (2^L*1), 2*(Real.sqrt 3)^shortcutOddCount L a := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro a p
      rw [mem_range,mul_one]
      exact (cassia_new s p).2.1
    _ = _ := by rw [← mul_sum,sum_shortcutOddCount_pow_dyadic,one_smul]

lemma cassia_price (s : L+1 ≤ j) (p : a ∈ cassiaNew L j) :
    cardamomFee a ≤ 9/2^L := by
  rw [cardamomFee,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (cassia_new s p).2.2.2.1.le

theorem cassia_increment (s : L+1 ≤ j) :
    cardamomC (L+1) j - cardamomC L j ≤ 18*cassiaRatio^L := by
  have v := cardamom_increase (Nat.le_succ L) s
  rw [cardamom_sum s,cardamom_sum ((Nat.le_succ L).trans s),
      ← sum_sdiff (f:=cardamomFee) v,add_sub_cancel_right]
  calc
    _ ≤ ∑ _a ∈ cassiaNew L j, (9:ℝ)/2^L := sum_le_sum fun _ h => cassia_price s h
    _ = ((cassiaNew L j).card:ℝ) * (9/2^L) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [cassiaRatio,div_pow,mul_pow,← mul_div_assoc,← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by positivity)]
      convert mul_le_mul_of_nonneg_left (cassia_card s) (show (0:ℝ) ≤ 9*2^L by positivity)
        using 1 <;> ring

theorem cassia_step (s : L+1 ≤ j) :
    cardamomC (L+1) j + cassiaReserve (L+1) ≤ cardamomC L j + cassiaReserve L := by
  have v := mul_le_mul_of_nonneg_left cassia_le (pow_nonneg cassia_pos.le L)
  rw [cassiaReserve,cassiaReserve,pow_succ]
  linarith [cassia_increment s,pow_nonneg cassia_pos.le L]

theorem cassia_tail (s : L ≤ k) (t : k ≤ j) :
    cardamomC k j + cassiaReserve k ≤ cardamomC L j + cassiaReserve L := by
  induction k, s using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (cassia_step t).trans (ih (by omega))

theorem cassia_cut (L : ℕ) :
    cassiaReserve (20*L) ≤ 530/2^L := by
  rw [cassiaReserve,pow_mul,div_eq_mul_one_div,← one_pow (M:=ℝ) L,← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := cassia_pos;positivity)
      cassia_small L) (by norm_num)

end CollatzConjecture.Ceiling.PermanentComponentFees

namespace CollatzConjecture.Ceiling.PermanentComponentFees
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw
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

lemma caper_meet (x : ℕ) : ShortcutMeets x (collatzStep x) := by
  by_cases e : Even x
  · rw [show collatzStep x = shortcutStep x by simp [collatzStep,shortcutStep,e]]
    exact shortcutMeets_step _
  have g : Even (3*x+1) := (((by decide : Odd 3).mul (Nat.not_even_iff_odd.mp e))).add_one
  have b : shortcutStep x = shortcutStep (collatzStep x) := by
    simp [collatzStep,shortcutStep,e,g]
  exact ⟨1,1,b⟩

lemma caper_path (i x : ℕ) : ShortcutMeets x (collatzStep^[i] x) := by
  induction i with
  | zero => exact ShortcutMeets.refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (caper_meet _)

lemma caper_same (v : Same x y) : ShortcutMeets x y := by
  obtain ⟨_,_,⟨i,rfl,_⟩,⟨d,e,_⟩⟩ := v
  have h := caper_path d y
  rw [e] at h
  exact (caper_path i x).trans h.symm

lemma caper_true (v : CardamomFree j x y) : Same x y := by
  induction v with
  | rel x y m =>
    obtain ⟨_,i,_,rfl⟩ := m
    exact same_ancestor ⟨_,actual_time x i⟩
  | refl => exact Same.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih h => exact ih.trans h

theorem caper_eventual (v : Same x y) :
    ∀ᶠ j in atTop, CardamomFree j x y := by
  obtain ⟨i,d,e⟩ := caper_same v
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop d,
    eventually_ge_atTop x,eventually_ge_atTop y] with j p q h t
  have u := cardamom_segment (h.trans_lt Nat.lt_two_pow_self) p
  rw [e] at u
  exact (cardamom_equiv j).trans u ((cardamom_equiv j).symm
    (cardamom_segment (t.trans_lt Nat.lt_two_pow_self) q))

lemma caper_le (j x : ℕ) : ridgeRoot x ≤ cardamomRoot j x :=
  ridge_le (caper_true (cardamom_true j x))

theorem caper_stable (x : ℕ) :
    ∀ᶠ j in atTop, cardamomRoot j x = ridgeRoot x := by
  filter_upwards [caper_eventual (ridge_true x)] with j h
  exact le_antisymm (cardamom_le h) (caper_le j x)

end CollatzConjecture.Ceiling.PermanentComponentFees

namespace CollatzConjecture.Ceiling.PermanentComponentFees
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw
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

/-- Restrict to actual least representatives of full components. -/
noncomputable def caperRoots (L : ℕ) :=
  (range (2^L)).filter fun a => 1 < a ∧ ridgeRoot a = a ∧ 9*(a+1) ≤ 4*2^L

noncomputable def caperPartial (L : ℕ) :=
  ∑ a ∈ caperRoots L, cardamomFee a

noncomputable def caperLimit : ℝ := ⨆ L, caperPartial L

lemma caper_spec :
    a ∈ caperRoots L ↔ 1 < a ∧ ridgeRoot a = a ∧ 9*(a+1) ≤ 4*2^L := by
  rw [caperRoots,mem_filter,mem_range]
  omega

lemma caper_mono : Monotone caperPartial := by
  intro L k g
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => by unfold cardamomFee;positivity)
  intro a m
  obtain ⟨l,h,u⟩ := caper_spec.mp m
  have t := Nat.pow_le_pow_right (n:=2) (by decide) g
  exact caper_spec.mpr ⟨l,h,by omega⟩

lemma caper_keep (s : L ≤ j) :
    caperPartial L ≤ cardamomC L j := by
  rw [cardamom_sum s]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => by unfold cardamomFee;positivity)
  intro a m
  obtain ⟨l,h,u⟩ := caper_spec.mp m
  exact (cardamom_spec s).mpr
    ⟨l,le_antisymm (cardamom_self j a) (h.ge.trans (caper_le j a)),u⟩

theorem caper_fixed (L : ℕ) :
    ∀ᶠ j in atTop, cardamomC L j = caperPartial L := by
  have t : ∀ᶠ j in atTop, ∀ a ∈ range (2^L), cardamomRoot j a = ridgeRoot a :=
    (eventually_all_finset _).mpr fun a _ => caper_stable a
  filter_upwards [t,eventually_ge_atTop L] with j v s
  rw [cardamom_sum s,caperPartial]
  apply sum_congr _ fun _ _ => rfl
  ext a
  by_cases b : a ∈ range (2^L)
  · rw [cardamom_spec s,caper_spec,v a b]
  simp only [cardamomClasses,caperRoots,mem_filter,b,false_and]

theorem caper_tail (s : L ≤ k) :
    caperPartial k + cassiaReserve k ≤ caperPartial L + cassiaReserve L := by
  obtain ⟨j,⟨v,u⟩,t⟩ := (((caper_fixed k).and (caper_fixed L)).and
    (eventually_ge_atTop k)).exists
  rw [← v,← u]
  exact cassia_tail s t

lemma caper_nonneg (L : ℕ) : 0 ≤ caperPartial L :=
  sum_nonneg fun _ _ => by unfold cardamomFee;positivity

lemma caper_reserve (L : ℕ) : 0 ≤ cassiaReserve L := by
  have := cassia_pos
  unfold cassiaReserve
  positivity

theorem caper_limit : Tendsto caperPartial atTop (𝓝 caperLimit) := by
  apply tendsto_atTop_ciSup caper_mono
  use caperPartial 0 + cassiaReserve 0
  rintro _ ⟨L,rfl⟩
  exact (le_add_of_nonneg_right (caper_reserve L)).trans (caper_tail (Nat.zero_le L))

lemma caper_bounds (L : ℕ) :
    caperPartial L ≤ caperLimit ∧ caperLimit ≤ caperPartial L + cassiaReserve L := by
  refine ⟨caper_mono.ge_of_tendsto caper_limit L,le_of_tendsto caper_limit ?_⟩
  filter_upwards [eventually_ge_atTop L] with k h
  exact (le_add_of_nonneg_right (caper_reserve k)).trans (caper_tail h)

end CollatzConjecture.Ceiling.PermanentComponentFees

namespace CollatzConjecture.Ceiling.PermanentComponentFees
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw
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

/-- A fixed eligible prefix can be resolved first. Afterwards every
larger opening and closing is inside the same short interval. -/
theorem caper_window (L : ℕ) :
    ∀ᶠ k in atTop, ∀ j ≥ k, caperPartial L ≤ cardamomC k j ∧
      cardamomC k j ≤ caperPartial L + cassiaReserve L := by
  obtain ⟨K,p⟩ := eventually_atTop.mp (caper_fixed L)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop L] with k u s
  intro j t
  refine ⟨(caper_mono s).trans (caper_keep t),?_⟩
  rw [← p j (u.trans t)]
  exact (le_add_of_nonneg_right (caper_reserve k)).trans (cassia_tail s t)

theorem caper_uniform (e : 0 < ε) :
    ∀ᶠ k in atTop, ∀ j ≥ k, |cardamomC k j - caperLimit| < ε := by
  obtain ⟨L,h⟩ := (cassia_limit.eventually (gt_mem_nhds e)).exists
  obtain ⟨a,b⟩ := caper_bounds L
  filter_upwards [caper_window L] with k p
  intro j t
  obtain ⟨u,v⟩ := p j t
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem caper_diagonal : Tendsto (fun k => cardamomC k k) atTop (𝓝 caperLimit) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [caper_uniform e] with k h
  rw [Real.dist_eq]
  exact h k le_rfl

theorem caper_no_savings (e : 0 < ε) :
    ∀ᶠ k in atTop, ∀ j ≥ k, cardamomC k k - cardamomC k j < ε := by
  obtain ⟨L,h⟩ := (cassia_limit.eventually (gt_mem_nhds e)).exists
  filter_upwards [caper_window L] with k p
  intro j t
  linarith [(p k le_rfl).2,(p j t).1]

lemma caper_positive : 0 ≤ caperLimit :=
  (caper_nonneg 0).trans (caper_bounds 0).1

lemma caper_atom (l : 1 < a) (p : ridgeRoot a = a) : cardamomFee a ≤ caperLimit := by
  obtain ⟨L,u⟩ := pow_unbounded_of_one_lt (9*(a+1)) (by decide : (1:ℕ) < 2)
  have w : a ∈ caperRoots L := caper_spec.mpr ⟨l,p,by omega⟩
  exact (single_le_sum (f:=cardamomFee) (fun _ _ => by unfold cardamomFee;positivity)
    w).trans (caper_bounds L).1

end CollatzConjecture.Ceiling.PermanentComponentFees

namespace CollatzConjecture.Ceiling.PermanentComponentFees
open Finset Filter Topology InvariantDensity TaoDensity CallerMinimumCharge SquareRootClock BulkComponentLaw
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

noncomputable def caperFee (a : ℕ) :=
  if 1 < a ∧ ridgeRoot a = a then cardamomFee a else 0

lemma caper_fee (a : ℕ) : 0 ≤ caperFee a := by
  rw [caperFee]
  split
  · unfold cardamomFee
    positivity
  exact le_rfl

lemma caper_cut (L : ℕ) :
    (∑ a ∈ range (4*2^L/9), caperFee a) = caperPartial L := by
  unfold caperFee caperPartial
  rw [← sum_filter]
  apply sum_congr _ fun _ _ => rfl
  ext a
  rw [mem_filter,mem_range,caper_spec]
  omega

lemma caper_grows : Tendsto (fun L : ℕ => 4*2^L/9) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_ge_atTop (9*N)] with L h
  have t : L < 2^L := Nat.lt_two_pow_self
  omega

/-- Exact limiting sum, with one term per noncentral full component. -/
theorem caper_series : HasSum caperFee caperLimit := by
  have p := summable_of_sum_range_le (c:=caperLimit) caper_fee (by
    intro N
    obtain ⟨L,h⟩ := (caper_grows.eventually (eventually_ge_atTop N)).exists
    refine le_trans (b:=∑ a ∈ range (4*2^L/9), caperFee a)
      (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun a _ _ => caper_fee a)) ?_
    rw [caper_cut]
    exact (caper_bounds L).1)
  have g : Tendsto (fun L : ℕ => ∑ a ∈ range (4*2^L/9), caperFee a) atTop
      (𝓝 (∑' a, caperFee a)) :=
    ((hasSum_iff_tendsto_nat_of_nonneg caper_fee _).mp p.hasSum).comp caper_grows
  simp only [caper_cut] at g
  rw [← tendsto_nhds_unique g caper_limit]
  exact p.hasSum

theorem caper_identity :
    Tendsto (fun k => cardamomC k k) atTop
      (𝓝 (∑' a : ℕ, if 1 < a ∧ ridgeRoot a = a then 4/((a:ℝ)+1) else 0)) := by
  change Tendsto _ _ (𝓝 (∑' a, caperFee a))
  rw [caper_series.tsum_eq]
  exact caper_diagonal

end CollatzConjecture.Ceiling.PermanentComponentFees
