import Collatz.Community.Ledger.CommonOrbitTwentieth
import Collatz.Community.Ledger.CertifiedTargetMargin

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
# Any finite list misses mass, even after sorting by largest charge

Continue the ordinary parent test in LocalVisitTests, the common-set
score from CommonOrbitPower and the visit lower bounds from
CertifiedTargetMargin. Complement to the rank upper bound. Independent
of the numerical constants of the upper bound.

For each z let w(z) be the ordinary target balance, namely the square
of its visit density less the sum of those squares over all parents.
Put d = b(8) and let L(S) be the sum of |w| outside S.

* junco_reserve. For every finite S of m vertices,
                 d^2 <= (m+1)*L(S).
  On a path visiting 8 record the first even parent 2*z with z in S
  that it visits, or none. Two equal labels imply agreement on every
  such parent visit. Exclude the finitely many starts in S. Then no
  positive common charge can lie in S, since distinct parents force
  one even and one odd. The two paths share 8 and therefore have a
  positive charge somewhere. Use Cauchy with at most m+1 labels.
* junco_cap. The sum of |w| capped at t^2 is at least 2*d*t-t^2.
  In each finite prefix select the m entries above the cap and
  minimize m*t^2+d^2/(m+1), then take limits.
* junco_diverges. The sum of square roots of |w| diverges. Otherwise
  divide the cap sum by t and use dominated convergence at t=0+.

This last divergence is unconditional, even in the event of complete
convergence of all Collatz trajectories. No sign assertion.
-/

namespace CollatzConjecture.Ceiling.ParentBalanceReserve
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower
open CertifiedTargetMargin hiding flag_yes flag_no flag_bounds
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


def JuncoTouch (S : Finset ℕ) (x i : ℕ) :=
  collatzStep^[i] x ∈ S.image (fun z => 2*z)

noncomputable def juncoLabel (S : Finset ℕ) (x : ℕ) :=
  if h : ∃ i, JuncoTouch S x i then collatzStep^[Nat.find h] x + 1 else 0

def juncoRange (S : Finset ℕ) := insert 0 (S.image (fun z => 2*z+1))

lemma junco_range (S : Finset ℕ) (x : ℕ) : juncoLabel S x ∈ juncoRange S := by
  unfold juncoLabel juncoRange
  split
  next h =>
    obtain ⟨z,l,v⟩ := mem_image.mp (show _ ∈ _ from Nat.find_spec h)
    exact mem_insert_of_mem (mem_image.mpr ⟨z,l,congrArg (·+1) v⟩)
  exact mem_insert_self ..

lemma junco_card (S : Finset ℕ) : (juncoRange S).card ≤ S.card+1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right card_image_le _)

/-- Knowing just the first even parent visited determines every
visit to a selected even parent, including through a cycle. -/
lemma junco_agree (p : juncoLabel S x = juncoLabel S y) (m : z ∈ S)
    (r : reachesTarget (2*z) x) : reachesTarget (2*z) y := by
  obtain ⟨i,u⟩ := r
  have h : ∃ i, JuncoTouch S x i := ⟨i,mem_image.mpr ⟨z,m,u.symm⟩⟩
  have e : Nat.find h ≤ i := Nat.find_min' h (mem_image.mpr ⟨z,m,u.symm⟩)
  rw [juncoLabel,dite_eq_left h,juncoLabel] at p
  split at p
  next q =>
    have w := Nat.succ.inj p
    refine ⟨i-Nat.find h+Nat.find q,?_⟩
    rw [Function.iterate_add_apply,← w,← Function.iterate_add_apply,Nat.sub_add_cancel e,u]
  omega

lemma junco_enter (h : x ≠ z) (v : reachesTarget z x) :
    ∃ u, reachesTarget u x ∧ collatzStep u = z := by
  obtain ⟨i,e⟩ := v
  cases i with
  | zero => exact (h e).elim
  | succ i =>
    rw [Function.iterate_succ_apply'] at e
    exact ⟨_,⟨i,rfl⟩,e⟩

lemma junco_parents (h : collatzStep x = z) (g : collatzStep y = z) :
    x = y ∨ x = 2*z ∨ y = 2*z := by
  simp only [collatzStep,Nat.even_iff] at h g
  split at h <;> split at g <;> omega

end CollatzConjecture.Ceiling.ParentBalanceReserve

namespace CollatzConjecture.Ceiling.ParentBalanceReserve
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower
open CertifiedTargetMargin hiding flag_yes flag_no flag_bounds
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


lemma junco_nonpos (p : juncoLabel S x = juncoLabel S y)
    (a : S.sup id < x) (b : S.sup id < y) (m : z ∈ S) :
    delta (Common x y) z ≤ 0 := by
  by_cases q : z ∈ Common x y
  · have l : z ≤ S.sup id := le_sup (f:=id) m
    obtain ⟨u,v,e⟩ := junco_enter (by omega : x ≠ z) q.1
    obtain ⟨w,r,d⟩ := junco_enter (by omega : y ≠ z) q.2
    apply delta_nonpos_of_feeder
    rcases junco_parents e d with h|h|h
    · subst w
      exact ⟨u,mem_filter.mpr ⟨parent_mem e,v,r⟩⟩
    · subst u
      exact ⟨_,mem_filter.mpr ⟨parent_mem e,v,junco_agree p m v⟩⟩
    subst w
    exact ⟨_,mem_filter.mpr ⟨parent_mem d,junco_agree p.symm m r,r⟩⟩
  exact (delta_absent q).le

lemma junco_save (p : juncoLabel S x = juncoLabel S y)
    (a : S.sup id < x) (b : S.sup id < y) (q : 8 ∈ Common x y) :
    1 ≤ points (Common x y) - selectedSum S (Common x y) := by
  unfold selectedSum
  rw [sum_congr rfl (fun z m => abs_of_nonpos (junco_nonpos p a b m)),sum_neg_distrib,
    points,flag_yes (eight_forces_fork q)]
  linarith [(delta_cut x y S).1,(flag_bounds (Common x y).Infinite).1]

noncomputable def juncoCell (S : Finset ℕ) (i x : ℕ) :=
  if juncoLabel S x = i then flag (reachesTarget 8 x) else 0

lemma junco_cross (S : Finset ℕ) (x y : ℕ) :
    (∑ i ∈ juncoRange S, juncoCell S i x * juncoCell S i y) =
      if juncoLabel S y = juncoLabel S x then flag (8 ∈ Common x y) else 0 := by
  unfold juncoCell
  simp only [ite_mul,zero_mul]
  rw [sum_ite_eq_of_mem _ _ _ (junco_range S x)]
  by_cases p : juncoLabel S y = juncoLabel S x
  · rw [ite_eq_left p,ite_eq_left p]
    by_cases v : reachesTarget 8 x <;> by_cases q : reachesTarget 8 y <;>
      simp [Common,flag,v,q]
  rw [ite_eq_right p,ite_eq_right p,mul_zero]

lemma junco_pair (S : Finset ℕ) (x y : ℕ) :
    (∑ i ∈ juncoRange S, juncoCell S i x * juncoCell S i y) ≤
      points (Common x y) - selectedSum S (Common x y) +
      3 * (flag (x ≤ S.sup id) + flag (y ≤ S.sup id)) := by
  rw [junco_cross]
  have h : 0 ≤ points (Common x y) - selectedSum S (Common x y) :=
    sub_nonneg.mpr (selected_le ..)
  have f := (flag_bounds (x ≤ S.sup id)).1
  have g := (flag_bounds (y ≤ S.sup id)).1
  split
  next p =>
    by_cases q : 8 ∈ Common x y
    · rw [flag_yes q]
      by_cases a : x ≤ S.sup id
      · rw [flag_yes a];linarith
      by_cases b : y ≤ S.sup id
      · rw [flag_yes b];linarith
      linarith [junco_save p.symm (lt_of_not_ge a) (lt_of_not_ge b) q]
    rw [flag_no q]
    linarith
  linarith

end CollatzConjecture.Ceiling.ParentBalanceReserve

namespace CollatzConjecture.Ceiling.ParentBalanceReserve
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower
open CertifiedTargetMargin hiding flag_yes flag_no flag_bounds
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


noncomputable def juncoMass (S : Finset ℕ) (N i : ℕ) :=
  ∑ x ∈ Icc 1 N, juncoCell S i x

lemma junco_total (S : Finset ℕ) (N : ℕ) :
    ∑ i ∈ juncoRange S, juncoMass S N i = total N (reachesTarget 8) := by
  unfold juncoMass total
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact sum_ite_eq_of_mem _ _ (fun _ => flag (reachesTarget 8 x)) (junco_range S x)

lemma junco_squares (S : Finset ℕ) (N : ℕ) :
    (total N (reachesTarget 8))^2 ≤
      ((S.card:ℝ)+1) * (∑ i ∈ juncoRange S, (juncoMass S N i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (juncoRange S) (fun _ => (1:ℝ)) (juncoMass S N)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,junco_total] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast junco_card S)
    (sum_nonneg fun _ _ => sq_nonneg _))

lemma junco_bound (S : Finset ℕ) (N : ℕ) :
    (∑ i ∈ juncoRange S, (juncoMass S N i)^2) ≤
      (∑ t ∈ square N, (points (Common t.1 t.2) - selectedSum S (Common t.1 t.2))) +
        6 * (S.sup id : ℕ) * N := by
  have h (i : ℕ) : (juncoMass S N i)^2 =
      ∑ t ∈ square N, juncoCell S i t.1 * juncoCell S i t.2 := by
    rw [sq]
    exact square_product _ _ _
  rw [sum_congr rfl (fun i _ => h i),sum_comm]
  refine (sum_le_sum (fun t _ => junco_pair S t.1 t.2)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add le_rfl (small_sum ..)

theorem junco_sample (S : Finset ℕ) (u : 0 < N) :
    (densitiesAt N 8)^2 ≤ ((S.card:ℝ)+1) *
      (mean N (fun s => points s - selectedSum S s) + 6*(S.sup id:ℕ)/N) := by
  change (positiveStartsFraction (reachesTarget 8) N)^2 ≤ _
  rw [← total_norm,div_pow,mean]
  have h := (junco_squares S N).trans (mul_le_mul_of_nonneg_left (junco_bound S N) (by positivity))
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  have z : (N:ℝ) ≠ 0 := by positivity
  field_simp

end CollatzConjecture.Ceiling.ParentBalanceReserve

namespace CollatzConjecture.Ceiling.ParentBalanceReserve
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower
open CertifiedTargetMargin hiding flag_yes flag_no flag_bounds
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


/-- Every m selected targets leave at least b(8)^2 / (m+1)
of the total absolute charge unaccounted for, regardless of height. -/
theorem junco_reserve {b : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
    (p : DensityList b) (h : CommonLaw μ) (S : Finset ℕ) :
    b 8^2 ≤ ((S.card:ℝ)+1)*(obstruction μ - selectedExcess S b) := by
  have t : Tendsto (fun N : ℕ => 6 * (S.sup id:ℕ) / (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have v := (selected_limit p h S).add t
  rw [add_zero] at v
  refine le_of_tendsto_of_tendsto ((p 8).pow 2) (v.const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with N l
  exact junco_sample S l

lemma junco_full {b : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
    (p : DensityList b) (h : CommonLaw μ) :
    Tendsto (fun n => ∑ z ∈ range n, |targetBalance b z|) atTop
      (𝓝 (obstruction μ + 2*b 8^2)) := by
  have f : targetBalance b 4 = -b 8^2 :=
    tendsto_nhds_unique (balance_limit p 4) (((p 8).pow 2).neg.congr fun N => (reference N).symm)
  have d : Tendsto (fun n : ℕ => n-1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k+1)] with n l
    exact Nat.le_sub_one_of_lt l
  have t := ((excess_limit p h).add_const (2*b 8^2)).comp d
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with n l
  change targetExcess (n-1) b + 2*b 8^2 = _
  rw [targetExcess,Nat.sub_add_cancel (by omega : 1 ≤ n),
    ← add_sum_erase _ _ (mem_range.mpr (by omega : 4 < n)),f,abs_neg,abs_of_nonneg (sq_nonneg _)]
  ring

end CollatzConjecture.Ceiling.ParentBalanceReserve

namespace CollatzConjecture.Ceiling.ParentBalanceReserve
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower
open CertifiedTargetMargin hiding flag_yes flag_no flag_bounds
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


lemma junco_parabola {d t e m : ℝ} (h : d^2 ≤ (m+1)*e) (p : 0 ≤ m) :
    2*d*t-t^2 ≤ e + m*t^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < m+1 by linarith)
  nlinarith only [h,sq_nonneg (d-(m+1)*t)]

lemma junco_trim {b : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
    (p : DensityList b) (h : CommonLaw μ) (L : Finset ℕ) (t : ℝ) :
    2*b 8*t-t^2 ≤ obstruction μ + 2*b 8^2 - (∑ z ∈ L, |targetBalance b z|) +
      (∑ z ∈ L, min |targetBalance b z| (t^2)) := by
  let S := L.filter fun z => t^2 ≤ |targetBalance b z|
  have r := junco_parabola (t:=t) (junco_reserve p h S) (Nat.cast_nonneg _)
  have f : ∑ z ∈ S, min |targetBalance b z| (t^2) = S.card*t^2 := by
    rw [sum_congr rfl (fun z m => min_eq_right (mem_filter.mp m).2),sum_const,nsmul_eq_mul]
  have g : ∑ z ∈ L \ S, min |targetBalance b z| (t^2) = ∑ z ∈ L \ S, |targetBalance b z| := by
    apply sum_congr rfl
    intro z m
    obtain ⟨a,u⟩ := mem_sdiff.mp m
    exact min_eq_left (le_of_not_ge (fun v => u (mem_filter.mpr ⟨a,v⟩)))
  have l : S ⊆ L := filter_subset ..
  rw [← sum_sdiff l (f:=fun z => |targetBalance b z|),
      ← sum_sdiff l (f:=fun z => min |targetBalance b z| (t^2)),g,f]
  unfold selectedExcess at r
  linarith only [r]

lemma junco_summable {b : ℕ → ℝ} (p : DensityList b) :
    Summable fun z => |targetBalance b z| := by
  obtain ⟨μ,h⟩ := common_law
  obtain ⟨B,e⟩ := (junco_full p h).bddAbove_range
  exact summable_of_sum_range_le (c:=B) (fun _ => abs_nonneg _) (fun n => e (Set.mem_range_self n))

/-- The lower estimate holds for every cap t^2. The constant 2*b(8)
comes from optimizing over the number of vertices retained. -/
theorem junco_cap {b : ℕ → ℝ} (p : DensityList b) (t : ℝ) :
    2*b 8*t-t^2 ≤ ∑' z, min |targetBalance b z| (t^2) := by
  obtain ⟨μ,h⟩ := common_law
  have g := ((junco_full p h).const_sub (obstruction μ + 2*b 8^2))
  have a : Summable (fun z => min |targetBalance b z| (t^2)) :=
    Summable.of_nonneg_of_le (fun _ => le_min (abs_nonneg _) (sq_nonneg _))
      (fun _ => min_le_left ..) (junco_summable p)
  have v := g.add a.hasSum.tendsto_sum_nat
  rw [sub_self,zero_add] at v
  exact ge_of_tendsto' v (fun n => junco_trim p h (range n) t)

end CollatzConjecture.Ceiling.ParentBalanceReserve

namespace CollatzConjecture.Ceiling.ParentBalanceReserve
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower
open CertifiedTargetMargin hiding flag_yes flag_no flag_bounds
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


lemma junco_dom {x t : ℝ} (a : 0 ≤ x) (v : 0 < t) :
    ‖min x (t^2)/t‖ ≤ Real.sqrt x := by
  have n := le_min a (sq_nonneg t)
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg n v.le)]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,div_le_iff₀ (by positivity),sq]
  exact mul_le_mul (min_le_left ..) (min_le_right ..) n a

theorem junco_not_summable {b : ℕ → ℝ} (p : DensityList b) :
    ¬Summable (fun z => Real.sqrt |targetBalance b z|) := by
  intro s
  let f (t : ℝ) (z : ℕ) := min |targetBalance b z| (t^2)/t
  have l : Tendsto (fun t => ∑' z, f t z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have r : Tendsto (fun t => ∑' z, f t z) (𝓝[>] (0:ℝ)) (𝓝 (∑' _z : ℕ, (0:ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (g:=fun _ => (0:ℝ)) s ?_ ?_
      · intro z
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t u
          exact div_nonneg (le_min (abs_nonneg _) (sq_nonneg _)) (le_of_lt u)
        filter_upwards [self_mem_nhdsWithin] with t u
        exact (div_le_iff₀ (show 0 < t from u)).mpr
          ((min_le_right ..).trans_eq (sq t))
      filter_upwards [self_mem_nhdsWithin] with t u z
      exact junco_dom (abs_nonneg _) u
    simpa using r
  have a : Tendsto (fun t => 2*b 8-t) (𝓝[>] (0:ℝ)) (𝓝 (2*b 8)) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_sub (2*b 8)
  have e : 2*b 8 ≤ 0 := by
    apply le_of_tendsto_of_tendsto a l
    filter_upwards [self_mem_nhdsWithin] with t u
    unfold f
    rw [tsum_div_const,le_div_iff₀ (show 0 < t from u)]
    exact le_trans (le_of_eq (by ring)) (junco_cap p t)
  have v : 0 < b 8 := unit_anchor p (by decide) (by decide)
  linarith

theorem junco_diverges {b : ℕ → ℝ} (p : DensityList b) :
    Tendsto (fun n => ∑ z ∈ range n, |targetBalance b z|^(1/2:ℝ)) atTop atTop := by
  have t := junco_not_summable p
  rw [summable_iff_not_tendsto_nat_atTop_of_nonneg (fun _ => Real.sqrt_nonneg _),not_not] at t
  simpa only [Real.sqrt_eq_rpow] using t

end CollatzConjecture.Ceiling.ParentBalanceReserve
