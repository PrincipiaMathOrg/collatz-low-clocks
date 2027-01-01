import Collatz.Community.Ledger.ParentBalanceReserve
import Collatz.Community.Ledger.SparseNonperiodicCover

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
# Universal lower bounds for the mass omitted by any list

For the ordinary Collatz iteration let w(z) be the square of the visit
density less the sum of those squares over parents of z. Write L(S)
for the sum of |w| outside S. In the notation of LocalVisitTests
this is obstruction minus selectedExcess, by junco_full.

* beech_lower. For a finite set A of noncyclic anchors, suppose at least
  fraction X >= 0 of all starts visit some anchor in every sufficiently
  large sample. Then X^2 <= (#S + #A) L(S) for every finite list S.
  Record just the first visit to A or to any marked even parent 2*z
  with z in S. Equal records force a common noncyclic vertex as well
  as agreement on every marked visit. Except for starts in S the
  positive common charge must therefore be outside S.
* beech_reserve. The sparse nonperiodic cover gives #A <= 2^(19j)
  and X = 1-O(2^(-j)) for all sufficiently large j, with no restriction
  to a particular basin.
* beech_cap. The sum of |w| capped at t^2 is at least
  (2-O(2^(-j)))t for all 0 <= t <= 2^(-20j).
* beech_large. The product #S * L(S) is at least 1-O(2^(-j))
  whenever #S >= 2^(20j), even for lists chosen by largest charge.

No conclusion on the sign of the retained excess.
-/

namespace CollatzConjecture.Ceiling.UniversalBalanceReserve
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve SparseNonperiodicCover CommonOrbitTwentieth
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


def beechMarks (A S : Finset ℕ) := A ∪ S.image (fun z => 2*z)

def BeechAccess (A : Finset ℕ) (x : ℕ) := ∃ a ∈ A, reachesTarget a x

noncomputable def beechLabel (G : Finset ℕ) (x : ℕ) :=
  if h : ∃ i : ℕ, collatzStep^[i] x ∈ G then collatzStep^[Nat.find h] x else 0

lemma beech_first (p : z ∈ G) (v : reachesTarget z x) :
    beechLabel G x ∈ G ∧ reachesTarget (beechLabel G x) x ∧ reachesTarget z (beechLabel G x) := by
  obtain ⟨i,rfl⟩ := v
  have t : ∃ j, collatzStep^[j] x ∈ G := ⟨i,p⟩
  rw [beechLabel,dite_eq_left t]
  refine ⟨Nat.find_spec t,⟨Nat.find t,rfl⟩,i-Nat.find t,?_⟩
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel (Nat.find_min' t p)]

lemma beech_member (p : BeechAccess A x) : beechLabel (beechMarks A S) x ∈ beechMarks A S := by
  obtain ⟨z,m,v⟩ := p
  exact (beech_first (mem_union_left _ m) v).1

lemma beech_move (p : beechLabel (beechMarks A S) x = beechLabel (beechMarks A S) y)
    (r : BeechAccess A y) (m : z ∈ beechMarks A S) (v : reachesTarget z x) :
    reachesTarget z y := by
  obtain ⟨u,l,f⟩ := r
  have g : reachesTarget (beechLabel (beechMarks A S) y) y :=
    (beech_first (mem_union_left _ l) f).2.1
  rw [← p] at g
  exact follows g (beech_first m v).2.2

lemma beech_nonpos (p : beechLabel (beechMarks A S) x = beechLabel (beechMarks A S) y)
    (l : BeechAccess A x) (r : BeechAccess A y)
    (a : S.sup id < x) (b : S.sup id < y) (m : z ∈ S) :
    delta (Common x y) z ≤ 0 := by
  by_cases q : z ∈ Common x y
  · have c : z ≤ S.sup id := le_sup (f:=id) m
    have d : 2*z ∈ beechMarks A S :=
      mem_union_right _ (mem_image.mpr ⟨z,m,rfl⟩)
    obtain ⟨u,v,e⟩ := junco_enter (by omega : x ≠ z) q.1
    obtain ⟨w,f,g⟩ := junco_enter (by omega : y ≠ z) q.2
    apply delta_nonpos_of_feeder
    rcases junco_parents e g with h|h|h
    · subst w
      exact ⟨u,mem_filter.mpr ⟨parent_mem e,v,f⟩⟩
    · subst u
      exact ⟨_,mem_filter.mpr ⟨parent_mem e,v,beech_move p r d v⟩⟩
    subst w
    exact ⟨_,mem_filter.mpr ⟨parent_mem g,beech_move p.symm l d f,f⟩⟩
  exact (delta_absent q).le

end CollatzConjecture.Ceiling.UniversalBalanceReserve

namespace CollatzConjecture.Ceiling.UniversalBalanceReserve
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve SparseNonperiodicCover CommonOrbitTwentieth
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


lemma beech_head (r : z ∈ Common x y) (u : ¬Cyclic z) :
    ∃ a, delta (Common x y) a = 1 := by
  obtain ⟨a,m,f⟩ := first_common ⟨z,r⟩
  have n : ¬ Cyclic a := fun g => u (g.forward (f z r))
  have e : feeders (Common x y) a = ∅ := by
    refine eq_empty_of_forall_notMem fun w h => ?_
    obtain ⟨i,v⟩ := feeder_iff.mp h
    obtain ⟨j,rfl⟩ := f w i
    exact n ⟨j+1,Nat.succ_pos _,by rwa [Function.iterate_succ_apply']⟩
  exact ⟨a,by rw [delta_card,e,flag_yes m,card_empty,Nat.cast_zero,sub_zero]⟩

lemma beech_save (c : ∀ a ∈ A, ¬Cyclic a)
    (p : beechLabel (beechMarks A S) x = beechLabel (beechMarks A S) y)
    (l : BeechAccess A x) (r : BeechAccess A y)
    (a : S.sup id < x) (b : S.sup id < y) :
    1 ≤ points (Common x y) - selectedSum S (Common x y) := by
  obtain ⟨z,m,t⟩ := l
  obtain ⟨u,v⟩ := beech_head (x:=x) (y:=y) ⟨t,beech_move p r (mem_union_left _ m) t⟩ (c z m)
  have f : u ∉ S := by
    intro w
    have := beech_nonpos p ⟨z,m,t⟩ r a b w
    linarith
  have h := selected_le (insert u S) x y
  unfold selectedSum at h ⊢
  rw [sum_insert f,v,abs_one] at h
  linarith

noncomputable def beechCell (A S : Finset ℕ) (i x : ℕ) :=
  if beechLabel (beechMarks A S) x = i then flag (BeechAccess A x) else 0

lemma beech_pair (h : ∀ a ∈ A, ¬Cyclic a) (S : Finset ℕ) (x y : ℕ) :
    (∑ i ∈ beechMarks A S, beechCell A S i x * beechCell A S i y) ≤
      points (Common x y) - selectedSum S (Common x y) +
      3 * (flag (x ≤ S.sup id) + flag (y ≤ S.sup id)) := by
  have q : 0 ≤ points (Common x y) - selectedSum S (Common x y) :=
    sub_nonneg.mpr (selected_le ..)
  have f := (flag_bounds (x ≤ S.sup id)).1
  have g := (flag_bounds (y ≤ S.sup id)).1
  by_cases l : BeechAccess A x
  · unfold beechCell
    simp only [ite_mul,zero_mul,flag_yes l,one_mul]
    rw [sum_ite_eq_of_mem _ _ _ (beech_member l)]
    split
    next p =>
      by_cases r : BeechAccess A y
      · rw [flag_yes r]
        by_cases a : x ≤ S.sup id
        · rw [flag_yes a];linarith
        by_cases b : y ≤ S.sup id
        · rw [flag_yes b];linarith
        linarith [beech_save h p.symm l r (lt_of_not_ge a) (lt_of_not_ge b)]
      rw [flag_no r]
      linarith
    linarith
  simp only [beechCell,flag_no l,ite_self,zero_mul,sum_const_zero]
  linarith

end CollatzConjecture.Ceiling.UniversalBalanceReserve

namespace CollatzConjecture.Ceiling.UniversalBalanceReserve
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve SparseNonperiodicCover CommonOrbitTwentieth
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

noncomputable def beechMass (A S : Finset ℕ) (N i : ℕ) :=
  ∑ x ∈ Icc 1 N, beechCell A S i x

lemma beech_total (A S : Finset ℕ) (N : ℕ) :
    ∑ i ∈ beechMarks A S, beechMass A S N i = total N (BeechAccess A) := by
  unfold beechMass total
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases p : BeechAccess A x
  · exact sum_ite_eq_of_mem _ _ (fun _ => flag (BeechAccess A x)) (beech_member p)
  simp [beechCell,flag_no p]

lemma beech_card (A S : Finset ℕ) : (beechMarks A S).card ≤ S.card+A.card := by
  refine (card_union_le ..).trans ?_
  rw [add_comm S.card]
  exact Nat.add_le_add_left card_image_le _

lemma beech_squares (A S : Finset ℕ) (N : ℕ) :
    (total N (BeechAccess A))^2 ≤
      ((S.card:ℝ)+A.card) * (∑ i ∈ beechMarks A S, (beechMass A S N i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (beechMarks A S) (fun _ => (1:ℝ)) (beechMass A S N)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,beech_total] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast beech_card A S)
    (sum_nonneg fun _ _ => sq_nonneg _))

lemma beech_bound (c : ∀ a ∈ A, ¬Cyclic a) (S : Finset ℕ) (N : ℕ) :
    (∑ i ∈ beechMarks A S, (beechMass A S N i)^2) ≤
      (∑ t ∈ square N, (points (Common t.1 t.2) - selectedSum S (Common t.1 t.2))) +
        6 * (S.sup id : ℕ) * N := by
  have h (i : ℕ) : (beechMass A S N i)^2 =
      ∑ t ∈ square N, beechCell A S i t.1 * beechCell A S i t.2 := by
    rw [sq]
    exact square_product _ _ _
  rw [sum_congr rfl (fun i _ => h i),sum_comm]
  refine (sum_le_sum (fun t _ => beech_pair c S t.1 t.2)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add le_rfl (small_sum ..)

theorem beech_sample (c : ∀ a ∈ A, ¬Cyclic a) (S : Finset ℕ) (u : 0 < N) :
    (positiveStartsFraction (BeechAccess A) N)^2 ≤ ((S.card:ℝ)+A.card) *
      (mean N (fun s => points s - selectedSum S s) + 6*(S.sup id:ℕ)/N) := by
  rw [← total_norm,div_pow,mean]
  have h := (beech_squares A S N).trans (mul_le_mul_of_nonneg_left (beech_bound c S N) (by positivity))
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  have z : (N:ℝ) ≠ 0 := by positivity
  field_simp

end CollatzConjecture.Ceiling.UniversalBalanceReserve

namespace CollatzConjecture.Ceiling.UniversalBalanceReserve
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve SparseNonperiodicCover CommonOrbitTwentieth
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


lemma beech_lower {b : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
    (p : DensityList b) (h : CommonLaw μ) (c : ∀ a ∈ A, ¬Cyclic a)
    (u : 0 ≤ X) (v : ∀ᶠ N in atTop, X ≤ positiveStartsFraction (BeechAccess A) N)
    (S : Finset ℕ) :
    X^2 ≤ ((S.card:ℝ)+A.card)*(obstruction μ - selectedExcess S b) := by
  have t : Tendsto (fun N : ℕ => 6 * (S.sup id:ℕ) / (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have f := (selected_limit p h S).add t
  rw [add_zero] at f
  refine ge_of_tendsto (f.const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0,v] with N l a
  exact (pow_le_pow_left₀ u a 2).trans (beech_sample c S l)

lemma beech_gap {b : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
    (p : DensityList b) (h : CommonLaw μ) (S : Finset ℕ) :
    0 ≤ obstruction μ - selectedExcess S b := by
  refine ge_of_tendsto' (selected_limit p h S) ?_
  intro N
  exact div_nonneg (sum_nonneg fun _ _ => sub_nonneg.mpr (selected_le ..)) (sq_nonneg _)

/-- A list of marked parents plus a sparse list of noncyclic
anchors covers almost all starts, including hypothetical escapes
and hypothetical basins of other cycles. -/
theorem beech_reserve {b : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
    (p : DensityList b) (h : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, 0 ≤ 1 - B/2^j ∧ ∀ S : Finset ℕ,
      (1-B/2^j)^2 ≤ ((S.card:ℝ)+2^(19*j)) * (obstruction μ - selectedExcess S b) := by
  obtain ⟨B,hB,f⟩ := vale_list
  have t : Tendsto (fun j : ℕ => B/(2:ℝ)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine ⟨B,hB,?_⟩
  filter_upwards [f,t.eventually (gt_mem_nhds zero_lt_one)] with j m l
  obtain ⟨A,q,c,v⟩ := m
  have u : 0 ≤ 1-B/(2:ℝ)^j := sub_nonneg.mpr (le_of_lt l)
  refine ⟨u,fun S => ?_⟩
  refine le_trans (beech_lower p h c u ?_ S)
    (mul_le_mul_of_nonneg_right (by gcongr) (beech_gap p h S))
  filter_upwards [eventually_ge_atTop (cragH j)] with N n
  have r := positiveStartsFraction_not_add (BeechAccess A) ((crag_pos j).trans_le n)
  have w : positiveStartsFraction (fun x => ¬BeechAccess A x) N ≤ B/2^j := v N n
  linarith

end CollatzConjecture.Ceiling.UniversalBalanceReserve

namespace CollatzConjecture.Ceiling.UniversalBalanceReserve
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve SparseNonperiodicCover CommonOrbitTwentieth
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

lemma beech_parabola {d t e m k : ℝ} (h : d^2 ≤ (m+k)*e) (p : 0 ≤ m) (q : 0 < k) :
    2*d*t-k*t^2 ≤ e + m*t^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < m+k by linarith)
  nlinarith only [h,sq_nonneg (d-(m+k)*t)]

lemma beech_trim {b : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
    (r : ∀ S : Finset ℕ,
      X^2 ≤ ((S.card:ℝ)+Y) * (obstruction μ - selectedExcess S b))
    (y : 0 < Y) (L : Finset ℕ) (t : ℝ) :
    2*X*t-Y*t^2 ≤ obstruction μ + 2*b 8^2 - (∑ z ∈ L, |targetBalance b z|) +
      (∑ z ∈ L, min |targetBalance b z| (t^2)) := by
  let S := L.filter fun z => t^2 ≤ |targetBalance b z|
  have r := beech_parabola (t:=t) (r S) (Nat.cast_nonneg _) y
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

/-- For t up to 2^(-20*j), at most (2B+1)/2^j is lost
from the constant 2 in the rescaled lower bound. -/
theorem beech_cap {b : ℕ → ℝ} (p : DensityList b) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1/(2:ℝ)^(20*j) →
      (2-B/2^j)*t ≤ ∑' z, min |targetBalance b z| (t^2) := by
  obtain ⟨μ,h⟩ := common_law
  obtain ⟨B,hB,f⟩ := beech_reserve p h
  refine ⟨2*B+1,by positivity,?_⟩
  filter_upwards [f] with j u
  intro t t₀ a
  have g := ((junco_full p h).const_sub (obstruction μ + 2*b 8^2))
  have s : Summable (fun z => min |targetBalance b z| (t^2)) :=
    Summable.of_nonneg_of_le (fun _ => le_min (abs_nonneg _) (sq_nonneg _))
      (fun _ => min_le_left ..) (junco_summable p)
  have v := g.add s.hasSum.tendsto_sum_nat
  rw [sub_self,zero_add] at v
  refine le_trans ?_ (ge_of_tendsto' v (fun n => beech_trim u.2 (by positivity) (range n) t))
  have w : (2:ℝ)^(19*j)*t ≤ 1/(2:ℝ)^j := by
    refine (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (2:ℝ)^(19*j))).trans_eq ?_
    rw [show 20*j=19*j+j by omega,pow_add]
    field_simp
  have d := mul_le_mul_of_nonneg_right w t₀
  rw [add_div,mul_div_assoc]
  linarith only [d]

end CollatzConjecture.Ceiling.UniversalBalanceReserve

namespace CollatzConjecture.Ceiling.UniversalBalanceReserve
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower ParentBalanceReserve SparseNonperiodicCover CommonOrbitTwentieth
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


/-- The constant in front of the reciprocal of the list size
is at least one, up to a power saving, independently of b(8). -/
theorem beech_large {b : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}
    (p : DensityList b) (h : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ S : Finset ℕ, 2^(20*j) ≤ S.card →
        1-B/2^j ≤ S.card * (obstruction μ - selectedExcess S b) := by
  obtain ⟨B,hB,f⟩ := beech_reserve p h
  refine ⟨2*B+1,by positivity,?_⟩
  filter_upwards [f] with j u
  intro S s
  have a : (2:ℝ)^(19*j) ≤ (1/2^j)*(S.card:ℝ) := by
    have r : (2:ℝ)^(20*j) ≤ S.card := by exact_mod_cast s
    rw [show 20*j=19*j+j by omega, pow_add] at r
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    exact r
  have m := mul_le_mul_of_nonneg_right a (beech_gap p h S)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1+1/2^j by positivity)
  have w : (1-(2*B+1)/2^j)*(1+1/2^j) ≤ (1-B/2^j)^2 := by
    rw [add_div,mul_div_assoc]
    simp only [div_eq_mul_inv]
    nlinarith only [sq_nonneg ((B+1)*((2:ℝ)^j)⁻¹)]
  linarith only [w,m,u.2 S]

end CollatzConjecture.Ceiling.UniversalBalanceReserve
