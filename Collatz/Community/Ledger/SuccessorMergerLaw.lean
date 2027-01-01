import Collatz.Community.Ledger.OctaveMergerLaw
import Collatz.Community.Ledger.SelectedCeilingLaw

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
# Remove the parent weight from each merger

At heights m=2v between N+1 and 2N where v=2 mod 3 and a genuine
merger occurs, count only the sampled size of the old component of v.
Take the fraction of this weight for which the new vertex does not
reach 1 in the enlarged box. It has the same limit as the merger
fraction weighted by the product of both sizes.

* sorrel_conditional uses SelectedCeilingLaw at ceiling 2v-1. Early
  iterates divided by the input are nonincreasing on each relevant
  arithmetic column, and the total selected agreement is positive
  in density by doubling and a bounded shift of early-visible rows.
* sorrel_skip bounds the entire cost of redundant mergers by N.
* sorrel_lower, sorrel_limit and sorrel_compare give the lower bound,
  limiting ratio and comparison with OctaveMergerLaw.
* sorrel_test is equivalent to the full conjecture. The required
  vanishing remains open.
-/

namespace CollatzConjecture.Ceiling.SuccessorMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma sorrel_step (s : x ≤ y) (t : v*x ≤ u*y) (q : Even v ↔ Even u) :
    collatzStep v*x ≤ collatzStep u*y := by
  by_cases a : Even u
  · rw [collatzStep,collatzStep,ite_eq_left (q.mpr a),ite_eq_left a]
    have b : v = 2*(v/2) := by have := Nat.even_iff.mp (q.mpr a); omega
    have d : u = 2*(u/2) := by have := Nat.even_iff.mp a; omega
    rw [b,d,mul_assoc,mul_assoc] at t
    omega
  rw [collatzStep,collatzStep,ite_eq_right (mt q.mp a),ite_eq_right a,
    add_mul,add_mul,one_mul,one_mul,mul_assoc,mul_assoc]
  omega

lemma sorrel_slope (x j k : ℕ) (g : j ≤ k) :
    ∀ a : ℕ, ∃ w : ℕ,
      collatzStep^[j] (x+2^k*a) = collatzStep^[j] x + 2^(k-j)*w ∧
      collatzStep^[j] (x+2^k*a)*x ≤ collatzStep^[j] x*(x+2^k*a) := by
  induction j with
  | zero =>
    exact fun a => ⟨a,by simp,by simp [mul_comm]⟩
  | succ j ih =>
    intro a
    obtain ⟨w,h,t⟩ := ih (by omega) a
    let d := k-(j+1)
    have l : k-j = d+1 := by unfold d;omega
    rw [l] at h
    obtain ⟨b,z⟩ := step_shift (collatzStep^[j] x) d w
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    refine ⟨b,by rw [h,z],sorrel_step (by omega) t ?_⟩
    have e : Even (2^(d+1)*w) := ⟨2^d*w,by rw [pow_succ];ring⟩
    rw [h,Nat.even_add]
    simp [e]

lemma sorrel_rise (g : 0 < x) (t : Visible k (2*x-1) x) (a : ℕ) :
    Visible k (2*(x+2^k*a)-1) (x+2^k*a) := by
  intro j u
  obtain ⟨_,_,v⟩ := sorrel_slope x j k u a
  have b : collatzStep^[j] x < 2*x := by have := t j u;omega
  have d := v.trans_lt (Nat.mul_lt_mul_of_pos_right b (show 0 < x+2^k*a by omega))
  rw [mul_assoc, mul_comm x,← mul_assoc] at d
  have := Nat.lt_of_mul_lt_mul_right d
  omega

end CollatzConjecture.Ceiling.SuccessorMergerLaw

namespace CollatzConjecture.Ceiling.SuccessorMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- Addresses of the lower (even) successors v=m/2 at new heights
m=4 mod 6 in N+1,...,2N. The square supplies the upper bound v≤N. -/
def SorrelBand (N v : ℕ) := N < 2*v ∧ v%3 = 2

def SorrelW (N x _y : ℕ) := SorrelBand N x

def sorrelH (x _y : ℕ) := 2*x-1

lemma sorrel_ok (N : ℕ) : YarrowOK N (SorrelW N) sorrelH := by
  intro x y g
  have t := g.1
  unfold sorrelH
  omega

lemma sorrel_left (N J y : ℕ) : YarrowRow (2^J*3)
    (fun x => YarrowEarly J (SorrelW N) sorrelH x y) := by
  rintro x a b ⟨⟨l,d⟩,v,u⟩ _
  unfold sorrelH at v u
  rw [mul_assoc (2^J) 3 a]
  refine ⟨⟨by omega,?_⟩,sorrel_rise (by omega) v (3*a),?_⟩
  · rw [← mul_assoc,mul_comm (2^J) 3,mul_assoc]
    omega
  intro j g
  exact (u j g).trans (show 2*x-1 ≤ 2*(x+2^J*(3*a))-1 by omega)

lemma sorrel_mask (N J : ℕ) :
    YarrowMask (2^J*3) (YarrowEarly J (SorrelW N) sorrelH) := by
  refine ⟨sorrel_left N J,?_⟩
  rintro x y a b ⟨l,r,_⟩ ⟨_,_,u⟩
  refine ⟨l,r,fun j g => ?_⟩
  have t := u j g
  unfold sorrelH at t
  rw [mul_assoc (2^J) 3 b] at t
  exact (iterate_order _ (3*b) J j g).trans t

noncomputable def sorrelAll (N : ℕ) :=
  pairFraction (YarrowHit (SorrelW N) sorrelH) N

noncomputable def sorrelLaw (N : ℕ) :=
  yarrowLaw N (SorrelW N) sorrelH

theorem sorrel_select (h : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ Q : Set ℕ → Prop,
      |sorrelLaw N Q - sorrelAll N * heathPick μ Q| ≤ ε := by
  obtain ⟨J,g⟩ := yarrow_select h e
  filter_upwards [g J le_rfl (2^J*3) (by positivity)] with N z
  exact z _ _ (sorrel_ok N) (sorrel_mask N J)

end CollatzConjecture.Ceiling.SuccessorMergerLaw

namespace CollatzConjecture.Ceiling.SuccessorMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

noncomputable def sorrelRim (N J : ℕ) :=
  (visibleSet N N J).filter fun x => N < 2*x

noncomputable def sorrelBand (N J : ℕ) :=
  (sorrelRim N J).filter fun x => x%3 = 2

noncomputable def sorrelCover (N J k : ℕ) :=
  (visibleSet N N J).filter fun x => N < 2^k*x

lemma sorrel_double (v : x ∈ visibleSet N N J) (h : 2*x ≤ N) :
    2*x ∈ visibleSet N N J := by
  obtain ⟨p,g⟩ := mem_filter.mp v
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp p).1;omega,h⟩,?_⟩
  intro i t
  cases i with
  | zero => exact h
  | succ i =>
    rw [Function.iterate_succ_apply,show collatzStep (2*x) = x by simp [collatzStep]]
    exact g i (by omega)

lemma sorrel_cover (N J k : ℕ) :
    (sorrelCover N J k).card ≤ k*(sorrelRim N J).card := by
  induction k with
  | zero =>
    rw [zero_mul,nonpos_iff_eq_zero,card_eq_zero]
    refine eq_empty_of_forall_notMem fun x g => ?_
    obtain ⟨p,h⟩ := mem_filter.mp g
    simp only [pow_zero,one_mul] at h
    exact h.not_ge (mem_Icc.mp (mem_filter.mp p).1).2
  | succ k ih =>
    have t : (sorrelCover N J (k+1) \ sorrelRim N J).card ≤ (sorrelCover N J k).card := by
      refine card_le_card_of_injOn (fun x => 2*x) ?_ ?_
      · intro x g
        obtain ⟨p,r⟩ := mem_sdiff.mp g
        obtain ⟨q,u⟩ := mem_filter.mp p
        have v := le_of_not_gt fun h : N < 2*x => r (mem_filter.mpr ⟨q,h⟩)
        rw [pow_succ,mul_assoc] at u
        exact mem_filter.mpr ⟨sorrel_double q v,u⟩
      intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h
    have d := le_card_sdiff (t:=sorrelCover N J (k+1)) (s:=sorrelRim N J)
    rw [Nat.succ_mul]
    omega

lemma sorrel_rim (N J k : ℕ) :
    (visibleSet N N J).card ≤ N/2^k + k*(sorrelRim N J).card := by
  have t : visibleSet N N J ⊆ Icc 1 (N/2^k) ∪ sorrelCover N J k := by
    intro x g
    by_cases q : N < 2^k*x
    · exact mem_union_right _ (mem_filter.mpr ⟨g,q⟩)
    exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp g).1).1,
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by rw [mul_comm];omega)⟩)
  have w := (card_le_card t).trans (card_union_le ..)
  simpa using w.trans (Nat.add_le_add_left (sorrel_cover N J k) _)

end CollatzConjecture.Ceiling.SuccessorMergerLaw

namespace CollatzConjecture.Ceiling.SuccessorMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma sorrel_back (g : x ∈ sorrelRim N J) (h : N/2 + 2*2^J < x) (t : a ≤ 2)
    (r : (x-2^J*a)%3 = 2) : x-2^J*a ∈ sorrelBand N J := by
  obtain ⟨p,_⟩ := mem_filter.mp g
  obtain ⟨v,u⟩ := mem_filter.mp p
  have b := (mem_Icc.mp v).2
  have l := Nat.mul_le_mul_left (2^J) t
  rw [mul_comm (2^J) 2] at l
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨by omega,by omega⟩,?_⟩,by omega⟩,r⟩
  intro i e
  have z := iterate_order (x-2^J*a) a J i e
  rw [Nat.sub_add_cancel (by omega)] at z
  exact z.trans (u i e)

lemma sorrel_trit (N J : ℕ) :
    (sorrelRim N J).card ≤ 2*2^J + 3*(sorrelBand N J).card := by
  let S := sorrelBand N J
  let D := 2^J
  let L := Ioc (N/2) (N/2+2*D)
  let A := S.image (fun x => x+D)
  let B := S.image (fun x => x+2*D)
  have f : D%3 ≠ 0 := by
    intro q
    exact (by decide : ¬ (3:ℕ) ∣ 2)
      (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero q : 3 ∣ 2^J))
  have v : sorrelRim N J ⊆ L ∪ S ∪ A ∪ B := by
    intro x g
    simp only [mem_union]
    by_cases h : N/2+2*D < x
    · have l := Nat.sub_add_cancel (by omega : D ≤ x)
      have r := Nat.sub_add_cancel (by omega : 2*D ≤ x)
      have z : x%3=2 ∨ (x-D)%3=2 ∨ (x-2*D)%3=2 := by
        have q (x u v d : ℕ) (g : d%3 ≠ 0) (p : u+d=x) (q : v+2*d=x) :
            x%3=2 ∨ u%3=2 ∨ v%3=2 := by
          have e : d%3=1 ∨ d%3=2 := by omega
          have h : v%3=0 ∨ v%3=1 ∨ v%3=2 := by omega
          rcases e with e|e <;> rcases h with h|h|h <;> omega
        exact q _ _ _ _ f l r
      rcases z with p|p|p
      · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨g,p⟩)))
      · have d := sorrel_back g h (show 1 ≤ 2 by decide) (by rwa [mul_one])
        rw [mul_one] at d
        exact Or.inl (Or.inr (mem_image.mpr ⟨x-D,d,by omega⟩))
      have d := sorrel_back g h (show 2 ≤ 2 by decide) (by rwa [mul_comm])
      rw [mul_comm (2^J) 2] at d
      exact Or.inr (mem_image.mpr ⟨x-2*D,d,by omega⟩)
    have t := (mem_filter.mp g).2
    exact Or.inl (Or.inl (Or.inl (mem_Ioc.mpr ⟨by omega,by omega⟩)))
  have k : L.card = 2*D := by simp [L]
  have u : A.card ≤ S.card := card_image_le
  have t : B.card ≤ S.card := card_image_le
  change _ ≤ 2*D+3*S.card
  have := card_le_card v
  have := card_union_le (L ∪ S ∪ A) B
  have := card_union_le (L ∪ S) A
  have := card_union_le L S
  omega

end CollatzConjecture.Ceiling.SuccessorMergerLaw

namespace CollatzConjecture.Ceiling.SuccessorMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma sorrel_floor :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ J : ℕ,
      c*(N:ℝ) ≤ ((visibleSet N N J).card:ℝ) := by
  obtain ⟨f,p⟩ := density_list
  have t := mul_pos fell_pos (one_pos p)
  refine ⟨_,half_pos t,?_⟩
  filter_upwards [eventually_ge_atTop 4,
    (larch_visible p).eventually (lt_mem_nhds (half_lt_self t))] with N u v J
  have g : larchSet N N ⊆ visibleSet N N J := by
    intro x h
    obtain ⟨a,b⟩ := larch_mem.mp h
    exact mem_filter.mpr ⟨a,fun i _ => stays_of_one b u i⟩
  have w : 0 < N := by omega
  rw [larch_mass,lt_div_iff₀ (by positivity : 0 < (N:ℝ))] at v
  exact v.le.trans (Nat.cast_le.mpr (card_le_card g))

lemma sorrel_top :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ J : ℕ,
      c*(N:ℝ) ≤ ((sorrelRim N J).card:ℝ) := by
  obtain ⟨d,h,t⟩ := sorrel_floor
  have l : Tendsto (fun k : ℕ => 1/(2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨k,u,v⟩ := ((eventually_gt_atTop 0).and
    (l.eventually (gt_mem_nhds (half_pos h)))).exists
  have b : 0 < (k:ℝ) := by exact_mod_cast u
  refine ⟨d/2/k,by positivity,?_⟩
  filter_upwards [t] with N p J
  have g := (Nat.cast_le (α:=ℝ)).mpr (sorrel_rim N J k)
  rw [Nat.cast_add,Nat.cast_mul] at g
  have a : ((N/2^k:ℕ):ℝ) ≤ d/2*N := by
    refine (Nat.cast_div_le (α:=ℝ)).trans ?_
    push_cast
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using v.le)
      (Nat.cast_nonneg _)
  rw [div_mul_eq_mul_div,div_le_iff₀ b]
  linarith only [a,g,p J]

lemma sorrel_density :
    ∃ c : ℝ, 0 < c ∧ ∀ J : ℕ, ∀ᶠ N : ℕ in atTop,
      c*(N:ℝ) ≤ ((sorrelBand N J).card:ℝ) := by
  obtain ⟨d,h,t⟩ := sorrel_top
  refine ⟨d/6,by positivity,fun J => ?_⟩
  obtain ⟨L,u⟩ := exists_nat_gt ((↑(2*2^J:ℕ):ℝ)/(d/2))
  filter_upwards [t,eventually_ge_atTop L] with N p v
  have a := (div_lt_iff₀ (half_pos h)).mp (u.trans_le (Nat.cast_le.mpr v))
  have b := (Nat.cast_le (α:=ℝ)).mpr (sorrel_trit N J)
  rw [Nat.cast_add,Nat.cast_mul (m:=3),Nat.cast_ofNat] at b
  linarith only [b,a,p J]

end CollatzConjecture.Ceiling.SuccessorMergerLaw

namespace CollatzConjecture.Ceiling.SuccessorMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma sorrel_rectangle (N J : ℕ) :
    ((sorrelBand N J).card:ℝ)^2 ≤
      ∑ t ∈ square N, flag (YarrowEarly J (SorrelW N) sorrelH t.1 t.2) := by
  let S := sorrelBand N J ×ˢ sorrelBand N J
  have b : sorrelBand N J ⊆ Icc 1 N :=
    (filter_subset ..).trans ((filter_subset ..).trans (filter_subset ..))
  have u : S ⊆ square N := product_subset_product b b
  have a : ((sorrelBand N J).card:ℝ)^2 = ∑ _ ∈ S, (1:ℝ) := by simp [S,sq,card_product]
  rw [a]
  refine sum_le_sum_of_injOn id (fun _ _ _ _ h => h) (by simpa using u) ?_
    (fun _ _ _ => (CommonOrbitPower.flag_bounds _).1)
  rintro ⟨x,y⟩ h
  obtain ⟨p,q⟩ := mem_product.mp h
  obtain ⟨r,d⟩ := mem_filter.mp p
  obtain ⟨v,l⟩ := mem_filter.mp r
  have t := (mem_filter.mp v).2
  have f := (mem_filter.mp (mem_filter.mp (mem_filter.mp q).1).1).2
  have z : YarrowEarly J (SorrelW N) sorrelH x y := by
    have e : N ≤ 2*x-1 := by omega
    exact ⟨⟨l,d⟩,fun i g => (t i g).trans e,fun i g => (f i g).trans e⟩
  exact (CommonOrbitPower.flag_yes z).symm.le

lemma sorrel_area :
    ∃ c : ℝ, 0 < c ∧ ∀ J : ℕ, ∀ᶠ N in atTop,
      c ≤ pairFraction (YarrowEarly J (SorrelW N) sorrelH) N := by
  obtain ⟨d,h,t⟩ := sorrel_density
  refine ⟨d^2,by positivity,fun J => ?_⟩
  filter_upwards [t J,eventually_gt_atTop 0] with N g u
  rw [heath_pair_sum,le_div_iff₀ (by positivity : 0 < (N:ℝ)^2),← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) g 2).trans (sorrel_rectangle N J)

theorem sorrel_positive :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, c ≤ sorrelAll N := by
  obtain ⟨μ,h⟩ := common_law
  obtain ⟨d,p,t⟩ := sorrel_area
  have e := half_pos (mul_pos p (heath_pos h))
  obtain ⟨J,g⟩ := yarrow_estimate h e
  refine ⟨_,e,?_⟩
  filter_upwards [g J le_rfl (2^J*3) (by positivity),t J] with N l v
  have a := l _ _ (sorrel_ok N) (sorrel_mask N J) (fun _ => True)
  have f : HeathSome (fun _ => True) = Set.Nonempty := by
    funext s
    exact propext (by simp [HeathSome])
  rw [f] at a
  simp only [yarrowLaw,and_true] at a
  unfold sorrelAll
  linarith only [(abs_le.mp a).1,mul_le_mul_of_nonneg_right v (heath_pos h).le]

end CollatzConjecture.Ceiling.SuccessorMergerLaw

namespace CollatzConjecture.Ceiling.SuccessorMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- The ceiling is assigned by the first coordinate alone. Sum
the community's uniform bound once in each corresponding column. -/
noncomputable def sorrelPending (N : ℕ) :=
  (square N).filter fun z =>
    Join (max N (2*z.1-1)) z.1 z.2 ∧ Pending (max N (2*z.1-1)) z.2

lemma sorrel_pending (e : 0 < ε) :
    ∀ᶠ N in atTop, ((sorrelPending N).card:ℝ) ≤ ε*(N:ℝ)^2 := by
  obtain ⟨B,h⟩ := pending_columns ε e
  filter_upwards [eventually_ge_atTop B] with N u
  let L (x : ℕ) := max N (2*x-1)
  have f : (sorrelPending N).card = ∑ x ∈ Icc 1 N,
      ((CollatzConjecture.Ceiling.piece N (L x) x).filter (Pending (L x))).card := by
    simp only [sorrelPending,L,square,CollatzConjecture.Ceiling.piece,
      filter_filter,card_filter,sum_product]
  rw [f,Nat.cast_sum]
  exact (sum_le_sum (fun x _ => (h N u (L x) (le_max_left ..) x).le)).trans_eq
    (by simp;ring)

def SorrelAway (N x y : ℕ) :=
  YarrowHit (SorrelW N) sorrelH x y ∧ ¬Inside (2*x-1) x 1

lemma sorrel_real (g : 4 ≤ N) (a : x ∈ Icc 1 N) (b : y ∈ Icc 1 N)
    (k : (x,y) ∉ sorrelPending N) :
    SorrelAway N x y ↔ YarrowHit (SorrelW N) sorrelH x y ∧ 1 ∉ Common x y := by
  constructor
  · rintro ⟨⟨d,v⟩,q⟩
    refine ⟨⟨d,v⟩,fun u => k (mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,?_⟩)⟩
    have l : N ≤ 2*x-1 := sorrel_ok N x y d
    change Join (max N (2*x-1)) x y ∧ Pending (max N (2*x-1)) y
    rw [max_eq_right l]
    exact ⟨v,Or.inr ⟨u.2,mt (larch_home (g.trans l) v).mpr q⟩⟩
  rintro ⟨⟨d,v⟩,q⟩
  have l : N ≤ 2*x-1 := sorrel_ok N x y d
  exact ⟨⟨d,v⟩,fun h => q ⟨path_hit h,path_hit ((larch_home (g.trans l) v).mp h)⟩⟩

noncomputable def sorrelCost (N : ℕ) := pairFraction (SorrelAway N) N

theorem sorrel_share (g : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, |sorrelCost N - sorrelAll N * (μ FellAway / μ Set.Nonempty)| ≤ ε := by
  filter_upwards [sorrel_pending (half_pos e),sorrel_select g (half_pos e),
    eventually_ge_atTop 4] with N t u k
  refine (abs_sub_le _ (sorrelLaw N (fun s => 1 ∉ s)) _).trans ?_
  exact (add_le_add (pair_error (half_pos e).le t
    (fun _ a _ b q => sorrel_real k a b q)) (u _)).trans_eq (add_halves ε)

end CollatzConjecture.Ceiling.SuccessorMergerLaw

namespace CollatzConjecture.Ceiling.SuccessorMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- One-sided ratio before suppressing redundant mergers. -/
noncomputable def sorrelRatio (N : ℕ) := sorrelCost N / sorrelAll N

theorem sorrel_conditional (g : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ Q : Set ℕ → Prop,
      |sorrelLaw N Q / sorrelAll N - heathPick μ Q| ≤ ε := by
  obtain ⟨c,h,t⟩ := sorrel_positive
  obtain ⟨J,f⟩ := yarrow_conditional g h e
  filter_upwards [t,f J le_rfl (2^J*3) (by positivity)] with N l p
  exact p _ _ (sorrel_ok N) (sorrel_mask N J) l

theorem sorrel_ratio (v : CommonLaw μ) :
    Tendsto sorrelRatio atTop (𝓝 (μ FellAway / μ Set.Nonempty)) := by
  obtain ⟨c,h,t⟩ := sorrel_positive
  rw [Metric.tendsto_nhds]
  intro ε e
  have b := half_pos (mul_pos e h)
  filter_upwards [t,sorrel_share v b] with N u g
  have w := h.trans_le u
  rw [Real.dist_eq,sorrelRatio,div_sub' w.ne',abs_div,abs_of_pos w,div_lt_iff₀ w]
  exact g.trans_lt
    ((half_lt_self (mul_pos e h)).trans_le (mul_le_mul_of_nonneg_left u e.le))

lemma sorrel_only (q : SorrelBand N x) : (2*x-1+1)%6=4 ∧
    (2*x-1+1)/2=x ∧ 2*x-1+1=2*x := by
  obtain ⟨a,b⟩ := q
  omega

lemma sorrel_home (q : SorrelBand N x) :
    Inside (2*x) (2*x) 1 ↔ Inside (2*x-1) x 1 := by
  obtain ⟨v,u,d⟩ := sorrel_only q
  have t := (swale_even v).1.trans u
  rw [← d]
  constructor
  · intro l
    have a := swale_from l (by omega)
    rwa [t] at a
  intro l
  have a := Inside.step (H:=2*x-1+1) (x:=2*x-1+1) le_rfl (by rw [t];omega)
  rw [t] at a
  exact a.trans (l.mono (Nat.le_succ _))

end CollatzConjecture.Ceiling.SuccessorMergerLaw

namespace CollatzConjecture.Ceiling.SuccessorMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma sorrel_repeat (h : Inside (H+1) x (H+1)) (l : collatzStep (H+1)=x) :
    Stays (H+1) x := by
  obtain ⟨i,e,p⟩ := h
  have t : collatzStep^[i+1] x=x := by
    rw [Function.iterate_succ_apply',e,l]
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases v : j ≤ i
    · exact p j v
    have z := ih (j-(i+1)) (by omega)
    rw [show j=j-(i+1)+(i+1) by omega,Function.iterate_add_apply,t]
    exact z

def SorrelSkip (N x y : ℕ) :=
  YarrowHit (SorrelW N) sorrelH x y ∧ ¬SwaleActive (2*x-1)

/-- If a candidate height closes a loop, its successor's whole
previous component reaches that height and never passes above it. -/
lemma sorrel_last (p : SorrelSkip N x y) :
    Stays (2*x) y ∧ Inside (2*x) y (2*x) := by
  obtain ⟨⟨q,g⟩,s⟩ := p
  obtain ⟨v,u,d⟩ := sorrel_only q
  have t := (swale_even v).1.trans u
  have k := (swale_even v).2
  have r : Join (2*x-1) ((2*x-1+1)/3) x := by
    by_contra b
    exact s ⟨v,by rwa [u]⟩
  have e : Exit (2*x-1) ((2*x-1+1)/3) ((2*x-1+1)/3) :=
    ⟨Inside.refl (by omega),by rw [k];omega⟩
  have l := (e.transport r).1
  have a := Inside.step (H:=2*x-1+1) (x:=(2*x-1+1)/3) (by omega) k.le
  rw [k] at a
  have w := (l.mono (Nat.le_succ _)).trans a
  have z := ((e.transport (r.trans g)).1.mono (Nat.le_succ _)).trans a
  have f := transfer_stays (sorrel_repeat w t) (g.mono (H:=2*x-1) (Nat.le_succ _))
  change Inside (2*x-1+1) y (2*x-1+1) at z
  rw [d] at f z
  exact ⟨f,z⟩

lemma sorrel_unique (p : SorrelSkip N x y) (q : SorrelSkip N v y) : x=v := by
  obtain ⟨a,⟨i,b,_⟩⟩ := sorrel_last p
  obtain ⟨l,⟨j,r,_⟩⟩ := sorrel_last q
  have := a j
  have := l i
  omega

noncomputable def sorrelSkipped (N : ℕ) :=
  (square N).filter fun z => SorrelSkip N z.1 z.2

lemma sorrel_skip (N : ℕ) : (sorrelSkipped N).card ≤ N := by
  have t : (sorrelSkipped N).card ≤ (Icc 1 N).card := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).2
    rintro ⟨x,y⟩ h ⟨v,w⟩ k r
    change y=w at r
    subst w
    exact Prod.ext (sorrel_unique (mem_filter.mp h).2 (mem_filter.mp k).2) rfl
  simpa using t

end CollatzConjecture.Ceiling.SuccessorMergerLaw

namespace CollatzConjecture.Ceiling.SuccessorMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- Keep only the size on the successor side of a genuine merger.
P selects any list of successors. -/
noncomputable def sorrelSum (N : ℕ) (P : ℕ → Prop) :=
  ∑ x ∈ Icc 1 N, if SorrelBand N x ∧ SwaleActive (2*x-1) ∧ P x then
    (CollatzConjecture.Ceiling.piece N (2*x-1) x).card else 0

noncomputable def sorrelWeight (N : ℕ) (P : ℕ → Prop) :=
  (sorrelSum N P:ℝ)/(N:ℝ)^2

lemma sorrel_sum (N : ℕ) (P : ℕ → Prop) :
    sorrelWeight N P = pairFraction (fun x y =>
      YarrowHit (SorrelW N) sorrelH x y ∧ SwaleActive (2*x-1) ∧ P x) N := by
  rw [sorrelWeight,sorrelSum,Nat.cast_sum,heath_pair_sum,square,sum_product]
  refine congrArg (· / (N:ℝ)^2) (sum_congr rfl fun x _ => ?_)
  split
  · rename_i h
    obtain ⟨d,v,p⟩ := h
    rw [CollatzConjecture.Ceiling.piece,← sum_boole]
    exact sum_congr rfl fun y _ => by
      simp [YarrowHit,SorrelW,sorrelH,d,v,p,flag]
  rename_i h
  rw [Nat.cast_zero]
  symm
  refine sum_eq_zero fun y _ => CommonOrbitPower.flag_no ?_
  exact fun q => h ⟨q.1.1,q.2⟩

lemma sorrel_keep (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ P : ℕ → Prop,
      |sorrelWeight N P - pairFraction
        (fun x y => YarrowHit (SorrelW N) sorrelH x y ∧ P x) N| ≤ ε := by
  obtain ⟨L,u⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop L] with N g P
  rw [sorrel_sum]
  have h : ((sorrelSkipped N).card:ℝ) ≤ ε*(N:ℝ)^2 := by
    refine (Nat.cast_le.mpr (sorrel_skip N)).trans ?_
    have t := (div_lt_iff₀ e).mp (u.trans_le (Nat.cast_le.mpr g))
    nlinarith only [mul_le_mul_of_nonneg_right t.le (Nat.cast_nonneg N)]
  refine pair_error e.le h ?_
  intro x a y b k
  exact ⟨fun f => ⟨f.1,f.2.2⟩,fun f => ⟨f.1,by
    by_contra v
    exact k (mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,f.1,v⟩),f.2⟩⟩

end CollatzConjecture.Ceiling.SuccessorMergerLaw

namespace CollatzConjecture.Ceiling.SuccessorMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

def SorrelOut (x : ℕ) := ¬ Inside (2*x) (2*x) 1

lemma sorrel_total (e : 0 < ε) :
    ∀ᶠ N in atTop, |sorrelWeight N (fun _ => True) - sorrelAll N| ≤ ε := by
  filter_upwards [sorrel_keep e] with N h
  simpa only [sorrelAll,and_true] using h (fun _ => True)

lemma sorrel_out (e : 0 < ε) :
    ∀ᶠ N in atTop, |sorrelWeight N SorrelOut - sorrelCost N| ≤ ε := by
  filter_upwards [sorrel_keep e] with N h
  have t : (fun x y => YarrowHit (SorrelW N) sorrelH x y ∧ SorrelOut x) =
      SorrelAway N := by
    funext x y
    apply propext
    unfold SorrelOut SorrelAway
    exact ⟨fun p => ⟨p.1,mt (sorrel_home p.1.1).mpr p.2⟩,
      fun p => ⟨p.1,mt (sorrel_home p.1.1).mp p.2⟩⟩
  have z := h SorrelOut
  rwa [t] at z

theorem sorrel_main (v : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, |sorrelWeight N SorrelOut -
      sorrelWeight N (fun _ => True) * (μ FellAway / μ Set.Nonempty)| ≤ ε := by
  have t : 0 < ε/3 := by positivity
  filter_upwards [sorrel_total t,sorrel_out t,sorrel_share v t] with N h g u
  have b := heath_lip v (fun s => 1 ∉ s) h
  change |sorrelWeight N (fun _ => True) * (μ FellAway / μ Set.Nonempty) -
    sorrelAll N * (μ FellAway / μ Set.Nonempty)| ≤ ε/3 at b
  rw [abs_sub_comm] at b
  refine (abs_sub_le _ (sorrelCost N) _).trans ?_
  refine (add_le_add g ((abs_sub_le _ (sorrelAll N * (μ FellAway / μ Set.Nonempty))
    _).trans (add_le_add u b))).trans ?_
  linarith

theorem sorrel_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, c ≤ sorrelWeight N (fun _ => True) := by
  obtain ⟨c,h,t⟩ := sorrel_positive
  refine ⟨_,half_pos h,?_⟩
  filter_upwards [t,sorrel_total (half_pos h)] with N l p
  linarith only [l,(abs_le.mp p).1]

end CollatzConjecture.Ceiling.SuccessorMergerLaw

namespace CollatzConjecture.Ceiling.SuccessorMergerLaw
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- Over all eligible vertices v=m/2 in the upper half of the box,
count only genuine mergers at 2v. Weight a merger solely by the old
component size on the v side, counting vertices from the sample. -/
noncomputable def sorrelRead (N : ℕ) :=
  (sorrelSum N SorrelOut:ℝ)/(sorrelSum N (fun _ => True):ℝ)

theorem sorrel_limit (v : CommonLaw μ) :
    Tendsto sorrelRead atTop (𝓝 (μ FellAway / μ Set.Nonempty)) := by
  obtain ⟨c,h,t⟩ := sorrel_lower
  rw [Metric.tendsto_nhds]
  intro ε e
  have b := half_pos (mul_pos e h)
  filter_upwards [t,sorrel_main v b,eventually_gt_atTop 0] with N u g k
  have w := h.trans_le u
  have a : sorrelRead N = sorrelWeight N SorrelOut / sorrelWeight N (fun _ => True) := by
    rw [sorrelRead,sorrelWeight,sorrelWeight,
      div_div_div_cancel_right₀ (by positivity : (N:ℝ)^2 ≠ 0)]
  rw [Real.dist_eq,a,div_sub' w.ne',abs_div,abs_of_pos w,div_lt_iff₀ w]
  exact g.trans_lt
    ((half_lt_self (mul_pos e h)).trans_le (mul_le_mul_of_nonneg_left u e.le))

theorem sorrel_compare : Tendsto (fun N => sorrelRead N - swaleRead N) atTop (𝓝 0) := by
  obtain ⟨μ,v⟩ := common_law
  simpa only [sub_self] using (sorrel_limit v).sub (swale_limit v)

theorem sorrel_test : Tendsto sorrelRead atTop (𝓝 0) ↔
    ∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1 := by
  obtain ⟨μ,v⟩ := common_law
  rw [← larch_test,larch_steps,← swale_zero v]
  have t := sorrel_limit v
  constructor
  · intro g
    exact (div_eq_zero_iff.mp (tendsto_nhds_unique t g)).resolve_right (heath_pos v).ne'
  intro h
  rwa [h,zero_div] at t

end CollatzConjecture.Ceiling.SuccessorMergerLaw
