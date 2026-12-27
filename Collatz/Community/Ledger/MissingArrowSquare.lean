import Collatz.Community.Ledger.OrdinaryArrowThreshold
import Collatz.Community.Ledger.RelativeCommonOrbit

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
# The entire escape charge from a histogram of missing high arrows

Use OrdinaryArrowThreshold and the first n arrows before reaching 8
from each start in [N,2N). Reuse those arrows without a clock bound.
If the resulting path stops at a missing source at least 2N, record
that source. Discard paths ending below 2N or cycling within the table.
Let c(z) count recorded stops.

* ruby_rate and ruby_square. Sum c(z)^2/N^2 tends to the probability
  of an infinite common set, uniformly in n with 5*2^n >= 2N.
  This includes the earliest depth at which the source 5 is available.
  There is no assumption excluding foreign cycles.
* ruby_peak_test. NoDivergentOrbit iff for all K,B there exist
  N >= B and n in this range with K*max c(z) < N. All the counts
  are executable, including the empty support case.
* ruby_loss and ruby_sample. Simultaneous visibility at any fixed
  low list and total variation for the common set within one octave.

Uses the community CommonOrbitTests and first-exit foundation,
the timed fall estimate and the relative comparison of rectangle
samples. A large enough family of small maxima remains open.
-/

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- Joint convergence independent of the two prefix lengths. -/
lemma ruby_rect (p : CommonLaw μ) (e : 0 < ε) :
    ∃ B, ∀ L ≥ B, ∀ M ≥ B, ∀ Q : Set ℕ → Prop, |mistRect L M Q-μ Q| ≤ ε := by
  let r := μ (fun _ => True)
  have f : 0 ≤ r := event_nonneg p _
  let δ := (ε/2)/(r+1)
  have h : 0 < δ := by unfold δ;positivity
  obtain ⟨B,_,u⟩ := mist_law p 1 h
  have g : Tendsto (fun t : ℕ => B/(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨t,a,b⟩ := (u.and (g.eventually (gt_mem_nhds (half_pos e)))).exists
  refine ⟨2^(1200*t),?_⟩
  intro L l M m Q
  have d := a L M l m Q
  rw [pow_one] at d
  have v : μ Q ≤ r := p.monotone (fun _ _ => trivial)
  have p' : δ*(r+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  change B/(t:ℝ) < ε/2 at b
  linarith only [mul_le_mul_of_nonneg_left v h.le,p',h,d,b]

noncomputable def rubyArea (S A : Finset ℕ) (D : ℕ → ℕ → Prop) :=
  ∑ y ∈ A, ∑ x ∈ S, flag (D x y)

noncomputable def rubyRate (N : ℕ) (D : ℕ → ℕ → Prop) :=
  rubyArea (Ico N (2*N)) (Ico N (2*N)) D/(N:ℝ)^2

lemma ruby_prefix (a : 0 < N) (b : 0 < M) (Q : Set ℕ → Prop) :
    rubyArea (Ico 1 (N+1)) (Ico 1 (M+1)) (fun x y => Q (Common x y)) =
    (N:ℝ)*M*mistRect N M Q := by
  simp only [rubyArea,sum_Ico_eq_sum_range,Nat.add_sub_cancel,Nat.add_comm 1]
  simp only [mistRect,mistRow,positiveStartsFraction,flag,sum_boole,← sum_div]
  field_simp

end CollatzConjecture.Ceiling.MissingArrowSquare

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

lemma ruby_area (u : 0 < N) (D : ℕ → ℕ → Prop) :
    rubyArea (Ico N (2*N)) (Ico N (2*N)) D =
    rubyArea (Ico 1 (2*N)) (Ico 1 (2*N)) D -
    rubyArea (Ico 1 N) (Ico 1 (2*N)) D -
    rubyArea (Ico 1 (2*N)) (Ico 1 N) D +
    rubyArea (Ico 1 N) (Ico 1 N) D := by
  have v (g : ℕ → ℝ) :
      ∑ i ∈ Ico N (2*N), g i = ∑ i ∈ Ico 1 (2*N), g i - ∑ i ∈ Ico 1 N, g i := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact sum_Ico_consecutive g u (by omega)
  unfold rubyArea
  rw [v]
  simp only [v,sum_sub_distrib]
  ring

lemma ruby_bound (x : 0 < i) (y : 0 < j) (c : i ≤ 2*N)
    (d : j ≤ 2*N) (b : |mistRect i j Q-μ Q| ≤ ε) :
    |rubyArea (Ico 1 (i+1)) (Ico 1 (j+1)) (fun x y => Q (Common x y)) -
      (i:ℝ)*j*μ Q| ≤ 4*(N:ℝ)^2*ε := by
  rw [ruby_prefix x y,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)*j)]
  refine mul_le_mul ?_ b (abs_nonneg _) (by positivity)
  have a : (i:ℝ) ≤ 2*N := by exact_mod_cast c
  have f : (j:ℝ) ≤ 2*N := by exact_mod_cast d
  exact (mul_le_mul a f (by positivity) (by positivity)).trans_eq (by ring)

end CollatzConjecture.Ceiling.MissingArrowSquare

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- The project law in total variation on an arbitrary ordinary octave. -/
theorem ruby_sample (p : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ Q : Set ℕ → Prop,
      |rubyRate N (fun x y => Q (Common x y))-μ Q| ≤ ε := by
  obtain ⟨B,h⟩ := ruby_rect p (show 0 < ε/16 by positivity)
  filter_upwards [eventually_gt_atTop (B+1)] with N l Q
  have y : 0 < N := by omega
  have b (i j : ℕ) (u : N ≤ i) (v : i ≤ 2*N) (z : N ≤ j) (w : j ≤ 2*N) :
      |rubyArea (Ico 1 i) (Ico 1 j) (fun x y => Q (Common x y)) -
      ((i:ℝ)-1)*(j-1)*μ Q| ≤ 4*(N:ℝ)^2*(ε/16) := by
    have d := ruby_bound (N:=N) (μ:=μ) (by omega : 0 < i-1) (by omega : 0 < j-1)
      (by omega) (by omega) (h (i-1) (by omega) (j-1) (by omega) Q)
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega),
      Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at d
    exact d
  have g : N ≤ 2*N := by omega
  have r := abs_le.mp (b (2*N) (2*N) g le_rfl g le_rfl)
  have s := abs_le.mp (b (2*N) N g le_rfl le_rfl g)
  have t := abs_le.mp (b N (2*N) le_rfl g g le_rfl)
  have a := abs_le.mp (b N N le_rfl g le_rfl g)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at r s t
  rw [rubyRate,ruby_area y,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [r.1,r.2,s.1,s.2,t.1,t.2,a.1,a.2]

end CollatzConjecture.Ceiling.MissingArrowSquare

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- Any event eventually absent on each fixed pair is small uniformly
on all sufficiently large octaves and at all sufficiently late indices. -/
lemma ruby_tail (P : ℕ → Set ℕ → Prop) (h : ∀ x y, ∀ᶠ i in atTop, ¬ P i (Common x y))
    (e : 0 < ε) : ∃ A, ∀ N ≥ A, ∀ i ≥ A,
      rubyRate N (fun x y => P i (Common x y)) ≤ ε := by
  obtain ⟨μ,p⟩ := common_law
  obtain ⟨M,w⟩ := p _ (half_pos e)
  obtain ⟨B,u⟩ := eventually_atTop.1 (ruby_sample p (half_pos e))
  have b : ∀ᶠ i in atTop, ∀ a ∈ square M, ¬ P i (Common a.1 a.2) :=
    (eventually_all_finset _).mpr fun a _ => h a.1 a.2
  obtain ⟨L,v⟩ := eventually_atTop.1 b
  refine ⟨max B L,?_⟩
  intro N n i a
  have g : observation M (P i) = 0 := by
    rw [← mean_event,mean,sum_eq_zero,zero_div]
    exact fun x k => flag_no (v i (by omega) x k)
  have f := (abs_le.mp (w M le_rfl (P i))).1
  rw [g] at f
  linarith only [f,(abs_le.mp (u N (by omega) (P i))).2]

def RubyFalse (K : ℕ) (s : Set ℕ) := s.Finite ∧ ∃ z ∈ s, K ≤ z

def RubyLate (K : ℕ) (s : Set ℕ) := s.Infinite ∧ ∀ z ∈ s, K ≤ z

lemma ruby_false (x y : ℕ) : ∀ᶠ K in atTop, ¬ RubyFalse K (Common x y) := by
  by_cases b : (Common x y).Finite
  · obtain ⟨M,v⟩ := b.bddAbove
    filter_upwards [eventually_gt_atTop M] with K k h
    obtain ⟨z,f,q⟩ := h.2
    exact k.not_ge (q.trans (v f))
  exact Eventually.of_forall fun _ h => b h.1

lemma ruby_late (x y : ℕ) : ∀ᶠ K in atTop, ¬ RubyLate K (Common x y) := by
  by_cases b : (Common x y).Infinite
  · obtain ⟨z,f⟩ := b.nonempty
    filter_upwards [eventually_gt_atTop z] with K k h
    exact k.not_ge (h.2 z f)
  exact Eventually.of_forall fun _ h => b h.1

end CollatzConjecture.Ceiling.MissingArrowSquare

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- Trace only recorded sources. A visit to z needs no arrow out of z. -/
def RubyWalk (S : Finset ℕ) (x z : ℕ) :=
  ∃ i : ℕ, collatzStep^[i] x = z ∧ ∀ j < i, collatzStep^[j] x ∈ S

def RubyStop (S : Finset ℕ) (x z : ℕ) := z ∉ S ∧ RubyWalk S x z

def RubyMeet (N n x y : ℕ) := ∃ z, 2*N ≤ z ∧ RubyStop (onyxSources N n) x z ∧
  RubyStop (onyxSources N n) y z

lemma RubyWalk.reach (v : RubyWalk S x z) : reachesTarget z x := by
  obtain ⟨i,u,_⟩ := v
  exact ⟨i,u⟩

lemma RubyWalk.follow (a : RubyWalk S x z) (b : RubyWalk S z y) : RubyWalk S x y := by
  obtain ⟨i,rfl,p⟩ := a
  obtain ⟨j,rfl,q⟩ := b
  refine ⟨j+i,Function.iterate_add_apply ..,?_⟩
  intro t h
  rcases lt_or_ge t i with v|v
  · exact p t v
  rw [← Nat.sub_add_cancel v,Function.iterate_add_apply]
  exact q _ (by omega)

lemma RubyStop.unique (a : RubyStop S x y) (b : RubyStop S x z) : y = z := by
  obtain ⟨v,i,rfl,p⟩ := a
  obtain ⟨u,j,rfl,q⟩ := b
  rcases lt_trichotomy i j with l|l|l
  · exact (v (q i l)).elim
  · rw [l]
  exact (u (p j l)).elim

lemma ruby_out (b : ¬Bounded x) (S : Finset ℕ) : ∃ z, RubyStop S x z := by
  have v : ∃ i : ℕ, collatzStep^[i] x ∉ S := by
    by_contra! p
    have q := S.finite_toSet.bddAbove
    obtain ⟨M,h⟩ := q
    exact b ⟨M,fun i => h (p i)⟩
  exact ⟨_,Nat.find_spec v,_,rfl,fun _ l => not_not.mp (Nat.find_min v l)⟩

lemma ruby_low (b : ¬Bounded x) : 4 < x ∧ x ≠ 8 := by
  have f : ∀ i : ℕ, collatzStep^[i] x ≠ 1 :=
    fun i g => b ((ancestor_bounded (show reachesTarget 1 x from ⟨i,g⟩)).mpr
      (show Cyclic 1 from ⟨3,by decide,by decide⟩).bounded)
  constructor
  · by_contra! h
    interval_cases x
    · exact b (show Cyclic 0 from ⟨1,by decide,by decide⟩).bounded
    · exact f 0 rfl
    · exact f 1 (by decide)
    · exact f 7 (by decide)
    · exact f 2 (by decide)
  rintro rfl
  exact f 3 (by decide)

end CollatzConjecture.Ceiling.MissingArrowSquare

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

lemma ruby_path (v : x ∈ Ico N (2*N)) (b : ¬Bounded x)
    (q : 2*N ≤ 5*2^n) (f : OnyxRead N n z x) :
    RubyWalk (onyxSources N n) x z := by
  obtain ⟨i,u,g⟩ := f
  have h (j : ℕ) := ruby_low (mt (ancestor_bounded (show
    reachesTarget (collatzStep^[j] x) x from ⟨j,rfl⟩)).mpr b)
  refine ⟨i,u,?_⟩
  intro j l
  exact (onyx_sources ..).mpr (onyx_path v l (g j l) (fun d _ => (h d).2) (h j).1
    (q.trans (Nat.mul_le_mul_right _ (h j).1)))

lemma ruby_high (v : RubyStop (onyxSources N n) x z) (b : ¬Bounded x)
    (q : 2*N ≤ 5*2^n) : 2*N ≤ z := by
  have d := ruby_low (mt (ancestor_bounded v.2.reach).mpr b)
  by_contra! h
  exact v.1 ((onyx_sources ..).mpr (onyx_halves d.1 d.2 h
    (q.trans (Nat.mul_le_mul_right _ d.1))))

lemma ruby_merge (v : x ∈ Ico N (2*N)) (w : y ∈ Ico N (2*N))
    (p : (Common x y).Infinite) (q : 2*N ≤ 5*2^n)
    (a : OnyxRead N n z x) (b : OnyxRead N n z y) : RubyMeet N n x y := by
  have u := (common_infinite.mp p).2
  rw [mist_symm] at p
  have d := (common_infinite.mp p).2
  have i := ruby_path v u q a
  have j := ruby_path w d q b
  have c := mt (ancestor_bounded i.reach).mpr u
  obtain ⟨z,h⟩ := ruby_out c (onyxSources N n)
  exact ⟨z,ruby_high h c q,⟨h.1,i.follow h.2⟩,h.1,j.follow h.2⟩

lemma ruby_above (b : RubyMeet N n x y) :
    (Common x y).Infinite ∨ RubyFalse N (Common x y) := by
  obtain ⟨z,h,u,v⟩ := b
  exact or_iff_not_imp_left.mpr fun k =>
    ⟨Set.not_infinite.mp k,z,⟨u.2.reach,v.2.reach⟩,by omega⟩

def RubyLoss (K N n x : ℕ) := ∃ z < K, reachesTarget z x ∧ ¬OnyxRead N n z x

lemma ruby_below (v : x ∈ Ico N (2*N)) (w : y ∈ Ico N (2*N))
    (q : 2*N ≤ 5*2^n) (p : (Common x y).Infinite) :
    RubyMeet N n x y ∨ RubyLate K (Common x y) ∨ RubyLoss K N n x ∨ RubyLoss K N n y := by
  by_cases b : RubyLate K (Common x y)
  · exact Or.inr (Or.inl b)
  have f : ¬∀ z ∈ Common x y, K ≤ z := fun a => b ⟨p,a⟩
  push Not at f
  obtain ⟨z,g,l⟩ := f
  by_cases a : OnyxRead N n z x
  · by_cases c : OnyxRead N n z y
    · exact Or.inl (ruby_merge v w p q a c)
    exact Or.inr (Or.inr (Or.inr ⟨z,l,g.2,c⟩))
  exact Or.inr (Or.inr (Or.inl ⟨z,l,g.1,a⟩))

end CollatzConjecture.Ceiling.MissingArrowSquare

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- Simultaneous visibility for every fixed low target. -/
theorem ruby_loss (K R : ℕ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ R*2^n → onyxMean N (RubyLoss K N n) ≤ ε := by
  obtain ⟨k,_,b⟩ := onyx_late e
  have g : ∀ᶠ M in atTop, ∀ z ∈ range K, ∀ a ≤ 2^(350*k),
      reachesTarget z a → Inside M a z :=
    (eventually_all_finset _).mpr fun z _ => all_low_hits _ z
  obtain ⟨M,a⟩ := eventually_atTop.1 g
  filter_upwards [eventually_gt_atTop M,eventually_gt_atTop (2^(350*k)),
    eventually_gt_atTop (R*2^(2*(k+1)))] with N l q y n h
  have v : 2*(k+1) ≤ n := by
    by_contra! p
    have := Nat.mul_le_mul_left R (Nat.pow_le_pow_right (by decide : 0 < 2) p.le)
    omega
  refine le_trans (onyx_order ?_) (b N (by omega))
  intro x r w t
  obtain ⟨z,u,p,j⟩ := w
  exact j (onyx_read (mem_Ico.mp r).2 (by omega) v
    (a (2*N-1) (by omega) z (mem_range.mpr u)) t p)

lemma ruby_rate_order {U : ℕ → ℕ → Prop}
    (b : ∀ x ∈ Ico N (2*N), ∀ y ∈ Ico N (2*N), D x y → U x y) :
    rubyRate N D ≤ rubyRate N U := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun y v => sum_le_sum fun x u => ?_)
    (by positivity)
  by_cases a : D x y
  · rw [flag_yes a,flag_yes (b x u y v a)]
  rw [flag_no a]
  exact (flag_bounds _).1

lemma ruby_union {U V : ℕ → ℕ → Prop}
    (b : ∀ x ∈ Ico N (2*N), ∀ y ∈ Ico N (2*N), D x y → U x y ∨ V x y) :
    rubyRate N D ≤ rubyRate N U + rubyRate N V := by
  unfold rubyRate rubyArea
  rw [← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun y v => ?_) (by positivity)
  rw [← sum_add_distrib]
  refine sum_le_sum fun x u => ?_
  by_cases a : D x y
  · rw [flag_yes a]
    rcases b x u y v a with f|f
    · rw [flag_yes f]
      exact le_add_of_nonneg_right (flag_bounds _).1
    rw [flag_yes f]
    exact le_add_of_nonneg_left (flag_bounds _).1
  rw [flag_no a]
  exact add_nonneg (flag_bounds _).1 (flag_bounds _).1

end CollatzConjecture.Ceiling.MissingArrowSquare

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

lemma ruby_left (g : 0 < N) (P : ℕ → Prop) :
    rubyRate N (fun x _ => P x) = onyxMean N P := by
  simp only [rubyRate,rubyArea,sum_const,Nat.card_Ico,nsmul_eq_mul,onyxMean,
    show 2*N-N=N by omega]
  field_simp

lemma ruby_right (g : 0 < N) (P : ℕ → Prop) :
    rubyRate N (fun _ y => P y) = onyxMean N P := by
  rw [← ruby_left g]
  unfold rubyRate rubyArea
  rw [sum_comm]

lemma ruby_ceiling (N n : ℕ) :
    rubyRate N (RubyMeet N n) ≤
    rubyRate N (fun x y => (Common x y).Infinite) +
      rubyRate N (fun x y => RubyFalse N (Common x y)) :=
  ruby_union fun _ _ _ _ => ruby_above

lemma ruby_floor (g : 0 < N) (q : 2*N ≤ 5*2^n) (K : ℕ) :
    rubyRate N (fun x y => (Common x y).Infinite) ≤
    rubyRate N (RubyMeet N n) + rubyRate N (fun x y => RubyLate K (Common x y)) +
      2*onyxMean N (RubyLoss K N n) := by
  let L := RubyLoss K N n
  let A (x y : ℕ) := RubyLate K (Common x y)
  have f : rubyRate N (fun x y => L x ∨ L y) ≤
      rubyRate N (fun x _ => L x) + rubyRate N (fun _ y => L y) :=
    ruby_union fun _ _ _ _ => id
  rw [ruby_left g,ruby_right g] at f
  have b : rubyRate N (fun x y => A x y ∨ L x ∨ L y) ≤
      rubyRate N A + rubyRate N (fun x y => L x ∨ L y) :=
    ruby_union fun _ _ _ _ => id
  have c : rubyRate N (fun x y => (Common x y).Infinite) ≤
      rubyRate N (RubyMeet N n) + rubyRate N (fun x y => A x y ∨ L x ∨ L y) :=
    ruby_union fun _ h _ j => ruby_below h j q
  change _ ≤ rubyRate N (RubyMeet N n) + rubyRate N A + 2*onyxMean N L
  linarith only [f,b,c]

end CollatzConjecture.Ceiling.MissingArrowSquare

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- The probability of a shared high missing arrow converges to the
entire escape charge, including at the first depth opening 5.
The approximation holds for arbitrarily deep recordings too. -/
theorem ruby_rate (p : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ n : ℕ, 2*N ≤ 5*2^n →
      |rubyRate N (RubyMeet N n)-μ Set.Infinite| ≤ ε := by
  have v : 0 < ε/4 := by positivity
  obtain ⟨A,u⟩ := ruby_tail RubyFalse ruby_false v
  obtain ⟨K,w⟩ := ruby_tail RubyLate ruby_late v
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop A,eventually_ge_atTop K,
    ruby_loss K 5 v,ruby_sample p v] with N g a k l h n q
  have f := abs_le.mp (h Set.Infinite)
  have x := u N a N a
  have y := w N k K le_rfl
  rw [abs_le]
  constructor
  · linarith only [ruby_floor g q K,l n q,y,f.1]
  linarith only [ruby_ceiling N n,x,f.2,e]

theorem ruby_limit (p : CommonLaw μ) {D : ℕ → ℕ}
    (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) :
    Tendsto (fun N => rubyRate N (RubyMeet N (D N))) atTop (𝓝 (μ Set.Infinite)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [b,ruby_rate p (half_pos e)] with N h u
  rw [Real.dist_eq]
  exact (u _ h).trans_lt (half_lt_self e)

theorem ruby_test {D : ℕ → ℕ} (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) :
    NoDivergentOrbit ↔
      Tendsto (fun N => rubyRate N (RubyMeet N (D N))) atTop (𝓝 0) := by
  obtain ⟨μ,p⟩ := common_law
  rw [← p.infinite_zero]
  exact ⟨fun h => h ▸ ruby_limit p b,fun r => tendsto_nhds_unique (ruby_limit p b) r⟩

end CollatzConjecture.Ceiling.MissingArrowSquare

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- Follow at most the number of sources. A returned vertex still
in S signals a cycle inside S. -/
def rubyRun (S : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j+1, x => if x ∈ S then rubyRun S j (collatzStep x) else x

lemma ruby_walk (S : Finset ℕ) (i x : ℕ) : RubyWalk S x (rubyRun S i x) := by
  induction i generalizing x with
  | zero => exact ⟨0,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ i ih =>
    rw [rubyRun]
    by_cases v : x ∈ S
    · rw [ite_eq_left v]
      have h : RubyWalk S x (collatzStep x) := by
        refine ⟨1,rfl,fun j l => ?_⟩
        rwa [show j=0 by omega,Function.iterate_zero_apply]
      exact h.follow (ih _)
    rw [ite_eq_right v]
    exact ⟨0,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

lemma ruby_arrive (a : collatzStep^[i] x ∉ S) (b : ∀ j < i, collatzStep^[j] x ∈ S)
    (u : i ≤ n) : rubyRun S n x = collatzStep^[i] x := by
  induction i generalizing x n with
  | zero =>
    change x ∉ S at a
    cases n
    · rfl
    simp [rubyRun,a]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have f : x ∈ S := b 0 (Nat.zero_lt_succ i)
      rw [rubyRun,ite_eq_left f]
      exact ih (x:=collatzStep x) a (fun j l => b (j+1) (Nat.succ_lt_succ l)) (by omega)

lemma ruby_length (a : collatzStep^[i] x ∉ S) (b : ∀ j < i, collatzStep^[j] x ∈ S) :
    i ≤ S.card := by
  have v (j k : ℕ) (h : j < k) (p : k < i)
      (g : collatzStep^[j] x = collatzStep^[k] x) : False := by
    have d := b (i-k+j) (by omega)
    rw [Function.iterate_add_apply,g,← Function.iterate_add_apply,Nat.sub_add_cancel p.le] at d
    exact a d
  calc
    _ = (range i).card := (card_range i).symm
    _ ≤ _ := by
      refine card_le_card_of_injOn (fun j => collatzStep^[j] x)
        (fun j l => b j (mem_range.mp l)) ?_
      intro j f k g u
      rcases lt_trichotomy j k with p|p|p
      · exact (v j k p (mem_range.mp g) u).elim
      · exact p
      exact (v k j p (mem_range.mp f) u.symm).elim

lemma ruby_stop (S : Finset ℕ) (x z : ℕ) : RubyStop S x z ↔
    rubyRun S S.card x = z ∧ z ∉ S := by
  constructor
  · rintro ⟨a,i,rfl,b⟩
    exact ⟨ruby_arrive a b (ruby_length a b),a⟩
  rintro ⟨rfl,a⟩
  exact ⟨a,ruby_walk ..⟩

end CollatzConjecture.Ceiling.MissingArrowSquare

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

def rubyEnd (N n x : ℕ) :=
  let S := onyxSources N n
  rubyRun S S.card x

def rubyBins (N n : ℕ) :=
  ((Ico N (2*N)).image (rubyEnd N n)).filter (fun z => 2*N ≤ z ∧ z ∉ onyxSources N n)

def rubyCount (N n z : ℕ) := ((Ico N (2*N)).filter (fun x => rubyEnd N n x = z)).card

def rubySquare (N n : ℕ) := ∑ z ∈ rubyBins N n, rubyCount N n z ^ 2

def rubyPeak (N n : ℕ) := (rubyBins N n).sup (rubyCount N n)

lemma ruby_iff (b : x ∈ Ico N (2*N)) (n y : ℕ) : RubyMeet N n x y ↔
    rubyEnd N n x ∈ rubyBins N n ∧ rubyEnd N n y = rubyEnd N n x := by
  simp only [RubyMeet,ruby_stop,rubyBins,mem_filter,rubyEnd]
  constructor
  · rintro ⟨z,l,⟨rfl,a⟩,f,_⟩
    exact ⟨⟨mem_image.mpr ⟨x,b,rfl⟩,l,a⟩,f⟩
  rintro ⟨⟨_,l,a⟩,f⟩
  exact ⟨_,l,⟨rfl,a⟩,f,a⟩

lemma ruby_cell (b : x ∈ Ico N (2*N)) (n y : ℕ) :
    flag (RubyMeet N n x y) = ∑ z ∈ rubyBins N n,
      flag (rubyEnd N n x = z)*flag (rubyEnd N n y = z) := by
  rw [ruby_iff b]
  simp only [flag,ite_mul,one_mul,zero_mul,sum_ite_eq]
  by_cases g : rubyEnd N n x ∈ rubyBins N n <;> simp [g]

lemma ruby_count (N n z : ℕ) :
    ∑ x ∈ Ico N (2*N), flag (rubyEnd N n x = z) = (rubyCount N n z:ℝ) := by
  rw [rubyCount,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  by_cases p : rubyEnd N n x = z <;> simp [flag,p]

end CollatzConjecture.Ceiling.MissingArrowSquare

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- The probability uses two independent starts, so the diagonal counts too. -/
theorem ruby_square (N n : ℕ) :
    rubyRate N (RubyMeet N n) = (rubySquare N n:ℝ)/(N:ℝ)^2 := by
  let I := Ico N (2*N)
  have f (y : ℕ) : ∑ x ∈ I, flag (RubyMeet N n x y) =
      ∑ z ∈ rubyBins N n, (rubyCount N n z:ℝ)*flag (rubyEnd N n y = z) := by
    rw [sum_congr rfl (fun x (h : x ∈ I) => ruby_cell h n y),sum_comm]
    simp only [← sum_mul,I,ruby_count]
  rw [rubyRate,rubyArea]
  change (∑ y ∈ I, ∑ x ∈ I, flag (RubyMeet N n x y))/(N:ℝ)^2 = _
  simp only [f]
  rw [sum_comm]
  simp only [← mul_sum,I,ruby_count,rubySquare,Nat.cast_sum,Nat.cast_mul,sq]

lemma ruby_total (N n : ℕ) : (∑ z ∈ rubyBins N n, rubyCount N n z) ≤ N := by
  have v : (∑ z ∈ rubyBins N n, (rubyCount N n z:ℝ)) ≤ N := by
    simp only [← ruby_count]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ Ico N (2*N), (1:ℝ) := by
        refine sum_le_sum fun x _ => ?_
        by_cases h : rubyEnd N n x ∈ rubyBins N n
        · rw [sum_eq_single_of_mem _ h (fun z _ t => flag_no t.symm)]
          exact (flag_bounds _).2
        apply le_trans (b:=(0:ℝ)) _ zero_le_one
        exact le_of_eq (sum_eq_zero (fun z hz => flag_no (fun p : rubyEnd N n x = z => h (p.symm ▸ hz))))
      _ = _ := by simp [Nat.card_Ico,show 2*N-N=N by omega]
  exact_mod_cast v

end CollatzConjecture.Ceiling.MissingArrowSquare

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

theorem ruby_bounds (N n : ℕ) :
    rubyPeak N n ^ 2 ≤ rubySquare N n ∧ rubySquare N n ≤ N*rubyPeak N n := by
  constructor
  · by_cases b : (rubyBins N n).Nonempty
    · obtain ⟨z,h,e⟩ := Finset.exists_mem_eq_sup (rubyBins N n) b (rubyCount N n)
      rw [rubyPeak,e]
      exact single_le_sum (f:=fun i => (rubyCount N n i)^2) (fun _ _ => Nat.zero_le _) h
    simp [rubyPeak,not_nonempty_iff_eq_empty.mp b]
  calc
    _ ≤ ∑ z ∈ rubyBins N n, rubyCount N n z * rubyPeak N n := by
      refine sum_le_sum fun z h => ?_
      rw [sq]
      exact Nat.mul_le_mul_left _ (le_sup (f:=rubyCount N n) h)
    _ ≤ _ := by
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (ruby_total N n)

lemma ruby_ratio (u : 0 < N) (n : ℕ) :
    ((rubyPeak N n:ℝ)/N)^2 ≤ rubyRate N (RubyMeet N n) ∧
    rubyRate N (RubyMeet N n) ≤ (rubyPeak N n:ℝ)/N := by
  obtain ⟨a,b⟩ := ruby_bounds N n
  rw [ruby_square,div_pow,sq (N:ℝ)]
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast a) (by positivity)
  have f : (rubySquare N n:ℝ) ≤ N*(rubyPeak N n:ℝ) := by exact_mod_cast b
  exact (div_le_div_of_nonneg_right f (by positivity : 0 ≤ (N:ℝ)*N)).trans_eq
    (mul_div_mul_left _ _ (by positivity))

end CollatzConjecture.Ceiling.MissingArrowSquare

namespace CollatzConjecture.Ceiling.MissingArrowSquare
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold RelativeCommonOrbit DiagonalVisibility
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- A single large group is the only way the high square can persist. -/
theorem ruby_peak_test : NoDivergentOrbit ↔
    ∀ K B : ℕ, ∃ N ≥ B, ∃ n : ℕ, 2*N ≤ 5*2^n ∧ K*rubyPeak N n < N := by
  obtain ⟨μ,p⟩ := common_law
  rw [← p.infinite_zero]
  constructor
  · intro j K B
    let r := 1/((K:ℝ)+1)
    have f : 0 < r := by unfold r;positivity
    obtain ⟨N,⟨b,h⟩,q⟩ := (((eventually_ge_atTop B).and (eventually_gt_atTop 0)).and
      (ruby_rate p (half_pos (sq_pos_of_pos f)))).exists
    have d : 2*N ≤ 5*2^N := by have : N < 2^N := Nat.lt_two_pow_self;omega
    refine ⟨N,b,N,d,?_⟩
    have a := (abs_le.mp (q N d)).2
    rw [j,sub_zero] at a
    have u := (ruby_ratio h N).1.trans a
    have v : (rubyPeak N N:ℝ)/N < r := by
      by_contra! h
      have g := pow_le_pow_left₀ f.le h 2
      linarith only [sq_pos_of_pos f,g,u]
    unfold r at v
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at v
    have w : (K:ℝ)*rubyPeak N N < N := by
      linarith only [v,Nat.cast_nonneg (α:=ℝ) (rubyPeak N N)]
    exact_mod_cast w
  intro b
  by_contra j
  have v := lt_of_le_of_ne (event_nonneg p Set.Infinite) (Ne.symm j)
  obtain ⟨K,w⟩ := exists_nat_gt (1/(μ Set.Infinite/2))
  have g : 0 < (K:ℝ) := lt_trans (by positivity) w
  rw [div_lt_iff₀ (half_pos v)] at w
  obtain ⟨B,h⟩ := eventually_atTop.1 (ruby_rate p (half_pos v))
  obtain ⟨N,l,n,d,u⟩ := b K B
  have z : 0 < N := by omega
  have a := (abs_le.mp (h N l n d)).1
  have f := (ruby_ratio z n).2
  have c : μ Set.Infinite/2 ≤ (rubyPeak N n:ℝ)/N := by linarith only [f,a]
  have y := w.trans_le (mul_le_mul_of_nonneg_left c g.le)
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at y
  exact u.not_ge (le_of_lt (by exact_mod_cast y))

end CollatzConjecture.Ceiling.MissingArrowSquare
