import Collatz.Community.Ledger.SmallEntranceSquares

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
# The linear law for any list that captures the square

Main implication and converse of n-9a1f31346a. Build on DiagonalVisibility,
SmallEntranceSquares, LocalVisitTests and the community common-set theory.
Use the ordinary graph on [1,N], including site 4 in this statement.
The sample sizes can run through any sequence tending to infinity.

* taffeta_open, taffeta_closed, taffeta_full. The three instances of
  TaffetaRule pair exterior, interior and all sites with Escapes,
  Bounded and True. For a fixed low cutoff R choose a height K
  containing every bounded orbit launched from [1,R]. No effective
  onset is asserted.
* taffeta_local. Among starts that reach [1,R] inside the box,
  every paid site also receives a payment from sample [1,2K].
  taffeta_size bounds the number of such labels by 2K.
* taffeta_controls. For each of the three parts a bounded list
  captures at least the calibrated linear mass minus epsilon.
  The upper bound for any list adds an error proportional to the
  number of exterior sites divided by N.
* taffeta_ceiling. When this proportion tends to zero the limsup
  is at most crestConstant times the actual invariant density.
* taffeta_iff. The selected linear sum divided by N tends to this
  limit iff the omitted square sum divided by N^2 tends to zero.
  Only the exterior part of a list needs to be sparse. Both the
  labels and the sample sequence may be chosen after inspection.

The crest rows and delayed descent give the calibration. For the
reverse implication adjoin just one more site in the upper bound.
This does not settle either of the two remaining Collatz steps.
-/

namespace CollatzConjecture.Ceiling.LinearSelectorLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares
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

lemma taffeta_cycle (g : TarnBack H z) : Cyclic z := by
  obtain ⟨u,⟨j,rfl,_⟩,e⟩ := g
  exact ⟨j+1,by omega,by rw [Function.iterate_succ_apply'];exact e⟩

lemma taffeta_return (g : Cyclic x) (t : ℕ) : reachesTarget x (collatzStep^[t] x) := by
  obtain ⟨p,h,q⟩ := g
  have a : Function.IsPeriodicPt collatzStep p x := q
  have b : t ≤ p*t := Nat.le_mul_of_pos_left _ h
  refine ⟨p*t-t,?_⟩
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel b]
  exact a.mul_const t

lemma taffeta_inside (k : z ≤ H) (p : 0 < velvetAt H x z) : Cyclic z := by
  apply taffeta_cycle (H:=H)
  by_contra v
  exact p.not_ge (max_le (neg_nonpos.mpr (tarn_plus v k x x)) le_rfl)

lemma taffeta_parent (p : 0 < velvetAt H x z) :
    ∃ i, (∀ j ≤ i, collatzStep^[j] x ≤ H) ∧ collatzStep (collatzStep^[i] x) = z := by
  have a : 0 ≤ mark (path H x) z := by unfold mark flag;split <;> norm_num
  obtain ⟨u,b⟩ := card_pos.mp (Nat.cast_pos.mp (a.trans_lt (velvet_live p)))
  obtain ⟨m,e⟩ := mem_filter.mp b
  obtain ⟨i,rfl,t⟩ := mem_path.mp m
  exact ⟨i,t,e⟩

lemma taffeta_paid (p : 0 < velvetAt H x z) : reachesTarget z x := by
  obtain ⟨i,_,e⟩ := taffeta_parent p
  exact ⟨i+1,by rw [Function.iterate_succ_apply']; exact e⟩

lemma taffeta_exit (p : 0 < velvetAt H x z) (u : Stays H x) : z ≤ H := by
  obtain ⟨i,rfl⟩ := taffeta_paid p
  exact u i

lemma taffeta_bound (p : 0 < velvetAt H x z) (b : z ≤ H) : Bounded x := by
  obtain ⟨i,rfl⟩ := taffeta_paid p
  exact (bounded_stable.iter x i).mpr (taffeta_inside b p).bounded

end CollatzConjecture.Ceiling.LinearSelectorLaw

namespace CollatzConjecture.Ceiling.LinearSelectorLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares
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

/-- One finite height contains every bounded orbit launched through R. -/
def TaffetaCover (R K : ℕ) := ∀ y ≤ R, Bounded y → Stays K y

lemma taffeta_cover (R : ℕ) : ∃ K ≥ R, TaffetaCover R K := by
  have a : ∀ y, ∃ M, Bounded y → Stays M y := by
    intro y
    by_cases b : Bounded y
    · obtain ⟨M,q⟩ := b
      exact ⟨M,fun _ => q⟩
    exact ⟨0,fun h => False.elim (b h)⟩
  choose M h using a
  refine ⟨max R ((range (R+1)).sup M),le_max_left ..,?_⟩
  intro y u g i
  exact (h y g i).trans ((le_sup (f:=M) (mem_range.mpr (Nat.lt_succ_of_le u))).trans
    (le_max_right ..))

lemma taffeta_lower (g : TaffetaCover R K) (l : Low H R x) (q : Cyclic x) : x ≤ K := by
  obtain ⟨y,e,⟨j,rfl,_⟩⟩ := l
  obtain ⟨i,t⟩ := taffeta_return q j
  exact t ▸ g _ e (q.forward ⟨j,rfl⟩).bounded i

lemma taffeta_stays (g : TaffetaCover R K) (k : K ≤ H) (l : Low H R x)
    (b : Bounded x) : Stays H x := by
  obtain ⟨y,e,⟨j,rfl,h⟩⟩ := l
  intro i
  rcases le_total i j with u|u
  · exact h i u
  have q := (g _ e ((bounded_stable.iter x j).mp b) (i-j)).trans k
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel u] at q

lemma taffeta_local (l : Low H R x) (p : 0 < velvetAt H x z)
    (g : TaffetaCover R K) (k : R ≤ K) (v : 0 < x) : 0 < ginghamBill (2*K) H z := by
  by_contra! h
  obtain ⟨i,d,t⟩ := velvet_first p (le_antisymm h (gingham_nonneg ..)) v
  obtain ⟨y,b,⟨j,rfl,w⟩⟩ := l
  have e : i+1 ≤ j := Nat.lt_of_not_ge (fun a => by have := d _ a;omega)
  have f : collatzStep^[i+1] x = z := by rw [Function.iterate_succ_apply'];exact t
  have m : z ≤ H := f ▸ w _ e
  have u := suffix_inside e w
  rw [f] at u
  have a : z ≤ K := taffeta_lower g ⟨_,b,u⟩ (taffeta_inside m p)
  exact (d i le_rfl).not_ge ((gingham_short t).trans (Nat.mul_le_mul_left 2 a))

end CollatzConjecture.Ceiling.LinearSelectorLaw

namespace CollatzConjecture.Ceiling.LinearSelectorLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares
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

lemma taffeta_start (p : x ≤ H) (q : ¬Cyclic x) :
    Frontier.surplus H x x = 0 := by
  have t : incoming (path H x) x = ∅ := by
    refine eq_empty_of_forall_notMem fun u h => ?_
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact q (taffeta_cycle ⟨u,mem_path.mp m,e⟩)
  simp [Frontier.surplus,t,marked (mem_path.mpr (Inside.refl p)),flag]

lemma taffeta_path (p : x ≤ H) (q : ¬Cyclic x) (z : ℕ) :
    velvetAt H x z = Frontier.surplus H x z := by
  refine le_antisymm (velvet_charge H x z) ?_
  by_cases a : z = x
  · subst z
    rw [taffeta_start p q]
    exact velvet_nonneg ..
  rw [Frontier.surplus,show flag (z=x) = 0 by simp [flag,a],add_zero,velvetAt,velvet_read]
  exact le_max_left .. 

theorem taffeta_unit (p : x ≤ H) (q : ¬Cyclic x) :
    (∑ z ∈ ginghamRange H, velvetAt H x z) = 1 := by
  simp only [taffeta_path p q,velvet_surplus p]

lemma taffeta_low_sum (l : Low H R x) (p : x ≤ H) (g : TaffetaCover R K)
    (k : R ≤ K) (a : K < x) (s : S ⊆ ginghamRange H)
    (c : ∀ z ∈ ginghamRange H, 0 < ginghamBill (2*K) H z → 0 < velvetAt H x z → z ∈ S) :
    (∑ z ∈ S, velvetAt H x z) = 1 := by
  have u : ¬Cyclic x := fun v => a.not_ge (taffeta_lower g l v)
  rw [← taffeta_unit p u]
  refine sum_subset s fun z t b => le_antisymm (le_of_not_gt fun e => ?_) (velvet_nonneg ..)
  exact b (c z t (taffeta_local l e g k (Nat.zero_lt_of_lt a)) e)

/-- Include target 4 in the small-sample list for the mass accounting. -/
noncomputable def taffetaTags (R H : ℕ) :=
  (ginghamRange H).filter (fun z => 0 < ginghamBill R H z)

lemma taffeta_sub (R H : ℕ) : taffetaTags R H ⊆ ginghamRange H := filter_subset ..

lemma taffeta_size (p : R ≤ H) : (taffetaTags R H).card ≤ R := by
  have t : ((taffetaTags R H).card:ℝ) ≤ (R:ℝ) := by
    calc
      _ = ∑ _z ∈ taffetaTags R H, (1:ℝ) := by simp
      _ ≤ ∑ z ∈ taffetaTags R H, ginghamBill R H z :=
        sum_le_sum fun z t => muslin_positive (mem_filter.mp t).2
      _ ≤ ∑ z ∈ ginghamRange H, ginghamBill R H z :=
        sum_le_sum_of_subset_of_nonneg (taffeta_sub ..) fun _ _ _ => gingham_nonneg ..
      _ ≤ _ := gingham_budget p
  exact_mod_cast t

end CollatzConjecture.Ceiling.LinearSelectorLaw

namespace CollatzConjecture.Ceiling.LinearSelectorLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares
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

def taffetaPre (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => S
  | j+1 => S ∪ (taffetaPre S j).biUnion (fun z => {2*z,(z-1)/3})

lemma taffeta_hit (t : collatzStep^[i] x ∈ S) (b : i ≤ j) : x ∈ taffetaPre S j := by
  induction j generalizing i x with
  | zero =>
    rw [show i=0 by omega] at t
    exact t
  | succ j ih =>
    rw [taffetaPre,mem_union]
    cases i with
    | zero => exact Or.inl t
    | succ i =>
      rw [Function.iterate_succ_apply] at t
      refine Or.inr (mem_biUnion.mpr ⟨_,ih t (by omega),?_⟩)
      simp only [mem_insert,mem_singleton,collatzStep,Nat.even_iff]
      split <;> omega

lemma taffeta_count (S : Finset ℕ) (j : ℕ) :
    (taffetaPre S j).card ≤ 3^j*S.card := by
  induction j with
  | zero => simp [taffetaPre]
  | succ j ih =>
    have e : (∑ z ∈ taffetaPre S j, ({2*z,(z-1)/3} : Finset ℕ).card)
        ≤ (taffetaPre S j).card * 2 := by
      simpa using sum_le_sum (s:=taffetaPre S j) (fun z _ =>
        show ({2*z,(z-1)/3} : Finset ℕ).card ≤ 2 from
          (card_insert_le ..).trans (by simp))
    rw [taffetaPre]
    refine (card_union_le ..).trans
      ((Nat.add_le_add (le_refl _) (card_biUnion_le.trans e)).trans ?_)
    have d : S.card ≤ 3^j*S.card := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ,mul_right_comm]
    omega

lemma taffeta_early (p : 0 < velvetAt H x z) (m : z ∈ S)
    (a : ¬UnderCrest k H x) : x ∈ taffetaPre S (2*k) := by
  obtain ⟨i,u,v⟩ := taffeta_parent p
  have b : i < 2*k := lt_of_not_ge fun d =>
    a (crest_of_visible (fun j t => u _ (t.trans d)))
  have e : collatzStep^[i+1] x ∈ S := by rw [Function.iterate_succ_apply',v];exact m
  exact taffeta_hit e b

end CollatzConjecture.Ceiling.LinearSelectorLaw

namespace CollatzConjecture.Ceiling.LinearSelectorLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares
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
variable {h : ℕ} {U L₁ : ℕ → Finset ℕ} {K₀ : ℕ → ℕ} {c : ℝ}

/-- Connect a set of sites to the actual fate of any paying start that
    has visited the fixed lower interval. -/
def TaffetaRule (U : ℕ → Finset ℕ) (P : ℕ → Prop) :=
  (∀ H, U H ⊆ ginghamRange H) ∧
  ∀ R K H x z : ℕ, TaffetaCover R K → K ≤ H → Low H R x →
    z ∈ ginghamRange H → 0 < velvetAt H x z → (z ∈ U H ↔ P x)

def taffetaOutside (H : ℕ) := (ginghamRange H).filter (fun z => H < z)
def taffetaInside (H : ℕ) := range (H+1)

lemma taffeta_closed : TaffetaRule taffetaInside Bounded := by
  refine ⟨gingham_include,fun _ _ _ _ _ g k l _ p => ?_⟩
  rw [taffetaInside,mem_range,Nat.lt_succ_iff]
  exact ⟨taffeta_bound p,fun a => taffeta_exit p (taffeta_stays g k l a)⟩

lemma taffeta_open : TaffetaRule taffetaOutside Escapes := by
  refine ⟨fun _ => filter_subset ..,fun _ _ _ _ _ g k l u p => ?_⟩
  rw [taffetaOutside,mem_filter,and_iff_right u,Escapes,← not_le]
  exact not_congr ⟨taffeta_bound p,fun a => taffeta_exit p (taffeta_stays g k l a)⟩

lemma taffeta_full : TaffetaRule ginghamRange (fun _ => True) :=
  ⟨fun _ => Subset.refl _,fun _ _ _ _ _ _ _ _ u _ => iff_true_intro u⟩

lemma taffeta_marker (u : A ⊆ S) : (∑ x ∈ S, mark A x) = (A.card:ℝ) := by
  rw [← sum_subset u (fun _ _ h => Frontier.unmarked h)]
  simp [sum_congr rfl (fun x (p : x ∈ A) => marked p)]

lemma taffeta_mark_le (A S : Finset ℕ) : (∑ x ∈ S, mark A x) ≤ (A.card:ℝ) := by
  have t : (∑ x ∈ S, mark A x) = ∑ x ∈ S, mark (A ∩ S) x := by
    refine sum_congr rfl fun x p => ?_
    by_cases h : x ∈ A
    · rw [marked h,marked (mem_inter.mpr ⟨h,p⟩)]
    rw [Frontier.unmarked h,Frontier.unmarked (fun e => h (mem_inter.mp e).1)]
  rw [t,taffeta_marker inter_subset_right]
  exact Nat.cast_le.mpr (card_le_card inter_subset_left)

lemma taffeta_nn (S : Finset ℕ) (x : ℕ) : 0 ≤ mark S x := by
  unfold mark flag
  split <;> norm_num

noncomputable def taffetaMass (N : ℕ) (S : Finset ℕ) := ∑ z ∈ S, ginghamBill N N z

lemma taffeta_swap (N : ℕ) (S : Finset ℕ) :
    taffetaMass N S = ∑ x ∈ Icc 1 N, ∑ z ∈ S, velvetAt N x z := by
  simp only [taffetaMass,velvet_column]
  exact sum_comm

end CollatzConjecture.Ceiling.LinearSelectorLaw

namespace CollatzConjecture.Ceiling.LinearSelectorLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares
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
variable {h : ℕ} {U L₁ : ℕ → Finset ℕ} {K₀ : ℕ → ℕ} {c : ℝ}

def taffetaEsc (N : ℕ) (S : Finset ℕ) := S.filter (fun z => N < z)

noncomputable def taffetaGood (N k : ℕ) (P : ℕ → Prop) :=
  (crestRows N N k).filter P

noncomputable def taffetaBad (N h L k : ℕ) :=
  population (fun x => ¬TimedFall h L k x) N

lemma taffeta_good_sub (N k : ℕ) (P : ℕ → Prop) : taffetaGood N k P ⊆ Icc 1 N :=
  (filter_subset ..).trans (filter_subset ..)

lemma taffeta_paid_high (v : ¬UnderCrest k H x) (t : x ≤ H)
    (p : 0 < velvetAt H x z) : H < z := by
  by_contra! h
  have g : ¬Stays H x := fun a => v (crest_of_visible (fun j _ => a j))
  exact p.not_ge ((velvet_charge H x z).trans (surplus_open t g h).le)

lemma taffeta_upper_row (g : TaffetaRule U P) (s : S ⊆ U N)
    (a : TaffetaCover (2^h) K) (l : K ≤ N) (t : x ∈ Icc 1 N) (L k : ℕ) :
    (∑ z ∈ S, velvetAt N x z) ≤ mark (taffetaGood N k P) x +
      mark (taffetaBad N h L k) x + mark (taffetaPre (taffetaEsc N S) (2*k)) x := by
  have b := (mem_Icc.mp t).2
  have f := velvet_once b (s.trans (g.1 N))
  have b₁ := taffeta_nn (taffetaGood N k P) x
  have b₂ := taffeta_nn (taffetaBad N h L k) x
  have b₃ := taffeta_nn (taffetaPre (taffetaEsc N S) (2*k)) x
  by_cases q : ∃ z ∈ S, 0 < velvetAt N x z
  case neg =>
    have u : (∑ z ∈ S, velvetAt N x z) ≤ 0 :=
      sum_nonpos fun z v => le_of_not_gt (fun e => q ⟨z,v,e⟩)
    exact u.trans (add_nonneg (add_nonneg b₁ b₂) b₃)
  obtain ⟨z,i,p⟩ := q
  by_cases v : UnderCrest k N x
  case neg =>
    have j : z ∈ taffetaEsc N S := mem_filter.mpr ⟨i,taffeta_paid_high v b p⟩
    rw [marked (taffeta_early p j v)]
    exact f.trans (le_add_of_nonneg_left (add_nonneg b₁ b₂))
  by_cases r : TimedFall h L k x
  · have u := (g.2 _ _ _ _ _ a l (v.low r) (g.1 _ (s i)) p).mp (s i)
    have d : x ∈ taffetaGood N k P := mem_filter.mpr ⟨mem_filter.mpr ⟨t,v⟩,u⟩
    rw [marked d]
    exact f.trans ((le_add_of_nonneg_right b₂).trans (le_add_of_nonneg_right b₃))
  have d : x ∈ taffetaBad N h L k := by simp [taffetaBad,population,t,r]
  rw [marked d]
  exact f.trans ((le_add_of_nonneg_left b₁).trans (le_add_of_nonneg_right b₃))

lemma taffeta_upper (g : TaffetaRule U P) (s : S ⊆ U N)
    (a : TaffetaCover (2^h) K) (l : K ≤ N) (L k : ℕ) :
    taffetaMass N S ≤ ((taffetaGood N k P).card:ℝ) +
      (taffetaBad N h L k).card + 3^(2*k) * ((taffetaEsc N S).card:ℝ) := by
  rw [taffeta_swap]
  refine (sum_le_sum (fun x t => taffeta_upper_row g s a l t L k)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,taffeta_marker (taffeta_good_sub ..)]
  exact add_le_add (add_le_add le_rfl (taffeta_mark_le ..))
    ((taffeta_mark_le ..).trans (by exact_mod_cast taffeta_count _ _))

end CollatzConjecture.Ceiling.LinearSelectorLaw

namespace CollatzConjecture.Ceiling.LinearSelectorLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares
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
variable {h : ℕ} {U L₁ : ℕ → Finset ℕ} {K₀ : ℕ → ℕ} {c : ℝ}

lemma taffeta_lower_row (g : TaffetaRule U P)
    (a : TaffetaCover (2^h) K) (l : K ≤ N) (d : 2^h ≤ K)
    (t : x ∈ Icc 1 N) (L k : ℕ) :
    mark (taffetaGood N k P) x ≤
      (∑ z ∈ U N ∩ taffetaTags (2*K) N, velvetAt N x z) +
      mark (taffetaBad N h L k) x + mark (range (K+1)) x := by
  have b₁ : 0 ≤ ∑ z ∈ U N ∩ taffetaTags (2*K) N, velvetAt N x z :=
    sum_nonneg fun _ _ => velvet_nonneg ..
  have b₂ := taffeta_nn (taffetaBad N h L k) x
  have b₃ := taffeta_nn (range (K+1)) x
  by_cases q : x ∈ taffetaGood N k P
  case neg =>
    rw [Frontier.unmarked q]
    exact add_nonneg (add_nonneg b₁ b₂) b₃
  rw [marked q]
  by_cases p : K < x
  case neg =>
    rw [marked (show x ∈ range (K+1) from mem_range.mpr (by omega))]
    exact le_add_of_nonneg_left (add_nonneg b₁ b₂)
  by_cases r : TimedFall h L k x
  case neg =>
    have u : x ∈ taffetaBad N h L k := by simp [taffetaBad,population,t,r]
    rw [marked u]
    exact (le_add_of_nonneg_left b₁).trans (le_add_of_nonneg_right b₃)
  obtain ⟨e,i⟩ := mem_filter.mp q
  have v := UnderCrest.low (mem_filter.mp e).2 r
  have m : U N ∩ taffetaTags (2*K) N ⊆ ginghamRange N :=
    inter_subset_left.trans (g.1 N)
  have f := taffeta_low_sum v (mem_Icc.mp t).2 a d p m
    (fun z hz o w => mem_inter.mpr
      ⟨(g.2 _ _ _ _ _ a l v hz w).mpr i,mem_filter.mpr ⟨hz,o⟩⟩)
  rw [f]
  exact (le_add_of_nonneg_right b₂).trans (le_add_of_nonneg_right b₃)

lemma taffeta_capture (g : TaffetaRule U P)
    (a : TaffetaCover (2^h) K) (l : K ≤ N) (d : 2^h ≤ K) (L k : ℕ) :
    ((taffetaGood N k P).card:ℝ) ≤ taffetaMass N (U N ∩ taffetaTags (2*K) N) +
      (taffetaBad N h L k).card + ((K:ℝ)+1) := by
  have e := sum_le_sum (s:=Icc 1 N) (fun x t => taffeta_lower_row g a l d t L k)
  rw [sum_add_distrib,sum_add_distrib,taffeta_marker (taffeta_good_sub ..),← taffeta_swap] at e
  exact e.trans (add_le_add (add_le_add le_rfl (taffeta_mark_le ..))
    ((taffeta_mark_le ..).trans_eq (by simp)))

end CollatzConjecture.Ceiling.LinearSelectorLaw

namespace CollatzConjecture.Ceiling.LinearSelectorLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares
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
variable {h : ℕ} {U L₁ : ℕ → Finset ℕ} {K₀ : ℕ → ℕ} {c : ℝ}

lemma taffeta_stable (p : Stable P) : Calm P := by
  apply late_shift (f:=fun i => flag (P i)) _ _ 0
  · intro x _
    exact congrArg flag (propext (p.short x).symm)
  · intro x
    unfold flag
    split <;> norm_num
  intro x
  unfold flag
  split <;> norm_num

lemma taffeta_balance (p : Stable P) (u : HasDensity P c) (e : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ N : ℕ in atTop,
      |((taffetaGood N k P).card:ℝ) / N - crestConstant*c| < ε ∧
        ((taffetaBad N (350*k) N k).card:ℝ) / N < ε := by
  obtain ⟨B,h,b⟩ := timed_fall_power
  have t : Tendsto (fun k : ℕ => (480+B)*crestRatio^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using crest_ratio_zero.const_mul (480+B)
  obtain ⟨k,d,a,v⟩ := ((eventually_ge_atTop 1).and
    ((t.eventually (gt_mem_nhds e)).and (Metric.tendsto_nhds.mp
      (crest_converges.mul_const c) _ (half_pos e)))).exists
  rw [Real.dist_eq] at v
  refine ⟨k,d,?_⟩
  have f := crestRows_calibrate (taffeta_stable p) u k
  filter_upwards [Metric.tendsto_nhds.mp f _ (half_pos e),eventually_gt_atTop 0] with N l r
  constructor
  · rw [Real.dist_eq] at l
    unfold taffetaGood
    exact (abs_sub_le _ (crestShare k*c) _).trans_lt (by linarith only [v,l])
  have g := b (350*k) N k N (by omega) Nat.lt_two_pow_self
  rw [div_lt_iff₀ (by positivity : 0 < (N:ℝ))]
  exact g.trans_lt (mul_lt_mul_of_pos_right ((crest_cost h k).trans_lt a) (by positivity))

noncomputable def taffetaShare (N : ℕ) (S : Finset ℕ) := taffetaMass N S / (N:ℝ)

lemma taffeta_small_const (C : ℝ) :
    Tendsto (fun N : ℕ => C/(N:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

end CollatzConjecture.Ceiling.LinearSelectorLaw

namespace CollatzConjecture.Ceiling.LinearSelectorLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares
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
variable {h : ℕ} {U L₁ : ℕ → Finset ℕ} {K₀ : ℕ → ℕ} {c : ℝ}

/-- The selected mass lies below the calibrated density, except for
    early departures. A bounded list suffices for the reverse bound. -/
theorem taffeta_controls (g : TaffetaRule U P) (p : Stable P)
    (u : HasDensity P c) (e : 0 < ε) :
    ∃ R : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop,
      crestConstant*c - ε < taffetaShare N (U N ∩ taffetaTags R N) ∧
      ∀ S ⊆ U N, taffetaShare N S ≤ crestConstant*c + ε +
        D*(((taffetaEsc N S).card:ℝ)/N) := by
  obtain ⟨k,_,v⟩ := taffeta_balance p u (show 0 < ε/4 by positivity)
  obtain ⟨K,d,a⟩ := taffeta_cover (2^(350*k))
  refine ⟨2*K,3^(2*k),by positivity,?_⟩
  filter_upwards [v,eventually_ge_atTop K,(taffeta_small_const ((K:ℝ)+1)).eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))] with N l q t
  obtain ⟨b,w⟩ := l
  obtain ⟨b₁,b₂⟩ := abs_lt.mp b
  constructor
  · have f := div_le_div_of_nonneg_right (taffeta_capture g a q d N k)
      (Nat.cast_nonneg (α:=ℝ) N)
    rw [add_div,add_div] at f
    unfold taffetaShare
    linarith only [f,b₁,w,t,e]
  intro S s
  have f := div_le_div_of_nonneg_right (taffeta_upper g s a q N k)
    (Nat.cast_nonneg (α:=ℝ) N)
  rw [add_div,add_div,mul_div_assoc] at f
  unfold taffetaShare
  linarith only [f,b₂,w,e]

def TaffetaSparse (K₀ : ℕ → ℕ) (L₁ : ℕ → Finset ℕ) :=
  Tendsto (fun i => ((taffetaEsc (K₀ i) (L₁ i)).card:ℝ) / K₀ i) atTop (𝓝 0)

def TaffetaFits (K₀ : ℕ → ℕ) (L₁ U : ℕ → Finset ℕ) :=
  ∀ᶠ i in atTop, L₁ i ⊆ U (K₀ i)

theorem taffeta_ceiling (g : TaffetaRule U P) (p : Stable P)
    (u : HasDensity P c) (v : Tendsto K₀ atTop atTop)
    (f : TaffetaFits K₀ L₁ U) (s : TaffetaSparse K₀ L₁) (e : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, taffetaShare (K₀ i) (L₁ i) < crestConstant*c + ε := by
  obtain ⟨R,D,_,t⟩ := taffeta_controls g p u (half_pos e)
  unfold TaffetaSparse at s
  have a := s.const_mul D
  rw [mul_zero] at a
  unfold TaffetaFits at f
  filter_upwards [f,v.eventually t,a.eventually (gt_mem_nhds (half_pos e))] with i l b r
  exact (b.2 _ l).trans_lt (by linarith only [r])

end CollatzConjecture.Ceiling.LinearSelectorLaw

namespace CollatzConjecture.Ceiling.LinearSelectorLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares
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
variable {h : ℕ} {U L₁ : ℕ → Finset ℕ} {K₀ : ℕ → ℕ} {c : ℝ}

lemma taffeta_insert_count (N z : ℕ) (S : Finset ℕ) :
    (taffetaEsc N (insert z S)).card ≤ (taffetaEsc N S).card + 1 := by
  refine (card_le_card ?_).trans (card_insert_le z (taffetaEsc N S))
  intro u b
  obtain ⟨p,h⟩ := mem_filter.mp b
  rcases mem_insert.mp p with rfl|a
  · exact mem_insert_self ..
  exact mem_insert_of_mem (mem_filter.mpr ⟨a,h⟩)

theorem taffeta_plus_one (g : TaffetaRule U P) (p : Stable P)
    (u : HasDensity P c) (v : Tendsto K₀ atTop atTop)
    (f : TaffetaFits K₀ L₁ U) (s : TaffetaSparse K₀ L₁) (e : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ z ∈ U (K₀ i),
      taffetaShare (K₀ i) (insert z (L₁ i)) < crestConstant*c + ε := by
  obtain ⟨R,D,d,t⟩ := taffeta_controls g p u (half_pos e)
  unfold TaffetaSparse at s
  have a := (s.add ((taffeta_small_const 1).comp v)).const_mul D
  rw [add_zero,mul_zero] at a
  unfold TaffetaFits at f
  filter_upwards [f,v.eventually t,a.eventually (gt_mem_nhds (half_pos e))] with i l b r
  intro z h
  have m : (↑(taffetaEsc (K₀ i) (insert z (L₁ i))).card:ℝ) ≤
      ((taffetaEsc (K₀ i) (L₁ i)).card:ℝ) + 1 := by
    exact_mod_cast taffeta_insert_count _ _ _
  have j := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right m
    (Nat.cast_nonneg (α:=ℝ) (K₀ i))) d
  rw [add_div] at j
  simp only [Function.comp_apply] at r
  exact (b.2 _ (insert_subset h l)).trans_lt (by linarith only [j,r])

end CollatzConjecture.Ceiling.LinearSelectorLaw

namespace CollatzConjecture.Ceiling.LinearSelectorLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares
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
variable {h : ℕ} {U L₁ : ℕ → Finset ℕ} {K₀ : ℕ → ℕ} {c : ℝ}

noncomputable def taffetaSquare (N : ℕ) (S : Finset ℕ) :=
  ginghamSum N N S / (N:ℝ)^2

lemma taffeta_square_nn (N : ℕ) (S : Finset ℕ) : 0 ≤ taffetaSquare N S :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

lemma taffeta_small_bill (b : 0 < N) (s : S ⊆ ginghamRange N)
    (e : 0 < ε) (a : ∀ z ∈ S, ginghamBill N N z / N ≤ ε) :
    taffetaSquare N S ≤ ε := by
  have v : 0 < (N:ℝ) := by positivity
  rw [taffetaSquare,div_le_iff₀ (pow_pos v 2),sq,← mul_assoc]
  exact gingham_charge le_rfl s (mul_nonneg e.le v.le)
    (fun z hz => (div_le_iff₀ v).mp (a z hz))

lemma taffeta_insert (h : z ∉ S) (N : ℕ) :
    taffetaShare N (insert z S) = ginghamBill N N z/N + taffetaShare N S := by
  rw [taffetaShare,taffetaMass,sum_insert h,add_div]
  rfl

theorem taffeta_necessary (g : TaffetaRule U P) (p : Stable P)
    (u : HasDensity P c) (v : Tendsto K₀ atTop atTop)
    (f : TaffetaFits K₀ L₁ U) (s : TaffetaSparse K₀ L₁)
    (t : Tendsto (fun i => taffetaShare (K₀ i) (L₁ i)) atTop (𝓝 (crestConstant*c))) :
    Tendsto (fun i => taffetaSquare (K₀ i) (U (K₀ i) \ L₁ i)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ a => Eventually.of_forall fun _ =>
    a.trans_le (taffeta_square_nn ..),?_⟩
  intro ε e
  have q : 0 < ε/4 := by positivity
  filter_upwards [taffeta_plus_one g p u v f s q,v.eventually (eventually_gt_atTop 0),
    t.eventually (lt_mem_nhds (sub_lt_self (crestConstant*c) q))] with i a b d
  refine lt_of_le_of_lt (taffeta_small_bill b (sdiff_subset.trans (g.1 _))
    (half_pos e) ?_) (half_lt_self e)
  intro z h
  obtain ⟨w,j⟩ := Finset.mem_sdiff.mp h
  have r := a z w
  rw [taffeta_insert j] at r
  linarith only [r,d]

end CollatzConjecture.Ceiling.LinearSelectorLaw

namespace CollatzConjecture.Ceiling.LinearSelectorLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares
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
variable {h : ℕ} {U L₁ : ℕ → Finset ℕ} {K₀ : ℕ → ℕ} {c : ℝ}

lemma taffeta_piece (a : A ⊆ S) (N : ℕ) :
    taffetaMass N A ≤ taffetaMass N S :=
  sum_le_sum_of_subset_of_nonneg a fun _ _ _ => gingham_nonneg ..

lemma taffeta_bill_bound (a : z ∈ S) (t : taffetaSquare N S ≤ ε^2)
    (e : 0 < ε) : ginghamBill N N z / N ≤ ε := by
  apply le_of_sq_le_sq _ e.le
  rw [div_pow]
  exact (div_le_div_of_nonneg_right (gingham_member N N a) (sq_nonneg _)).trans t

lemma taffeta_compare (q : R ≤ N) (A S : Finset ℕ)
    (t : taffetaSquare N (A \ S) ≤ ε^2) (e : 0 < ε) :
    taffetaShare N (A ∩ taffetaTags R N) ≤ taffetaShare N S + R*ε := by
  let W := A ∩ taffetaTags R N
  let D := W \ (W ∩ S)
  have f : D ⊆ A \ S := by
    intro z b
    obtain ⟨p,h⟩ := Finset.mem_sdiff.mp b
    exact Finset.mem_sdiff.mpr ⟨(mem_inter.mp p).1,fun v => h (mem_inter.mpr ⟨p,v⟩)⟩
  have g : D.card ≤ R :=
    (card_le_card (sdiff_subset.trans inter_subset_right : D ⊆ taffetaTags R N)).trans
      (taffeta_size q)
  have l : taffetaShare N D ≤ R*ε := by
    rw [taffetaShare,taffetaMass,sum_div]
    refine (sum_le_sum (s:=D) (fun z hz => taffeta_bill_bound (f hz) t e)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g) e.le
  have w : taffetaShare N (W ∩ S) ≤ taffetaShare N S :=
    div_le_div_of_nonneg_right (taffeta_piece inter_subset_right _) (by positivity)
  have b : taffetaShare N D + taffetaShare N (W ∩ S) = taffetaShare N W := by
    unfold taffetaShare taffetaMass
    rw [← add_div,sum_sdiff inter_subset_left]
  rw [← b,add_comm]
  exact add_le_add w l

end CollatzConjecture.Ceiling.LinearSelectorLaw

namespace CollatzConjecture.Ceiling.LinearSelectorLaw
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares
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
variable {h : ℕ} {U L₁ : ℕ → Finset ℕ} {K₀ : ℕ → ℕ} {c : ℝ}

/-- Missing negligible square mass suffices, even if the labels and
    the sample sequence are chosen after seeing all the counts. -/
theorem taffeta_sufficient (g : TaffetaRule U P) (p : Stable P)
    (u : HasDensity P c) (v : Tendsto K₀ atTop atTop)
    (f : TaffetaFits K₀ L₁ U) (s : TaffetaSparse K₀ L₁)
    (t : Tendsto (fun i => taffetaSquare (K₀ i) (U (K₀ i) \ L₁ i)) atTop (𝓝 0)) :
    Tendsto (fun i => taffetaShare (K₀ i) (L₁ i)) atTop (𝓝 (crestConstant*c)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y h
    let ε := (crestConstant*c-y)/3
    have e : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
    obtain ⟨R,D,_,b⟩ := taffeta_controls g p u e
    have a : 0 < ε/((R:ℝ)+1) := by positivity
    have d : R*(ε/((R:ℝ)+1)) ≤ ε := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    filter_upwards [v.eventually b,v.eventually (eventually_ge_atTop R),
      t.eventually (gt_mem_nhds (pow_pos a 2))] with i l m q
    have z := taffeta_compare m _ _ q.le a
    have o : y+ε+ε < crestConstant*c := by unfold ε;linarith
    linarith only [o,l.1,d,z]
  intro y h
  have b := taffeta_ceiling g p u v f s (sub_pos.mpr h)
  rwa [add_sub_cancel] at b

theorem taffeta_iff (g : TaffetaRule U P) (p : Stable P)
    (u : HasDensity P c) (v : Tendsto K₀ atTop atTop)
    (f : TaffetaFits K₀ L₁ U) (s : TaffetaSparse K₀ L₁) :
    Tendsto (fun i => taffetaShare (K₀ i) (L₁ i)) atTop (𝓝 (crestConstant*c)) ↔
      Tendsto (fun i => taffetaSquare (K₀ i) (U (K₀ i) \ L₁ i)) atTop (𝓝 0) :=
  ⟨taffeta_necessary g p u v f s,taffeta_sufficient g p u v f s⟩

end CollatzConjecture.Ceiling.LinearSelectorLaw
