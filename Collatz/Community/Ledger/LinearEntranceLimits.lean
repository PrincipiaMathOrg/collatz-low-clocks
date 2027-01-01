import Collatz.Community.Ledger.LinearSelectorLaw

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
# Separating the reference entrance and the exit correction

Completes the selector law of n-9a1f31346a. Use the ordinary box with
sample and ceiling N. The objects measured are the positive excesses
of incoming visits over visits, including the start. In the statements
below c_* denotes crestConstant, d the density of reaching 1, e that
of escaping, and q that of entering other cycles.

* dobby_total. The linear total divided by N tends to 1.
* dobby_outside. On all exterior rows the limit is 1-c_*+c_*e.
* dobby_four. The payment at 4 divided by N tends to c_*d.
* dobby_escape, dobby_foreign and dobby_all. Away from 4, select
  any list with a sublinear number of exterior rows. Its linear
  mass divided by N tends to c_*e, c_*q or c_*(1-d) on the exterior,
  interior or union respectively iff the omitted square mass in
  the corresponding region divided by N^2 tends to zero.
* dobby_correction. In the exterior case the same condition is
  equivalent to omitted linear mass divided by N tending to 1-c_*.

These results keep both open obligations visible. They do not prove
that either selected mass vanishes.
-/

namespace CollatzConjecture.Ceiling.LinearEntranceLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw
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


lemma dobby_open_unit (p : x ≤ H) (q : ¬Stays H x) :
    (∑ z ∈ ginghamRange H, velvetAt H x z) = 1 := by
  rw [← velvet_surplus p]
  refine sum_congr rfl fun z _ => le_antisymm (velvet_charge H x z) ?_
  by_cases a : z = x
  · subst z
    rw [surplus_open p q p]
    exact velvet_nonneg ..
  rw [Frontier.surplus,show flag (z=x) = 0 by simp [flag,a],add_zero,velvetAt,velvet_read]
  exact le_max_left ..

lemma dobby_start (a : TaffetaCover (2^h) K) (t : x ∈ Icc 1 N) (L k : ℕ) :
    1 ≤ (∑ z ∈ ginghamRange N, velvetAt N x z) +
      mark (taffetaBad N h L k) x + mark (range (K+1)) x := by
  have b₁ : 0 ≤ ∑ z ∈ ginghamRange N, velvetAt N x z :=
    sum_nonneg fun _ _ => velvet_nonneg ..
  have b₂ := taffeta_nn (taffetaBad N h L k) x
  have b₃ := taffeta_nn (range (K+1)) x
  by_cases p : K < x
  case neg =>
    rw [marked (show x ∈ range (K+1) from mem_range.mpr (by omega))]
    exact le_add_of_nonneg_left (add_nonneg b₁ b₂)
  by_cases r : TimedFall h L k x
  case neg =>
    have u : x ∈ taffetaBad N h L k := by simp [taffetaBad,population,t,r]
    rw [marked u]
    exact (le_add_of_nonneg_left b₁).trans (le_add_of_nonneg_right b₃)
  have f : (∑ z ∈ ginghamRange N, velvetAt N x z) = 1 := by
    have e := (mem_Icc.mp t).2
    by_cases q : Stays N x
    · have l : UnderCrest k N x := crest_of_visible (fun j _ => q j)
      exact taffeta_unit e fun v => p.not_ge (taffeta_lower a (l.low r) v)
    exact dobby_open_unit e q
  rw [f]
  exact (le_add_of_nonneg_right b₂).trans (le_add_of_nonneg_right b₃)

lemma dobby_census (a : TaffetaCover (2^h) K) (N L k : ℕ) :
    (N:ℝ) ≤ taffetaMass N (ginghamRange N) +
      (taffetaBad N h L k).card + ((K:ℝ)+1) := by
  have e := sum_le_sum (s:=Icc 1 N) (fun x t => dobby_start a t L k)
  rw [sum_add_distrib,sum_add_distrib,← taffeta_swap] at e
  have j := e.trans (add_le_add (add_le_add le_rfl (taffeta_mark_le ..))
    ((taffeta_mark_le ..).trans_eq (show ((range (K+1)).card:ℝ) = K+1 by simp)))
  simpa using j

end CollatzConjecture.Ceiling.LinearEntranceLimits

namespace CollatzConjecture.Ceiling.LinearEntranceLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw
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


lemma dobby_true : HasDensity (fun _ => True) 1 := by
  refine ⟨zero_le_one,le_rfl,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n e
  simp [div_self (show (n:ℝ) ≠ 0 by positivity)]

lemma dobby_bounded (e : HasDensity Escapes c) : HasDensity Bounded (1-c) := by
  refine ⟨sub_nonneg.mpr e.2.1,sub_le_self _ e.1,
    (tendsto_const_nhds.sub e.2.2).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n h
  have r := card_filter_add_card_filter_not (s:=range n) Bounded
  rw [card_range] at r
  have p : (((range n).filter Bounded).card:ℝ) +
      ((range n).filter Escapes).card = n := by
    have a : (range n).filter Escapes = (range n).filter (fun x => ¬Bounded x) := by
      ext x
      simp [Escapes]
    rw [a]
    exact_mod_cast r
  rw [sub_eq_iff_eq_add,← add_div,p,div_self (by positivity)]

lemma dobby_stable : Stable (fun _ => True) := fun _ => Iff.rfl

theorem dobby_total :
    Tendsto (fun n => taffetaShare n (ginghamRange n)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y h
    let ε := (1-y)/3
    have e : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
    obtain ⟨k,_,v⟩ := taffeta_balance dobby_stable dobby_true e
    obtain ⟨K,_,a⟩ := taffeta_cover (2^(350*k))
    filter_upwards [v,eventually_gt_atTop 0,(taffeta_small_const ((K:ℝ)+1)).eventually
      (gt_mem_nhds e)] with N l q t
    have f := div_le_div_of_nonneg_right (dobby_census a N N k) (Nat.cast_nonneg (α:=ℝ) N)
    rw [add_div,add_div,div_self (by positivity)] at f
    have o : y+ε+ε < 1 := by unfold ε;linarith
    unfold taffetaShare
    linarith only [o,l.2,t,f]
  intro y h
  filter_upwards [eventually_gt_atTop 0] with N p
  have w := div_le_div_of_nonneg_right (gingham_budget (le_refl N))
    (Nat.cast_nonneg (α:=ℝ) N)
  rw [div_self (by positivity)] at w
  exact w.trans_lt h

end CollatzConjecture.Ceiling.LinearEntranceLimits

namespace CollatzConjecture.Ceiling.LinearEntranceLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw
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


lemma dobby_sparse (s : TaffetaFits K₀ L₁ taffetaInside) : TaffetaSparse K₀ L₁ := by
  refine tendsto_const_nhds.congr' ?_
  unfold TaffetaFits at s
  filter_upwards [s] with i t
  have e : taffetaEsc (K₀ i) (L₁ i) = ∅ := by
    refine eq_empty_of_forall_notMem fun z u => ?_
    obtain ⟨j,l⟩ := mem_filter.mp u
    exact l.not_ge (Nat.le_of_lt_succ (mem_range.mp (t j)))
  simp [e]

lemma dobby_inside (e : HasDensity Escapes c) :
    Tendsto (fun n => taffetaShare n (taffetaInside n)) atTop (𝓝 (crestConstant*(1-c))) := by
  have a : TaffetaFits id taffetaInside taffetaInside := Eventually.of_forall fun _ => le_rfl
  refine taffeta_sufficient taffeta_closed bounded_stable (dobby_bounded e)
    tendsto_id a (dobby_sparse a) ?_
  simp [taffetaSquare,ginghamSum]

lemma dobby_split (N : ℕ) :
    taffetaShare N (ginghamRange N) - taffetaShare N (taffetaInside N) =
      taffetaShare N (taffetaOutside N) := by
  have j : ginghamRange N \ taffetaInside N = taffetaOutside N := by
    ext z
    simp [taffetaOutside,taffetaInside]
  unfold taffetaShare taffetaMass
  rw [← j,← sub_div]
  congr 1
  rw [sub_eq_iff_eq_add,sum_sdiff (taffeta_closed.1 N)]

/-- The measured exit fraction includes the correction from the finite ceiling. -/
theorem dobby_outside (e : HasDensity Escapes c) :
    Tendsto (fun n => taffetaShare n (taffetaOutside n)) atTop
      (𝓝 (1-crestConstant+crestConstant*c)) := by
  rw [show 1-crestConstant+crestConstant*c = 1-crestConstant*(1-c) by ring]
  exact (dobby_total.sub (dobby_inside e)).congr' (Eventually.of_forall dobby_split)

end CollatzConjecture.Ceiling.LinearEntranceLimits

namespace CollatzConjecture.Ceiling.LinearEntranceLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw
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


lemma dobby_amount (p : 8 ≤ H) (N : ℕ) : ginghamBill N H 4 = visits N H 8 := by
  apply (sq_eq_sq₀ (gingham_nonneg ..) (visits_nonneg ..)).mp
  rw [gingham_square,four_exact N p,neg_neg,max_eq_left (sq_nonneg _)]

theorem dobby_four (p : DensityList F) :
    Tendsto (fun n => ginghamBill n n 4 / (n:ℝ)) atTop (𝓝 (crestConstant*F 1)) := by
  rw [← same_density p]
  refine (diagonal_visit p 8).congr' ?_
  filter_upwards [eventually_ge_atTop 8] with n h
  rw [dobby_amount h]

lemma dobby_add (v : Tendsto K₀ atTop atTop) (s : TaffetaSparse K₀ L₁) :
    TaffetaSparse K₀ (fun i => insert 4 (L₁ i)) := by
  unfold TaffetaSparse at *
  refine s.congr' ?_
  filter_upwards [v.eventually (eventually_ge_atTop 4)] with i h
  have t : taffetaEsc (K₀ i) (insert 4 (L₁ i)) = taffetaEsc (K₀ i) (L₁ i) := by
    ext z
    simp only [taffetaEsc,mem_filter,mem_insert]
    exact ⟨fun ⟨a,b⟩ => ⟨a.resolve_left (by omega),b⟩,fun ⟨a,b⟩ => ⟨.inr a,b⟩⟩
  rw [t]

lemma dobby_difference (p : 4 ∉ S) (N : ℕ) :
    taffetaShare N S = taffetaShare N (insert 4 S) - ginghamBill N N 4 / N := by
  rw [taffeta_insert p,add_sub_cancel_left]

lemma dobby_erase (p : DensityList F) (v : Tendsto K₀ atTop atTop)
    (j : ∀ᶠ i in atTop, 4 ∉ L₁ i) :
    Tendsto (fun i => taffetaShare (K₀ i) (L₁ i)) atTop (𝓝 (crestConstant*(c-F 1))) ↔
    Tendsto (fun i => taffetaShare (K₀ i) (insert 4 (L₁ i))) atTop (𝓝 (crestConstant*c)) := by
  have t := (dobby_four p).comp v
  constructor
  · intro l
    have e := t.add l
    rw [mul_sub,add_sub_cancel] at e
    refine e.congr' ?_
    filter_upwards [j] with i h
    exact (taffeta_insert h _).symm
  intro l
  rw [mul_sub]
  refine (l.sub t).congr' ?_
  filter_upwards [j] with i h
  exact (dobby_difference h _).symm

end CollatzConjecture.Ceiling.LinearEntranceLimits

namespace CollatzConjecture.Ceiling.LinearEntranceLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw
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


lemma dobby_transfer (g : TaffetaRule U P) (p : Stable P)
    (u : HasDensity P c) (v : Tendsto K₀ atTop atTop)
    (f : TaffetaFits K₀ L₁ (fun N => (U N).erase 4)) (s : TaffetaSparse K₀ L₁)
    (j : ∀ᶠ N in atTop, 4 ∈ U N) (d : DensityList F) :
    Tendsto (fun i => taffetaShare (K₀ i) (L₁ i)) atTop (𝓝 (crestConstant*(c-F 1))) ↔
      Tendsto (fun i => taffetaSquare (K₀ i) ((U (K₀ i)).erase 4 \ L₁ i)) atTop (𝓝 0) := by
  unfold TaffetaFits at f
  have b : TaffetaFits K₀ (fun i => insert 4 (L₁ i)) U := by
    filter_upwards [f,v.eventually j] with i t w
    exact insert_subset w (t.trans (erase_subset ..))
  have a : ∀ᶠ i in atTop, 4 ∉ L₁ i := by
    filter_upwards [f] with i t h
    exact (mem_erase.mp (t h)).1 rfl
  rw [dobby_erase d v a,taffeta_iff g p u v b (dobby_add v s)]
  apply tendsto_congr' (Eventually.of_forall fun i => ?_)
  have l : U (K₀ i) \ insert 4 (L₁ i) = (U (K₀ i)).erase 4 \ L₁ i := by
    ext z
    simp only [Finset.mem_sdiff,mem_insert,mem_erase]
    tauto
  rw [l]

lemma dobby_inner :
    ginghamInner = fun N => (taffetaInside N).erase 4 := by
  funext N
  ext z
  simp only [ginghamInner,ginghamRows,taffetaInside,ginghamRange,mem_filter,mem_erase,mem_range]
  omega

lemma dobby_outer (p : 4 ≤ N) : ginghamOuter N = taffetaOutside N := by
  ext z
  simp only [ginghamOuter,ginghamRows,taffetaOutside,mem_filter,mem_erase]
  exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨by omega,a⟩,b⟩⟩

end CollatzConjecture.Ceiling.LinearEntranceLimits

namespace CollatzConjecture.Ceiling.LinearEntranceLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw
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


lemma dobby_partition (p : DensityList F) (e : HasDensity Escapes c)
    (q : HasDensity Other β) : 1-c-F 1 = β := by
  have w : HasDensity One (F 1) := calm_density (target_calm 1) (p 1)
  have f := (dobby_bounded e).2.2.sub w.2.2
  refine tendsto_nhds_unique (f.congr' ?_) q.2.2
  refine Eventually.of_forall fun n => ?_
  have h : (range n).filter One ⊆ (range n).filter Bounded := by
    intro x g
    obtain ⟨j,l⟩ := mem_filter.mp g
    refine mem_filter.mpr ⟨j,(ancestor_bounded (z:=1) l).mpr ?_⟩
    exact Cyclic.bounded ⟨3,by decide,by decide⟩
  have a : (range n).filter Other = (range n).filter Bounded \ (range n).filter One := by
    ext x
    simp only [mem_filter,Other,Finset.mem_sdiff]
    tauto
  dsimp only
  rw [← sub_div,a,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

theorem dobby_escape (u : HasDensity Escapes c) (v : Tendsto K₀ atTop atTop)
    (f : TaffetaFits K₀ L₁ ginghamOuter) (s : TaffetaSparse K₀ L₁) :
    Tendsto (fun i => taffetaShare (K₀ i) (L₁ i)) atTop (𝓝 (crestConstant*c)) ↔
      Tendsto (fun i => taffetaSquare (K₀ i) (ginghamOuter (K₀ i) \ L₁ i)) atTop (𝓝 0) := by
  have j := v.eventually (eventually_ge_atTop 4)
  have a : TaffetaFits K₀ L₁ taffetaOutside := by
    unfold TaffetaFits at *
    filter_upwards [f,j] with i t h
    rwa [← dobby_outer h]
  rw [taffeta_iff taffeta_open open_stable u v a s]
  apply tendsto_congr'
  filter_upwards [j] with i h
  rw [dobby_outer h]

theorem dobby_foreign (q : HasDensity Other β) (v : Tendsto K₀ atTop atTop)
    (f : TaffetaFits K₀ L₁ ginghamInner) :
    Tendsto (fun i => taffetaShare (K₀ i) (L₁ i)) atTop (𝓝 (crestConstant*β)) ↔
      Tendsto (fun i => taffetaSquare (K₀ i) (ginghamInner (K₀ i) \ L₁ i)) atTop (𝓝 0) := by
  obtain ⟨F,p⟩ := density_list
  obtain ⟨c,e,_⟩ := escape_density
  rw [← dobby_partition p e q,dobby_inner]
  rw [dobby_inner] at f
  have a : TaffetaFits K₀ L₁ taffetaInside := by
    unfold TaffetaFits at *
    filter_upwards [f] with i t
    exact t.trans (erase_subset ..)
  refine dobby_transfer taffeta_closed bounded_stable (dobby_bounded e) v f (dobby_sparse a) ?_ p
  filter_upwards [eventually_ge_atTop 4] with N h
  exact mem_range.mpr (by omega)

theorem dobby_all (d : DensityList F) (v : Tendsto K₀ atTop atTop)
    (f : TaffetaFits K₀ L₁ ginghamRows) (s : TaffetaSparse K₀ L₁) :
    Tendsto (fun i => taffetaShare (K₀ i) (L₁ i)) atTop (𝓝 (crestConstant*(1-F 1))) ↔
      Tendsto (fun i => taffetaSquare (K₀ i) (ginghamRows (K₀ i) \ L₁ i)) atTop (𝓝 0) := by
  refine dobby_transfer taffeta_full dobby_stable dobby_true v f s ?_ d
  filter_upwards [eventually_ge_atTop 4] with N h
  simp only [ginghamRange,mem_range]
  omega

end CollatzConjecture.Ceiling.LinearEntranceLimits

namespace CollatzConjecture.Ceiling.LinearEntranceLimits
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw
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


lemma dobby_subtract (N : ℕ) (u : A ⊆ S) :
    taffetaShare N S - taffetaShare N A = taffetaShare N (S \ A) := by
  unfold taffetaShare taffetaMass
  rw [← sub_div]
  congr 1
  rw [sub_eq_iff_eq_add,sum_sdiff u]

/-- Every sparse selection capturing the exterior squares misses
    exactly the same amount of linear exit mass in the limit. -/
theorem dobby_correction (v : Tendsto K₀ atTop atTop)
    (f : TaffetaFits K₀ L₁ ginghamOuter) (s : TaffetaSparse K₀ L₁) :
    Tendsto (fun i => taffetaShare (K₀ i) (ginghamOuter (K₀ i) \ L₁ i)) atTop
      (𝓝 (1-crestConstant)) ↔
    Tendsto (fun i => taffetaSquare (K₀ i) (ginghamOuter (K₀ i) \ L₁ i)) atTop (𝓝 0) := by
  obtain ⟨c,e,_⟩ := escape_density
  rw [← dobby_escape e v f s]
  have w : Tendsto (fun i => taffetaShare (K₀ i) (ginghamOuter (K₀ i))) atTop
      (𝓝 (1-crestConstant+crestConstant*c)) := by
    refine ((dobby_outside e).comp v).congr' ?_
    filter_upwards [v.eventually (eventually_ge_atTop 4)] with i h
    rw [dobby_outer h]
    rfl
  unfold TaffetaFits at f
  constructor
  · intro l
    have t := w.sub l
    rw [add_sub_cancel_left] at t
    refine t.congr' ?_
    filter_upwards [f] with i h
    rw [← dobby_subtract _ h,sub_sub_cancel]
  intro l
  have t := w.sub l
  rw [add_sub_cancel_right] at t
  refine t.congr' ?_
  filter_upwards [f] with i h
  exact dobby_subtract _ h

end CollatzConjecture.Ceiling.LinearEntranceLimits
