import Collatz.Community.Ledger.LinearEntranceBalance
import Collatz.Community.Ledger.ShortcutImageBound
import Collatz.Community.Ledger.OddEndpointTest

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
# Three integer counts on one sparse list test both official steps

Third part of n-16ba4bef50. Take N = 4^r. Prepare a list of odd
sources 1 < x <= N in the unrestricted shortcut image after 2r steps
of the whole interval [1,N]. The list has size o(N).

Use the ordinary graph on [1,N], stopping at an exit or repetition.
Let c_y be the distinct visit count, zero outside the interval.

* gabardine_criterion. Both open steps hold iff for every positive
  epsilon there are arbitrarily large r such that on this list
  c_x + c_{6x+2} <= c_{3x+1} + epsilon N.
* gabardine_no_escape. Restrict to 3x+1 > N. The inequality reduces
  to c_x <= epsilon N and tests NoDivergentOrbit.
* gabardine_no_foreign. Restrict to 3x+1 <= N. This tests
  NoNontrivialCycle. The two cofinal sequences can differ.
* gabardine_loss. The omitted sum of squares divided by N^2 is
  at most (3/2)(3/4)^r even with arbitrary row restrictions.
* gabardine_escape, gabardine_foreign and gabardine_weighted.
  The two retained sums recover the two limiting probabilities
  with factor crestConstant^2. The weighted sum recovers the
  full obstruction with the same factor.

Uses LinearEntranceBalance, ShortcutImageBound and OddEndpointTest.
Proving the required upper for this particular list is open.
-/

namespace CollatzConjecture.Ceiling.SparseEntranceCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance ShortcutImageBound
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

def gabardineN (r : ℕ) := 2^(2*r)

lemma gabardine_pow (r : ℕ) : gabardineN r = 4^r := by
  rw [gabardineN,pow_mul]
  norm_num

lemma gabardine_pos (r : ℕ) : 0 < (gabardineN r:ℝ) := by
  rw [gabardine_pow]
  positivity

lemma gabardine_grow : Tendsto gabardineN atTop atTop := by
  simp only [show gabardineN = (fun r => 4^r) from funext gabardine_pow]
  exact tendsto_pow_atTop_atTop_of_one_lt (by decide)

/-- List of candidate odd sources, chosen without knowing any counts. -/
noncomputable def gabardineList (r : ℕ) :=
  (flannelImage (2*r)).filter (fun x => Odd x ∧ 1 < x ∧ x ≤ gabardineN r)

lemma gabardine_row (a : x ∈ gabardineList r) :
    Odd x ∧ 1 < x ∧ x ≤ gabardineN r ∧ x % 3 ≠ 0 ∧ 3*x+1 ∈ ginghamRows (gabardineN r) := by
  obtain ⟨p,o,b,h⟩ := mem_filter.mp a
  exact ⟨o,b,h,flannel_unit p,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩⟩

theorem gabardine_sparse :
    Tendsto (fun r => ((gabardineList r).card:ℝ) / gabardineN r) atTop (𝓝 0) := by
  have t : Tendsto (fun r : ℕ => 2*r) atTop atTop :=
    tendsto_atTop_mono (fun r => show r ≤ 2*r by omega) tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (flannel_sparse.comp t) (fun r => by dsimp;positivity) ?_
  intro r
  simp only [Function.comp_apply,gabardineN,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

noncomputable def gabardineKeep (r : ℕ) (S : Finset ℕ) :=
  ((gabardineList r).image (fun x => 3*x+1)).filter (· ∈ S)

lemma gabardine_sub (r : ℕ) (S : Finset ℕ) : gabardineKeep r S ⊆ S :=
  fun _ a => (mem_filter.mp a).2

lemma gabardine_in (p : x ∈ gabardineList r) (h : 3*x+1 ∈ S) :
    3*x+1 ∈ gabardineKeep r S :=
  mem_filter.mpr ⟨mem_image.mpr ⟨x,p,rfl⟩,h⟩

/-- Linear formula with three ordinary visit counts, at the same sample and ceiling. -/
noncomputable def gabardineL (r x : ℕ) : ℝ :=
  let v := visits (gabardineN r) (gabardineN r)
  max (v x + v (2*(3*x+1)) - v (3*x+1)) 0

lemma gabardine_source (p : x ∈ gabardineList r) :
    ginghamBill (gabardineN r) (gabardineN r) (3*x+1) = gabardineL r x :=
  gingham_linear _ _ (gabardine_row p).1

noncomputable def gabardineScore (r : ℕ) (S : Finset ℕ) :=
  ginghamSum (gabardineN r) (gabardineN r) (gabardineKeep r S) / (gabardineN r:ℝ)^2

theorem gabardine_formula (r : ℕ) (S : Finset ℕ) :
    gabardineScore r S =
      (∑ x ∈ gabardineList r with 3*x+1 ∈ S, gabardineL r x ^ 2) / (gabardineN r:ℝ)^2 := by
  rw [gabardineScore,ginghamSum,gabardineKeep,filter_image,sum_image]
  · congr 1
    exact sum_congr rfl fun x p => congrArg (· ^ 2) (gabardine_source (mem_filter.mp p).1)
  exact fun a _ b _ e => by omega

end CollatzConjecture.Ceiling.SparseEntranceCriterion

namespace CollatzConjecture.Ceiling.SparseEntranceCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance ShortcutImageBound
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

lemma gabardine_discard (p : z ∈ ginghamRows (gabardineN r)) (t : z ∈ S)
    (g : z ∉ gabardineKeep r S) :
    ginghamBill (gabardineN r) (gabardineN r) z ≤ (3/2:ℝ) * 3^r := by
  by_cases q : 0 < ginghamBill (gabardineN r) (gabardineN r) z
  case neg => exact (le_of_not_gt q).trans (by positivity)
  obtain ⟨x,o,b,h,rfl⟩ := gingham_source p q
  have d : x ∉ flannelImage (2*r) := fun v =>
    g (gabardine_in (mem_filter.mpr ⟨v,o,b,h⟩) t)
  refine (gingham_cap _ _ o).trans ?_
  unfold gabardineN
  linarith only [flannel_discard o d]

lemma gabardine_subrange (s : S ⊆ ginghamRows H) : S ⊆ ginghamRange H :=
  s.trans (erase_subset ..)

theorem gabardine_loss (s : S ⊆ ginghamRows (gabardineN r)) :
    let N := gabardineN r
    0 ≤ ginghamSum N N S / (N:ℝ)^2 - gabardineScore r S ∧
    ginghamSum N N S / (N:ℝ)^2 - gabardineScore r S ≤ (3/2:ℝ) * (3/4:ℝ)^r := by
  have a := gingham_loss (N:=gabardineN r) le_rfl (gabardine_subrange s) (gabardine_sub r S)
    (by positivity : 0 ≤ (3/2:ℝ)*3^r) (fun z hz => gabardine_discard (s hz) hz)
  dsimp only [gabardineScore]
  rw [← sub_div]
  refine ⟨div_nonneg a.1 (sq_nonneg _),?_⟩
  refine (div_le_div_of_nonneg_right a.2 (sq_nonneg _)).trans_eq ?_
  rw [gabardine_pow,Nat.cast_pow,Nat.cast_ofNat,div_pow]
  field_simp

lemma gabardine_transfer {U : ℕ → Finset ℕ}
    (s : ∀ N, U N ⊆ ginghamRows N)
    (t : Tendsto (fun N => ginghamSum N N (U N) / (N:ℝ)^2) atTop (𝓝 C)) :
    Tendsto (fun r => gabardineScore r (U (gabardineN r))) atTop (𝓝 C) := by
  have a := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul (3/2)
  rw [mul_zero] at a
  have b := t.comp gabardine_grow
  have l := b.sub a
  rw [sub_zero] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l b
    (fun r => sub_le_comm.mp (gabardine_loss (r:=r) (s _)).2)
    (fun r => sub_nonneg.mp (gabardine_loss (r:=r) (s _)).1)

end CollatzConjecture.Ceiling.SparseEntranceCriterion

namespace CollatzConjecture.Ceiling.SparseEntranceCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance ShortcutImageBound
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}

variable {U : ℕ → Finset ℕ}

/-- Every retained label with target in S satisfies the stated linear cap. -/
def GabardineCap (r : ℕ) (S : Finset ℕ) (ε : ℝ) :=
  ∀ x ∈ gabardineList r, 3*x+1 ∈ S → gabardineL r x ≤ ε * gabardineN r

def GabardineSmall (U : ℕ → Finset ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ r ≥ R, GabardineCap r (U (gabardineN r)) ε

lemma gabardine_nonneg (r : ℕ) (S : Finset ℕ) : 0 ≤ gabardineScore r S :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

lemma gabardine_below (e : 0 < ε) (t : gabardineScore r S ≤ ε^2) :
    GabardineCap r S ε := by
  intro x p h
  have a := gabardine_pos r
  have b := gingham_member (gabardineN r) (gabardineN r) (gabardine_in p h)
  rw [gabardine_source p] at b
  rw [gabardineScore,div_le_iff₀ (pow_pos a 2),← mul_pow] at t
  exact le_of_sq_le_sq (b.trans t) (mul_nonneg e.le a.le)

lemma gabardine_above (s : S ⊆ ginghamRows (gabardineN r))
    (e : 0 < ε) (t : GabardineCap r S ε) : gabardineScore r S ≤ ε := by
  have a := gabardine_pos r
  rw [gabardineScore,div_le_iff₀ (pow_pos a 2),sq,← mul_assoc]
  refine gingham_charge le_rfl ((gabardine_sub r S).trans (gabardine_subrange s))
    (mul_nonneg e.le a.le) ?_
  intro z hz
  obtain ⟨p,h⟩ := mem_filter.mp hz
  obtain ⟨x,q,rfl⟩ := mem_image.mp p
  rw [gabardine_source q]
  exact t x q h

lemma gabardine_small (s : ∀ N, U N ⊆ ginghamRows N)
    (t : Tendsto (fun r => gabardineScore r (U (gabardineN r))) atTop (𝓝 C)) :
    GabardineSmall U ↔ C = 0 := by
  constructor
  · intro p
    have a : 0 ≤ C := le_of_tendsto_of_tendsto tendsto_const_nhds t
      (Eventually.of_forall fun _ => gabardine_nonneg ..)
    by_contra v
    have b := lt_of_le_of_ne a (Ne.symm v)
    obtain ⟨R,q⟩ := eventually_atTop.mp (t.eventually (lt_mem_nhds (half_lt_self b)))
    obtain ⟨r,h,e⟩ := p _ (half_pos b) R
    exact (q _ h).not_ge (gabardine_above (s _) (half_pos b) e)
  intro w ε e R
  rw [w] at t
  obtain ⟨r,h,u⟩ := ((eventually_ge_atTop R).and
    (t.eventually (gt_mem_nhds (pow_pos e 2)))).exists
  exact ⟨r,h,gabardine_below e u.le⟩

end CollatzConjecture.Ceiling.SparseEntranceCriterion

namespace CollatzConjecture.Ceiling.SparseEntranceCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance ShortcutImageBound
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}

variable {U : ℕ → Finset ℕ}

theorem gabardine_escape (g : CommonLaw μ) :
    Tendsto (fun r => gabardineScore r (ginghamOuter (gabardineN r))) atTop
      (𝓝 (crestConstant^2 * μ Set.Infinite)) :=
  gabardine_transfer (U:=ginghamOuter) (fun _ => filter_subset ..) (gingham_escape g)

theorem gabardine_foreign (g : CommonLaw μ) :
    Tendsto (fun r => gabardineScore r (ginghamInner (gabardineN r))) atTop
      (𝓝 (crestConstant^2 * μ OtherFork)) :=
  gabardine_transfer (U:=ginghamInner) (fun _ => filter_subset ..) (gingham_foreign g)

theorem gabardine_all (g : CommonLaw μ) :
    Tendsto (fun r => gabardineScore r (ginghamRows (gabardineN r))) atTop
      (𝓝 (crestConstant^2 * (μ Set.Infinite + μ OtherFork))) :=
  gabardine_transfer (U:=ginghamRows) (fun _ => Subset.refl _) (gingham_limit g)

theorem gabardine_weighted (g : CommonLaw μ) :
    Tendsto (fun r => gabardineScore r (ginghamOuter (gabardineN r)) +
      2 * gabardineScore r (ginghamInner (gabardineN r))) atTop
      (𝓝 (crestConstant^2 * obstruction μ)) := by
  have t := (gabardine_escape g).add ((gabardine_foreign g).const_mul 2)
  rw [show crestConstant^2 * μ Set.Infinite + 2 * (crestConstant^2 * μ OtherFork) =
      crestConstant^2 * obstruction μ by unfold obstruction;ring] at t
  exact t

lemma gabardine_test (s : ∀ N, U N ⊆ ginghamRows N)
    (t : Tendsto (fun r => gabardineScore r (U (gabardineN r))) atTop
       (𝓝 (crestConstant^2 * C))) : GabardineSmall U ↔ C = 0 := by
  rw [gabardine_small s t,mul_eq_zero,or_iff_right (pow_ne_zero _ fell_pos.ne')]

theorem gabardine_open_iff : GabardineSmall ginghamOuter ↔ NoDivergentOrbit := by
  obtain ⟨μ,g⟩ := common_law
  rw [gabardine_test (U:=ginghamOuter) (fun _ => filter_subset ..) (gabardine_escape g)]
  exact g.infinite_zero

theorem gabardine_closed_iff : GabardineSmall ginghamInner ↔ NoNontrivialCycle := by
  obtain ⟨μ,g⟩ := common_law
  rw [gabardine_test (U:=ginghamInner) (fun _ => filter_subset ..) (gabardine_foreign g)]
  exact ⟨fun h => by by_contra q;exact (felt_bad g q).ne' h, felt_no_other g⟩

theorem gabardine_both_iff :
    GabardineSmall ginghamRows ↔ NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨μ,g⟩ := common_law
  rw [gabardine_test (U:=ginghamRows) (fun _ => Subset.refl _) (gabardine_all g)]
  constructor
  · intro h
    have a := event_nonneg g Set.Infinite
    have b := event_nonneg g OtherFork
    exact ⟨by by_contra q;linarith only [felt_bad g q,h,a],g.infinite_zero.mp (by linarith)⟩
  rintro ⟨p,q⟩
  rw [g.infinite_zero.mpr q,felt_no_other g p,add_zero]

end CollatzConjecture.Ceiling.SparseEntranceCriterion

namespace CollatzConjecture.Ceiling.SparseEntranceCriterion
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower DiagonalVisibility AllComponentSquares OddEndpointTest LinearEntranceBalance ShortcutImageBound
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

lemma gabardine_linear (r x : ℕ) (e : 0 < ε) :
    let N := gabardineN r
    gabardineL r x ≤ ε * N ↔
      visits N N x + visits N N (6*x+2) ≤ visits N N (3*x+1) + ε * N := by
  have t := mul_nonneg e.le (gabardine_pos r).le
  dsimp only [gabardineL]
  rw [max_le_iff,and_iff_left t,sub_le_iff_le_add,add_comm (ε * _),
    show 2*(3*x+1) = 6*x+2 by omega]

lemma gabardine_exit (h : gabardineN r < 3*x+1) :
    gabardineL r x = visits (gabardineN r) (gabardineN r) x := by
  dsimp only [gabardineL]
  rw [gingham_out _ (show gabardineN r < 2*(3*x+1) by omega),
    gingham_out _ h,add_zero,sub_zero,max_eq_left (visits_nonneg ..)]

theorem gabardine_no_escape :
    NoDivergentOrbit ↔ ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ r ≥ R,
      let N := gabardineN r
      ∀ x ∈ gabardineList r, N < 3*x+1 → visits N N x ≤ ε * N := by
  rw [← gabardine_open_iff]
  constructor
  · intro p ε e R
    obtain ⟨r,h,a⟩ := p _ e R
    refine ⟨r,h,fun x b c => ?_⟩
    rw [← gabardine_exit c]
    exact a x b (mem_filter.mpr ⟨(gabardine_row b).2.2.2.2,c⟩)
  intro p ε e R
  obtain ⟨r,h,a⟩ := p _ e R
  refine ⟨r,h,fun x b c => ?_⟩
  have t := (mem_filter.mp c).2
  rw [gabardine_exit t]
  exact a x b t

theorem gabardine_no_foreign :
    NoNontrivialCycle ↔ ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ r ≥ R,
      let N := gabardineN r
      ∀ x ∈ gabardineList r, 3*x+1 ≤ N →
        visits N N x + visits N N (6*x+2) ≤ visits N N (3*x+1) + ε * N := by
  rw [← gabardine_closed_iff]
  constructor
  · intro p ε e R
    obtain ⟨r,h,a⟩ := p _ e R
    exact ⟨r,h,fun x b c => (gabardine_linear r x e).mp
      (a x b (mem_filter.mpr ⟨(gabardine_row b).2.2.2.2,c⟩))⟩
  intro p ε e R
  obtain ⟨r,h,a⟩ := p _ e R
  exact ⟨r,h,fun x b c => (gabardine_linear r x e).mpr (a x b (mem_filter.mp c).2)⟩

theorem gabardine_criterion :
    NoNontrivialCycle ∧ NoDivergentOrbit ↔
      ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ r ≥ R,
        let N := gabardineN r
        ∀ x ∈ gabardineList r,
          visits N N x + visits N N (6*x+2) ≤ visits N N (3*x+1) + ε * N := by
  rw [← gabardine_both_iff]
  constructor
  · intro p ε e R
    obtain ⟨r,h,a⟩ := p _ e R
    exact ⟨r,h,fun x b => (gabardine_linear r x e).mp (a x b (gabardine_row b).2.2.2.2)⟩
  intro p ε e R
  obtain ⟨r,h,a⟩ := p _ e R
  exact ⟨r,h,fun x b _ => (gabardine_linear r x e).mpr (a x b)⟩

end CollatzConjecture.Ceiling.SparseEntranceCriterion
