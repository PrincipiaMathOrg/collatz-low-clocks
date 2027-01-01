import Collatz.Community.Ledger.MovingArrowThreshold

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
# Most starts pass a short list of nonperiodic states

H_j = 2^(20*j). For all large j there is one list of at most
2^(19*j) nonperiodic targets. For every N >= H_j the fraction
of 1,...,N avoiding the entire list is at most B/2^j.

* vale_cycles bounds the number of periodic states below H_j
  by following orbits of the rare parity blocks backwards on
  their cycles. No restriction on a period or on the largest site.
* vale_cover lists nonperiodic witnesses for every nonperiodic
  start below H_j. The witnesses can be higher than H_j.
  For an early cycle entry use the last nonperiodic parent.
* vale_access lifts the low count to all larger samples using
  the prefix result crag_thin. See vale_list for the conclusion.

Uses the community shortcut counts, trit estimates and ordinary
arrow clock. No assumption on which cycles or escaping paths exist.
-/

namespace CollatzConjecture.Ceiling.SparseNonperiodicCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SquareRootClock ShortcutSparsity ComponentContrast PrefixLandingLaw CertifiedTargetMargin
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

/-- One complete block. Outside the exceptional parity list, every
input below H_(j+1) falls below H_j in at most 40*(j+1) ordinary steps. -/
lemma vale_drop (u : x < cragH (j+1)) (h : ¬JasperRare (j+1) x) :
    ∃ d ≤ 40*(j+1), collatzStep^[d] x < cragH j := by
  let t := 20*(j+1)
  let r := shortcutOddCount t x
  have g : 3^r*3^14 ≤ cragH (j+1) := by
    rw [← pow_add]
    exact jasper_pow h
  have v := (shortcut_affine_bounds x t).2
  rw [odds_count] at v
  have w : T^[t] x < cragH j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=cragH (j+1))
    have z := crag_pos j
    calc
      _ ≤ 3^r*(x+cragH (j+1)) := v
      _ < 3^r*(3^14*cragH j) := by
        apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
        rw [crag_step] at u ⊢
        norm_num
        omega
      _ = 3^r*3^14*cragH j := (mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ g
  have e := actual_time x t
  rw [odds_count] at e
  have a : t+r < 33*(j+1) := beryl_time h le_rfl
  exact ⟨t+r,by omega,by rw [e];exact w⟩

def valeRare (j : ℕ) :=
  (range (cragH j)).filter (fun x => 429*j < 34*(shortcutOddCount (20*j) x+14))

lemma vale_small (j : ℕ) : (valeRare j).card ≤ 1700*524272^j :=
  rare_twenty (filter_subset ..) fun _ v => (mem_filter.mp v).2

end CollatzConjecture.Ceiling.SparseNonperiodicCover

namespace CollatzConjecture.Ceiling.SparseNonperiodicCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SquareRootClock ShortcutSparsity ComponentContrast PrefixLandingLaw CertifiedTargetMargin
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

def valeSeeds : ℕ → Finset ℕ
  | 0 => {0}
  | j+1 => valeSeeds j ∪ valeRare (j+1)

lemma vale_seeds (j : ℕ) : (valeSeeds j).card ≤ 1701*524272^j := by
  induction j with
  | zero => simp [valeSeeds]
  | succ j ih =>
    rw [valeSeeds]
    refine (card_union_le ..).trans ?_
    have u := vale_small (j+1)
    rw [pow_succ] at u ⊢
    omega

lemma vale_return (g : Cyclic x) (t : ℕ) : reachesTarget x (collatzStep^[t] x) := by
  obtain ⟨p,h,q⟩ := g
  have v : Function.IsPeriodicPt collatzStep p x := q
  have l : t ≤ p*(t+1) := by
    have := Nat.mul_le_mul_right (t+1) h
    omega
  refine ⟨p*(t+1)-t,?_⟩
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel l]
  exact (v.mul_const (t+1)).eq

lemma vale_seed (g : Cyclic x) (l : x < cragH j) :
    CragRows (valeSeeds j) x := by
  induction j generalizing x with
  | zero =>
    have : x = 0 := by simp [cragH] at l;omega
    subst x
    exact ⟨0,mem_singleton_self _,0,rfl⟩
  | succ j ih =>
    rw [valeSeeds]
    by_cases h : JasperRare (j+1) x
    · exact ⟨x,mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr l,h⟩),0,rfl⟩
    obtain ⟨d,_,u⟩ := vale_drop l h
    obtain ⟨y,a,b⟩ := ih (g.forward ⟨d,rfl⟩) u
    exact ⟨y,mem_union_left _ a,follows b (vale_return g d)⟩

end CollatzConjecture.Ceiling.SparseNonperiodicCover

namespace CollatzConjecture.Ceiling.SparseNonperiodicCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SquareRootClock ShortcutSparsity ComponentContrast PrefixLandingLaw CertifiedTargetMargin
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

noncomputable def valeCycles (j : ℕ) := (range (cragH j)).filter Cyclic

/-- Count all periodic sites at once, with no bound on their periods
or on the heights of the missing portions of their cycles. -/
theorem vale_cycles (j : ℕ) :
    (valeCycles j).card ≤ 3443*(j+1)^2*524272^(j+1) := by
  let S := population (CragRows (valeSeeds j)) (cragH (j+1)-1)
  have f : (valeSeeds j).card ≤ 524272^(j+1) := by
    refine (vale_seeds j).trans ?_
    rw [pow_succ',mul_le_mul_iff_left₀ (by positivity)]
    norm_num
  have q : S.card ≤ 3442*(j+1)^2*524272^(j+1) := crag_orbit (by omega) f
  have g : valeCycles j ⊆ insert 0 S := by
    intro x h
    obtain ⟨r,p⟩ := mem_filter.mp h
    have d := mem_range.mp r
    by_cases v : x=0
    · exact mem_insert.mpr (Or.inl v)
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,?_⟩,vale_seed p d⟩)
    rw [crag_step]
    omega
  have z : 1 ≤ (j+1)^2*524272^(j+1) := Nat.succ_le_of_lt (by positivity)
  exact ((card_le_card g).trans (card_insert_le ..)).trans (by linarith only [q,z])

lemma vale_cyc (p : x ∈ valeCycles j) : Cyclic x := (mem_filter.mp p).2

lemma vale_cyclic (h : x < cragH j) (p : Cyclic x) : x ∈ valeCycles j :=
  mem_filter.mpr ⟨mem_range.mpr h,p⟩

end CollatzConjecture.Ceiling.SparseNonperiodicCover

namespace CollatzConjecture.Ceiling.SparseNonperiodicCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SquareRootClock ShortcutSparsity ComponentContrast PrefixLandingLaw CertifiedTargetMargin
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma vale_unique (p : Cyclic x) (q : Cyclic y)
    (e : collatzStep^[t] x = collatzStep^[t] y) : x = y := by
  induction t with
  | zero => exact e
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at e
    exact ih ((p.forward ⟨t,rfl⟩).injective (q.forward ⟨t,rfl⟩) e)

noncomputable def valeBack (z t : ℕ) :=
  if h : ∃ a : ℕ, Cyclic a ∧ collatzStep^[t] a = z then Classical.choose h else 0

lemma vale_back (p : Cyclic a) (e : collatzStep^[t] a = z) : valeBack z t = a := by
  have h : ∃ a : ℕ, Cyclic a ∧ collatzStep^[t] a = z := ⟨_,p,e⟩
  rw [valeBack,dite_eq_left h]
  obtain ⟨g,r⟩ := Classical.choose_spec h
  exact vale_unique g p (r.trans e.symm)

def valeParents (a : ℕ) : Finset ℕ := {2*a,(a-1)/3}

lemma vale_parent (a : ℕ) : a ∈ valeParents (collatzStep a) := by
  simp only [valeParents,mem_insert,mem_singleton,collatzStep]
  split <;> simp only [Nat.even_iff] at * <;> omega

noncomputable def valeDoors (j : ℕ) :=
  (((valeCycles j) ×ˢ range (40*(j+1))).biUnion fun p =>
    valeParents (valeBack p.1 p.2)).filter (fun a => ¬Cyclic a)

lemma vale_doors (j : ℕ) :
    (valeDoors j).card ≤ 2*(valeCycles j).card*(40*(j+1)) := by
  refine (card_filter_le ..).trans ((card_biUnion_le ..).trans ?_)
  refine (sum_le_sum (g:=fun _ => 2) (fun u _ => ?_)).trans ?_
  · unfold valeParents
    exact (card_insert_le ..).trans (by simp)
  simp only [sum_const,smul_eq_mul,card_product,card_range]
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.SparseNonperiodicCover

namespace CollatzConjecture.Ceiling.SparseNonperiodicCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SquareRootClock ShortcutSparsity ComponentContrast PrefixLandingLaw CertifiedTargetMargin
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma vale_gate (p : ¬Cyclic x) (q : z ∈ valeCycles j)
    (l : t ≤ 40*(j+1)) (e : collatzStep^[t] x = z) :
    ∃ a ∈ valeDoors j, reachesTarget a x := by
  induction t generalizing x with
  | zero =>
    change x=z at e
    exact (p (e.symm ▸ vale_cyc q)).elim
  | succ t ih =>
    rw [Function.iterate_succ_apply] at e
    by_cases h : Cyclic (collatzStep x)
    · refine ⟨x,mem_filter.mpr ⟨?_,p⟩,0,rfl⟩
      have m : (z,t) ∈ valeCycles j ×ˢ range (40*(j+1)) :=
        mem_product.mpr ⟨q,mem_range.mpr (show t < 40*(j+1) by omega)⟩
      refine mem_biUnion.mpr ⟨(z,t),m,?_⟩
      change x ∈ valeParents (valeBack z t)
      rw [vale_back h e]
      exact vale_parent x
    obtain ⟨a,u,r⟩ := ih h (by omega) e
    exact ⟨a,u,follows ⟨1,rfl⟩ r⟩

noncomputable def valeCover : ℕ → Finset ℕ
  | 0 => ∅
  | j+1 => valeCover j ∪ (valeRare (j+1)).filter (fun a => ¬Cyclic a) ∪ valeDoors j

lemma vale_clean (t : a ∈ valeCover j) : ¬Cyclic a := by
  induction j with
  | zero => simp [valeCover] at t
  | succ j ih =>
    rw [valeCover] at t
    rcases mem_union.mp t with p|p
    · rcases mem_union.mp p with q|q
      · exact ih q
      exact (mem_filter.mp q).2
    exact (mem_filter.mp p).2

theorem vale_cover (p : ¬Cyclic x) (u : x < cragH j) :
    ∃ a ∈ valeCover j, reachesTarget a x := by
  induction j generalizing x with
  | zero =>
    have : x = 0 := by simp [cragH] at u;omega
    subst x
    exact (p ⟨1,by decide,by decide⟩).elim
  | succ j ih =>
    rw [valeCover]
    by_cases h : JasperRare (j+1) x
    · have a : x ∈ valeRare (j+1) := mem_filter.mpr ⟨mem_range.mpr u,h⟩
      exact ⟨x,mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨a,p⟩)),0,rfl⟩
    obtain ⟨d,l,v⟩ := vale_drop u h
    by_cases q : Cyclic (collatzStep^[d] x)
    · obtain ⟨a,w,r⟩ := vale_gate p (vale_cyclic v q) l rfl
      exact ⟨a,mem_union_right _ w,r⟩
    obtain ⟨a,w,r⟩ := ih q v
    exact ⟨a,mem_union_left _ (mem_union_left _ w),follows ⟨d,rfl⟩ r⟩

end CollatzConjecture.Ceiling.SparseNonperiodicCover

namespace CollatzConjecture.Ceiling.SparseNonperiodicCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SquareRootClock ShortcutSparsity ComponentContrast PrefixLandingLaw CertifiedTargetMargin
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma vale_width (j : ℕ) :
    (valeDoors j).card ≤ 275440*(j+1)^3*524272^(j+1) := by
  refine (vale_doors j).trans ?_
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (vale_cycles j)))
    (le_of_eq (by ring))

/-- The selected vertices may be high. Their number depends only
on the cutoff through which visits must be covered. -/
theorem vale_size (j : ℕ) :
    (valeCover j).card ≤ 300000*j^3*524272^j := by
  induction j with
  | zero => simp [valeCover]
  | succ j ih =>
    rw [valeCover]
    refine (card_union_le ..).trans ?_
    have c : ((valeRare (j+1)).filter (fun a => ¬Cyclic a)).card ≤ 1700*524272^(j+1) :=
      (card_filter_le ..).trans (vale_small (j+1))
    have v := Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add ih c))
      (vale_width j)
    refine le_trans v ?_
    have u := Nat.mul_le_mul_right (524272^j) (Nat.pow_le_pow_left (show j ≤ j+1 by omega) 3)
    have z := Nat.mul_le_mul_right (524272^j)
      (show 1 ≤ (j+1)^3 from Nat.succ_le_of_lt (by positivity))
    rw [pow_succ 524272]
    linarith only [u,z,Nat.zero_le (524272^j)]

theorem vale_rank :
    ∀ᶠ j : ℕ in atTop, ((valeCover j).card:ℝ) ≤ (2:ℝ)^(19*j) := by
  have v := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (by norm_num : (0:ℝ) ≤ 524272/524288)
    (by norm_num : (524272:ℝ)/524288 < 1)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/300000 by norm_num))
  filter_upwards [v] with j u
  change (j:ℝ)^3*(524272/524288)^j < 1/300000 at u
  rw [div_pow,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)] at u
  have g : ((valeCover j).card:ℝ) ≤ 300000*(j:ℝ)^3*524272^j :=
    by exact_mod_cast vale_size j
  rw [pow_mul]
  norm_num
  linarith only [g,u]

end CollatzConjecture.Ceiling.SparseNonperiodicCover

namespace CollatzConjecture.Ceiling.SparseNonperiodicCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SquareRootClock ShortcutSparsity ComponentContrast PrefixLandingLaw CertifiedTargetMargin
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

def ValeLow (j x : ℕ) := ∃ y < cragH j, ¬Cyclic y ∧ reachesTarget y x

lemma vale_next (g : cragH j ≤ x) : ValeLow j (collatzStep x) ↔ ValeLow j x := by
  constructor
  · rintro ⟨y,h,p,r⟩
    exact ⟨_,h,p,follows ⟨1,rfl⟩ r⟩
  rintro ⟨y,h,p,i,r⟩
  rcases i with _|i
  · change x=y at r
    omega
  exact ⟨_,h,p,i,r⟩

lemma vale_shift (g : cragH j ≤ x) : ValeLow j (T x) ↔ ValeLow j x := by
  have v := vale_next g
  rw [collatzStep] at v
  rw [T]
  split
  · rename_i h
    rwa [ite_eq_left h] at v
  rename_i h
  rw [ite_eq_right h] at v
  have u := vale_next (by omega : cragH j ≤ 3*x+1)
  rw [collatzStep,ite_eq_left (show Even (3*x+1) by
    simp only [Nat.even_iff] at h ⊢
    omega)] at u
  exact u.trans v

lemma vale_eligible (p : ValeLow j x) :
    ∃ a ∈ valeCover j, reachesTarget a x := by
  obtain ⟨y,h,v,u⟩ := p
  obtain ⟨a,g,r⟩ := vale_cover v h
  exact ⟨a,g,follows u r⟩

lemma vale_blank (j : ℕ) :
    population (fun x => ¬ ValeLow j x) (cragH j-1) ⊆ valeCycles j := by
  have e := crag_pos j
  intro x h
  simp only [population,mem_filter,mem_Icc] at h
  obtain ⟨⟨_,f⟩,s⟩ := h
  have u : x < cragH j := by omega
  exact vale_cyclic u (Classical.byContradiction fun p => s ⟨x,u,p,0,rfl⟩)

end CollatzConjecture.Ceiling.SparseNonperiodicCover

namespace CollatzConjecture.Ceiling.SparseNonperiodicCover
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth OrdinaryArrowSparsity MovingArrowThreshold SquareRootClock ShortcutSparsity ComponentContrast PrefixLandingLaw CertifiedTargetMargin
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

/-- All but a power-saving fraction have an accessible nonperiodic
target below the cutoff. The quantifiers are uniform in the larger sample. -/
theorem vale_access :
    ∃ B : ℝ, 0 < B ∧ ∀ j N, 1 ≤ j → cragH j ≤ N →
      positiveStartsFraction (fun x => ¬ ValeLow j x) N ≤ B/2^j := by
  obtain ⟨B,h,v⟩ := crag_thin 2 (show (0:ℝ) ≤ 3443*4*524272 by norm_num)
  refine ⟨B,h,?_⟩
  intro j N b l
  refine v j N b l _ (fun x u => not_congr (vale_shift u)) ?_
  have a := (card_le_card (vale_blank j)).trans (vale_cycles j)
  have t := Nat.pow_le_pow_left (by omega : j+1 ≤ 2*j) 2
  have w : (population (fun x => ¬ ValeLow j x) (cragH j-1)).card ≤
      3443*4*524272*j^2*524272^j := by
    refine a.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3443 t)).trans_eq ?_)
    rw [pow_succ 524272]
    ring
  exact_mod_cast w

/-- One list works simultaneously for every sample above the cutoff. -/
theorem vale_list :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∃ S : Finset ℕ,
      (S.card:ℝ) ≤ (2:ℝ)^(19*j) ∧ (∀ a ∈ S, ¬Cyclic a) ∧
        ∀ N ≥ cragH j,
          positiveStartsFraction (fun x => ¬∃ a ∈ S, reachesTarget a x) N ≤ B/2^j := by
  obtain ⟨B,h,v⟩ := vale_access
  refine ⟨B,h,?_⟩
  filter_upwards [vale_rank,eventually_ge_atTop 1] with j r u
  refine ⟨valeCover j,r,fun a b => vale_clean b,?_⟩
  intro N l
  refine le_trans ?_ (v j N u l)
  rw [← total_norm,← total_norm]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro x _
  by_cases p : ValeLow j x
  · rw [flag_no (not_not.mpr (vale_eligible p))]
    exact (flag_bounds _).1
  rw [flag_yes p]
  exact (flag_bounds _).2

end CollatzConjecture.Ceiling.SparseNonperiodicCover
