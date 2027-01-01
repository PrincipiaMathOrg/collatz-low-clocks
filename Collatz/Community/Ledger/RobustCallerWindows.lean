import Collatz.Community.Ledger.FreeLabelSavings
import Collatz.Community.Ledger.HartSqrtSavingRoute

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
# Robust connectivity of low starts through late comparison calls

Uses HartSqrtSavingRoute by the Principia community (Hart Part IV)
and Anton Shakov's component induction n-9dee0c0f3f and n-2f8cc9159b.

* celery_finite. For arbitrary affine forms of distinct normalizations,
  the shortcut equalities x<L and one orientation bound on J..L
  force all positive inputs up to H to have one colour, for some L.
  The same finite window works for every Boolean colouring.
* celery_routes. Even after deleting up to C 2^s / s^(1/2+δ)
  calls per octave in one such window, every ordered pair in [1,H]
  is joined by a path of short undirected shortcut edges and the
  remaining directed comparisons n → 9n-1. These comparison edges do
  not give actual Collatz mergers.
* celery_credit. Colour the opening free classes. Use a window for
  twice the stated budget. If a low pair is separated and the calls
  still crossing from true to false and still nonloops at closing
  fit the budget, the saving is at least a constant times
  (C/(2 L^(1/2+δ)))^20. The colouring may depend on the closing.
* celery_split, celery_persistence. A fixed positive colour split in
  ANY sample forces separation below fixed H. At sufficiently late
  openings, residual calls must break the budget in a finite window.
* celery_series and celery_vanish. Bound the total credits across
  moving windows and isolate an equivalent opportunity criterion.

The arithmetic producing suitable closures is open.
-/

namespace CollatzConjecture.Ceiling.RobustCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge DiagonalVisibility ComponentContrast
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

/-- A shortcut-invariant Boolean label has positive lower density
for each colour actually seen at a positive integer. -/
theorem celery_mass (p : FinDefect χ 0) (v : 0 < x) :
    HasPosLowerDensity χ (χ x) := by
  let P := fun u => χ u = χ x
  have g : ClosedUnderSteps P := by
    intro u
    unfold P
    rw [p u (Nat.zero_le _)]
  obtain ⟨d,t⟩ := g.density
  obtain ⟨B,h,b⟩ := maximal_population
  have w := b P g d t x
  have q : x ∈ population P x := crest_pop.mpr ⟨mem_Icc.mpr ⟨v,le_rfl⟩,rfl⟩
  have e : 0 < d := by
    have r : 0 < ((population P x).card:ℝ) :=
      by exact_mod_cast (show 0 < (population P x).card from card_pos.mpr ⟨x,q⟩)
    exact pos_of_mul_pos_right (r.trans_le w) (by positivity)
  have f := eventually_atTop.mp (t.eventually (lt_mem_nhds (half_lt_self e)))
  obtain ⟨N,l⟩ := f
  refine ⟨d/2,by positivity,N+1,?_⟩
  intro M u
  have c := l M (by omega)
  have k : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have z := (le_div_iff₀ k).mp c.le
  simpa [positiveStartsFraction,P] using z

end CollatzConjecture.Ceiling.RobustCallerWindows

namespace CollatzConjecture.Ceiling.RobustCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge DiagonalVisibility ComponentContrast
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

noncomputable def celeryRate (C δ : ℝ) (s : ℕ) :=
  C * (2:ℝ)^s / (s:ℝ)^(1/2+δ)

def CeleryQuiet (χ : ℕ → Bool) (P Q : AffineForm) (C δ : ℝ) (s : ℕ) :=
  (orientCount χ P Q true false (2^s) : ℝ) ≤ celeryRate C δ s

theorem celery_hart (h : P₁.norm ≠ Q₁.norm) (b : 0 < δ)
    (p : FinDefect χ 0) (v : ∀ s ≥ J, CeleryQuiet χ P₁ Q₁ C δ s)
    (l : 0 < x) (q : 0 < y) : χ x = χ y := by
  have t := HartRoute.not_both_pos_lower_density_of_orient_sqrt_saving_uncond
    p h δ b C J v
  have f := celery_mass p l
  have g := celery_mass p q
  cases i : χ x <;> cases j : χ y <;> try rfl
  · rw [i] at f
    rw [j] at g
    exact (t ⟨g,f⟩).elim
  · rw [i] at f
    rw [j] at g
    exact (t ⟨f,g⟩).elim

end CollatzConjecture.Ceiling.RobustCallerWindows

namespace CollatzConjecture.Ceiling.RobustCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge DiagonalVisibility ComponentContrast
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

variable {c : ℕ → ℕ → Bool}

lemma celery_point (t : Tendsto c atTop (𝓝 χ)) (x : ℕ) :
    ∀ᶠ n in atTop, c n x = χ x := by
  have v := tendsto_pi_nhds.mp t x
  exact v.eventually ((isOpen_discrete ({χ x} : Set Bool)).mem_nhds (Set.mem_singleton _))

lemma celery_window (t : Tendsto c atTop (𝓝 χ)) (A : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ x ∈ A, c n x = χ x :=
  (eventually_all_finite A.finite_toSet).mpr fun x _ => celery_point t x

lemma celery_orientation (t : Tendsto c atTop (𝓝 χ)) (P Q : AffineForm) (s : ℕ) :
    ∀ᶠ n in atTop, orientCount (c n) P Q true false (2^s) =
      orientCount χ P Q true false (2^s) := by
  let A := Ico (2^s) (2*2^s)
  filter_upwards [celery_window t (A.image P.evalNat),celery_window t (A.image Q.evalNat)]
    with n p q
  change (A.filter (fun x => c n (P.evalNat x) = true ∧ c n (Q.evalNat x) = false)).card =
    (A.filter (fun x => χ (P.evalNat x) = true ∧ χ (Q.evalNat x) = false)).card
  congr 1
  apply filter_congr
  intro x h
  rw [p _ (mem_image_of_mem _ h),q _ (mem_image_of_mem _ h)]

end CollatzConjecture.Ceiling.RobustCallerWindows

namespace CollatzConjecture.Ceiling.RobustCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge DiagonalVisibility ComponentContrast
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

def CeleryFlat (H : ℕ) (χ : ℕ → Bool) := ∀ x ∈ Icc 1 H, χ x = χ 1

/-- A finite form of Hart's obstruction. The conclusion is simultaneous
for all colours on a single finite part of the shortcut graph. -/
theorem celery_finite (h : P₁.norm ≠ Q₁.norm) (b : 0 < δ) (H J : ℕ) (C : ℝ) :
    ∃ L ≥ J, ∀ χ : ℕ → Bool, (∀ x < L, χ (shortcutStep x) = χ x) →
      (∀ s ∈ Icc J L, CeleryQuiet χ P₁ Q₁ C δ s) → CeleryFlat H χ := by
  by_contra e
  have v (n : ℕ) : ∃ χ : ℕ → Bool, (∀ x < n+J, χ (shortcutStep x) = χ x) ∧
      (∀ s ∈ Icc J (n+J), CeleryQuiet χ P₁ Q₁ C δ s) ∧ ¬ CeleryFlat H χ := by
    by_contra! p
    exact e ⟨n+J,by omega,p⟩
  choose c g q r using v
  obtain ⟨χ,φ,m,t⟩ := CompactSpace.tendsto_subseq c
  have p : FinDefect χ 0 := by
    intro x _
    obtain ⟨n,l,u,z⟩ := ((eventually_gt_atTop x).and
      ((celery_point t x).and (celery_point t (shortcutStep x)))).exists
    rw [← z,← u]
    exact g (φ n) x (by have cl : n ≤ φ n := m.id_le n;omega)
  have f : ∀ s ≥ J, CeleryQuiet χ P₁ Q₁ C δ s := by
    intro s w
    obtain ⟨n,l,u⟩ := ((eventually_ge_atTop s).and (celery_orientation t P₁ Q₁ s)).exists
    unfold CeleryQuiet
    rw [← u]
    exact q (φ n) s (mem_Icc.mpr ⟨w,by have cl : n ≤ φ n := m.id_le n;omega⟩)
  obtain ⟨n,u,z⟩ := ((celery_window t (Icc 1 H)).and (celery_point t 1)).exists
  apply r (φ n)
  intro x l
  change (c ∘ φ) n x = (c ∘ φ) n 1
  rw [u x l,z]
  exact celery_hart h b p f (mem_Icc.mp l).1 (by decide)

end CollatzConjecture.Ceiling.RobustCallerWindows

namespace CollatzConjecture.Ceiling.RobustCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge DiagonalVisibility ComponentContrast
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

def celeryFirst : AffineForm := ⟨1,0,by decide⟩
def celeryLast : AffineForm := ⟨9,-1,by decide⟩

lemma celery_distinct : celeryFirst.norm ≠ celeryLast.norm := by
  intro e
  have v := celeryFirst.norm_eval 1
  have w := celeryLast.norm_eval 1
  rw [e] at v
  rw [AffineForm.twoVal_pos_odd (by decide : celeryFirst.a % 2 = 1),
    Function.iterate_zero_apply] at v
  rw [AffineForm.twoVal_pos_odd (by decide : celeryLast.a % 2 = 1),
    Function.iterate_zero_apply] at w
  exact (by decide : celeryFirst.eval 1 ≠ celeryLast.eval 1) (v.trans w.symm)

lemma celery_first (n : ℕ) : celeryFirst.evalNat n = n := by
  change ((1:ℤ)*n+0).toNat = n
  simp

lemma celery_last (n : ℕ) : celeryLast.evalNat n = 9*n-1 := by
  change ((9:ℤ)*n+(-1)).toNat = 9*n-1
  omega

def celeryOctave (s : ℕ) := Ico (2^s) (2*2^s)

def celeryCross (χ : ℕ → Bool) (s : ℕ) :=
  (celeryOctave s).filter fun n => χ n = true ∧ χ (9*n-1) = false

lemma celery_cross (χ : ℕ → Bool) (s : ℕ) :
    orientCount χ celeryFirst celeryLast true false (2^s) = (celeryCross χ s).card := by
  change ((celeryOctave s).filter fun n =>
    χ (celeryFirst.evalNat n) = true ∧ χ (celeryLast.evalNat n) = false).card = _
  simp only [celery_first,celery_last]
  rfl

lemma celery_eligible (e : n ∈ celeryOctave s) (w : s ≤ L) :
    0 < n ∧ 9*n ≤ 2^(L+5) := by
  obtain ⟨u,v⟩ := mem_Ico.mp e
  have b : 0 < (2:ℕ)^s := by positivity
  have z := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) w
  rw [pow_add]
  omega

end CollatzConjecture.Ceiling.RobustCallerWindows

namespace CollatzConjecture.Ceiling.RobustCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge DiagonalVisibility ComponentContrast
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

/-- Work on a finite graph. Include both directions of the short
arrows at x<L. For calls n → 9n-1 include only the forward direction
and allow an adversary to delete the callers E s on each octave. -/
def CeleryEdge (J L : ℕ) (E : ℕ → Finset ℕ) (x y : ℕ) :=
  (x < L ∧ y = shortcutStep x) ∨ (y < L ∧ x = shortcutStep y) ∨
    (∃ s ∈ Icc J L, x ∈ celeryOctave s ∧ x ∉ E s ∧ y = 9*x-1)

def CeleryRoute (J L : ℕ) (E : ℕ → Finset ℕ) :=
  Relation.ReflTransGen (CeleryEdge J L E)

/-- Simultaneous robust directed connectivity of all low starts.
The window is chosen before the deletion sets and the two ends.
It can start arbitrarily late. -/
theorem celery_routes (b : 0 < δ) (H J : ℕ) (C : ℝ) :
    ∃ L ≥ J, ∀ E : ℕ → Finset ℕ, (∀ s ∈ Icc J L, ((E s).card:ℝ) ≤ celeryRate C δ s) →
      ∀ x ∈ Icc 1 H, ∀ y ∈ Icc 1 H, CeleryRoute J L E x y := by
  obtain ⟨L,l,v⟩ := celery_finite celery_distinct b H J C
  refine ⟨L,l,?_⟩
  intro E p x u y q
  let χ := fun z => decide (CeleryRoute J L E x z)
  have f (m : ℕ) (w : m < L) : χ (shortcutStep m) = χ m := by
    rw [Bool.eq_iff_iff]
    simp only [χ,decide_eq_true_eq]
    exact ⟨fun h => Relation.ReflTransGen.tail h (Or.inr (Or.inl ⟨w,rfl⟩)),
      fun h => Relation.ReflTransGen.tail h (Or.inl ⟨w,rfl⟩)⟩
  have g (s : ℕ) (h : s ∈ Icc J L) : CeleryQuiet χ celeryFirst celeryLast C δ s := by
    unfold CeleryQuiet
    rw [celery_cross]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (p s h)
    intro n e
    obtain ⟨d,a,c⟩ := mem_filter.mp e
    by_contra r
    have i : CeleryEdge J L E n (9*n-1) := Or.inr (Or.inr ⟨s,h,d,r,rfl⟩)
    have z : CeleryRoute J L E x n := of_decide_eq_true a
    have w : χ (9*n-1) = true := decide_eq_true (Relation.ReflTransGen.tail z i)
    simp [w] at c
  have j := v χ f g
  have o : χ x = true := decide_eq_true Relation.ReflTransGen.refl
  have t : χ y = true := (j y q).trans ((j x u).symm.trans o)
  exact of_decide_eq_true t

end CollatzConjecture.Ceiling.RobustCallerWindows

namespace CollatzConjecture.Ceiling.RobustCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge DiagonalVisibility ComponentContrast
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

def CeleryColour (k : ℕ) (χ : ℕ → Bool) :=
  ∀ x y, CardamomFree k x y → χ x = χ y

lemma celery_colour (k : ℕ) (ω : ℕ → Bool) :
    CeleryColour k (fun x => ω (cardamomRoot k x)) :=
  fun _ _ g => congrArg ω (cardamom_eq g)

lemma celery_head (p : CeleryColour k χ) (z : L+5 ≤ k)
    (w : x < L) : χ (shortcutStep x) = χ x := by
  have v : x < 2^k := (show x < k by omega).trans Nat.lt_two_pow_self
  exact (p _ _ (cardamom_segment v (by omega : 1 ≤ k))).symm

/-- Each window is a finite list of tests. -/
def CeleryWindow (H J L : ℕ) (C δ : ℝ) :=
  J ≤ L ∧ ∀ χ : ℕ → Bool, (∀ x < L, χ (shortcutStep x) = χ x) →
    ¬CeleryFlat H χ → ∃ s ∈ Icc J L, celeryRate C δ s < ((celeryCross χ s).card:ℝ)

theorem celery_window_exists (b : 0 < δ) (H J : ℕ) (C : ℝ) :
    ∃ L, CeleryWindow H J L C δ := by
  obtain ⟨L,h,v⟩ := celery_finite celery_distinct b H J C
  refine ⟨L,h,fun χ p q => ?_⟩
  by_contra! e
  apply q (v χ p ?_)
  intro s w
  unfold CeleryQuiet
  rw [celery_cross]
  exact e s w

theorem celery_free (v : CeleryWindow H J L C δ)
    (z : L+5 ≤ k) (p : CeleryColour k χ) (q : ¬CeleryFlat H χ) :
    ∃ s ∈ Icc J L, celeryRate C δ s < ((celeryCross χ s).card:ℝ) :=
  v.2 χ (fun _ => celery_head p z) q

end CollatzConjecture.Ceiling.RobustCallerWindows

namespace CollatzConjecture.Ceiling.RobustCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge DiagonalVisibility ComponentContrast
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

/-- Crossings selected at the opening that survive until j. -/
noncomputable def celeryLeft (χ : ℕ → Bool) (j s : ℕ) :=
  (celeryCross χ s).filter fun n => cardamomRoot j n ≠ cardamomRoot j (9*n-1)

lemma celery_apart (p : CeleryColour k χ) (u : n ∈ celeryCross χ s) :
    cardamomRoot k n ≠ cardamomRoot k (9*n-1) := by
  obtain ⟨_,l,r⟩ := mem_filter.mp u
  intro g
  have f := p _ _ (cardamom_true k n)
  have w := p _ _ (cardamom_true k (9*n-1))
  rw [g,← w,l,r] at f
  contradiction

lemma celery_tally (p : CeleryColour k χ) (j s : ℕ) :
    (celeryCross χ s).card ≤ (celeryLeft χ j s).card +
      (population (NigellaClosed k j) (2*2^s)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro n u
  by_cases g : cardamomRoot j n = cardamomRoot j (9*n-1)
  · apply mem_union_right
    have d := (mem_filter.mp u).1
    have l := (celery_eligible d le_rfl).1
    exact crest_pop.mpr ⟨mem_Icc.mpr ⟨l,(mem_Ico.mp d).2.le⟩,celery_apart p u,g⟩
  exact mem_union_left _ (mem_filter.mpr ⟨u,g⟩)

/-- The rate is divided by two here because the prefix is twice
the length of its upper octave. -/
noncomputable def celeryMargin (C δ : ℝ) (s : ℕ) :=
  C / (s:ℝ)^(1/2+δ) / 2

lemma celery_margin (c : 0 < C) (v : 1 ≤ s) :
    0 < celeryMargin C δ s := by
  unfold celeryMargin
  have : 0 < (s:ℝ) := by exact_mod_cast v
  positivity

lemma celery_compare (c : 0 < C) (b : 0 < δ) (v : 1 ≤ s) (h : s ≤ L) :
    celeryMargin C δ L ≤ celeryMargin C δ s := by
  unfold celeryMargin
  have : 0 < (s:ℝ) := by exact_mod_cast v
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact div_le_div_of_nonneg_left c.le (by positivity)
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) (by positivity))

end CollatzConjecture.Ceiling.RobustCallerWindows

namespace CollatzConjecture.Ceiling.RobustCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge DiagonalVisibility ComponentContrast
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

lemma celery_pay (p : CeleryColour k χ)
    (u : celeryRate (2*C) δ s < ((celeryCross χ s).card:ℝ))
    (v : ((celeryLeft χ j s).card:ℝ) ≤ celeryRate C δ s) :
    celeryMargin C δ s < positiveStartsFraction (NigellaClosed k j) (2*2^s) := by
  have t := Nat.cast_le (α:=ℝ) |>.mpr (celery_tally p j s)
  rw [Nat.cast_add] at t
  rw [← population_rate,lt_div_iff₀ (by positivity)]
  push_cast
  unfold celeryMargin
  rw [show C/(s:ℝ)^(1/2+δ)/2*(2*2^s) = celeryRate C δ s by unfold celeryRate;ring]
  rw [show celeryRate (2*C) δ s = 2*celeryRate C δ s by unfold celeryRate;ring] at u
  linarith only [t,u,v]

/-- A robust window gives an opening-independent credit. One
orientation for a single chosen colouring suffices. -/
theorem celery_closed (v : CeleryWindow H J L (2*C) δ)
    (c : 0 < C) (b : 0 < δ) (o : 1 ≤ J) (z : L+5 ≤ k)
    (p : CeleryColour k χ) (q : ¬CeleryFlat H χ)
    (r : ∀ s ∈ Icc J L, ((celeryLeft χ j s).card:ℝ) ≤ celeryRate C δ s) :
    ∃ N : ℕ, 9*N ≤ 2^k ∧ celeryMargin C δ L ≤ positiveStartsFraction (NigellaClosed k j) N := by
  obtain ⟨s,w,e⟩ := celery_free v z p q
  obtain ⟨l,h⟩ := mem_Icc.mp w
  refine ⟨2*2^s,?_,(celery_compare c b (o.trans l) h).trans (celery_pay p e (r s w)).le⟩
  have a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
  have g := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) z
  rw [pow_add] at g
  omega

theorem celery_credit :
    ∃ B : ℝ, 0 < B ∧ ∀ {H J L k j : ℕ} {C δ : ℝ} {χ : ℕ → Bool},
      CeleryWindow H J L (2*C) δ → 0 < C → 0 < δ → 1 ≤ J → L+5 ≤ k → k ≤ j →
      CeleryColour k χ → ¬CeleryFlat H χ →
      (∀ s ∈ Icc J L, ((celeryLeft χ j s).card:ℝ) ≤ celeryRate C δ s) →
      (celeryMargin C δ L)^20 ≤ B*(cardamomC k k - cardamomC k j) := by
  obtain ⟨B,h,w⟩ := nigella_credit
  refine ⟨B,h,?_⟩
  intro H J L k j C δ χ v c b o z t p q r
  obtain ⟨N,g,f⟩ := celery_closed v c b o z p q r
  exact (pow_le_pow_left₀ (celery_margin c (o.trans v.1)).le f 20).trans (w k k j N le_rfl t g)

end CollatzConjecture.Ceiling.RobustCallerWindows

namespace CollatzConjecture.Ceiling.RobustCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge DiagonalVisibility ComponentContrast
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

/-- A single sample with many colours different from the one at 1
forces a difference in a fixed small prefix. No growth condition on N. -/
theorem celery_small :
    ∃ B : ℝ, 0 < B ∧ ∀ {H k N : ℕ} {χ : ℕ → Bool},
      1 ≤ H → N < 2^k → CeleryColour k χ → CeleryFlat H χ →
      (positiveStartsFraction (fun x => χ x ≠ χ 1) N)^20 * ((H:ℝ)+1) ≤ B := by
  obtain ⟨B,h,v⟩ := nigella_bulk
  refine ⟨B*4,by positivity,?_⟩
  intro H k N χ o l p q
  rw [← le_div_iff₀ (by positivity),mul_div_assoc]
  apply v k N l _ _ (by positivity)
  intro x u g
  have b := (cardamom_pos (cardamom_true k x)).mp (mem_Icc.mp u).1
  have t : H < cardamomRoot k x := by
    by_contra! e
    exact g ((p _ _ (cardamom_true k x)).trans (q _ (mem_Icc.mpr ⟨b,e⟩)))
  refine ⟨o.trans_lt t,?_⟩
  unfold cardamomFee
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (add_le_add_left (Nat.cast_le.mpr t.le) _)

theorem celery_split (w : 0 < ε) :
    ∃ H ≥ 1, ∀ {k N : ℕ} {χ : ℕ → Bool}, N < 2^k → CeleryColour k χ →
      ε ≤ positiveStartsFraction (fun x => χ x ≠ χ 1) N → ¬CeleryFlat H χ := by
  obtain ⟨B,h,v⟩ := celery_small
  obtain ⟨n,u⟩ := exists_nat_gt (B/ε^20)
  refine ⟨n+1,by omega,?_⟩
  intro k N χ e p g q
  have t := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w.le g 20) (by positivity)).trans
    (v (by omega) e p q)
  rw [div_lt_iff₀ (by positivity)] at u
  push_cast at t
  linarith only [t,u,pow_pos w 20]

end CollatzConjecture.Ceiling.RobustCallerWindows

namespace CollatzConjecture.Ceiling.RobustCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge DiagonalVisibility ComponentContrast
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

/-- A fixed colour split in any prefix, including one that changes
with the opening. The residual estimate is on just one orientation
and only on the finite interval requested in the quantifier over L. -/
def CeleryOpportunity :=
  ∀ ε : ℝ, 0 < ε → ∃ A C δ : ℝ, 0 < A ∧ 0 < C ∧ 0 < δ ∧
    ∃ J ≥ 1, ∀ L ≥ J, ∀ K : ℕ, ∃ k ≥ K, cardamomC k k ≤ ε ∨
      ∃ (j N : ℕ) (χ : ℕ → Bool), k ≤ j ∧ N < 2^k ∧ CeleryColour k χ ∧
        A ≤ positiveStartsFraction (fun x => χ x ≠ χ 1) N ∧
        ∀ s ∈ Icc J L, ((celeryLeft χ j s).card:ℝ) ≤ celeryRate C δ s

theorem celery_opportunity (h : CeleryOpportunity) : NigellaOpportunity := by
  intro ε e
  obtain ⟨A,C,δ,a,c,b,J,o,f⟩ := h ε e
  obtain ⟨H,_,u⟩ := celery_split a
  obtain ⟨L,v⟩ := celery_window_exists b H J (2*C)
  refine ⟨celeryMargin C δ L,celery_margin c (o.trans v.1),?_⟩
  intro K
  obtain ⟨k,t,g⟩ := f L v.1 (K+L+5)
  refine ⟨k,by omega,?_⟩
  rcases g with g|⟨j,N,χ,w,l,p,q,r⟩
  · exact Or.inl g
  exact Or.inr ⟨j,w,celery_closed v c b o (by omega) p (u l p q) r⟩

theorem celery_vanish : CeleryOpportunity ↔ caperLimit = 0 := by
  refine ⟨fun h => nigella_vanish.mp (celery_opportunity h),?_⟩
  intro e ε a
  refine ⟨1,1,1,by norm_num,by norm_num,by norm_num,1,le_rfl,?_⟩
  intro L _ K
  obtain ⟨k,g,t⟩ := ((eventually_ge_atTop K).and
    (caper_diagonal.eventually (gt_mem_nhds (by rw [e];exact a : caperLimit < ε)))).exists
  exact ⟨k,g,Or.inl t.le⟩

end CollatzConjecture.Ceiling.RobustCallerWindows

namespace CollatzConjecture.Ceiling.RobustCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge DiagonalVisibility ComponentContrast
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

/-- At every sufficiently late opening the separation forced by a
single sample must show up among the callers surviving any closing
time. This even allows a colour chosen after the closing is known. -/
theorem celery_persistence (a : 0 < ε) (c : 0 < C) (b : 0 < δ)
    (o : 1 ≤ J) :
    ∃ L ≥ J, ∀ᶠ k : ℕ in atTop, ∀ j ≥ k, ∀ N < 2^k, ∀ χ : ℕ → Bool,
      CeleryColour k χ → ε ≤ positiveStartsFraction (fun x => χ x ≠ χ 1) N →
      ∃ s ∈ Icc J L, celeryRate C δ s < ((celeryLeft χ j s).card:ℝ) := by
  obtain ⟨H,_,u⟩ := celery_split a
  obtain ⟨L,v⟩ := celery_window_exists b H J (2*C)
  obtain ⟨B,h,w⟩ := celery_credit
  have t := celery_margin (δ:=δ) c (o.trans v.1)
  have f : 0 < (celeryMargin C δ L)^20 / B := by positivity
  refine ⟨L,v.1,?_⟩
  filter_upwards [caper_no_savings f,eventually_ge_atTop (L+5)] with k r z j e N l χ p q
  by_contra! i
  have d := w v c b o z e p (u l p q) i
  have y := (lt_div_iff₀ h).mp (r j e)
  rw [mul_comm] at y
  exact y.not_ge d

end CollatzConjecture.Ceiling.RobustCallerWindows

namespace CollatzConjecture.Ceiling.RobustCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge DiagonalVisibility ComponentContrast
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

open CollatzConjecture.AffineCriterion

variable {χ ω : ℕ → Bool} {P₁ Q₁ : AffineForm} {J : ℕ}

/-- Windows, colours and budgets may vary with the block. The numbers
w i are the guaranteed credits before the twentieth power. -/
theorem celery_series {u : ℕ → ℕ} (p : Monotone u) (w : ℕ → ℝ)
    (h : ∀ i, w i = 0 ∨ ∃ (H J L : ℕ) (C δ : ℝ) (χ : ℕ → Bool),
      CeleryWindow H J L (2*C) δ ∧ 0 < C ∧ 0 < δ ∧ 1 ≤ J ∧ L+5 ≤ u i ∧
      CeleryColour (u i) χ ∧ ¬CeleryFlat H χ ∧
      (∀ s ∈ Icc J L, ((celeryLeft χ (u (i+1)) s).card:ℝ) ≤ celeryRate C δ s) ∧
      w i = celeryMargin C δ L) :
    Summable fun i => (w i)^20 := by
  obtain ⟨B,hB,f⟩ := celery_credit
  refine summable_of_sum_range_le (c:=B*nigellaEnergy (u 0))
    (fun i => by positivity) ?_
  intro n
  let g i := nigellaEnergy (u i)
  calc
    _ ≤ ∑ i ∈ range n, B*(g i-g (i+1)) := by
      apply sum_le_sum
      intro i _
      have t := p (Nat.le_succ i)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (nigella_pay t) hB.le)
      rcases h i with v|⟨H,J,L,C,δ,χ,v,c,b,o,z,l,q,r,e⟩
      · rw [v,zero_pow (by decide : 20 ≠ 0)]
        exact mul_nonneg hB.le (sub_nonneg.mpr (nigella_mono le_rfl t))
      rw [e]
      exact f v c b o z t l q r
    _ = B*(g 0-g n) := by rw [← mul_sum,sum_range_sub']
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (nigella_energy _)) hB.le

end CollatzConjecture.Ceiling.RobustCallerWindows
