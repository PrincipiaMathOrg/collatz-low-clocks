import Collatz.Community.Ledger.OrientedHarmonicMass
import Collatz.Community.Ledger.RobustCallerWindows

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
# Harmonic connectivity and permanent differences

Continue RobustCallerWindows using OrientedHarmonicMass, Hart's
comparison argument, Shakov's component induction and the limits of
free roots in PermanentComponentFees.

* rosemary_finite. Given a low cutoff H, a tail start J and a total
  harmonic budget B, one finite window suffices for all labellings.
* rosemary_routes. Remove any set of comparison parameters costing
  at most B in that window. All ordered pairs of positive inputs up
  to H remain connected by the remaining directed comparisons and
  short undirected shortcut edges, for every pair of affine forms
  with distinct normalizations.
* rosemary_persistent and rosemary_moving. With a fixed positive
  split from 1, all sufficiently late free colourings exhibit more
  than B in one orientation from parameters with distinct permanent
  roots. The split may be witnessed on moving samples.

Directed comparisons are not mergers of Collatz orbits.
-/

namespace CollatzConjecture.Ceiling.HarmonicCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity OrientedHarmonicMass RobustCallerWindows PermanentComponentFees CallerMinimumCharge BulkComponentLaw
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

/-- An invariant labelling separating positive starts pays more
than any fixed reciprocal budget, on every sufficiently long tail. -/
theorem rosemary_tail (h : P₁.norm ≠ Q₁.norm) (p : FinDefect χ 0) (l : 0 < x)
    (q : 0 < y) (e : χ x ≠ χ y) (J : ℕ) :
    Tendsto (fun N => ∑ n ∈ Ico J N, marjPay χ P₁ Q₁ n) atTop atTop := by
  have f := (celery_mass p l).toUpper
  have g := (celery_mass p q).toUpper
  cases i : χ x <;> cases j : χ y <;> rw [i,j] at e <;> try contradiction
  · rw [i] at f
    rw [j] at g
    exact marj_tail p h g f J
  · rw [i] at f
    rw [j] at g
    exact marj_tail p h f g J

lemma rosemary_limit {c : ℕ → ℕ → Bool} (t : Tendsto c atTop (𝓝 χ))
    (P Q : AffineForm) (J R : ℕ) :
    ∀ᶠ i in atTop, ∑ n ∈ Ico J R, marjPay (c i) P Q n =
      ∑ n ∈ Ico J R, marjPay χ P Q n := by
  filter_upwards [celery_window t ((Ico J R).image P.evalNat),
    celery_window t ((Ico J R).image Q.evalNat)] with i p q
  refine sum_congr rfl fun n e => ?_
  unfold marjPay
  rw [p _ (mem_image_of_mem _ e),q _ (mem_image_of_mem _ e)]

end CollatzConjecture.Ceiling.HarmonicCallerWindows

namespace CollatzConjecture.Ceiling.HarmonicCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity OrientedHarmonicMass RobustCallerWindows PermanentComponentFees CallerMinimumCharge BulkComponentLaw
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

/-- A common finite window for all labellings and a total (not
octave-by-octave) reciprocal budget. -/
theorem rosemary_finite (h : P₁.norm ≠ Q₁.norm) (H J : ℕ) (B : ℝ) :
    ∃ L ≥ J, ∀ χ : ℕ → Bool, (∀ x < L, χ (shortcutStep x) = χ x) →
      (∑ n ∈ Ico J L, marjPay χ P₁ Q₁ n) ≤ B → CeleryFlat H χ := by
  by_contra e
  have v (n : ℕ) : ∃ χ : ℕ → Bool, (∀ x < n+J, χ (shortcutStep x) = χ x) ∧
      (∑ i ∈ Ico J (n+J), marjPay χ P₁ Q₁ i) ≤ B ∧ ¬ CeleryFlat H χ := by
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
  have f (R : ℕ) : (∑ i ∈ Ico J R, marjPay χ P₁ Q₁ i) ≤ B := by
    obtain ⟨n,l,u⟩ := ((eventually_ge_atTop R).and (rosemary_limit t P₁ Q₁ J R)).exists
    rw [← u]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => marj_nonneg ..)) (q (φ n))
    intro i e
    have cl : n ≤ φ n := m.id_le n
    exact mem_Ico.mpr ⟨(mem_Ico.mp e).1,by have := (mem_Ico.mp e).2;omega⟩
  obtain ⟨n,u,z⟩ := ((celery_window t (Icc 1 H)).and (celery_point t 1)).exists
  apply r (φ n)
  intro x l
  change (c ∘ φ) n x = (c ∘ φ) n 1
  rw [u x l,z]
  by_contra d
  have b := rosemary_tail h p (mem_Icc.mp l).1 (by decide) d J
  obtain ⟨R,w⟩ := (b.eventually (eventually_gt_atTop B)).exists
  exact (f R).not_gt w

end CollatzConjecture.Ceiling.HarmonicCallerWindows

namespace CollatzConjecture.Ceiling.HarmonicCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity OrientedHarmonicMass RobustCallerWindows PermanentComponentFees CallerMinimumCharge BulkComponentLaw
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

/-- Deletion is by parameter. No comparison outside the window
is available, in either direction. -/
def RosemaryEdge (P Q : AffineForm) (J L : ℕ) (E : Set ℕ) (x y : ℕ) :=
  (x < L ∧ y = shortcutStep x) ∨ (y < L ∧ x = shortcutStep y) ∨
    (∃ n ∈ Ico J L, n ∉ E ∧ x = P.evalNat n ∧ y = Q.evalNat n)

def RosemaryRoute (P Q : AffineForm) (J L : ℕ) (E : Set ℕ) :=
  Relation.ReflTransGen (RosemaryEdge P Q J L E)

noncomputable def rosemaryCost (J L : ℕ) (E : Set ℕ) :=
  ∑ n ∈ Ico J L, if n ∈ E then 1/(n:ℝ) else 0

/-- All ordered pairs of low starts remain connected after arbitrary
deletions of total reciprocal weight at most B. The paths can include
directed comparisons and need not be genuine shortcut paths. -/
theorem rosemary_routes (h : P₁.norm ≠ Q₁.norm) (H J : ℕ) (B : ℝ) :
    ∃ L ≥ J, ∀ E : Set ℕ, rosemaryCost J L E ≤ B →
      ∀ x ∈ Icc 1 H, ∀ y ∈ Icc 1 H, RosemaryRoute P₁ Q₁ J L E x y := by
  obtain ⟨L,l,v⟩ := rosemary_finite h H J B
  refine ⟨L,l,?_⟩
  intro E p x u y q
  let χ := fun z => decide (RosemaryRoute P₁ Q₁ J L E x z)
  have f (m : ℕ) (w : m < L) : χ (shortcutStep m) = χ m := by
    rw [Bool.eq_iff_iff]
    simp only [χ,decide_eq_true_eq]
    exact ⟨fun h => Relation.ReflTransGen.tail h (Or.inr (Or.inl ⟨w,rfl⟩)),
      fun h => Relation.ReflTransGen.tail h (Or.inl ⟨w,rfl⟩)⟩
  have g : ∑ n ∈ Ico J L, marjPay χ P₁ Q₁ n ≤ B := by
    refine le_trans (sum_le_sum ?_) p
    intro n e
    unfold marjPay
    split
    · next a =>
        have r : n ∈ E := by
          by_contra nf
          have i : RosemaryEdge P₁ Q₁ J L E (P₁.evalNat n) (Q₁.evalNat n) :=
            Or.inr (Or.inr ⟨n,e,nf,rfl,rfl⟩)
          have z : RosemaryRoute P₁ Q₁ J L E x (P₁.evalNat n) := of_decide_eq_true a.1
          have w : χ (Q₁.evalNat n) = true := decide_eq_true (Relation.ReflTransGen.tail z i)
          exact Bool.false_ne_true (a.2.symm.trans w)
        rw [ite_eq_left r]
    split <;> positivity
  have j := v χ f g
  have o : χ x = true := decide_eq_true Relation.ReflTransGen.refl
  have t : χ y = true := (j y q).trans ((j x u).symm.trans o)
  exact of_decide_eq_true t

end CollatzConjecture.Ceiling.HarmonicCallerWindows

namespace CollatzConjecture.Ceiling.HarmonicCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity OrientedHarmonicMass RobustCallerWindows PermanentComponentFees CallerMinimumCharge BulkComponentLaw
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

/-- Count a crossing only when the two starts are in different
full components. This still depends on the opening colouring. -/
noncomputable def rosemaryPermanent (χ : ℕ → Bool) (P Q : AffineForm) (n : ℕ) :=
  if ridgeRoot (P.evalNat n) = ridgeRoot (Q.evalNat n) then 0 else marjPay χ P Q n

lemma rosemary_le (χ : ℕ → Bool) (P Q : AffineForm) (n : ℕ) :
    0 ≤ rosemaryPermanent χ P Q n ∧ rosemaryPermanent χ P Q n ≤ marjPay χ P Q n := by
  unfold rosemaryPermanent
  split <;> simp [marj_nonneg]

lemma rosemary_same (p : CeleryColour k χ)
    (u : cardamomRoot k (P₁.evalNat n) = ridgeRoot (P₁.evalNat n))
    (v : cardamomRoot k (Q₁.evalNat n) = ridgeRoot (Q₁.evalNat n)) :
    rosemaryPermanent χ P₁ Q₁ n = marjPay χ P₁ Q₁ n := by
  unfold rosemaryPermanent
  split
  · next e =>
      have d := p _ _ (cardamom_true k (P₁.evalNat n))
      rw [u,e,← v,← p _ _ (cardamom_true k (Q₁.evalNat n))] at d
      simp [marjPay,d]
  rfl

lemma rosemary_stable (P Q : AffineForm) (J L : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ χ : ℕ → Bool, CeleryColour k χ →
      (∑ n ∈ Ico J L, rosemaryPermanent χ P Q n) = ∑ n ∈ Ico J L, marjPay χ P Q n := by
  have t : ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ico J L,
      cardamomRoot k (P.evalNat n) = ridgeRoot (P.evalNat n) ∧
      cardamomRoot k (Q.evalNat n) = ridgeRoot (Q.evalNat n) :=
    (eventually_all_finset _).mpr fun n _ => (caper_stable _).and (caper_stable _)
  filter_upwards [t] with k u χ p
  exact sum_congr rfl fun n hn => rosemary_same p (u n hn).1 (u n hn).2

end CollatzConjecture.Ceiling.HarmonicCallerWindows

namespace CollatzConjecture.Ceiling.HarmonicCallerWindows
open Finset Filter Topology InvariantDensity TaoDensity OrientedHarmonicMass RobustCallerWindows PermanentComponentFees CallerMinimumCharge BulkComponentLaw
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

/-- For every positive split with respect to 1, all sufficiently late
free-class colourings pay an arbitrarily high prescribed amount, even
counting only comparisons whose ends will never merge. This is uniform
over the sampled prefix, the colouring, and all later cutoffs. -/
theorem rosemary_persistent (h : P₁.norm ≠ Q₁.norm) (a : 0 < ε) (B : ℝ) (J : ℕ) :
    ∃ L ≥ J, ∀ᶠ k : ℕ in atTop, ∀ N < 2^k, ∀ χ : ℕ → Bool,
      CeleryColour k χ → ε ≤ positiveStartsFraction (fun x => χ x ≠ χ 1) N →
      ∀ R ≥ L, B < ∑ n ∈ Ico J R, rosemaryPermanent χ P₁ Q₁ n := by
  obtain ⟨H,_,u⟩ := celery_split a
  obtain ⟨L,l,v⟩ := rosemary_finite h H J B
  refine ⟨L,l,?_⟩
  filter_upwards [rosemary_stable P₁ Q₁ J L,eventually_ge_atTop (L+5)] with k r z N e χ p q R d
  have t : B < ∑ n ∈ Ico J L, rosemaryPermanent χ P₁ Q₁ n := by
    rw [r χ p]
    exact lt_of_not_ge (fun w => u e p q (v χ (fun _ => celery_head p z) w))
  refine t.trans_le (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (rosemary_le ..).1))
  intro i f
  exact mem_Ico.mpr ⟨(mem_Ico.mp f).1,(mem_Ico.mp f).2.trans_le d⟩

theorem rosemary_moving (h : P₁.norm ≠ Q₁.norm) (a : 0 < ε)
    {c : ℕ → ℕ → Bool} {U R : ℕ → ℕ} (g : Tendsto R atTop atTop)
    (w : ∀ᶠ k in atTop, U k < 2^k ∧ CeleryColour k (c k) ∧
      ε ≤ positiveStartsFraction (fun x => c k x ≠ c k 1) (U k)) (J : ℕ) :
    Tendsto (fun k => ∑ n ∈ Ico J (R k), rosemaryPermanent (c k) P₁ Q₁ n) atTop atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  obtain ⟨L,_,p⟩ := rosemary_persistent h a B J
  filter_upwards [p,w,g.eventually (eventually_ge_atTop L)] with k z q d
  exact (z _ q.1 _ q.2.1 q.2.2 _ d).le

end CollatzConjecture.Ceiling.HarmonicCallerWindows
