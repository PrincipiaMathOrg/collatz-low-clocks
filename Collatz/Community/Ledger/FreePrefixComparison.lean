import Collatz.Community.Ledger.FreeLabelSavings
import Collatz.Community.Ledger.FirstLandingSurvival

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
# Relative comparison for any set of free classes

For Anton's induction, n-2f8cc9159b. The resolution k, the event P
and both sample sizes can vary. Any subset of the free classes at
k may be selected, even by consulting the entire future merger
history and actual component label of each minimum.

* carob_pull. Pull P back from first entry below 2^(80j). TimedFall
  guarantees that the prefix needed to do so is free. The first k
  steps may exceed the ceiling.
* carob_scale. By pool_law in FirstLandingSurvival, the pulled
  event has a common reference density to relative error delta and
  any fixed inverse power of j. The failed pulls cost O(2^(-j)).
* carob_law, carob_labels_law, carob_path. On [1,N] and [1,M],
  with 2^(240j) <= M,N < 2^k, for every fixed eps>0 and a, the
  proportion on the former is at most 1+eps times that on the
  latter plus C/(j^a), uniformly for all sufficiently large j.
  The two sizes may be interchanged.

A marginal estimate. Joint tests on n and 9n-1 do not automatically
give events constant on free classes.
-/

namespace CollatzConjecture.Ceiling.FreePrefixComparison
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- An event readable from the free classes, with no restriction
on later inspections used to select those classes. -/
def CarobFree (k : ℕ) (P : ℕ → Prop) :=
  ∀ x y, CardamomFree k x y → (P x ↔ P y)

lemma carob_labels (k : ℕ) (P : ℕ → Prop) :
    CarobFree k (fun x => P (cardamomRoot k x)) := by
  intro x y g
  simp only [cardamom_eq g]

lemma carob_before (l : 28*j < k) (v : x < 2^k)
    (w : TimedFall (80*j) k (28*j) x)
    (z : ∀ s < i, 2^(80*j) ≤ T^[s] x) : CardamomFree k x (T^[i] x) := by
  obtain ⟨t,_,e,u⟩ := w
  have a : i ≤ t := le_of_not_gt fun h => e.not_ge (z t h)
  clear z
  induction i with
  | zero => exact (cardamom_equiv k).refl _
  | succ i ih =>
    rcases le_or_gt (i+1) k with h|h
    · exact cardamom_segment v h
    have := u i (by omega) (by omega)
    rw [Function.iterate_succ_apply']
    exact (cardamom_equiv k).trans (ih (by omega))
      (cardamom_segment (x:=T^[i] x) (by omega) (i:=1) (by omega))

lemma carob_pull (l : 28*j < k) (v : x < 2^k)
    (w : TimedFall (80*j) k (28*j) x) (g : CarobFree k P) :
    BerylPull (2^(80*j)) P x ↔ P x := by
  constructor
  · intro h
    have e : ∃ i, T^[i] x < 2^(80*j) := ⟨w.choose,w.choose_spec.2.1⟩
    have z : ∀ s < Nat.find e, 2^(80*j) ≤ T^[s] x :=
      fun _ r => le_of_not_gt (Nat.find_min e r)
    exact (g _ _ (carob_before l v w z)).mpr (h _ (Nat.find_spec e) z)
  intro h i _ z
  exact (g _ _ (carob_before l v w z)).mp h

end CollatzConjecture.Ceiling.FreePrefixComparison

namespace CollatzConjecture.Ceiling.FreePrefixComparison
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma carob_compare {Q R : ℕ → Prop} (d : ∀ x ∈ Icc 1 N, R x → (P x ↔ Q x)) :
    positiveStartsFraction P N - positiveStartsFraction Q N ≤
      positiveStartsFraction (fun x => ¬ R x) N := by
  have v : population P N ⊆ population Q N ∪ population (fun x => ¬ R x) N := by
    intro x h
    obtain ⟨m,g⟩ := crest_pop.mp h
    by_cases w : R x
    · exact mem_union_left _ (crest_pop.mpr ⟨m,(d x m w).mp g⟩)
    exact mem_union_right _ (crest_pop.mpr ⟨m,w⟩)
  have f := (card_le_card v).trans (card_union_le ..)
  rw [← population_rate,← population_rate,← population_rate,sub_le_iff_le_add,add_comm,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast f) (by positivity)

lemma carob_step :
    ∃ B : ℝ, 0 < B ∧ ∀ j k N : ℕ, 1 ≤ j → 28*j < k → 0 < N → N < 2^k →
      ∀ P : ℕ → Prop, CarobFree k P →
      |positiveStartsFraction P N - positiveStartsFraction (BerylPull (2^(80*j)) P) N| ≤
        B/2^j := by
  obtain ⟨B,h,v⟩ := sesame_time
  refine ⟨B,h,?_⟩
  intro j k N b q l s P g
  let R := TimedFall (80*j) k (28*j)
  have r : positiveStartsFraction (fun x => ¬ R x) N ≤ B/2^j := by
    rw [← population_rate,div_le_iff₀ (by exact_mod_cast l)]
    exact v _ _ _ b s
  have w (x) (m : x ∈ Icc 1 N) (t : R x) :=
    carob_pull q ((mem_Icc.mp m).2.trans_lt s) t g
  rw [abs_sub_le_iff]
  exact ⟨(carob_compare (R:=R) fun x m t => (w x m t).symm).trans r,
    (carob_compare (R:=R) w).trans r⟩

end CollatzConjecture.Ceiling.FreePrefixComparison

namespace CollatzConjecture.Ceiling.FreePrefixComparison
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma carob_size (a : ℕ) :
    ∀ᶠ j : ℕ in atTop, (j:ℝ)^a ≤ 2^j := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt a (by norm_num : (1:ℝ) < 2)
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with j h
  exact (div_le_one (by positivity : 0 < (2:ℝ)^j)).mp (le_of_lt h)

/-- The reference probability is common to all these sample sizes,
even though it may depend on the resolution and the event. -/
theorem carob_scale (a : ℕ) (e : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, ∀ P : ℕ → Prop,
      CarobFree k P → ∃ ρ : ℝ, ∀ N : ℕ, 2^(240*j) ≤ N → N < 2^k →
      |positiveStartsFraction P N - ρ| ≤ δ*ρ+B/(j:ℝ)^a := by
  obtain ⟨B,h,v⟩ := carob_step
  obtain ⟨D,C,_,c,w⟩ := pool_law a e
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [carob_size a,eventually_ge_atTop D,eventually_ge_atTop 1] with j f d u
  intro k P g
  let Q := BerylPull (2^(80*j)) P
  have z : facetStable (2^(80*j)) Q := beryl_stable _ _
  obtain ⟨ρ,q⟩ := facet_mean z
  refine ⟨ρ,?_⟩
  intro N m s
  have l := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (m.trans_lt s)
  have p := v _ _ _ u (by omega : 28*j < k)
    ((by positivity : 0 < 2^(240*j)).trans_le m) s _ g
  have t := w (40*j) N _ (by omega)
    (by rw [show 6*(40*j)=240*j by omega];exact m)
    (by rw [← pow_add,show 4*(40*j)+80*j=240*j by omega];exact m) Q z _ q
  have b : B/(2:ℝ)^j ≤ B/(j:ℝ)^a := div_le_div_of_nonneg_left h.le (by positivity) f
  have r : C/((↑(40*j:ℕ)):ℝ)^a ≤ C/(j:ℝ)^a := div_le_div_of_nonneg_left c.le
    (by positivity) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _)
  rw [add_div]
  refine (abs_sub_le _ (positiveStartsFraction Q N) _).trans ?_
  exact (add_le_add (p.trans b) (t.trans (add_le_add le_rfl r))).trans (by linarith)

end CollatzConjecture.Ceiling.FreePrefixComparison

namespace CollatzConjecture.Ceiling.FreePrefixComparison
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma carob_algebra (e : 0 < ε) (u : |X-ρ| ≤ ε/(2+ε)*ρ+B)
    (v : |Y-ρ| ≤ ε/(2+ε)*ρ+B) : X ≤ (1+ε)*Y+(2+ε)*B := by
  let d := ε/(2+ε)
  have f : (1+ε)*(1-d)=1+d := by
    unfold d
    field_simp
    ring
  have b : X ≤ (1+d)*ρ+B := by unfold d;linarith only [(abs_le.mp u).2]
  have c : (1-d)*ρ ≤ Y+B := by unfold d;linarith only [(abs_le.mp v).1]
  have q := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 1+ε)
  rw [← mul_assoc,f] at q
  linarith only [q,b]

/-- At one fixed resolution compare two finite samples, in either
order. This is a relative estimate down to any fixed negative power
of the logarithm of the shorter sample. -/
theorem carob_law (a : ℕ) (e : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ k M N : ℕ,
      2^(240*j) ≤ M → M < 2^k → 2^(240*j) ≤ N → N < 2^k →
      ∀ P : ℕ → Prop, CarobFree k P →
      positiveStartsFraction P N ≤ (1+ε)*positiveStartsFraction P M + B/(j:ℝ)^a := by
  obtain ⟨B,h,v⟩ := carob_scale a (by positivity : 0 < ε/(2+ε))
  refine ⟨(2+ε)*B,by positivity,?_⟩
  filter_upwards [v] with j f k M N m s n t P g
  obtain ⟨ρ,q⟩ := f k P g
  rw [mul_div_assoc]
  exact carob_algebra e (q N n t) (q M m s)

theorem carob_labels_law (a : ℕ) (e : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ k M N : ℕ,
      2^(240*j) ≤ M → M < 2^k → 2^(240*j) ≤ N → N < 2^k →
      ∀ P : ℕ → Prop,
      positiveStartsFraction (fun x => P (cardamomRoot k x)) N ≤
        (1+ε)*positiveStartsFraction (fun x => P (cardamomRoot k x)) M + B/(j:ℝ)^a := by
  obtain ⟨B,h,v⟩ := carob_law a e
  refine ⟨B,h,?_⟩
  filter_upwards [v] with j f k M N m s n t P
  exact f k M N m s n t _ (carob_labels k P)

end CollatzConjecture.Ceiling.FreePrefixComparison

namespace CollatzConjecture.Ceiling.FreePrefixComparison
open Finset Filter Topology InvariantDensity TaoDensity FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma carob_later (t : k ≤ L) :
    CarobFree k (fun x => cardamomRoot L x ≠ cardamomRoot k x) := by
  intro x y g
  simp only [cardamom_eq g,cardamom_eq (cardamom_mono t g)]

/-- Membership in the set of starts with the wrong minimum is
constant on each free class. No test for the true minimum is required. -/
lemma carob_truth (k : ℕ) :
    CarobFree k (fun x => ridgeRoot x ≠ cardamomRoot k x) := by
  intro x y g
  obtain ⟨j,t,d,f⟩ := ((eventually_ge_atTop k).and
    ((caper_stable x).and (caper_stable y))).exists
  simp only [cardamom_eq g,← d,← f,cardamom_eq (cardamom_mono t g)]

/-- All future coarsenings can be observed through the opening labels,
including a predicate selected after the true fates are known. -/
theorem carob_path (a : ℕ) (e : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ k M N : ℕ,
      2^(240*j) ≤ M → M < 2^k → 2^(240*j) ≤ N → N < 2^k →
      ∀ P : ℕ → (ℕ → ℕ) → Prop,
      positiveStartsFraction (fun x => P (ridgeRoot x) (fun i => cardamomRoot (k+i) x)) N ≤
        (1+ε)*positiveStartsFraction
          (fun x => P (ridgeRoot x) (fun i => cardamomRoot (k+i) x)) M + B/(j:ℝ)^a := by
  obtain ⟨B,h,v⟩ := carob_law a e
  refine ⟨B,h,?_⟩
  filter_upwards [v] with j f k M N m s n t P
  apply f k M N m s n t
  intro x y g
  obtain ⟨q,b,u,z⟩ := ((eventually_ge_atTop k).and
    ((caper_stable x).and (caper_stable y))).exists
  have r : ridgeRoot x = ridgeRoot y := by
    rw [← u,← z,cardamom_eq (cardamom_mono b g)]
  have l : (fun i => cardamomRoot (k+i) x) = fun i => cardamomRoot (k+i) y :=
    funext fun _ => cardamom_eq (cardamom_mono (Nat.le_add_right ..) g)
  change P (ridgeRoot x) _ ↔ P (ridgeRoot y) _
  rw [r,l]

end CollatzConjecture.Ceiling.FreePrefixComparison
