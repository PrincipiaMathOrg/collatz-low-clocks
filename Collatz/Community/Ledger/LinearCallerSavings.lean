import Collatz.Community.Ledger.FreePrefixComparison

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
# A linear budget for newly closed comparisons

Continue Anton Shakov's component savings program (n-9dee0c0f3f),
using FreeLabelSavings, FreePrefixComparison and FirstLandingSurvival.

* fenugreek_linear. For arbitrary nondecreasing resolutions u and
  samples v with 9*v(i) <= 2^u(i), count the fraction through v(i)
  of n,9n-1 comparisons separate at u(i) and joined at u(i+1).
  Their sum over any finite set is bounded by an absolute constant.
* fenugreek_series. These fractions themselves are summable. This
  improves the power 20 in nigella_series and uses no two-window input.
* fenugreek_lists. The two endpoint lists may be chosen at each
  step, subject to injectivity in each and a fixed ratio of available
  prefix size to list length. They may even be chosen after all mergers.

Give each vertex x mass 1/((x+1)(x+2)). At a merger mark any class
whose mass at least doubles. Some side of each new pair is marked.
To compare different sample sizes, group them into dyadic bands,
and compare counts of all marks in a band by level sets. Couple
the bands by first entry from a common arbitrarily large prefix.
One good link preserves the entire count at all later resolutions.
Each bad link loses a linear number of marks with inverse fourth
power probability.

This result concerns sums over disjoint blocks. It does not assert
that the original fee pays linearly for any specific block. The
supply of actual mergers needed for either open step remains open.
-/

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- A fixed unit of mass on all vertices. This is separate from the
community charges on free minima. -/
noncomputable def cicelyWt (x : ℕ) : ℝ := 1/(((x:ℝ)+1)*(x+2))

lemma cicely_pos (x : ℕ) : 0 < cicelyWt x := by unfold cicelyWt;positivity

lemma cicely_budget (n : ℕ) : ∑ x ∈ range n, cicelyWt x ≤ 1 := by
  let f (i : ℕ) := 1/((i:ℝ)+1)
  have e (i : ℕ) : cicelyWt i = f i - f (i+1) := by
    unfold cicelyWt f
    push_cast
    rw [add_assoc,show (1:ℝ)+1=2 by norm_num]
    field_simp
    ring
  simp_rw [e]
  rw [sum_range_sub']
  have v : 0 ≤ f n := by unfold f;positivity
  exact (sub_le_self _ v).trans (by simp [f])

lemma cicely_sum : Summable cicelyWt :=
  summable_of_sum_range_le (fun i => (cicely_pos i).le) cicely_budget

noncomputable def cicelyPart (k x z : ℕ) : ℝ :=
  if CardamomFree k x z then cicelyWt z else 0

noncomputable def cicelyMass (k x : ℕ) := ∑' z, cicelyPart k x z

lemma cicely_part (k x z : ℕ) :
    0 ≤ cicelyPart k x z ∧ cicelyPart k x z ≤ cicelyWt z := by
  unfold cicelyPart
  split
  · exact ⟨(cicely_pos z).le,le_rfl⟩
  exact ⟨le_rfl,(cicely_pos z).le⟩

lemma cicely_summable (k x : ℕ) : Summable (cicelyPart k x) :=
  cicely_sum.of_nonneg_of_le (fun _ => (cicely_part ..).1) (fun _ => (cicely_part ..).2)

lemma cicely_range (k x : ℕ) :
    cicelyWt x ≤ cicelyMass k x ∧ cicelyMass k x ≤ 1 := by
  constructor
  · have h := (cicely_summable k x).le_tsum x fun _ _ => (cicely_part ..).1
    rwa [cicelyPart,ite_eq_left ((cardamom_equiv k).refl x)] at h
  exact ((cicely_summable k x).tsum_le_tsum (fun _ => (cicely_part ..).2)
    cicely_sum).trans (cicely_sum.tsum_le_of_sum_range_le cicely_budget)

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma cicely_same (a : CardamomFree k x y) : cicelyMass k x = cicelyMass k y := by
  have e : cicelyPart k x = cicelyPart k y := by
    funext z
    have d : CardamomFree k x z ↔ CardamomFree k y z :=
      ⟨(cardamom_equiv k).trans ((cardamom_equiv k).symm a),(cardamom_equiv k).trans a⟩
    simp only [cicelyPart,d]
  rw [cicelyMass,cicelyMass,e]

lemma cicely_mono (h : k ≤ j) (x : ℕ) : cicelyMass k x ≤ cicelyMass j x := by
  apply (cicely_summable k x).tsum_le_tsum _ (cicely_summable j x)
  intro z
  by_cases a : CardamomFree k x z
  · simp only [cicelyPart,ite_eq_left a,ite_eq_left (cardamom_mono h a),le_refl]
  rw [cicelyPart,ite_eq_right a]
  exact (cicely_part ..).1

lemma cicely_join (h : k ≤ j) (a : ¬CardamomFree k x y) (b : CardamomFree j x y) :
    cicelyMass k x + cicelyMass k y ≤ cicelyMass j x := by
  unfold cicelyMass
  rw [← (cicely_summable k x).tsum_add (cicely_summable k y)]
  apply ((cicely_summable k x).add (cicely_summable k y)).tsum_le_tsum _
    (cicely_summable j x)
  intro z
  change cicelyPart k x z + cicelyPart k y z ≤ _
  by_cases e : CardamomFree k x z
  · have u : ¬CardamomFree k y z := fun r =>
      a ((cardamom_equiv k).trans e ((cardamom_equiv k).symm r))
    simp [cicelyPart,e,u,cardamom_mono h e]
  rw [cicelyPart,ite_eq_right e,zero_add]
  by_cases f : CardamomFree k y z
  · have u := (cardamom_equiv j).trans b (cardamom_mono h f)
    simp [cicelyPart,f,u]
  rw [cicelyPart,ite_eq_right f]
  exact (cicely_part ..).1

def CicelyMark (k j x : ℕ) := 2*cicelyMass k x ≤ cicelyMass j x

lemma cicely_free (h : k ≤ j) : CarobFree k (CicelyMark k j) := by
  intro x y g
  simp only [CicelyMark,cicely_same g,cicely_same (cardamom_mono h g)]

lemma cicely_split (h : k ≤ j) (a : cardamomRoot k x ≠ cardamomRoot k y)
    (b : cardamomRoot j x = cardamomRoot j y) : CicelyMark k j x ∨ CicelyMark k j y := by
  have e : CardamomFree j x y := by
    apply (cardamom_equiv j).trans (cardamom_true j x)
    rw [b]
    exact (cardamom_equiv j).symm (cardamom_true j y)
  have f := cicely_join h (fun u => a (cardamom_eq u)) e
  unfold CicelyMark
  rw [← cicely_same e]
  by_cases v : cicelyMass k x ≤ cicelyMass k y
  · left;linarith
  right;linarith

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

noncomputable def cicelyFlag (u : ℕ → ℕ) (i x : ℕ) : ℕ :=
  if CicelyMark (u i) (u (i+1)) x then 1 else 0

noncomputable def cicelyCount (u : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) :=
  ∑ i ∈ S, cicelyFlag u i x

lemma cicely_grow {u : ℕ → ℕ} (p : Monotone u) (n x : ℕ) :
    (2:ℝ)^(cicelyCount u (range n) x)*cicelyWt x ≤ cicelyMass (u n) x := by
  induction n with
  | zero => simpa [cicelyCount] using (cicely_range (u 0) x).1
  | succ n ih =>
    rw [cicelyCount,sum_range_succ,← cicelyCount,cicelyFlag]
    split
    · rename_i h
      rw [pow_succ,mul_comm _ (2:ℝ),mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)).trans h
    exact ih.trans (cicely_mono (p (Nat.le_succ n)) _)

lemma cicely_cap {u : ℕ → ℕ} (p : Monotone u) (h : x < 2^d) (S : Finset ℕ) :
    cicelyCount u S x ≤ 2*(d+1) := by
  obtain ⟨n,l⟩ := S.bddAbove
  have t : S ⊆ range (n+1) := fun i r => mem_range.mpr (Nat.lt_succ_of_le (l r))
  have v : (2:ℝ)^cicelyCount u (range (n+1)) x ≤ ((x:ℝ)+1)*(x+2) := by
    have q := (cicely_grow p (n+1) x).trans (cicely_range ..).2
    rwa [cicelyWt,mul_one_div,div_le_iff₀ (by positivity),one_mul] at q
  have e : (x:ℝ)+2 ≤ 2^(d+1) := by
    have a : 1 ≤ (2:ℕ)^d := one_le_pow₀ (by decide)
    exact_mod_cast (show x+2 ≤ 2^(d+1) by rw [pow_succ];omega)
  calc
    cicelyCount u S x ≤ cicelyCount u (range (n+1)) x :=
      sum_le_sum_of_subset_of_nonneg t (fun _ _ _ => Nat.zero_le _)
    _ ≤ 2*(d+1) := by
      apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      rw [Nat.mul_comm,pow_mul,sq]
      exact v.trans (mul_le_mul (by linarith) e (by positivity) (by positivity))

lemma cicely_read {u : ℕ → ℕ} (p : Monotone u) {S : Finset ℕ}
    (l : ∀ i ∈ S, k ≤ u i) (g : CardamomFree k x y) :
    cicelyCount u S x = cicelyCount u S y := by
  apply sum_congr rfl
  intro i r
  have h := cicely_free (p (Nat.le_succ i)) _ _ (cardamom_mono (l i r) g)
  simp only [cicelyFlag,h]

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- First entry below H, with a value at infinity so that we may
compare the same start at two different levels. -/
noncomputable def purslaneAt (H x : ℕ) :=
  if h : ∃ t, T^[t] x < H then T^[Nat.find h] x else 0

lemma purslane_lt (h : 0 < H) (x : ℕ) : purslaneAt H x < H := by
  unfold purslaneAt
  split
  · rename_i e;exact Nat.find_spec e
  exact h

lemma purslane_value (a : T^[i] x < H) (b : ∀ s < i, H ≤ T^[s] x) :
    purslaneAt H x = T^[i] x := by
  have e : ∃ t, T^[t] x < H := ⟨i,a⟩
  have u : Nat.find e = i := le_antisymm (Nat.find_min' e a)
    (le_of_not_gt fun h => (Nat.find_spec e).not_ge (b _ h))
  rw [purslaneAt,dite_eq_left e,u]

lemma purslane_step (a : H ≤ x) : purslaneAt H (T x) = purslaneAt H x := by
  by_cases e : ∃ t, T^[t] (T x) < H
  · have u := Nat.find_spec e
    have l : ∀ s < Nat.find e, H ≤ T^[s] (T x) :=
      fun _ h => le_of_not_gt (Nat.find_min e h)
    have t : T^[Nat.find e+1] x < H := u
    rw [purslane_value u l,purslane_value t]
    · rfl
    rintro (_|s) h
    · exact a
    exact l s (Nat.succ_lt_succ_iff.mp h)
  have f : ¬∃ t, T^[t] x < H := by
    rintro ⟨_|t,b⟩
    · exact a.not_gt b
    exact e ⟨t,b⟩
  rw [purslaneAt,purslaneAt,dite_eq_right e,dite_eq_right f]

/-- Every threshold at least as high as the successful fall is reached
inside the same free class. -/
lemma purslane_before (l : 28*j < k) (v : x < 2^k)
    (w : TimedFall (80*j) k (28*j) x) (t : 2^(80*j) ≤ H) :
    CardamomFree k x (purslaneAt H x) := by
  have e : ∃ i, T^[i] x < H := ⟨w.choose,w.choose_spec.2.1.trans_le t⟩
  rw [purslaneAt,dite_eq_left e]
  exact carob_before l v w fun _ b => t.trans (le_of_not_gt (Nat.find_min e b))

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- The entire binary band fits in this prefix, even when the opening
resolution has the smallest possible value. -/
def purslaneX (d : ℕ) := 2^(d+1)-1
def purslaneH (d : ℕ) := 2^(80*(d/240))
noncomputable def purslaneY (d : ℕ) := purslaneAt (purslaneH d)

lemma purslane_size (d : ℕ) : 2^d ≤ purslaneX d ∧ purslaneX d < 2^(d+1) := by
  have : 1 ≤ (2:ℕ)^d := one_le_pow₀ (by decide)
  unfold purslaneX
  rw [pow_succ]
  omega

lemma purslane_bounds (d : ℕ) : 0 < purslaneH d ∧ purslaneH d ≤ 2^d ∧
    purslaneH d ≤ purslaneH (d+1) := by
  unfold purslaneH
  exact ⟨by positivity,Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_le_pow_right (by decide) (by omega)⟩

lemma purslane_small (d x : ℕ) : purslaneY d x < 2^d :=
  (purslane_lt (purslane_bounds d).1 x).trans_le (purslane_bounds d).2.1

def PurslaneOk (d : ℕ) :=
  TimedFall (80*(d/240)) (d+1) (28*(d/240))

lemma purslane_free (h : x ∈ Icc 1 (purslaneX d)) (e : PurslaneOk d x) :
    CardamomFree (d+1) x (purslaneY d x) ∧ CardamomFree (d+1) x (purslaneY (d+1) x) := by
  have t := ((mem_Icc.mp h).2).trans_lt (purslane_size d).2
  exact ⟨purslane_before (by omega) t e le_rfl,
    purslane_before (by omega) t e (purslane_bounds d).2.2⟩

lemma purslane_rate (P : ℕ → Prop) (N : ℕ) :
    0 ≤ positiveStartsFraction P N ∧ positiveStartsFraction P N ≤ 1 := by
  rw [← population_rate]
  refine ⟨by positivity,?_⟩
  rcases Nat.eq_zero_or_pos N with rfl|u
  · simp
  rw [div_le_iff₀ (by positivity),one_mul]
  have h : population P N ⊆ Icc 1 N := fun _ e => (crest_pop.mp e).1
  exact_mod_cast (card_le_card h).trans (by simp : (Icc 1 N).card ≤ N)

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- A stable event at the upper entry is comparable with any event on
the band that agrees with it when the lower entry was fast enough. -/
def PurslaneCompare (d : ℕ) (b : ℝ) :=
  ∀ M : ℕ, 2^d ≤ M → ∀ P Q : ℕ → Prop, facetStable (purslaneH (d+1)) Q →
    (∀ x ∈ Icc 1 (purslaneX d), PurslaneOk d x → (P x ↔ Q x)) →
    positiveStartsFraction P (purslaneX d) ≤ 2*positiveStartsFraction Q M + b ∧
    positiveStartsFraction Q M ≤ 2*positiveStartsFraction P (purslaneX d) + b

lemma purslane_more {a b : ℝ} (h : PurslaneCompare d a) (l : a ≤ b) :
    PurslaneCompare d b := by
  intro M v P Q s t
  obtain ⟨x,y⟩ := h M v P Q s t
  exact ⟨x.trans (by gcongr),y.trans (by gcongr)⟩

lemma purslane_one (d : ℕ) : PurslaneCompare d 1 := by
  intro M _ P Q _ _
  have s := purslane_rate P (purslaneX d)
  have t := purslane_rate Q M
  constructor <;> linarith

lemma purslane_transfer (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ d : ℕ, d/240 = j →
      PurslaneCompare d (B/(j:ℝ)^a) := by
  obtain ⟨B,h,v⟩ := sesame_time
  obtain ⟨D,C,_,c,w⟩ := pool_law a (show (0:ℝ) < 1/(2+1) by norm_num)
  refine ⟨2*B+3*C,by positivity,?_⟩
  filter_upwards [carob_size a,eventually_ge_atTop D,eventually_ge_atTop 1] with j f z u
  intro d hj M m P Q s t
  have r : positiveStartsFraction (fun x => ¬PurslaneOk d x) (purslaneX d) ≤
      B/(j:ℝ)^a := by
    refine le_trans ?_ (div_le_div_of_nonneg_left h.le (by positivity) f)
    have l := (show 0 < (2:ℕ)^d by positivity).trans_le (purslane_size d).1
    rw [← population_rate,div_le_iff₀ (by positivity)]
    unfold PurslaneOk
    rw [hj]
    exact v _ _ _ u (purslane_size d).2
  obtain ⟨ρ,q⟩ := facet_mean s
  have g (N : ℕ) (e : 2^d ≤ N) :
      |positiveStartsFraction Q N-ρ| ≤ 1/(2+1)*ρ+C/(j:ℝ)^a := by
    have l : 2^(4*(40*j))*purslaneH (d+1) ≤ N := by
      unfold purslaneH
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans e
    have b := w (40*j) N _ (by omega) ((Nat.pow_le_pow_right (by decide) (by omega)).trans e)
      l Q s _ q
    exact b.trans (add_le_add le_rfl (div_le_div_of_nonneg_left c.le
      (by positivity) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _)))
  have i := g (purslaneX d) (purslane_size d).1
  have o := g M m
  have y := (carob_compare t).trans r
  have b := (carob_compare (R:=PurslaneOk d) (fun x f e => (t x f e).symm)).trans r
  rw [add_div,mul_div_assoc,mul_div_assoc]
  constructor
  · linarith only [carob_algebra (by norm_num : (0:ℝ)<1) i o,y,
      show 0 ≤ B/(j:ℝ)^a by positivity]
  linarith only [carob_algebra (by norm_num : (0:ℝ)<1) o i,b]

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

noncomputable def purslaneError (B : ℝ) (d : ℕ) := B/((d:ℝ)+1)^4

lemma purslane_error (h : 0 ≤ B) (d : ℕ) : 0 ≤ purslaneError B d := by
  unfold purslaneError
  positivity

theorem purslane_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℕ, PurslaneCompare d (purslaneError B d) := by
  obtain ⟨B,h,t⟩ := purslane_transfer 4
  obtain ⟨D,s⟩ := eventually_atTop.mp (t.and (eventually_ge_atTop 1))
  let C := (240*((D:ℝ)+1))^4
  have p : 0 < C := by unfold C;positivity
  refine ⟨C+B*480^4,by positivity,?_⟩
  intro d
  let j := d/240
  by_cases a : D ≤ j
  · have l := (s j a).2
    have e : (d:ℝ)+1 ≤ 480*j := by
      exact_mod_cast (show d+1 ≤ 480*j by dsimp [j] at *;omega)
    apply purslane_more ((s j a).1 d rfl)
    rw [purslaneError,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ B*(480*(j:ℝ))^4 := by gcongr
      _ = B*480^4*(j:ℝ)^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left p.le) (by positivity)
  have e : (d:ℝ)+1 ≤ 240*((D:ℝ)+1) := by
    exact_mod_cast (show d+1 ≤ 240*(D+1) by dsimp [j] at a;omega)
  apply purslane_more (purslane_one d)
  rw [purslaneError,le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_left₀ (by positivity) e _).trans (le_add_of_nonneg_right (by positivity))

def PurslaneBreak (d x : ℕ) :=
  ¬ CardamomFree (d+1) (purslaneY d x) (purslaneY (d+1) x)

lemma purslane_link (h : PurslaneCompare d B) (s : 2^d ≤ M) :
    positiveStartsFraction (PurslaneBreak d) M ≤ B := by
  have z : facetStable (purslaneH (d+1)) (PurslaneBreak d) := by
    intro x g
    simp only [PurslaneBreak,purslaneY,purslane_step g,
      purslane_step ((purslane_bounds d).2.2.trans g)]
  have l := (h M s (fun _ => False) _ z (by
    intro x a b
    obtain ⟨u,v⟩ := purslane_free a b
    exact iff_of_false id (not_not.mpr ((cardamom_equiv _).trans
      ((cardamom_equiv _).symm u) v)))).2
  simpa [positiveStartsFraction] using l

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

noncomputable def purslaneAvg (f : ℕ → ℕ) (N : ℕ) :=
  (∑ x ∈ Icc 1 N, (f x:ℝ)) / N

lemma purslane_pos (f : ℕ → ℕ) (N : ℕ) : 0 ≤ purslaneAvg f N := by
  unfold purslaneAvg
  positivity

lemma purslane_add (f g : ℕ → ℕ) (N : ℕ) :
    purslaneAvg (fun x => f x + g x) N = purslaneAvg f N + purslaneAvg g N := by
  simp only [purslaneAvg,Nat.cast_add,sum_add_distrib,add_div]

lemma purslane_const (b N : ℕ) : purslaneAvg (fun _ => b) N ≤ b := by
  rcases Nat.eq_zero_or_pos N with rfl|u
  · simp [purslaneAvg]
  rw [purslaneAvg,div_le_iff₀ (by positivity)]
  simp [mul_comm]

lemma purslane_le {f g : ℕ → ℕ} (h : ∀ x, f x ≤ g x) (N : ℕ) :
    purslaneAvg f N ≤ purslaneAvg g N :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => Nat.cast_le.mpr (h x))) (by positivity)

lemma purslane_ind (P : ℕ → Prop) (N : ℕ) :
    purslaneAvg (fun x => if P x then 1 else 0) N = positiveStartsFraction P N := by
  rw [purslaneAvg,← population_rate]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_boole,population]

lemma purslane_freq (P : ℕ → Prop) (b N : ℕ) :
    purslaneAvg (fun x => if P x then b else 0) N = b*positiveStartsFraction P N := by
  rw [purslaneAvg,← population_rate,← mul_div_assoc]
  simp only [Nat.cast_ite,Nat.cast_zero,← sum_filter,sum_const,nsmul_eq_mul,population,mul_comm]

lemma purslane_swap (f : ℕ → ℕ → ℕ) (S : Finset ℕ) (N : ℕ) :
    (∑ i ∈ S, purslaneAvg (f i) N) = purslaneAvg (fun x => ∑ i ∈ S, f i x) N := by
  simp only [purslaneAvg,← sum_div,Nat.cast_sum]
  rw [sum_comm]

lemma purslane_levels (f : ℕ → ℕ) (l : ∀ x ∈ Icc 1 N, f x ≤ L) :
    (∑ i ∈ range L, positiveStartsFraction (fun x => i < f x) N) = purslaneAvg f N := by
  have g (i : ℕ) : (population (fun x => i < f x) N).card =
      ∑ x ∈ Icc 1 N, if i < f x then 1 else 0 := by
    rw [← card_filter]
    exact congrArg Finset.card (by ext;simp [population])
  simp_rw [← population_rate,g,Nat.cast_sum]
  rw [← sum_div,sum_comm,purslaneAvg]
  congr 1
  apply sum_congr rfl
  intro x e
  have t : (range L).filter (fun i => i < f x) = range (f x) := by
    ext i
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le (l x e)
  rw [← Nat.cast_sum,sum_boole,t,card_range,Nat.cast_id]

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

def purslaneCap (d : ℕ) := 2*(d+2)

/-- Charge all the selected blocks in a binary band at once. The
number of separate errors is bounded by the maximum possible count
for one start, independently of the size of the selected list. -/
theorem purslane_cost {u : ℕ → ℕ} (p : Monotone u) (l : ∀ i ∈ S, d+1 ≤ u i)
    (h : PurslaneCompare d B) (s : 2^d ≤ M) :
    purslaneAvg (cicelyCount u S) (purslaneX d) ≤
      2*purslaneAvg (fun x => cicelyCount u S (purslaneY d x)) M + purslaneCap d * B := by
  let f := cicelyCount u S
  have v (x) (a : x ∈ Icc 1 (purslaneX d)) : f x ≤ purslaneCap d :=
    cicely_cap p ((mem_Icc.mp a).2.trans_lt (purslane_size d).2) S
  have w (x) (_ : x ∈ Icc 1 M) : f (purslaneY d x) ≤ purslaneCap d :=
    (cicely_cap p (purslane_small d x) S).trans (by unfold purslaneCap;omega)
  have e (i : ℕ) : positiveStartsFraction (fun x => i < f x) (purslaneX d) ≤
      2*positiveStartsFraction (fun x => i < f (purslaneY d x)) M + B := by
    refine (h M s _ _ ?_ ?_).1
    · intro x a
      simp only [purslaneY,purslane_step ((purslane_bounds d).2.2.trans a)]
    intro x a b
    rw [show f x = f (purslaneY d x) from cicely_read p l (purslane_free a b).1]
  have z := sum_le_sum (s:=range (purslaneCap d)) fun i _ => e i
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    purslane_levels f v,purslane_levels (fun x => f (purslaneY d x)) w] at z
  exact z

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- The selected list can use arbitrarily many later resolutions.
On a good link all its charges are unchanged at once. -/
theorem purslane_shift {u : ℕ → ℕ} (p : Monotone u) (l : ∀ i ∈ S, d+1 ≤ u i)
    (h : PurslaneCompare d B) (s : 2^d ≤ M) :
    purslaneAvg (fun x => cicelyCount u S (purslaneY (d+1) x)) M ≤
      purslaneAvg (fun x => cicelyCount u S (purslaneY d x)) M + purslaneCap d * B := by
  let f := cicelyCount u S
  let r (x : ℕ) := if PurslaneBreak d x then purslaneCap d else 0
  have t (x : ℕ) : f (purslaneY (d+1) x) ≤ f (purslaneY d x) + r x := by
    unfold r
    split
    · exact (cicely_cap p (purslane_small (d+1) x) S).trans (Nat.le_add_left _ _)
    rename_i e
    have q := cicely_read p l (not_not.mp e)
    exact le_of_eq (by rw [add_zero];exact q.symm)
  refine (purslane_le t M).trans ?_
  rw [purslane_add _ r]
  apply add_le_add le_rfl
  rw [show purslaneAvg r M = _ from purslane_freq (PurslaneBreak d) (purslaneCap d) M]
  exact mul_le_mul_of_nonneg_left (purslane_link h s) (by positivity)

noncomputable def purslaneFee (B : ℝ) (d : ℕ) :=
  (purslaneCap d:ℝ)*purslaneError B d

lemma purslane_fee (h : 0 ≤ B) :
    (∀ d, 0 ≤ purslaneFee B d) ∧ Summable (purslaneFee B) := by
  have p (d : ℕ) : 0 ≤ purslaneFee B d :=
    mul_nonneg (by positivity) (purslane_error h _)
  have w : Summable (fun n : ℕ => 1/((n:ℝ)+1)^3) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  refine ⟨p,(w.mul_left (4*B)).of_nonneg_of_le p ?_⟩
  intro d
  unfold purslaneFee purslaneCap purslaneError
  push_cast
  field_simp
  nlinarith

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- The expected number of marks at a single sample size. -/
noncomputable def fenugreekRate (u v : ℕ → ℕ) (i : ℕ) :=
  positiveStartsFraction (CicelyMark (u i) (u (i+1))) (v i)

noncomputable def fenugreekBand (v : ℕ → ℕ) (S : Finset ℕ) (d : ℕ) :=
  S.filter (fun i => (v i).log2 = d)

noncomputable def fenugreekTail (v : ℕ → ℕ) (S : Finset ℕ) (d : ℕ) :=
  S.filter (fun i => d ≤ (v i).log2)

lemma fenugreek_split {u v : ℕ → ℕ} (S : Finset ℕ) (d x : ℕ) :
    cicelyCount u (fenugreekBand v S d) x + cicelyCount u (fenugreekTail v S (d+1)) x =
      cicelyCount u (fenugreekTail v S d) x := by
  unfold cicelyCount fenugreekBand fenugreekTail
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : (v i).log2 = d
  · simp [e]
  have t : d+1 ≤ (v i).log2 ↔ d ≤ (v i).log2 := by omega
  simp [e,t]

lemma fenugreek_single {u v : ℕ → ℕ} (h : 0 < v i) (e : (v i).log2 = d) :
    fenugreekRate u v i ≤
      2*positiveStartsFraction (CicelyMark (u i) (u (i+1))) (purslaneX d) := by
  have t : 2^d ≤ v i := by rw [← e,Nat.log2_eq_log_two];exact Nat.pow_log_le_self _ h.ne'
  have r := Nat.lt_log2_self (n:=v i)
  rw [e] at r
  let P := CicelyMark (u i) (u (i+1))
  have g : population P (v i) ⊆ population P (purslaneX d) := by
    intro x z
    obtain ⟨m,l⟩ := crest_pop.mp z
    exact crest_pop.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp m).1,(mem_Icc.mp m).2.trans
      (by unfold purslaneX;omega)⟩,l⟩
  have a : 0 < purslaneX d := lt_of_lt_of_le (by positivity) (purslane_size d).1
  have b : (purslaneX d:ℝ) ≤ 2*v i := by
    have := (purslane_size d).2
    rw [pow_succ] at this
    exact_mod_cast (show purslaneX d ≤ 2*v i by omega)
  rw [fenugreekRate,← population_rate,← population_rate,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ((population P (purslaneX d)).card:ℝ)*(2*v i) :=
      mul_le_mul (by exact_mod_cast card_le_card g) b (by positivity) (by positivity)
    _ = _ := by unfold P;ring

lemma fenugreek_band {u v : ℕ → ℕ} (a : ∀ i ∈ S, 0 < v i) (d : ℕ) :
    ∑ i ∈ fenugreekBand v S d, fenugreekRate u v i ≤
      2*purslaneAvg (cicelyCount u (fenugreekBand v S d)) (purslaneX d) := by
  refine (sum_le_sum (s:=fenugreekBand v S d) (fun i e =>
    fenugreek_single (u:=u) (a i (mem_filter.mp e).1) (mem_filter.mp e).2)).trans_eq ?_
  rw [← mul_sum]
  simp_rw [← purslane_ind]
  exact congrArg (fun z : ℝ => 2*z)
    (purslane_swap (cicelyFlag u) (fenugreekBand v S d) (purslaneX d))

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

noncomputable def fenugreekFuture (u v : ℕ → ℕ) (S : Finset ℕ) (M d : ℕ) :=
  purslaneAvg (fun x => cicelyCount u (fenugreekTail v S d) (purslaneY d x)) M

lemma fenugreek_initial {u : ℕ → ℕ} (p : Monotone u) (v : ℕ → ℕ) (S : Finset ℕ) (M : ℕ) :
    fenugreekFuture u v S M 0 ≤ 2 := by
  refine le_trans (purslane_le (g:=fun _ => 2) (fun x => ?_) M) ?_
  · exact cicely_cap p (purslane_small 0 x) _
  simpa using purslane_const 2 M

/-- All sample sizes within a band use one error for the whole
count, then one error to pass the remaining count to the next band. -/
theorem fenugreek_step {u v : ℕ → ℕ} (p : Monotone u)
    (a : ∀ i ∈ S, 0 < v i) (b : ∀ i ∈ S, v i < 2^u i)
    (h : PurslaneCompare d (purslaneError B d)) (s : 2^d ≤ M) :
    ∑ i ∈ fenugreekBand v S d, fenugreekRate u v i ≤
      4*(fenugreekFuture u v S M d - fenugreekFuture u v S M (d+1)) +
      6*purslaneFee B d := by
  have l (i) (e : i ∈ S) : (v i).log2 < u i := (Nat.log2_lt (a i e).ne').mpr (b i e)
  have f : ∀ i ∈ fenugreekBand v S d, d+1 ≤ u i := by
    intro i r
    obtain ⟨e,z⟩ := mem_filter.mp r
    have := l i e
    omega
  have g : ∀ i ∈ fenugreekTail v S (d+1), d+1 ≤ u i := by
    intro i r
    obtain ⟨e,z⟩ := mem_filter.mp r
    exact z.trans (l i e).le
  have v₁ := fenugreek_band (u:=u) a d
  have v₂ := purslane_cost p f h s
  have v₃ := purslane_shift p g h s
  have r := purslane_add
    (fun x => cicelyCount u (fenugreekBand v S d) (purslaneY d x))
    (fun x => cicelyCount u (fenugreekTail v S (d+1)) (purslaneY d x)) M
  simp only [fenugreek_split] at r
  unfold fenugreekFuture purslaneFee
  linarith only [v₁,v₂,v₃,r]

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

lemma fenugreek_finite {u v : ℕ → ℕ} (p : Monotone u)
    (a : ∀ i ∈ S, 0 < v i) (b : ∀ i ∈ S, v i < 2^u i)
    (h : ∀ d, PurslaneCompare d (purslaneError B d)) (e : 0 ≤ B) :
    ∑ i ∈ S, fenugreekRate u v i ≤ 8 + 6*∑' d, purslaneFee B d := by
  let L := S.sup (fun i => (v i).log2) + 1
  let F := fenugreekFuture u v S (2^L)
  have f (i) (z : i ∈ S) : (v i).log2 ∈ range L :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=fun i => (v i).log2) z))
  have g : F 0 ≤ 2 := fenugreek_initial p _ _ _
  have t : 0 ≤ F L := purslane_pos _ _
  obtain ⟨w,r⟩ := purslane_fee e
  calc
    _ = ∑ d ∈ range L, ∑ i ∈ fenugreekBand v S d, fenugreekRate u v i :=
      (sum_fiberwise_of_maps_to f _).symm
    _ ≤ ∑ d ∈ range L, (4*(F d-F (d+1)) + 6*purslaneFee B d) := by
      exact sum_le_sum fun d l => fenugreek_step p a b (h d)
        (Nat.pow_le_pow_right (by decide) (mem_range.mp l).le)
    _ = 4*(F 0-F L) + 6*∑ d ∈ range L, purslaneFee B d := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,sum_range_sub']
    _ ≤ _ := by linarith only [g,t,r.sum_le_tsum (range L) (fun d _ => w d)]

/-- Any positive sample strictly below each opening ceiling is
allowed. A zero sample has zero charge and needs no opening room. -/
theorem fenugreek_total :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℕ → ℕ, Monotone u → (∀ i, v i < 2^u i) →
      ∀ S : Finset ℕ, ∑ i ∈ S, fenugreekRate u v i ≤ C := by
  obtain ⟨B,h,t⟩ := purslane_uniform
  have r : 0 ≤ ∑' d, purslaneFee B d := tsum_nonneg (purslane_fee h.le).1
  refine ⟨8+6*∑' d, purslaneFee B d,by positivity,?_⟩
  intro u v p a S
  let A := S.filter fun i => 0 < v i
  have q : ∑ i ∈ S, fenugreekRate u v i = ∑ i ∈ A, fenugreekRate u v i := by
    symm
    refine sum_subset (filter_subset ..) ?_
    intro i f z
    have e : v i = 0 := Nat.eq_zero_of_not_pos fun s => z (mem_filter.mpr ⟨f,s⟩)
    simp [fenugreekRate,e,positiveStartsFraction]
  rw [q]
  exact fenugreek_finite p (fun _ z => (mem_filter.mp z).2) (fun i _ => a i) t h.le

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- The pairing can be redesigned at every step. Each list must
have distinct entries, but the two lists may overlap. -/
def FenugreekNew (f g : ℕ → ℕ) (k j n : ℕ) :=
  cardamomRoot k (f n) ≠ cardamomRoot k (g n) ∧
  cardamomRoot j (f n) = cardamomRoot j (g n)

def FenugreekList (f : ℕ → ℕ) (N M : ℕ) :=
  Set.MapsTo f (↑(Icc 1 N : Finset ℕ)) (↑(Icc 1 M : Finset ℕ)) ∧
  Set.InjOn f (↑(Icc 1 N : Finset ℕ))

lemma fenugreek_map {f : ℕ → ℕ} (a : FenugreekList f N M)
    (w : ∀ i ∈ S, i ∈ Icc 1 N ∧ P (f i)) :
    S.card ≤ (population P M).card := by
  refine card_le_card_of_injOn f ?_ ?_
  · intro i e
    exact crest_pop.mpr ⟨a.1 (w _ e).1,(w _ e).2⟩
  intro i e j r l
  exact a.2 (w _ e).1 (w _ r).1 l

lemma fenugreek_pairs {f g : ℕ → ℕ} (h : k ≤ j) (a : FenugreekList f N M)
    (b : FenugreekList g N M) :
    (population (FenugreekNew f g k j) N).card ≤
      2*(population (CicelyMark k j) M).card := by
  let S := population (FenugreekNew f g k j) N
  let A := S.filter fun i => CicelyMark k j (f i)
  have l : A.card ≤ (population (CicelyMark k j) M).card := by
    refine fenugreek_map a ?_
    intro i e
    obtain ⟨r,z⟩ := mem_filter.mp e
    exact ⟨(crest_pop.mp r).1,z⟩
  have t : (S \ A).card ≤ (population (CicelyMark k j) M).card := by
    refine fenugreek_map b ?_
    intro i e
    obtain ⟨r,z⟩ := mem_sdiff.mp e
    obtain ⟨w,u,v⟩ := crest_pop.mp r
    exact ⟨w,(cicely_split h u v).resolve_left fun x => z (mem_filter.mpr ⟨r,x⟩)⟩
  have d : (S \ A).card + A.card = S.card := card_sdiff_add_card_eq_card (filter_subset ..)
  change S.card ≤ _
  omega

lemma fenugreek_compare {f g : ℕ → ℕ} (h : k ≤ j) (a : FenugreekList f N M)
    (b : FenugreekList g N M) (l : M ≤ L*N) :
    positiveStartsFraction (FenugreekNew f g k j) N ≤
      2*L*positiveStartsFraction (CicelyMark k j) M := by
  have z := fenugreek_pairs h a b
  rw [← population_rate,← population_rate]
  rcases Nat.eq_zero_or_pos N with rfl|e
  · simp [population]
    positivity
  rcases Nat.eq_zero_or_pos M with rfl|t
  · have w : f 1 ∈ Icc 1 0 := a.1 (show 1 ∈ Icc 1 N from mem_Icc.mpr ⟨le_rfl,e⟩)
    simp at w
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast ((Nat.mul_le_mul z l).trans_eq (by ring))

end CollatzConjecture.Ceiling.LinearCallerSavings

namespace CollatzConjecture.Ceiling.LinearCallerSavings
open Finset Filter Topology InvariantDensity TaoDensity FreePrefixComparison FreeLabelSavings PermanentComponentFees CallerMinimumCharge MovingArrowThreshold DiagonalVisibility ComponentContrast PrefixLandingLaw FirstLandingSurvival BulkComponentLaw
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

/-- Both injective endpoint lists can depend on the block and its
entire merger history. The constant depends only on the ratio cap. -/
theorem fenugreek_lists (L : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (u v w : ℕ → ℕ) (f g : ℕ → ℕ → ℕ), Monotone u →
      (∀ i, w i < 2^u i) → (∀ i, w i ≤ L*v i) →
      (∀ i, FenugreekList (f i) (v i) (w i)) →
      (∀ i, FenugreekList (g i) (v i) (w i)) →
      ∀ S : Finset ℕ,
        ∑ i ∈ S, positiveStartsFraction (FenugreekNew (f i) (g i) (u i) (u (i+1))) (v i) ≤ B := by
  obtain ⟨C,c,h⟩ := fenugreek_total
  refine ⟨2*L*C+1,by positivity,?_⟩
  intro u v w f g p a b r t S
  refine (sum_le_sum (s:=S) (fun i _ =>
    fenugreek_compare (p (Nat.le_succ i)) (r i) (t i) (b i))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (h u w p a S) (by positivity : 0 ≤ (2:ℝ)*L)).trans
    (le_add_of_nonneg_right zero_le_one)

/-- The total newly closed fraction has a uniform linear budget.
Use arbitrary nondecreasing resolutions and a new eligible sample
at each block. This estimate does not require the two-window input. -/
theorem fenugreek_linear :
    ∃ B : ℝ, 0 < B ∧ ∀ u v : ℕ → ℕ, Monotone u → (∀ i, 9*v i ≤ 2^u i) →
      ∀ S : Finset ℕ,
        ∑ i ∈ S, positiveStartsFraction (NigellaClosed (u i) (u (i+1))) (v i) ≤ B := by
  obtain ⟨B,h,t⟩ := fenugreek_lists 9
  refine ⟨B,h,?_⟩
  intro u v p a S
  refine t u v (fun i => 9*v i-1) (fun _ x => x) (fun _ x => 9*x-1) p ?_
    (fun _ => Nat.sub_le ..) ?_ ?_ S
  · intro i
    have := a i
    have : 0 < (2:ℕ)^u i := by positivity
    omega
  · intro i
    refine ⟨?_,fun _ _ _ _ e => e⟩
    intro x e
    obtain ⟨s,r⟩ := mem_Icc.mp e
    change x ∈ Icc 1 (9*v i-1)
    exact mem_Icc.mpr ⟨s,by omega⟩
  intro i
  constructor
  · intro x e
    obtain ⟨s,r⟩ := mem_Icc.mp e
    change 9*x-1 ∈ Icc 1 (9*v i-1)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  intro x e y w r
  have := (mem_Icc.mp e).1
  have := (mem_Icc.mp w).1
  dsimp at r
  omega

theorem fenugreek_series {u v : ℕ → ℕ} (p : Monotone u) (b : ∀ i, 9*v i ≤ 2^u i) :
    Summable fun i => positiveStartsFraction (NigellaClosed (u i) (u (i+1))) (v i) := by
  obtain ⟨B,_,h⟩ := fenugreek_linear
  exact summable_of_sum_range_le (fun _ => (purslane_rate ..).1) (fun n => h u v p b (range n))

end CollatzConjecture.Ceiling.LinearCallerSavings
