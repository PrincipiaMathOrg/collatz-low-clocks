import Collatz.Community.Ledger.TwoClassSampleMarkers
import Collatz.Community.Ledger.UniformPairApproximation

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
# Two label histograms and certified deletion on finite paths

The square limit in item 3 of n-f20ee643ce for the ordinary graph.
High markers use TwoClassSampleMarkers. In the absence of a hit
use the first repeated vertex if originally seen at positive time
and different from 4. Count agreements with respective weights 1
and 2. A small exceptional set on starts works uniformly for both
types, unequal dates, and all deletions of certified bounded sites.

tobine_weight compares arbitrary pair weights to the same weights
on full paths. tobine_identity and tobine_test give the histogram
limit for independent starts. tobine_zero allows any finite repeat
search at the markers. Vanishing of the score is open.
-/

namespace CollatzConjecture.Ceiling.FiniteMarkerHistograms
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassSampleMarkers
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

/-- The first repeated vertex is seen at dates i and j.
There is no repeat through date j-1. -/
def TobineFirst (t x i j : ℕ) :=
  i < j ∧ j ≤ t ∧ collatzStep^[i] x = collatzStep^[j] x ∧
  ∀ k l : ℕ, k < l → l < j → collatzStep^[k] x ≠ collatzStep^[l] x

lemma tobine_first (h : LawnRepeat t x) : ∃ i j, TobineFirst t x i j := by
  have p : ∃ j ≤ t, ∃ i < j, collatzStep^[i] x = collatzStep^[j] x := by
    obtain ⟨i,j,u,v,w⟩ := h
    exact ⟨j,v,i,u,w⟩
  obtain ⟨a,i,b,c⟩ := Nat.find_spec p
  exact ⟨i,Nat.find p,b,a,c,fun k l d e f => Nat.find_min p e ⟨e.le.trans a,k,d,f⟩⟩

lemma tobine_door (q : TobineFirst t x (i+1) j) : Door (collatzStep^[i] x) := by
  obtain ⟨a,_,b,c⟩ := q
  have u : Cyclic (collatzStep^[i+1] x) :=
    ⟨j-(i+1),by omega,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel a.le,b]⟩
  rw [Function.iterate_succ_apply'] at b u
  refine ⟨fun d => ?_,u⟩
  apply c i (j-1) (by omega) (by omega)
  apply d.injective (d.forward (show reachesTarget (collatzStep^[j-1] x)
    (collatzStep^[i] x) from ⟨j-1-i,by rw [← Function.iterate_add_apply,
    Nat.sub_add_cancel (by omega : i ≤ j-1)]⟩))
  rw [b,← Function.iterate_succ_apply' collatzStep,show (j-1).succ=j by omega]

lemma tobine_from_cycle (p : reachesTarget a x) (q : Door a)
    (d : TobineFirst t x i j) : 1 ≤ i := by
  by_contra! h
  have f : i = 0 := by omega
  subst i
  have v : Cyclic x := ⟨j,d.1,d.2.2.1.symm⟩
  exact q.1 (v.forward p)

lemma tobine_inj (p : Door a) (q : Door b) (e : collatzStep a = collatzStep b) :
    a = b := by
  have c := p.2
  obtain ⟨_|i,t,u⟩ := p.2
  · omega
  let z := collatzStep^[i] (collatzStep a)
  have f : collatzStep z = collatzStep a := by
    rwa [Function.iterate_succ_apply'] at u
  have d : Cyclic z := c.forward ⟨i,rfl⟩
  have r : z ≠ a := fun g => p.1 (g ▸ d)
  have s : z ≠ b := fun g => q.1 (g ▸ d)
  have lemma₀ (a b z : ℕ) (f : collatzStep z = collatzStep a)
      (e : collatzStep a = collatzStep b) (r : z ≠ a) (s : z ≠ b) : a = b := by
    simp only [collatzStep,Nat.even_iff] at f e
    split_ifs at f e <;> omega
  exact lemma₀ a b z f e r s

end CollatzConjecture.Ceiling.FiniteMarkerHistograms

namespace CollatzConjecture.Ceiling.FiniteMarkerHistograms
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassSampleMarkers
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

lemma tobine_pos (p : Door a) : collatzStep a ≠ 0 := by
  intro l
  have r : a = 0 := by
    simp only [collatzStep,Nat.even_iff] at l
    split at l <;> omega
  subst a
  exact p.1 ⟨1,by decide,by decide⟩

lemma tobine_four (p : Door a) : collatzStep a = 4 ↔ a = 8 :=
  ⟨fun h => tobine_inj p main_door (h.trans (by decide)),by rintro rfl;decide⟩

def TobineTag (t x z : ℕ) :=
  ∃ i j, TobineFirst t x (i+1) j ∧ collatzStep^[i+1] x = z ∧ z ≠ 4

def TobineDoor (x z : ℕ) :=
  ∃ a, reachesTarget a x ∧ Door a ∧ a ≠ 8 ∧ collatzStep a = z

lemma tobine_spec :
    TobineTag t x z ↔ LawnRepeat t x ∧ TobineDoor x z := by
  constructor
  · rintro ⟨i,j,h,b,c⟩
    have d := tobine_door h
    rw [Function.iterate_succ_apply'] at b
    exact ⟨⟨i+1,j,h.1,h.2.1,h.2.2.1⟩,_,⟨i,rfl⟩,d,
      fun e => c (b.symm.trans ((tobine_four d).mpr e)),b⟩
  rintro ⟨h,a,m,d,e,rfl⟩
  obtain ⟨i,j,g⟩ := tobine_first h
  have u := tobine_from_cycle m d g
  obtain _|i := i
  · omega
  have q := door_unique (tobine_door g) d (show reachesTarget (collatzStep^[i] x) x
    from ⟨i,rfl⟩) m
  exact ⟨i,j,g,by rw [Function.iterate_succ_apply',q],fun f => e ((tobine_four d).mp f)⟩

lemma tobine_unique (p : TobineDoor x u) (q : TobineDoor x v) : u = v := by
  obtain ⟨a,g,c,_,rfl⟩ := p
  obtain ⟨b,h,d,_,rfl⟩ := q
  exact congrArg _ (door_unique c d g h)

lemma tobine_nonzero (p : TobineDoor x z) : z ≠ 0 := by
  obtain ⟨a,_,d,_,rfl⟩ := p
  exact tobine_pos d

lemma tobine_common :
    (∃ z, TobineDoor x z ∧ TobineDoor y z) ↔ OtherFork (Common x y) := by
  rw [other_door]
  constructor
  · rintro ⟨_,⟨a,g,c,p,rfl⟩,b,h,d,_,e⟩
    have r := tobine_inj d c e
    subst b
    exact ⟨a,⟨g,h⟩,c,p⟩
  rintro ⟨a,g,c,p⟩
  exact ⟨_,⟨a,g.1,c,p,rfl⟩,a,g.2,c,p,rfl⟩

end CollatzConjecture.Ceiling.FiniteMarkerHistograms

namespace CollatzConjecture.Ceiling.FiniteMarkerHistograms
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassSampleMarkers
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

/-- High markers have priority. Zero means no repeat label. -/
noncomputable def tobineCode (A : Finset ℕ) (t x : ℕ) :=
  if h : velluteRead A t x = 0 ∧ ∃ z, TobineTag t x z
  then Nat.find h.2 else 0

def TobineMatch (A : Finset ℕ) (s t x y : ℕ) :=
  tobineCode A s x ≠ 0 ∧ tobineCode A s x = tobineCode A t y

lemma tobine_tag (p : tobineCode A t x ≠ 0) :
    velluteRead A t x = 0 ∧ TobineDoor x (tobineCode A t x) := by
  unfold tobineCode at p ⊢
  split_ifs at p ⊢ with h
  · exact ⟨h.1,(tobine_spec.mp (Nat.find_spec h.2)).2⟩
  exact False.elim (p rfl)

lemma tobine_eq (a : velluteRead A t x = 0) (v : LawnRepeat t x) (q : TobineDoor x z) :
    tobineCode A t x = z := by
  have h : velluteRead A t x = 0 ∧ ∃ z, TobineTag t x z :=
    ⟨a,z,tobine_spec.mpr ⟨v,q⟩⟩
  rw [tobineCode,dite_eq_left h]
  exact tobine_unique (tobine_spec.mp (Nat.find_spec h.2)).2 q

/-- A nonzero cycle label is sound even on the shortest clock. -/
theorem tobine_sound (d : TobineMatch A s t x y) : OtherFork (Common x y) := by
  have u := (tobine_tag d.1).2
  have v := (tobine_tag (show tobineCode A t y ≠ 0 from d.2 ▸ d.1)).2
  rw [d.2] at u
  exact tobine_common.mp ⟨_,u,v⟩

lemma tobine_bound (p : TobineDoor x z) : Bounded x := by
  obtain ⟨a,v,d,_,rfl⟩ := p
  exact (ancestor_bounded (follows v (show reachesTarget (collatzStep a) a
    from ⟨1,rfl⟩))).mpr d.2.bounded

def TobineGood (A : Finset ℕ) (t x : ℕ) :=
  (velluteRead A t x ≠ 0 ↔ ¬Bounded x) ∧ (Bounded x → LawnRepeat t x)

lemma tobine_complete (p : TobineGood A t x) (h : TobineDoor x z) :
    tobineCode A t x = z :=
  tobine_eq (by_contra fun q => p.1.mp q (tobine_bound h)) (p.2 (tobine_bound h)) h

lemma tobine_pair (p : TobineGood A s x) (q : TobineGood A t y) :
    TobineMatch A s t x y ↔ OtherFork (Common x y) := by
  refine ⟨tobine_sound,?_⟩
  intro u
  obtain ⟨z,h,r⟩ := tobine_common.mpr u
  unfold TobineMatch
  rw [tobine_complete p h,tobine_complete q r]
  exact ⟨tobine_nonzero h,rfl⟩

end CollatzConjecture.Ceiling.FiniteMarkerHistograms

namespace CollatzConjecture.Ceiling.FiniteMarkerHistograms
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassSampleMarkers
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

lemma tobine_lift (a : LawnRepeat K (collatzStep^[i] x)) (h : i+K ≤ t) :
    LawnRepeat t x := by
  obtain ⟨j,l,p,q,c⟩ := a
  exact ⟨j+i,l+i,by omega,by omega,by rw [Function.iterate_add_apply,
    Function.iterate_add_apply,c]⟩

lemma tobine_low (H : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ x ≤ H, Bounded x → LawnRepeat K x := by
  have p : ∀ᶠ K : ℕ in atTop, ∀ x ∈ range (H+1), LawnRepeat K x ↔ Bounded x :=
    (Finset.eventually_all _).mpr fun x _ => lawn_repeat x
  exact p.mono fun K q x h => (q x (mem_range.mpr (by omega))).mpr

def TobineCorrect (A : Finset ℕ) (N K : ℕ) (S : Finset ℕ) :=
  VelluteCorrect A N K S ∧
  ∀ x ∈ Icc 1 N, x ∉ S → ∀ t ≥ VelluteClock N K, TobineGood A t x

theorem tobine_uniform (e : 0 < ε) {U : ℕ → Finset ℕ} (a : VelluteLists U) :
    ∃ L : ℕ, ∀ K ≥ L, ∀ N ≥ L, ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (S.card:ℝ) ≤ ε*N ∧ TobineCorrect (U K) N K S := by
  obtain ⟨L,u⟩ := vellute_uniform (half_pos e) a
  obtain ⟨H,C,c⟩ := low_clock _ (half_pos e)
  obtain ⟨M,p⟩ := eventually_atTop.mp (tobine_low H)
  refine ⟨max L (max M (2^C)),fun K l N n => ?_⟩
  have b : C ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
  obtain ⟨S,h,m,r,g⟩ := u K (by omega) N (by omega)
  refine ⟨S ∪ behind H N C,union_subset h (filter_subset ..),?_,⟨?_,?_⟩,?_⟩
  · have d : ((S ∪ behind H N C).card:ℝ) ≤ (S.card:ℝ)+(behind H N C).card :=
      by exact_mod_cast card_union_le S (behind H N C)
    exact d.trans ((add_le_add m (c N)).trans_eq (by ring))
  · exact fun x f j => r x f (fun w => j (mem_union_left _ w))
  · exact fun x f j y d z => g x f (fun w => j (mem_union_left _ w)) y d
      (fun w => z (mem_union_left _ w))
  intro x f j t w
  refine ⟨r x f (fun q => j (mem_union_left _ q)) t w,?_⟩
  intro v
  have q : Timely H (11*Nat.log 2 N+C) x :=
    by_contra fun y => j (mem_union_right _ (mem_filter.mpr ⟨f,y⟩))
  obtain ⟨i,d,k⟩ := q
  have y := p K (by omega) _ k ((ancestor_bounded (show reachesTarget (collatzStep^[i] x) x
    from ⟨i,rfl⟩)).mp v)
  unfold VelluteClock at w
  exact tobine_lift y (by omega)

end CollatzConjecture.Ceiling.FiniteMarkerHistograms

namespace CollatzConjecture.Ceiling.FiniteMarkerHistograms
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassSampleMarkers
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

noncomputable def tobineScore (A : Finset ℕ) (s t x y : ℕ) :=
  flag (VelluteMatch A s t x y) + 2 * flag (TobineMatch A s t x y)

lemma tobine_range (A : Finset ℕ) (s t x y : ℕ) :
    0 ≤ tobineScore A s t x y ∧ tobineScore A s t x y ≤ 2 := by
  by_cases h : TobineMatch A s t x y
  · have u : ¬VelluteMatch A s t x y := fun d => d.1 (tobine_tag h.1).1
    simp [tobineScore,flag_yes h,flag_no u]
  rw [tobineScore,flag_no h]
  unfold flag
  split <;> norm_num

lemma tobine_exact (a : TobineCorrect A N K S) (p : x ∈ Icc 1 N) (q : y ∈ Icc 1 N)
    (u : x ∉ S) (v : y ∉ S) (l : VelluteClock N K ≤ s) (r : VelluteClock N K ≤ t) :
    tobineScore A s t x y = lawnValue (Common x y) := by
  rw [tobineScore,lawnValue,a.1.2 x p u y q v s l t r,
    tobine_pair (a.2 x p u s l) (a.2 y q v t r)]

lemma tobine_error (a : TobineCorrect A N K S) (p : x ∈ Icc 1 N) (q : y ∈ Icc 1 N)
    (l : VelluteClock N K ≤ s) (r : VelluteClock N K ≤ t) :
    |tobineScore A s t x y - lawnValue (Common x y)| ≤
      2 * flag (x ∈ S) + 2 * flag (y ∈ S) := by
  obtain ⟨d,f⟩ := tobine_range A s t x y
  obtain ⟨w,z⟩ := lawn_bound_value x y
  have b : |tobineScore A s t x y - lawnValue (Common x y)| ≤ 2 := by
    exact abs_sub_le_iff.mpr ⟨by linarith only [f,w],by linarith only [z,d]⟩
  by_cases u : x ∈ S
  · rw [flag_yes u]
    exact b.trans (by unfold flag;split <;> norm_num)
  rw [flag_no u]
  by_cases v : y ∈ S
  · simpa only [flag_yes v,mul_zero,zero_add,mul_one] using b.trans_eq
      (show (2:ℝ)=0+2*flag (y ∈ S) by rw [flag_yes v];ring)
  rw [flag_no v,tobine_exact a p q u v l r]
  simp

end CollatzConjecture.Ceiling.FiniteMarkerHistograms

namespace CollatzConjecture.Ceiling.FiniteMarkerHistograms
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassSampleMarkers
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

lemma tobine_row (w : ℕ → ℕ → ℝ) (s : S ⊆ Icc 1 N)
    (r : ∀ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, w x y ≤ C) :
    (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, w x y * (2 * flag (x ∈ S))) ≤
      2 * C * S.card := by
  simp_rw [← sum_mul]
  have q : ∀ x ∈ Icc 1 N, (∑ y ∈ Icc 1 N, w x y) * (2 * flag (x ∈ S)) ≤
      2 * C * flag (x ∈ S) := by
    intro x h
    by_cases v : x ∈ S
    · rw [flag_yes v]
      linarith only [r x h]
    simp [flag_no v]
  refine (sum_le_sum q).trans_eq ?_
  have h : (Icc 1 N).filter (fun x => x ∈ S) = S := by
    ext x
    exact mem_filter.trans ⟨fun p => p.2,fun e => ⟨s e,e⟩⟩
  rw [← mul_sum]
  have t : ∀ x, flag (x ∈ S) = (if x ∈ S then 1 else (0:ℝ)) := by
    intro x
    by_cases v : x ∈ S
    · rw [flag_yes v,ite_eq_left v]
    rw [flag_no v,ite_eq_right v]
  simp only [t,sum_boole,h]

/-- A coupling need only have bounded row and column sums.
Each test date may depend on the pair. -/
theorem tobine_weight (a : TobineCorrect A N K S) (d : S ⊆ Icc 1 N)
    (w : ℕ → ℕ → ℝ) (p : ∀ x y, 0 ≤ w x y)
    (r : ∀ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, w x y ≤ C)
    (c : ∀ y ∈ Icc 1 N, ∑ x ∈ Icc 1 N, w x y ≤ C)
    (s t : ℕ → ℕ → ℕ) (u : ∀ x y, VelluteClock N K ≤ s x y)
    (v : ∀ x y, VelluteClock N K ≤ t x y) :
    (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, w x y *
      |tobineScore A (s x y) (t x y) x y - lawnValue (Common x y)|) ≤
      4 * C * S.card := by
  refine le_trans (b:=∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, w x y *
    (2 * flag (x ∈ S) + 2 * flag (y ∈ S))) ?_ ?_
  · exact sum_le_sum fun x h => sum_le_sum fun y l =>
      mul_le_mul_of_nonneg_left (tobine_error a h l (u x y) (v x y)) (p x y)
  simp_rw [mul_add,sum_add_distrib]
  have m := tobine_row w d r
  have n := tobine_row (fun x y => w y x) d c
  rw [sum_comm] at n
  exact (add_le_add m n).trans_eq (by ring)

end CollatzConjecture.Ceiling.FiniteMarkerHistograms

namespace CollatzConjecture.Ceiling.FiniteMarkerHistograms
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassSampleMarkers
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

lemma tobine_mean (a : TobineCorrect A N K S) (d : S ⊆ Icc 1 N) (n : 1 ≤ N)
    (b : (S.card:ℝ) ≤ ε*N) (s t : ℕ → ℕ → ℕ) (u : ∀ x y, VelluteClock N K ≤ s x y)
    (v : ∀ x y, VelluteClock N K ≤ t x y) :
    |lawnMean N N (fun x y => tobineScore A (s x y) (t x y) x y) -
     lawnMean N N (fun x y => lawnValue (Common x y))| ≤ 4*ε := by
  have p : 0 < (N:ℝ) := by exact_mod_cast n
  have r : (∑ _y ∈ Icc 1 N, (1:ℝ)) ≤ N := by simp [Nat.card_Icc]
  have w := tobine_weight a d (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ => r)
    (fun _ _ => r) s t u v
  simp only [one_mul] at w
  rw [lawnMean,lawnMean,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)*N),
    div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (w.trans ((mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 4*(N:ℝ))).trans_eq
    (by ring)))
  refine sum_le_sum fun x _ => ?_
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs ..

variable {μ : (Set ℕ → Prop) → ℝ}

/-- The two dates are allowed to depend on the pair. -/
theorem tobine_limit (h : CommonLaw μ) {U : ℕ → Finset ℕ} (a : VelluteLists U)
    {k : ℕ → ℕ} (b : Tendsto k atTop atTop)
    (s t : ℕ → ℕ → ℕ → ℕ)
    (u : ∀ᶠ N in atTop, ∀ x y, VelluteClock N (k N) ≤ s N x y)
    (v : ∀ᶠ N in atTop, ∀ x y, VelluteClock N (k N) ≤ t N x y) :
    Tendsto (fun N => lawnMean N N (fun x y =>
      tobineScore (U (k N)) (s N x y) (t N x y) x y)) atTop (𝓝 (obstruction μ)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  obtain ⟨L,q⟩ := tobine_uniform (show 0 < ε/8 by positivity) a
  have z := Metric.tendsto_nhds.mp (lawn_reference h) (ε/2) (half_pos e)
  filter_upwards [z,u,v,eventually_ge_atTop 1,eventually_ge_atTop L,
    b.eventually (eventually_ge_atTop L)] with N f p r n j l
  obtain ⟨S,d,w,g⟩ := q _ l N j
  rw [Real.dist_eq] at f ⊢
  have c := tobine_mean g d n w (s N) (t N) p r
  exact lt_of_le_of_lt (abs_sub_le _ _ _) ((add_lt_add_of_le_of_lt c f).trans_eq (by ring))

end CollatzConjecture.Ceiling.FiniteMarkerHistograms

namespace CollatzConjecture.Ceiling.FiniteMarkerHistograms
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassSampleMarkers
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

noncomputable def tobineSites (N : ℕ) (u : ℕ → ℕ) :=
  ((Icc 1 N).image u).erase 0

noncomputable def tobineSquares (N : ℕ) (u : ℕ → ℕ) :=
  ∑ z ∈ tobineSites N u, ((((Icc 1 N).filter (fun x => u x = z)).card:ℝ) / N)^2

lemma tobine_split (u : ℕ → ℕ) (p : x ∈ Icc 1 N) (y : ℕ) :
    flag (u x ≠ 0 ∧ u x = u y) =
      ∑ z ∈ tobineSites N u, flag (u x = z)*flag (u y = z) := by
  by_cases v : u x = 0
  · rw [flag_no (fun q => q.1 v)]
    symm
    refine sum_eq_zero fun z h => ?_
    have e : u x ≠ z := fun a => (mem_erase.mp h).1 (a.symm.trans v)
    rw [flag_no e,zero_mul]
  have d : u x ∈ tobineSites N u := mem_erase.mpr ⟨v,mem_image.mpr ⟨x,p,rfl⟩⟩
  rw [sum_eq_single_of_mem (u x) d,flag_yes rfl,one_mul]
  · simp only [v,ne_eq,not_false_eq_true,true_and,eq_comm]
  intro z _ h
  rw [flag_no (Ne.symm h),zero_mul]

lemma tobine_count (N z : ℕ) (u : ℕ → ℕ) :
    (∑ x ∈ Icc 1 N, flag (u x = z)) =
      (((Icc 1 N).filter (fun x => u x = z)).card:ℝ) := by
  have t : ∀ x, flag (u x = z) = (if u x = z then 1 else (0:ℝ)) := by
    intro x
    by_cases v : u x = z
    · rw [flag_yes v,ite_eq_left v]
    rw [flag_no v,ite_eq_right v]
  simp only [t,sum_boole]

lemma tobine_squares (N : ℕ) (u : ℕ → ℕ) :
    lawnMean N N (fun x y => flag (u x ≠ 0 ∧ u x = u y)) = tobineSquares N u := by
  rw [lawnMean,tobineSquares]
  have q : (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, flag (u x ≠ 0 ∧ u x = u y)) =
      ∑ z ∈ tobineSites N u, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
        flag (u x = z)*flag (u y = z) := by
    rw [sum_comm (s:=tobineSites N u)]
    refine sum_congr rfl fun x p => ?_
    rw [sum_comm (s:=tobineSites N u)]
    exact sum_congr rfl fun y _ => tobine_split u p y
  rw [q,sum_div]
  refine sum_congr rfl fun z _ => ?_
  simp_rw [← mul_sum,← sum_mul,tobine_count]
  rw [div_pow,sq,sq]

end CollatzConjecture.Ceiling.FiniteMarkerHistograms

namespace CollatzConjecture.Ceiling.FiniteMarkerHistograms
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassSampleMarkers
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

noncomputable def tobineHistogram (A : Finset ℕ) (N : ℕ) (t : ℕ → ℕ) :=
  tobineSquares N (fun x => velluteRead A (t x) x) +
  2 * tobineSquares N (fun x => tobineCode A (t x) x)

theorem tobine_identity (A : Finset ℕ) (N : ℕ) (t : ℕ → ℕ) :
    tobineHistogram A N t =
      lawnMean N N (fun x y => tobineScore A (t x) (t y) x y) := by
  rw [tobineHistogram,← tobine_squares,← tobine_squares]
  simp only [lawnMean,tobineScore,VelluteMatch,TobineMatch,sum_add_distrib,← mul_sum]
  ring

variable {μ : (Set ℕ → Prop) → ℝ}

theorem tobine_histogram (h : CommonLaw μ) {U : ℕ → Finset ℕ} (a : VelluteLists U)
    {k : ℕ → ℕ} (b : Tendsto k atTop atTop) (t : ℕ → ℕ → ℕ)
    (u : ∀ᶠ N in atTop, ∀ x, VelluteClock N (k N) ≤ t N x) :
    Tendsto (fun N => tobineHistogram (U (k N)) N (t N)) atTop (𝓝 (obstruction μ)) := by
  simp_rw [tobine_identity]
  exact tobine_limit h a b (fun N x _ => t N x) (fun N _ y => t N y)
    (u.mono fun _ p x _ => p x) (u.mono fun _ p _ y => p y)

theorem tobine_test (h : CommonLaw μ) {k m : ℕ → ℕ} (a : VelluteSeeds m)
    (b : Tendsto k atTop atTop) :
    Tendsto (fun N => tobineHistogram (velluteList (k N) (m (k N))) N
      (fun _ => VelluteClock N (k N))) atTop (𝓝 (obstruction μ)) :=
  tobine_histogram h (vellute_lists a) b (fun N _ => VelluteClock N (k N))
    (Eventually.of_forall fun _ _ => le_rfl)

end CollatzConjecture.Ceiling.FiniteMarkerHistograms

namespace CollatzConjecture.Ceiling.FiniteMarkerHistograms
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassSampleMarkers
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

/-- Any evidence that a marker has a bounded path permits its
deletion. The surviving list may depend on the sample. -/
def TobinePrune (A B : Finset ℕ) :=
  B ⊆ A ∧ ∀ z ∈ A, z ∉ B → Bounded z

lemma tobine_prune {U₁ : ℕ → Finset ℕ} (a : VelluteLists U₁) {V₁ : ℕ → Finset ℕ}
    (b : ∀ K, TobinePrune (U₁ K) (V₁ K)) : VelluteLists V₁ := by
  refine ⟨⟨a.1.1.mono fun K h z v => h z ((b K).1 v),?_⟩,?_⟩
  · intro D
    exact (a.1.2 D).mono fun K d =>
      (Nat.mul_le_mul_right _ (card_le_card (b K).1)).trans d
  intro x v
  filter_upwards [a.2 x v] with K d
  obtain ⟨i,p,q⟩ := d
  exact ⟨i,p,by_contra fun m => v ((ancestor_bounded (show reachesTarget (collatzStep^[i] x)
    x from ⟨i,rfl⟩)).mpr ((b K).2 _ q m))⟩

lemma tobine_restrict {B : Finset ℕ} (u₀ : 0 ∉ A) (p : TobineGood A t x) (q : TobinePrune A B) :
    velluteRead B t x = velluteRead A t x ∧ tobineCode B t x = tobineCode A t x := by
  have g : velluteRead B t x = velluteRead A t x := by
    by_cases v : ∃ i ≤ t, collatzStep^[i] x ∈ A
    · obtain ⟨i,b,z,h⟩ := vellute_first v
      have w : z ≠ 0 := fun d => u₀ (d ▸ h.2.1)
      have m := p.1.mp (by rw [vellute_eq h b];exact w)
      have e : z ∈ B := by_contra fun u =>
        m ((ancestor_bounded (show reachesTarget z x from ⟨i,h.1⟩)).mpr (q.2 z h.2.1 u))
      exact (vellute_eq (show VelluteFirst B x i z from
        ⟨h.1,e,fun k l d => h.2.2 k l (q.1 d)⟩) b).trans (vellute_eq h b).symm
    rw [velluteRead,dite_eq_right (show ¬ ∃ i ≤ t, collatzStep^[i] x ∈ B from
      fun ⟨i,b,m⟩ => v ⟨i,b,q.1 m⟩),velluteRead,dite_eq_right v]
  refine ⟨g,?_⟩
  by_cases f : ∃ z, TobineTag t x z
  · obtain ⟨z,h⟩ := f
    obtain ⟨r,d⟩ := tobine_spec.mp h
    have e : velluteRead A t x = 0 := by_contra fun u => p.1.mp u (tobine_bound d)
    exact (tobine_eq (g.trans e) r d).trans (tobine_eq e r d).symm
  have d (G : Finset ℕ) : tobineCode G t x = 0 := dite_eq_right fun r => f r.2
  rw [d,d]

end CollatzConjecture.Ceiling.FiniteMarkerHistograms

namespace CollatzConjecture.Ceiling.FiniteMarkerHistograms
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassSampleMarkers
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

lemma tobine_preserves {B : Finset ℕ} (u₀ : 0 ∉ A) (p : TobineCorrect A N K S)
    (q : TobinePrune A B) : TobineCorrect B N K S := by
  have g (x : ℕ) (h : x ∈ Icc 1 N) (l : x ∉ S) (t : ℕ) (b : VelluteClock N K ≤ t) :=
    (tobine_restrict u₀ (p.2 x h l t b) q).1
  have r (x : ℕ) (h : x ∈ Icc 1 N) (l : x ∉ S) (t : ℕ) (b : VelluteClock N K ≤ t) :
      velluteRead B t x ≠ 0 ↔ ¬Bounded x := by rw [g x h l t b];exact p.1.1 x h l t b
  refine ⟨⟨r,?_⟩,fun x h l t b => ⟨r x h l t b,(p.2 x h l t b).2⟩⟩
  intro x h l y m w s a t b
  unfold VelluteMatch
  rw [g x h l s a,g y m w t b]
  exact p.1.2 x h l y m w s a t b

noncomputable def tobineKeep (A : Finset ℕ) (c : ℕ → ℕ) :=
  A.filter fun z => ¬LawnRepeat (c z) z

theorem tobine_keep (A : Finset ℕ) (c : ℕ → ℕ) :
    TobinePrune A (tobineKeep A c) := by
  refine ⟨filter_subset ..,?_⟩
  intro z m h
  have p : LawnRepeat (c z) z := by_contra fun u => h (mem_filter.mpr ⟨m,u⟩)
  obtain ⟨i,j,g,_,r⟩ := p
  exact orbit_bounded_of_repeat (f:=collatzStep) (i:=i) (j:=j) (a:=z) g r

/-- The good starts can be chosen before the deletion decision,
even if each marker is tested by a different stopping rule. -/
theorem tobine_all (e : 0 < ε) {U : ℕ → Finset ℕ} (a : VelluteLists U) :
    ∃ L : ℕ, ∀ K ≥ L, ∀ N ≥ L, ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (S.card:ℝ) ≤ ε*N ∧ ∀ G, TobinePrune (U K) G → TobineCorrect G N K S := by
  obtain ⟨L,h⟩ := tobine_uniform e a
  obtain ⟨M,q⟩ := eventually_atTop.mp a.1.1
  refine ⟨max L M,fun K l N n => ?_⟩
  obtain ⟨S,u,v,r⟩ := h K (by omega) N (by omega)
  exact ⟨S,u,v,fun _ w => tobine_preserves (fun z =>
    (q K (by omega) 0 z).not_ge (Nat.zero_le K)) r w⟩

end CollatzConjecture.Ceiling.FiniteMarkerHistograms

namespace CollatzConjecture.Ceiling.FiniteMarkerHistograms
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility CommonOrbitPower InwardBalance UniformFirstWeight UniformPairApproximation SparseHighVisitSets TwoClassSampleMarkers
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

variable {μ : (Set ℕ → Prop) → ℝ}

/-- The retained list and dates may be chosen after the sample. -/
theorem tobine_adaptive (h : CommonLaw μ) {U : ℕ → Finset ℕ} (a : VelluteLists U)
    {k : ℕ → ℕ} (b : Tendsto k atTop atTop) {G : ℕ → Finset ℕ}
    (c : ∀ᶠ N in atTop, TobinePrune (U (k N)) (G N))
    (t : ℕ → ℕ → ℕ) (u : ∀ᶠ N in atTop, ∀ x, VelluteClock N (k N) ≤ t N x) :
    Tendsto (fun N => tobineHistogram (G N) N (t N)) atTop (𝓝 (obstruction μ)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  obtain ⟨L,q⟩ := tobine_all (show 0 < ε/8 by positivity) a
  have z := Metric.tendsto_nhds.mp (lawn_reference h) (ε/2) (half_pos e)
  filter_upwards [z,u,c,eventually_ge_atTop 1,eventually_ge_atTop L,
    b.eventually (eventually_ge_atTop L)] with N f p r n j l
  obtain ⟨S,d,w,g⟩ := q _ l N j
  rw [Real.dist_eq] at f ⊢
  rw [tobine_identity]
  have m := tobine_mean (g _ r) d n w (fun x _ => t N x) (fun _ y => t N y)
    (fun x _ => p x) (fun _ y => p y)
  exact lt_of_le_of_lt (abs_sub_le _ _ _) ((add_lt_add_of_le_of_lt m f).trans_eq (by ring))

theorem tobine_zero (h : CommonLaw μ) {k m : ℕ → ℕ} (a : VelluteSeeds m)
    (b : Tendsto k atTop atTop) (r : ℕ → ℕ → ℕ) :
    Tendsto (fun N =>
      tobineHistogram (tobineKeep (velluteList (k N) (m (k N))) (r N)) N
        (fun _ => VelluteClock N (k N))) atTop (𝓝 0) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  have p := tobine_adaptive h (vellute_lists a) b
    (G:=fun N => tobineKeep (velluteList (k N) (m (k N))) (r N))
    (Eventually.of_forall fun _ => tobine_keep _ _) (fun N _ => VelluteClock N (k N))
    (Eventually.of_forall fun _ _ => le_rfl)
  rw [← obstruction_zero_iff h]
  exact ⟨fun q => tendsto_nhds_unique p q,fun u => u ▸ p⟩

end CollatzConjecture.Ceiling.FiniteMarkerHistograms
