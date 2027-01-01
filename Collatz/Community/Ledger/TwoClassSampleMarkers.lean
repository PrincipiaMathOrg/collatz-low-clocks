import Collatz.Community.Ledger.SparseHighVisitSets
import Collatz.Community.Ledger.TwoClassBalanceTest
import Collatz.Community.Ledger.RayAccounting
import Collatz.Community.Ledger.UniformFirstWeight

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
# Two-class markers on finite ordinary paths

High labels in item 3 of n-f20ee643ce. The sample and marker
height may grow independently. The seed count tends to infinity
arbitrarily slowly and is sublinear. Search only for first high
odd sites, retaining markers congruent to 22 or 34 modulo 36.

vellute_test compares the observed labels with escape and the
infinite-common-set event. One exceptional set of starts suffices
for every pair, uniformly over both later dates. The proof uses
SparseHighVisitSets for early false positives, UniformFirstWeight
for the initial time, and the graph calculation of TwoClassBalanceTest.
No upper forcing the limiting escape probability to vanish is proved.
-/

namespace CollatzConjecture.Ceiling.TwoClassSampleMarkers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow UniformFirstWeight RayAccounting BulkComponentLaw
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

/-- Bounded search from one seed. Use twice the first odd
site above K/2 and return zero if no such site is found. -/
noncomputable def velluteSeed (K a : ℕ) :=
  if h : ∃ i ≤ flanneletteTop K, FinetteHigh K (collatzStep^[i] a)
  then 2 * collatzStep^[Nat.find h] a else 0

noncomputable def velluteList (K M : ℕ) :=
  ((Icc 1 M).image (velluteSeed K)).filter
    (fun z => K < z ∧ z ≤ flanneletteTop K ∧ FinetteClass z)

lemma vellute_size (K M : ℕ) : (velluteList K M).card ≤ M := by
  refine (card_filter_le ..).trans (card_image_le.trans ?_)
  rw [Nat.card_Icc]
  omega

lemma vellute_site (m : z ∈ velluteList K M) :
    K < z ∧ z ≤ flanneletteTop K ∧ FinetteClass z := (mem_filter.mp m).2

lemma vellute_unit (a i : ℕ) (u : 3 ∣ collatzStep^[i] a) :
    collatzStep^[i] a ≤ a := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at u ⊢
    simp only [collatzStep,Nat.even_iff] at u ⊢
    split at u <;> split <;> omega

lemma vellute_inj (v : ¬Bounded a) :
    Function.Injective (fun i => collatzStep^[i] a) := by
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (clock_strict ordinary_clock v l e).elim
  · exact l
  exact (clock_strict ordinary_clock v l e.symm).elim

lemma vellute_pos (v : ¬Bounded a) : 1 ≤ a := by
  by_contra! h
  have t : a = 0 := by omega
  subst a
  exact v (Cyclic.bounded ⟨1,by decide,by decide⟩)

lemma vellute_before (v : ¬Bounded a) (l : 3*a+1 ≤ K)
    (b : ∀ i < n, ¬ FinetteHigh K (collatzStep^[i] a)) : n ≤ flanneletteTop K := by
  have t : ((range n).image (fun i => collatzStep^[i] a)) ⊆ Icc 1 (flanneletteTop K) := by
    intro x h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    have q := mem_range.mp m
    refine mem_Icc.mpr ⟨?_,finette_bound l i fun j g => b j (g.trans q)⟩
    exact vellute_pos fun d => v ((ancestor_bounded (show reachesTarget
      (collatzStep^[i] a) a from ⟨i,rfl⟩)).mpr d)
  have f := card_le_card t
  rw [card_image_of_injective _ (vellute_inj v),card_range,Nat.card_Icc] at f
  omega

end CollatzConjecture.Ceiling.TwoClassSampleMarkers

namespace CollatzConjecture.Ceiling.TwoClassSampleMarkers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow UniformFirstWeight RayAccounting BulkComponentLaw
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

lemma vellute_found (v : ¬Bounded a) (l : 3*a+1 ≤ K) :
    ∃ i ≤ flanneletteTop K, FinetteHigh K (collatzStep^[i] a) := by
  by_contra! h
  have b := vellute_before v l (n:=flanneletteTop K+1) (fun i g => h i (by omega))
  omega

lemma vellute_skip (l : 3*a+1 ≤ K) (m : FinetteHigh K (collatzStep^[i] a)) : 2 ≤ i := by
  by_contra! h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [Function.iterate_zero_apply] at m
    exact m.2.not_ge (by omega)
  rw [Function.iterate_one] at m
  simp only [FinetteHigh,Nat.odd_iff,collatzStep,Nat.even_iff] at m
  split at m <;> omega

/-- A seed on an unbounded path gives a retained marker without
using any visit density. The marker is the ordinary site just
before the first high odd. -/
theorem vellute_read (v : ¬Bounded a) (l : 3*a+1 ≤ K) :
    K < velluteSeed K a ∧ velluteSeed K a ≤ flanneletteTop K ∧
      FinetteClass (velluteSeed K a) ∧
      ∃ i ≤ flanneletteTop K, collatzStep^[i] a = velluteSeed K a := by
  have t := vellute_found v l
  let i := Nat.find t - 2
  obtain ⟨b,h⟩ := Nat.find_spec t
  have u : i+2 = Nat.find t := Nat.sub_add_cancel (vellute_skip l h)
  have w (j : ℕ) (g : j ≤ i+1) : collatzStep^[j] a ≤ flanneletteTop K :=
    finette_bound l j (fun s r z => Nat.find_min t (by omega : s < Nat.find t) ⟨by omega,z⟩)
  let x := collatzStep^[i] a
  rw [← u,Function.iterate_succ_apply',Function.iterate_succ_apply'] at h
  have e : collatzStep x ≤ flanneletteTop K := by
    have d := w (i+1) le_rfl
    rwa [Function.iterate_succ_apply'] at d
  obtain ⟨o,k,c,d⟩ := finette_prev h (w i (by omega)) e
  have r : collatzStep x = 3*x+1 := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
  have g : ¬3 ∣ x := by
    intro j
    have q : x ≤ a := vellute_unit a i j
    change K < 3*x+1 at k
    omega
  have y : velluteSeed K a = 3*x+1 := by
    rw [velluteSeed,dite_eq_left t,← u,Function.iterate_succ_apply',Function.iterate_succ_apply']
    change 2 * collatzStep (collatzStep x) = _
    rw [r]
    have z := Nat.odd_iff.mp o
    rw [collatzStep,ite_eq_left (Nat.even_iff.mpr (by omega))]
    omega
  rw [y]
  refine ⟨k,c,?_,i+1,by omega,?_⟩
  · unfold FinetteClass
    change x % 4 = 3 at d
    omega
  rw [Function.iterate_succ_apply']
  exact r

end CollatzConjecture.Ceiling.TwoClassSampleMarkers

namespace CollatzConjecture.Ceiling.TwoClassSampleMarkers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow UniformFirstWeight RayAccounting BulkComponentLaw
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

/-- No prescribed rate of increase is needed. -/
def VelluteSeeds (m : ℕ → ℕ) :=
  Tendsto m atTop atTop ∧ ∀ D : ℕ, ∀ᶠ K : ℕ in atTop, m K * D ≤ K

def VelluteLists (U : ℕ → Finset ℕ) :=
  SarsenetLists U ∧ ∀ x, ¬Bounded x → ∀ᶠ K : ℕ in atTop,
    ∃ i ≤ 2*K, collatzStep^[i] x ∈ U K

theorem vellute_lists {m : ℕ → ℕ} (h : VelluteSeeds m) :
    VelluteLists (fun K => velluteList K (m K)) := by
  refine ⟨⟨Eventually.of_forall (fun _ _ g => (vellute_site g).1),?_⟩,?_⟩
  · intro D
    exact (h.2 D).mono fun K g =>
      (Nat.mul_le_mul_right _ (vellute_size K (m K))).trans g
  intro x v
  filter_upwards [h.1.eventually (eventually_ge_atTop x),
    eventually_ge_atTop (3*x+1)] with K a b
  obtain ⟨u,c,d,i,l,r⟩ := vellute_read v b
  refine ⟨i,?_,?_⟩
  · unfold flanneletteTop at l
    omega
  rw [r]
  exact mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_Icc.mpr ⟨vellute_pos v,a⟩,rfl⟩,u,c,d⟩

theorem vellute_sqrt : VelluteSeeds Nat.sqrt := by
  have t : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun D => ?_
    exact (eventually_ge_atTop (D*D)).mono fun K g => Nat.le_sqrt.mpr g
  exact ⟨t,fun D => (t.eventually (eventually_ge_atTop D)).mono fun K g =>
    (Nat.mul_le_mul_left _ g).trans (Nat.sqrt_le K)⟩

end CollatzConjecture.Ceiling.TwoClassSampleMarkers

namespace CollatzConjecture.Ceiling.TwoClassSampleMarkers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow UniformFirstWeight RayAccounting BulkComponentLaw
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

def VelluteFirst (A : Finset ℕ) (x i z : ℕ) :=
  collatzStep^[i] x = z ∧ z ∈ A ∧ ∀ j < i, collatzStep^[j] x ∉ A

noncomputable def velluteRead (A : Finset ℕ) (t x : ℕ) :=
  if h : ∃ i ≤ t, collatzStep^[i] x ∈ A
  then collatzStep^[Nat.find h] x else 0

lemma vellute_first (h : ∃ i ≤ t, collatzStep^[i] x ∈ A) :
    ∃ i ≤ t, ∃ z, VelluteFirst A x i z := by
  obtain ⟨b,m⟩ := Nat.find_spec h
  exact ⟨Nat.find h,b,_,rfl,m,fun j g r => Nat.find_min h g ⟨g.le.trans b,r⟩⟩

lemma vellute_eq (h : VelluteFirst A x i z) (l : i ≤ t) :
    velluteRead A t x = z := by
  have m : collatzStep^[i] x ∈ A := h.1.symm ▸ h.2.1
  have g : ∃ i ≤ t, collatzStep^[i] x ∈ A := ⟨i,l,m⟩
  have d : Nat.find g = i := le_antisymm (Nat.find_min' g ⟨l,m⟩)
    (le_of_not_gt fun r => h.2.2 _ r (Nat.find_spec g).2)
  rw [velluteRead,dite_eq_left g,d,h.1]

lemma vellute_from (h : VelluteFirst A x i z)
    (b : ∀ j < k, collatzStep^[j] x ∉ A) :
    VelluteFirst A (collatzStep^[k] x) (i-k) z := by
  have d : k ≤ i := le_of_not_gt fun q => b i q (h.1.symm ▸ h.2.1)
  refine ⟨?_,h.2.1,fun j g => ?_⟩
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel d,h.1]
  rw [← Function.iterate_add_apply]
  exact h.2.2 _ (by omega)

lemma vellute_back (h : VelluteFirst A (collatzStep^[k] x) i z)
    (b : ∀ j < k, collatzStep^[j] x ∉ A) :
    VelluteFirst A x (i+k) z := by
  refine ⟨by rw [Function.iterate_add_apply,h.1],h.2.1,fun j g => ?_⟩
  by_cases e : j < k
  · exact b j e
  have a := h.2.2 (j-k) (by omega)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : k ≤ j)] at a

end CollatzConjecture.Ceiling.TwoClassSampleMarkers

namespace CollatzConjecture.Ceiling.TwoClassSampleMarkers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow UniformFirstWeight RayAccounting BulkComponentLaw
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

/-- Visiting the same nonzero marker is a certificate of a
common site. To read infinitude one also needs escape. -/
lemma vellute_inf :
    (Common x y).Infinite ↔ ¬Bounded x ∧ Same x y := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h.nonempty
    obtain ⟨⟨i,u⟩,⟨j,v⟩⟩ : reachesTarget z x ∧ reachesTarget z y := hz
    refine ⟨?_,Same.iff_paths.mpr ⟨i,j,u.trans v.symm⟩⟩
    rintro ⟨H,d⟩
    apply h
    refine (Set.finite_Iic H).subset ?_
    rintro w ⟨⟨l,rfl⟩,_⟩
    exact d l
  rintro ⟨v,h⟩
  obtain ⟨i,j,w⟩ := Same.iff_paths.mp h
  have a : reachesTarget (collatzStep^[j] y) x := ⟨i,w⟩
  have c : ¬Bounded (collatzStep^[j] y) := fun g => v ((ancestor_bounded a).mpr g)
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (vellute_inj c))
  rintro z ⟨l,rfl⟩
  exact ⟨follows a ⟨l,rfl⟩,follows ⟨j,rfl⟩ ⟨l,rfl⟩⟩

def VelluteStable (A : Finset ℕ) (K x : ℕ) :=
  (Bounded x → ∀ i, collatzStep^[i] x ∉ A) ∧
  (¬Bounded x → ∃ i ≤ 2*K, ∃ z, VelluteFirst A x i z ∧ z ≠ 0)

lemma vellute_stable {U : ℕ → Finset ℕ} (a : VelluteLists U) (x : ℕ) :
    ∀ᶠ K : ℕ in atTop, VelluteStable (U K) K x := by
  by_cases h : Bounded x
  · obtain ⟨H,t⟩ := h
    filter_upwards [a.1.1,eventually_ge_atTop H] with K c d
    exact ⟨fun _ i g => (c _ g).not_ge ((t i).trans d),fun v => (v ⟨H,t⟩).elim⟩
  filter_upwards [a.1.1,a.2 x h] with K c d
  obtain ⟨i,g,z,m⟩ := vellute_first d
  exact ⟨fun p => (h p).elim,fun _ => ⟨i,g,z,m,(Nat.zero_le K |>.trans_lt (c z m.2.1)).ne'⟩⟩

lemma vellute_stable_eq (h : VelluteStable A K x) (p : 2*K ≤ t) :
    velluteRead A t x = velluteRead A (2*K) x ∧
    (velluteRead A t x ≠ 0 ↔ ¬Bounded x) := by
  by_cases v : Bounded x
  · have g (t : ℕ) : velluteRead A t x = 0 := by
      exact dite_eq_right fun ⟨i,_,m⟩ => h.1 v i m
    simp [g,v]
  obtain ⟨i,l,z,d,b⟩ := h.2 v
  simp [vellute_eq d (l.trans p),vellute_eq d l,b,v]

end CollatzConjecture.Ceiling.TwoClassSampleMarkers

namespace CollatzConjecture.Ceiling.TwoClassSampleMarkers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow UniformFirstWeight RayAccounting BulkComponentLaw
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

lemma vellute_prefix {U : ℕ → Finset ℕ} (a : VelluteLists U) (x i : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ j < i, collatzStep^[j] x ∉ U K := by
  let L := (range i).sup (fun j => collatzStep^[j] x)
  filter_upwards [a.1.1,eventually_ge_atTop L] with K c d
  intro j u g
  exact (c _ g).not_ge ((le_sup (s:=range i) (f:=fun r => collatzStep^[r] x)
    (mem_range.mpr u)).trans d)

def VelluteTogether (A : Finset ℕ) (K x y : ℕ) :=
  velluteRead A (2*K) x ≠ 0 ∧ velluteRead A (2*K) x = velluteRead A (2*K) y

lemma vellute_pair {U : ℕ → Finset ℕ} (a : VelluteLists U) (x y : ℕ) :
    ∀ᶠ K : ℕ in atTop, VelluteTogether (U K) K x y ↔ (Common x y).Infinite := by
  have suff : ∀ᶠ K : ℕ in atTop, (Common x y).Infinite → VelluteTogether (U K) K x y := by
    by_cases h : (Common x y).Infinite
    · obtain ⟨v,m⟩ := vellute_inf.mp h
      obtain ⟨i,j,d⟩ := Same.iff_paths.mp m
      filter_upwards [vellute_stable a x,vellute_stable a y,vellute_prefix a x i,
        vellute_prefix a y j] with K f g c e
      intro _
      obtain ⟨l,u,z,r,p⟩ := f.2 v
      have q := vellute_from r c
      rw [d] at q
      have b := vellute_back q e
      have s := (vellute_stable_eq g (show 2*K ≤ 2*K+j by omega)).1
      unfold VelluteTogether
      rw [vellute_eq r u,← s,vellute_eq b (by omega)]
      exact ⟨p,rfl⟩
    exact Eventually.of_forall fun _ w => (h w).elim
  filter_upwards [vellute_stable a x,vellute_stable a y,suff] with K f g w
  refine ⟨?_,w⟩
  rintro ⟨u,d⟩
  have v := (vellute_stable_eq f le_rfl).2.mp u
  have m := (vellute_stable_eq g le_rfl).2.mp (d ▸ u)
  obtain ⟨i,ci,z,r,_⟩ := f.2 v
  obtain ⟨j,cj,l,s,_⟩ := g.2 m
  rw [vellute_eq r ci,vellute_eq s cj] at d
  exact vellute_inf.mpr ⟨v,Same.iff_paths.mpr ⟨i,j,r.1.trans (d.trans s.1.symm)⟩⟩

end CollatzConjecture.Ceiling.TwoClassSampleMarkers

namespace CollatzConjecture.Ceiling.TwoClassSampleMarkers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow UniformFirstWeight RayAccounting BulkComponentLaw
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

def VelluteClean (H N : ℕ) (A : Finset ℕ) (x : ℕ) :=
  ∃ i ≤ 12 * Nat.log 2 N, collatzStep^[i] x ≤ H ∧
    ∀ j < i, collatzStep^[j] x ∉ A

lemma vellute_clean (e : 0 < ε) {U : ℕ → Finset ℕ} (a : SarsenetLists U) :
    ∃ H L : ℕ, 1 ≤ H ∧ ∀ᶠ K : ℕ in atTop, ∀ N ≥ L,
      ((population (fun x => ¬VelluteClean H N (U K) x) N).card : ℝ) ≤ ε*N := by
  obtain ⟨Y,C,c⟩ := low_clock _ (half_pos e)
  obtain ⟨L,l,p⟩ := sarsenet_lists (half_pos e) a
  let H := max Y L
  refine ⟨H,2^C,l.trans (le_max_right ..),?_⟩
  filter_upwards [p] with K t
  intro N b
  have v : C ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) b
  have d : population (fun x => ¬VelluteClean H N (U K) x) N ⊆
      behind Y N C ∪ population (SarsenetHit H (U K)) N := by
    intro x g
    obtain ⟨r,h⟩ := crest_pop.mp g
    by_cases q : Timely Y (11 * Nat.log 2 N + C) x
    · obtain ⟨i,u,m⟩ := q
      have j : collatzStep^[i] x ≤ H := m.trans (le_max_left ..)
      have s : ∃ k, collatzStep^[k] x ≤ H := ⟨i,j⟩
      have w := Nat.find_min' s j
      refine mem_union.mpr (.inr (crest_pop.mpr ⟨r,?_⟩))
      by_contra f
      refine h ⟨Nat.find s,by omega,Nat.find_spec s,fun k z y => ?_⟩
      exact f ⟨k,y,fun r h => lt_of_not_ge (Nat.find_min s (h.trans_lt z))⟩
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨r,q⟩))
  have g : ((population (fun x => ¬VelluteClean H N (U K) x) N).card : ℝ) ≤
      ((behind Y N C).card:ℝ) + (population (SarsenetHit H (U K)) N).card := by
    exact_mod_cast (card_le_card d).trans (card_union_le ..)
  exact g.trans ((add_le_add (c N) (t N H (le_max_right ..))).trans_eq (by ring))

end CollatzConjecture.Ceiling.TwoClassSampleMarkers

namespace CollatzConjecture.Ceiling.TwoClassSampleMarkers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow UniformFirstWeight RayAccounting BulkComponentLaw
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

lemma vellute_shift (x y i j : ℕ) :
    (Common (collatzStep^[i] x) (collatzStep^[j] y)).Infinite ↔
      (Common x y).Infinite := by
  let a := collatzStep^[i] x
  let b := collatzStep^[j] y
  have q : Same x a := Same.iff_paths.mpr ⟨i,0,rfl⟩
  have r : Same y b := Same.iff_paths.mpr ⟨j,0,rfl⟩
  rw [vellute_inf,vellute_inf,← ancestor_bounded (show reachesTarget a x from ⟨i,rfl⟩)]
  exact and_congr_right fun _ =>
    ⟨fun h => q.trans (h.trans r.symm),fun h => q.symm.trans (h.trans r)⟩

lemma vellute_lift (b : ∀ j < i, collatzStep^[j] x ∉ A)
    (h : VelluteStable A K (collatzStep^[i] x)) (l : i+2*K ≤ t) :
    velluteRead A t x = velluteRead A (2*K) (collatzStep^[i] x) := by
  by_cases v : Bounded (collatzStep^[i] x)
  · have m : ∀ j, collatzStep^[j] x ∉ A := by
      intro j
      by_cases d : j < i
      · exact b j d
      have g := h.1 v (j-i)
      rwa [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ j)] at g
    apply Eq.trans (b:=0)
    · exact dite_eq_right fun ⟨j,_,r⟩ => m j r
    symm
    exact dite_eq_right fun ⟨j,_,r⟩ => h.1 v j r
  obtain ⟨j,c,z,r,_⟩ := h.2 v
  exact (vellute_eq (vellute_back r b) (by omega)).trans (vellute_eq r c).symm

lemma vellute_low {U : ℕ → Finset ℕ} (a : VelluteLists U) (H : ℕ) :
    ∀ᶠ K : ℕ in atTop,
      (∀ x ≤ H, VelluteStable (U K) K x) ∧
      ∀ x ≤ H, ∀ y ≤ H, VelluteTogether (U K) K x y ↔ (Common x y).Infinite := by
  have q : ∀ᶠ K : ℕ in atTop, ∀ x ∈ range (H+1), VelluteStable (U K) K x :=
    (Finset.eventually_all _).mpr fun x _ => vellute_stable a x
  have r : ∀ᶠ K : ℕ in atTop, ∀ x ∈ range (H+1), ∀ y ∈ range (H+1),
      VelluteTogether (U K) K x y ↔ (Common x y).Infinite :=
    (Finset.eventually_all _).mpr fun x _ =>
      (Finset.eventually_all _).mpr fun y _ => vellute_pair a x y
  filter_upwards [q,r] with K c d
  exact ⟨fun x p => c x (mem_range.mpr (by omega)),fun x p y g =>
    d x (mem_range.mpr (by omega)) y (mem_range.mpr (by omega))⟩

end CollatzConjecture.Ceiling.TwoClassSampleMarkers

namespace CollatzConjecture.Ceiling.TwoClassSampleMarkers
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast DiagonalVisibility SparseHighVisitSets TwoClassBalanceTest EscapingBalanceWindow UniformFirstWeight RayAccounting BulkComponentLaw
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

def VelluteMatch (A : Finset ℕ) (s t x y : ℕ) :=
  velluteRead A s x ≠ 0 ∧ velluteRead A s x = velluteRead A t y

def VelluteClock (N K : ℕ) := 12 * Nat.log 2 N + 2*K

def VelluteCorrect (A : Finset ℕ) (N K : ℕ) (S : Finset ℕ) :=
  (∀ x ∈ Icc 1 N, x ∉ S → ∀ t ≥ VelluteClock N K,
    (velluteRead A t x ≠ 0 ↔ ¬Bounded x)) ∧
  ∀ x ∈ Icc 1 N, x ∉ S → ∀ y ∈ Icc 1 N, y ∉ S →
    ∀ s ≥ VelluteClock N K, ∀ t ≥ VelluteClock N K,
    (VelluteMatch A s t x y ↔ (Common x y).Infinite)

/-- One common exceptional set of starts suffices for all
pairs and all later observation dates, even unequal ones. -/
theorem vellute_uniform (e : 0 < ε) {U : ℕ → Finset ℕ} (a : VelluteLists U) :
    ∃ L : ℕ, ∀ K ≥ L, ∀ N ≥ L, ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (S.card:ℝ) ≤ ε*N ∧ VelluteCorrect (U K) N K S := by
  obtain ⟨H,R,_,h⟩ := vellute_clean e a.1
  obtain ⟨P,p⟩ := eventually_atTop.mp (h.and (vellute_low a H))
  refine ⟨max P R,fun K b N c => ?_⟩
  obtain ⟨w,f,g⟩ := p K (by omega)
  let S := population (fun x => ¬VelluteClean H N (U K) x) N
  have t (x : ℕ) (m : x ∈ Icc 1 N) (u : x ∉ S) : VelluteClean H N (U K) x :=
    by_contra fun v => u (crest_pop.mpr ⟨m,v⟩)
  refine ⟨S,fun x d => (crest_pop.mp d).1,w N (by omega),?_,?_⟩
  · intro x l u s q
    obtain ⟨i,r,d,v⟩ := t x l u
    unfold VelluteClock at q
    rw [vellute_lift v (f _ d) (by omega),
      (vellute_stable_eq (f _ d) le_rfl).2,
      ancestor_bounded (show reachesTarget (collatzStep^[i] x) x from ⟨i,rfl⟩)]
  intro x l u y m v s q j r
  obtain ⟨i,ci,d,z⟩ := t x l u
  obtain ⟨k,ck,e,w⟩ := t y m v
  unfold VelluteClock at q r
  unfold VelluteMatch
  rw [vellute_lift z (f _ d) (by omega),vellute_lift w (f _ e) (by omega)]
  exact (g _ d _ e).trans (vellute_shift x y i k)

theorem vellute_test (e : 0 < ε) {m : ℕ → ℕ} (h : VelluteSeeds m) :
    ∃ L : ℕ, ∀ K ≥ L, ∀ N ≥ L, ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (S.card:ℝ) ≤ ε*N ∧ VelluteCorrect (velluteList K (m K)) N K S :=
  vellute_uniform e (vellute_lists h)

end CollatzConjecture.Ceiling.TwoClassSampleMarkers
