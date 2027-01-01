import Collatz.Community.Ledger.TritFirstCrossing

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
# Exactly one first crossing per escaping component at late dates

Record an odd positive integer y at the first positive depth m where
h m y > e*y. Keep it if it does not return to itself in the first
m odd steps. The finite list juteSet uses y < 3^m, which is automatic
for all sufficiently large m. Choose any fixed threshold 0 < e <= C,
where C is a positive trace floor as in MaximalOccupation.

* jute_cover. Every sufficiently late high row passing the return
  test occurs before position m on one of finitely many fixed odd
  paths. This uses the community signed transport in OddTableSquare.
* jute_back. Every late record on the list is a successor of a
  previous record. Minimize date less position for each source.
* jute_exact. From some date on, the odd map carries successive
  lists bijectively and all their members escape. For each x the
  list has exactly one member in its component iff the component
  escapes and ever has a high row. See also jute_unique and
  jute_class for the separate directions.
* jute_active, jute_quiet, jute_law. An escaping x with e*x < 1 is
  represented at all sufficiently late dates. Eventual emptiness for
  all small thresholds is equivalent to NoDivergentOrbit.

This is the guarded part of n-c1d9bb236f. No exceptional thresholds
within the stated interval, no effective onset, no exclusion of
escape or other cycles.
-/

namespace CollatzConjecture.Ceiling.TritCrossingComponents
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness TritFirstCrossing
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def JuteOpen (N y : ℕ) := ∀ i : ℕ, 0 < i → i ≤ N → oddAdvance^[i] y ≠ y

lemma jute_open (o : Odd x) (v : ¬Bounded x) (t N : ℕ) :
    JuteOpen N (oddAdvance^[t] x) := by
  intro i p _ f
  rw [← Function.iterate_add_apply] at f
  have g : i+t=t := odd_successive v (by
    simp only [oddPath,stem_odd o]
    exact f)
  omega

end CollatzConjecture.Ceiling.TritCrossingComponents

namespace CollatzConjecture.Ceiling.TritCrossingComponents
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness TritFirstCrossing
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

/-- A source has at most one hit of an open target in m odd steps. -/
lemma jute_once (w : JuteOpen m y) (a : i < m) (b : j < m)
    (u : oddPath x i=y) (v : oddPath x j=y) : i=j := by
  have step (i j : ℕ) (p : i < j) (l : j < m)
      (g : oddPath x i=y) (h : oddPath x j=y) : False := by
    refine w (j-i) (by omega) (by omega) ?_
    rw [← g,oddPath,← Function.iterate_add_apply,Nat.sub_add_cancel p.le]
    exact h.trans g.symm
  rcases lt_trichotomy i j with q|q|q
  · exact (step i j q b u v).elim
  · exact q
  exact (step j i q a v u).elim

lemma jute_weight (w : JuteOpen m y) (x : ℕ) :
    ‖pulseLine m x (markOdd y)‖ ≤ 1 := by
  by_cases q : ∀ i < m-kk x, oddPath x i ≠ y
  · rw [line_none q,norm_zero];norm_num
  push Not at q
  obtain ⟨i,u,v⟩ := q
  have a : pulseLine m x (markOdd y) = rowPath x i := by
    rw [line_weight,sum_eq_single_of_mem i (mem_range.mpr u),markOdd,flag_yes v,mul_one]
    intro j l r
    have := mem_range.mp l
    have g : oddPath x j ≠ y := fun t => r (jute_once w (by omega) (by omega) t v)
    rw [markOdd,flag_no g,mul_zero]
  have r := odd_discount_range (oddStem x) i
  rw [a,rowPath,Real.norm_eq_abs,abs_of_pos r.1]
  exact r.2

noncomputable def juteRemainder (k x : ℕ) :=
  if x < k then 0 else ‖newTrit 0 x‖

lemma jute_remainder (k : ℕ) : Summable (juteRemainder k) :=
  Summable.of_nonneg_of_le (fun _ => ite_nonneg le_rfl (norm_nonneg _))
    (fun x => by unfold juteRemainder; split <;> simp) newTrit_first.norm

theorem jute_small : Tendsto (fun k => ∑' x, juteRemainder k x) atTop (𝓝 0) := by
  rw [← tsum_zero (α:=ℝ) (β:=ℕ)]
  apply tendsto_tsum_of_dominated_convergence newTrit_first.norm
  · intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop x] with k r
    exact (ite_eq_left r).symm
  exact Eventually.of_forall fun k x => by
    unfold juteRemainder
    split <;> simp

end CollatzConjecture.Ceiling.TritCrossingComponents

namespace CollatzConjecture.Ceiling.TritCrossingComponents
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness TritFirstCrossing
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma jute_pay (o : Odd y) (w : JuteOpen m y)
    (u : ∀ x < k, ∀ i < m, oddPath x i ≠ y) :
    pulse m y ≤ ∑' x, juteRemainder k x := by
  let f := fun x => pulseLine m x (markOdd y)*newTrit 0 x
  have a (x : ℕ) : ‖f x‖ ≤ juteRemainder k x := by
    unfold f juteRemainder
    split
    · rename_i h
      rw [line_none (fun i l => u x h i (by omega)),zero_mul,norm_zero]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (jute_weight w x)
  rw [pulse_mark o]
  exact (Summable.of_norm_bounded (jute_remainder k) a).tsum_le_tsum
    (fun x => (le_abs_self _).trans (a x)) (jute_remainder k)

/-- All open high rows are captured up to the exact date m by a
fixed list of initial odd paths. Each path gets at most m visits. -/
theorem jute_cover (e : 0 < ε) :
    ∃ B : ℕ, ∀ᶠ m : ℕ in atTop, ∀ y : ℕ, Odd y → JuteOpen m y →
      ε*y < h m y → ∃ x < B, ∃ i < m, oddPath x i=y := by
  obtain ⟨k,u⟩ := (jute_small.eventually (gt_mem_nhds (half_pos e))).exists
  obtain ⟨A,t⟩ := eventually_atTop.mp (H_fade.eventually (gt_mem_nhds (half_pos e)))
  refine ⟨A+k,?_⟩
  filter_upwards [ramie_large e,eventually_gt_atTop 0] with m r l y o w f
  by_contra! p
  have v : A ≤ y := le_of_not_gt fun b => p y (by omega) 0 l (by
    simp only [oddPath,Function.iterate_zero_apply,stem_odd o])
  have d : (y:ℝ) < 3^m :=
    lt_of_mul_lt_mul_left ((f.trans_le (SquareRootClock.trit_peak ..)).trans_le r) e.le
  have b := (jute_pay (k:=k) o w (fun x h => p x (by omega))).trans_lt u
  rw [pulse_inside ((fits_trits l).mpr (by exact_mod_cast d))] at b
  have z : ε < hRow m y := (lt_div_iff₀
    (show (0:ℝ) < y by exact_mod_cast o.pos)).mpr f
  linarith only [b,z,t y v]

end CollatzConjecture.Ceiling.TritCrossingComponents

namespace CollatzConjecture.Ceiling.TritCrossingComponents
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness TritFirstCrossing
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

/-- First crossing at this date with the finite return test. -/
def JuteFresh (ε : ℝ) (m y : ℕ) :=
  HempSeen ε m y ∧ ¬ HempSeen ε (m-1) y ∧ JuteOpen m y

lemma jute_first (p : JuteFresh ε m y) :
    0 < m ∧ Odd y ∧ ε*y < h m y := by
  obtain ⟨⟨o,k,l,t,b⟩,v,_⟩ := p
  have g : k=m := by
    by_contra f
    exact v ⟨o,k,l,by omega,b⟩
  subst k
  exact ⟨l,o,b⟩

lemma jute_fixed (ε : ℝ) (y : ℕ) :
    ∀ᶠ m : ℕ in atTop, ¬JuteFresh ε (m+1) y := by
  by_cases a : ∃ t, HempSeen ε t y
  · obtain ⟨k,p⟩ := a
    filter_upwards [eventually_ge_atTop k] with m u v
    exact v.2.1 (hemp_more p u)
  exact Eventually.of_forall fun _ p => a ⟨_,p.1⟩

lemma jute_head (ε : ℝ) (x i : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, JuteFresh ε (m+1) (oddPath x j) → i < j := by
  have a : ∀ᶠ m : ℕ in atTop, ∀ j ∈ range (i+1), ¬JuteFresh ε (m+1) (oddPath x j) :=
    (eventually_all_finset _).mpr fun j _ => jute_fixed ε _
  filter_upwards [a] with m f j h
  exact lt_of_not_ge fun t => f j (mem_range.mpr (by omega)) h

lemma jute_advance (f : TraceFloor C) (a : ε ≤ C) (p : HempSeen ε m y) :
    HempSeen ε (m+1) (oddAdvance y) :=
  hemp_advance (m:=m+1) (fun z _ u =>
    (quince_floor f.1).mp f.2 _ _ (by omega) u) a p (by omega)

lemma jute_relay (f : TraceFloor C) (a : ε ≤ C)
    (p : HempSeen ε m (oddPath x i)) (t : ℕ) :
    HempSeen ε (m+t) (oddPath x (i+t)) := by
  induction t with
  | zero => exact p
  | succ t ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,
      show oddPath x (i+t+1)=oddAdvance (oddPath x (i+t)) from Function.iterate_succ_apply' ..]
    exact jute_advance f a ih

end CollatzConjecture.Ceiling.TritCrossingComponents

namespace CollatzConjecture.Ceiling.TritCrossingComponents
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness TritFirstCrossing
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma jute_before (f : TraceFloor C) (a : ε ≤ C)
    (p : JuteFresh ε (m+1) (oddAdvance y)) (b : HempSeen ε m y) :
    JuteFresh ε m y := by
  refine ⟨b,?_,?_⟩
  · intro u
    obtain ⟨_,k,l,q,_⟩ := b
    exact p.2.1 (hemp_more (jute_advance f a u) (by omega))
  intro i l v r
  refine p.2.2 i l (by omega) ?_
  rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',r]

/-- Minimize date less position among discoveries supplied by a
fixed path where the position is strictly below the date. -/
theorem jute_path (f : TraceFloor C) (a : ε ≤ C) (x : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ j < m+1, JuteFresh ε (m+1) (oddPath x j) →
      ∃ y : ℕ, JuteFresh ε m y ∧ oddAdvance y=oddPath x j := by
  let P (d : ℕ) := ∃ i n : ℕ, i < n ∧ n-i=d ∧ JuteFresh ε n (oddPath x i)
  by_cases q : ∃ d, P d
  · obtain ⟨i,n,u,g,p⟩ := Nat.find_spec q
    filter_upwards [jute_head ε x i] with m r j l b
    have e : Nat.find q ≤ m+1-j := Nat.find_min' q ⟨j,m+1,l,rfl,b⟩
    have h := r j b
    obtain ⟨t,z⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
    have w : oddAdvance (oddPath x (i+t))=oddPath x j := by
      rw [show j=i+t+1 by omega]
      exact (Function.iterate_succ_apply' ..).symm
    exact ⟨_,jute_before f a (w.symm ▸ b)
      (hemp_more (jute_relay f a p.1 t) (by omega)),w⟩
  exact Eventually.of_forall fun m j l b => (q ⟨_,j,m+1,l,rfl,b⟩).elim

theorem jute_back (f : TraceFloor C) (e : 0 < ε) (a : ε ≤ C) :
    ∀ᶠ m : ℕ in atTop, ∀ y : ℕ, JuteFresh ε (m+1) y →
      ∃ z : ℕ, JuteFresh ε m z ∧ oddAdvance z=y := by
  obtain ⟨B,h⟩ := jute_cover e
  have t := (eventually_all_finset (range B)).mpr (fun x _ => jute_path f a x)
  filter_upwards [t,(tendsto_add_atTop_nat 1).eventually h] with m b r y u
  obtain ⟨_,o,v⟩ := jute_first u
  obtain ⟨x,g,i,l,rfl⟩ := r y o u.2.2 v
  exact b x (mem_range.mpr g) i l u

end CollatzConjecture.Ceiling.TritCrossingComponents

namespace CollatzConjecture.Ceiling.TritCrossingComponents
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness TritFirstCrossing
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

noncomputable def juteSet (ε : ℝ) (m : ℕ) :=
  (range (3^m)).filter (JuteFresh ε m)

lemma jute_inside (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ y, y ∈ juteSet ε m ↔ JuteFresh ε m y := by
  filter_upwards [ramie_large e] with m w y
  refine ⟨fun p => (mem_filter.mp p).2,fun p => mem_filter.mpr ⟨mem_range.mpr ?_,p⟩⟩
  have t : (y:ℝ) < 3^m := lt_of_mul_lt_mul_left ((hemp_height p.1).trans_le w) e.le
  exact_mod_cast t

lemma jute_subset (f : TraceFloor C) (e : 0 < ε) (a : ε ≤ C) :
    ∀ᶠ m : ℕ in atTop, juteSet ε (m+1) ⊆ (juteSet ε m).image oddAdvance := by
  filter_upwards [jute_back f e a,jute_inside e] with m v p y h
  obtain ⟨z,t,g⟩ := v y (mem_filter.mp h).2
  exact mem_image.mpr ⟨z,(p z).mpr t,g⟩

lemma jute_constant (g : ℕ → ℕ) (u : ∀ᶠ m : ℕ in atTop, g (m+1) ≤ g m) :
    ∃ B, ∀ᶠ m : ℕ in atTop, g m=B := by
  obtain ⟨N,h⟩ := eventually_atTop.mp u
  have p : ∃ b, ∃ m ≥ N, g m=b := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨i,t,q⟩ := Nat.find_spec p
  refine ⟨Nat.find p,eventually_atTop.mpr ⟨i,fun m l => ?_⟩⟩
  induction m, l using Nat.le_induction with
  | base => exact q
  | succ k d ih =>
    exact le_antisymm ((h k (by omega)).trans_eq ih) (Nat.find_min' p ⟨k+1,by omega,rfl⟩)

theorem jute_count (f : TraceFloor C) (e : 0 < ε) (a : ε ≤ C) :
    ∃ B, ∀ᶠ m : ℕ in atTop, (juteSet ε m).card=B := by
  apply jute_constant
  filter_upwards [jute_subset f e a] with m b
  exact (card_le_card b).trans card_image_le

end CollatzConjecture.Ceiling.TritCrossingComponents

namespace CollatzConjecture.Ceiling.TritCrossingComponents
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness TritFirstCrossing
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

lemma jute_next (f : TraceFloor C) (e : 0 < ε) (a : ε ≤ C) :
    ∀ᶠ m : ℕ in atTop, Set.BijOn oddAdvance ↑(juteSet ε m) ↑(juteSet ε (m+1)) := by
  obtain ⟨B,h⟩ := jute_count f e a
  filter_upwards [jute_subset f e a,h,(tendsto_add_atTop_nat 1).eventually h] with m p u v
  have g : juteSet ε (m+1) = (juteSet ε m).image oddAdvance :=
    eq_of_subset_of_card_le p (card_image_le.trans (u.trans v.symm).le)
  have w : Set.InjOn oddAdvance ↑(juteSet ε m) :=
    card_image_iff.mp (by rw [← g,u,v])
  rw [g,coe_image]
  exact ⟨fun _ h => ⟨_,h,rfl⟩,w,Set.Subset.rfl⟩

def JuteStable (ε : ℝ) (m : ℕ) :=
  ∀ t : ℕ, Set.BijOn (oddAdvance^[t]) ↑(juteSet ε m) ↑(juteSet ε (m+t))

/-- No exclusion of thresholds tied to limiting integer values
or to the limiting values at moving positions is necessary. -/
theorem jute_stable (f : TraceFloor C) (e : 0 < ε) (a : ε ≤ C) :
    ∀ᶠ m : ℕ in atTop, JuteStable ε m := by
  obtain ⟨K,h⟩ := eventually_atTop.mp (jute_next f e a)
  filter_upwards [eventually_ge_atTop K] with m u
  intro t
  induction t with
  | zero => exact Set.bijOn_id _
  | succ t ih =>
    rw [Function.iterate_succ',← Nat.add_assoc]
    exact (h (m+t) (by omega)).comp ih

lemma jute_date (s : y ∈ juteSet ε m) (t : y ∈ juteSet ε n) : m=n := by
  obtain ⟨a,b,_⟩ := (mem_filter.mp s).2
  obtain ⟨c,d,_⟩ := (mem_filter.mp t).2
  rcases lt_trichotomy m n with l|l|l
  · exact (d (hemp_more a (by omega))).elim
  · exact l
  exact (b (hemp_more c (by omega))).elim

lemma jute_image (v : JuteStable ε m) (p : y ∈ juteSet ε m) (i : ℕ) :
    oddPath y i ∈ juteSet ε (m+i) := by
  have o := (jute_first (mem_filter.mp p).2).2.1
  rw [oddPath,stem_odd o]
  exact (v i).1 p

end CollatzConjecture.Ceiling.TritCrossingComponents

namespace CollatzConjecture.Ceiling.TritCrossingComponents
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness TritFirstCrossing
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

/-- Every surviving first crossing in the stable regime escapes. -/
theorem jute_escape (v : JuteStable ε m) (p : y ∈ juteSet ε m) : ¬Bounded y := by
  have a : Function.Injective (oddPath y) := by
    intro i j h
    have d := jute_date (h ▸ jute_image v p i : oddPath y j ∈ juteSet ε (m+i))
      (jute_image v p j)
    omega
  have g : Tendsto (oddPath y) atTop atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact a.tendsto_cofinite
  rintro ⟨B,h⟩
  obtain ⟨i,u⟩ := (g.eventually (eventually_gt_atTop B)).exists
  obtain ⟨j,r⟩ := odd_reached y i
  exact u.not_ge (r ▸ h j)

/-- Two stable first crossings cannot even meet at different dates. -/
theorem jute_unique (v : JuteStable ε m) (p : y ∈ juteSet ε m)
    (q : z ∈ juteSet ε m) (r : Same y z) : y=z := by
  obtain ⟨i,j,h⟩ := odd_both (common_infinite.mpr ⟨r,jute_escape v p⟩)
  change oddPath y i=oddPath z j at h
  have g := jute_date (h ▸ jute_image v p i : oddPath z j ∈ juteSet ε (m+i))
    (jute_image v q j)
  have d : i=j := by omega
  subst j
  rw [oddPath,oddPath,stem_odd (jute_first (mem_filter.mp p).2).2.1,
    stem_odd (jute_first (mem_filter.mp q).2).2.1] at h
  exact (v i).2.1 p q h

def JuteClass (ε : ℝ) (x : ℕ) :=
  ∃ k y : ℕ, HempSeen ε k y ∧ (Common x y).Infinite

lemma jute_member (v : JuteStable ε m) (p : y ∈ juteSet ε m) :
    JuteClass ε y :=
  ⟨m,y,(mem_filter.mp p).2.1,common_infinite.mpr ⟨Same.refl _,jute_escape v p⟩⟩

end CollatzConjecture.Ceiling.TritCrossingComponents

namespace CollatzConjecture.Ceiling.TritCrossingComponents
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness TritFirstCrossing
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

theorem jute_enters (f : TraceFloor C) (e : 0 < ε) (a : ε ≤ C)
    (b : HempSeen ε m y) (v : ¬Bounded y) :
    ∃ i : ℕ, JuteFresh ε (m+1) (oddPath y i) := by
  obtain ⟨R,l⟩ := exists_nat_gt ((2:ℝ)^m/ε)
  rw [div_lt_iff₀ e,mul_comm] at l
  obtain ⟨k,w⟩ := ((odd_high v).eventually (eventually_ge_atTop R)).exists
  have t : ∃ i : ℕ, ¬HempSeen ε m (oddPath y i) := by
    refine ⟨k,fun r => ?_⟩
    exact (hemp_height r).not_ge (l.le.trans (mul_le_mul_of_nonneg_left
      (show (R:ℝ) ≤ oddPath y k by exact_mod_cast w) e.le))
  obtain ⟨i,p,lo⟩ : ∃ i : ℕ, ¬HempSeen ε m (oddPath y i) ∧
      ∀ j < i, HempSeen ε m (oddPath y j) :=
    ⟨Nat.find t,Nat.find_spec t,fun j l => not_not.mp (Nat.find_min t l)⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by
    rintro rfl
    exact p (by simpa only [oddPath,Function.iterate_zero_apply,stem_odd b.1] using b))
  refine ⟨j+1,?_,p,?_⟩
  · rw [show oddPath y (j+1)=oddAdvance (oddPath y j) from Function.iterate_succ_apply' ..]
    exact jute_advance f a (lo j (by omega))
  rw [oddPath,stem_odd b.1]
  exact jute_open b.1 v _ _

/-- At every sufficiently late date the record contains a representative
of every escaping component which ever crosses the threshold. -/
theorem jute_class (f : TraceFloor C) (e : 0 < ε) (a : ε ≤ C)
    (v : JuteStable ε m) (p : JuteClass ε x) :
    ∃ z ∈ juteSet ε m, Same x z := by
  obtain ⟨k,y,t,r⟩ := p
  obtain ⟨j,u,g⟩ := ((eventually_ge_atTop (m+k)).and
    ((tendsto_add_atTop_nat 1).eventually (jute_inside e))).exists
  obtain ⟨i,h⟩ := jute_enters f e a (m:=j) (hemp_more t (by omega)) (both_escape r).2
  obtain ⟨s,w⟩ := Nat.exists_eq_add_of_le (show m ≤ j+1 by omega)
  have l : oddPath y i ∈ juteSet ε (m+s) := w ▸ (g _).mpr h
  obtain ⟨z,q,d⟩ := (v s).2.2 l
  have b : Same z (oddPath y i) := d ▸ same_ancestor (clock_reach odd_advance_clock z s)
  exact ⟨z,q,((common_infinite.mp r).1.trans (same_ancestor (odd_reached y i))).trans b.symm⟩

end CollatzConjecture.Ceiling.TritCrossingComponents

namespace CollatzConjecture.Ceiling.TritCrossingComponents
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness TritFirstCrossing
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

/-- The guarded first-crossing list gives exactly one name for every
escaping component that ever crosses, without exceptional thresholds. -/
theorem jute_exact (f : TraceFloor C) (e : 0 < ε) (a : ε ≤ C) :
    ∀ᶠ m : ℕ in atTop, JuteStable ε m ∧
      (∀ y ∈ juteSet ε m, ¬Bounded y) ∧
      (∀ x, JuteClass ε x ↔ ∃! y, y ∈ juteSet ε m ∧ Same x y) := by
  filter_upwards [jute_stable f e a] with m v
  refine ⟨v,fun _ p => jute_escape v p,fun x => ⟨?_,?_⟩⟩
  · intro p
    obtain ⟨z,u,h⟩ := jute_class f e a v p
    exact ⟨z,⟨u,h⟩,fun y q => jute_unique v q.1 u (q.2.symm.trans h)⟩
  rintro ⟨y,⟨p,h⟩,_⟩
  have r : ¬Bounded x := mt (matched_bounded h).mp (jute_escape v p)
  exact ⟨m,y,(mem_filter.mp p).2.1,common_infinite.mpr ⟨h,r⟩⟩

lemma jute_start (e : 0 < ε) (v : ¬Bounded x) (t : ε*x < 1) : JuteClass ε x := by
  have p := hemp_first (visits_odd_stem (escaping_pos v))
    ((mul_le_mul_of_nonneg_left (show (oddStem x:ℝ) ≤ x by exact_mod_cast stem_drop x) e.le).trans_lt t) e
  exact ⟨1,oddPath x 1,p,common_infinite.mpr ⟨same_ancestor (odd_reached x 1),v⟩⟩

end CollatzConjecture.Ceiling.TritCrossingComponents

namespace CollatzConjecture.Ceiling.TritCrossingComponents
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace UniformTraceFloor MaximalOccupation RayAccounting OddTableSquare FiniteTritFloor TritTableCompactness TritFirstCrossing
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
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

theorem jute_active (f : TraceFloor C) (e : 0 < ε) (a : ε ≤ C)
    (v : ¬Bounded x) (t : ε*x < 1) :
    ∀ᶠ m : ℕ in atTop, ∃! y, y ∈ juteSet ε m ∧ Same x y := by
  filter_upwards [jute_exact f e a] with m u
  exact (u.2.2 x).mp (jute_start e v t)

theorem jute_quiet (g : NoDivergentOrbit) (f : TraceFloor C) (e : 0 < ε) (a : ε ≤ C) :
    ∀ᶠ m : ℕ in atTop, juteSet ε m = ∅ := by
  filter_upwards [jute_stable f e a] with m v
  exact eq_empty_iff_forall_notMem.mpr fun y w =>
    jute_escape v w (g y (jute_first (mem_filter.mp w).2).2.1.pos)

theorem jute_law :
    (∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ c →
      ∃ᶠ m : ℕ in atTop, juteSet ε m = ∅) ↔ NoDivergentOrbit := by
  obtain ⟨C,p⟩ := floor_exists
  refine ⟨?_,fun g => ⟨C,p.1,fun _ e a => (jute_quiet g p e a).frequently⟩⟩
  rintro ⟨c,l,h⟩ x o
  by_contra v
  let δ : ℝ := min c (min C (1/(x:ℝ)/2))
  have b : 0 < (x:ℝ) := by positivity
  have t : 0 < δ := lt_min l (lt_min p.1 (by positivity))
  have a : δ*x < 1 := by
    rw [← lt_div_iff₀ b]
    exact (le_trans (min_le_right ..) (min_le_right ..)).trans_lt
      (half_lt_self (by positivity))
  obtain ⟨m,u,y,w,_⟩ := ((h δ t (min_le_left ..)).and_eventually
    (jute_active p t ((min_le_right ..).trans (min_le_left ..)) v a)).exists
  exact notMem_empty y (u ▸ w.1)

end CollatzConjecture.Ceiling.TritCrossingComponents
