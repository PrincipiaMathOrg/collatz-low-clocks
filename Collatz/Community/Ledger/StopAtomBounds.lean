import Collatz.Community.Ledger.FullOccupation
import Collatz.Community.Ledger.PositiveStopTail
import Collatz.Community.Ledger.OrdinarySurvivalLimit
import Collatz.Community.Ledger.ExplicitArrivalMargin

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
# Common stops cost order 1/R. The largest atom is R^(-1+o(1)).

Let k_R(y) be deltaAtom for the positive stop DeltaStop OR [0,R].
Its mass is scale = log(4/3)/2. These are true atoms, not empirical hits.

* atlas_atom. For every fixed positive integer m, uniformly in y,
  (R k_R(y))^m <= C_m R eventually.
* atlas_square. R sum_{y in S} k_R(y)^2 <= C for every finite S.
* atlas_window and atlas_lower. Asymptotically all the mass is
  in (R/2,R]. For every c < 2 scale^2, eventually
    (R+1) sum_{y<=R} k_R(y)^2 >= c.
  The two estimates thus have the sharp powers of R.

Proof. Replay low stops from entry below 2^(2000q). The discarded
high stops cost exponentially little by PositiveStopTail. Transfer
the replay event to one octave with RareOctaveFlux at arbitrary log
power, then use UniformPassagePower to make the clock O(q). Before
the stop every state after entry is above R. On the whole octave
FullOccupation gives a peak O(q^2/R) and square O(1/R) for visits
above a suitable floor. The error for every set in atlas_dominate
bounds the positive part of the difference in l1. It is not paid
once per site. Choose q as a small power of R.

The mass after a slow site remains uncontrolled. No return bound.
Thanks to Eric Hou, Matthew Hart, Sven Ullrich, jtsonis, Lech Mazur
and the project teams working on entry, occupancy and density.
-/

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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
/-- Retest an arbitrary event on the low stops with any observation
that is invariant until the first low entry. -/
lemma atlas_low (l : R ≤ H) {Q : ℕ → Prop} (d : AboveRule (H+1) Q)
    (u : Tendsto (positiveStartsFraction Q) atTop (𝓝 ρ))
    (p : ∀ y ≤ H, P (deltaSite (delta_region R) y) → Q y) :
    deltaMass (delta_region R) (fun y => flag (y ≤ H ∧ P y)) ≤ scale*ρ := by
  let c := delta_region H
  let f := (fun y => flag (y ≤ H ∧ P y)) ∘ deltaSite (delta_region R)
  let g := fun x => flag (Q x)
  have e : deltaMass c g = scale*ρ :=
    delta_density c (R:=H) (Q:=Q)
      (fun x z => d x (lt_of_not_ge (fun v => z (Or.inl v))))
      (fun x z => d x z) u
  rw [← e,← estuary_nest (delta_region R) c (fun _ z => z.imp (fun p => p.trans l) id)]
  rw [estuary_retest c (f:=f) (g:=f ∘ deltaSite c)
      (fun x h => by simp only [Function.comp_apply,delta_fix c h]),
      estuary_retest c (f:=g) (g:=g ∘ deltaSite c)
      (fun x h => by simp only [Function.comp_apply,delta_fix c h])]
  refine delta_mono c (fun _ => (flag_bounds _).1) (fun x => ?_) (fun _ => (flag_bounds _).2)
  change f (deltaSite c x) ≤ g (deltaSite c x)
  generalize e : deltaSite c x = y
  have a : DeltaRegion H y := e ▸ delta_hit c x
  unfold f g
  rw [Function.comp_apply]
  by_cases b : deltaSite (delta_region R) y ≤ H ∧ P (deltaSite (delta_region R) y)
  · have l : y ≤ H := by
      rcases a with v|v
      · exact v
      simpa only [delta_fix (delta_region R) (Or.inr v)] using b.1
    rw [flag_yes b,flag_yes (p y l b.2)]
  rw [flag_no b]
  exact (flag_bounds _).1

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

/-- Above the added interval, seeing a high stop entails seeing the
    same stop with the original gate. -/
lemma atlas_high (l : R ≤ H) (P : ℕ → Prop) :
    deltaMass (delta_region R) (fun y => flag (P y)) -
      deltaMass (delta_region R) (fun y => flag (y ≤ H ∧ P y)) ≤
      deltaMass delta_gate (fun y => flag (H < y)) := by
  let c := delta_region R
  let f := fun y => flag (P y) - flag (y ≤ H ∧ P y)
  let g := (fun y => flag (H < y)) ∘ deltaSite delta_gate
  rw [← delta_linear c (delta_flag P) (delta_flag (fun y => y ≤ H ∧ P y)),
    ← estuary_nest delta_gate c (fun _ z => Or.inr z)]
  rw [estuary_retest c (f:=f) (g:=f ∘ deltaSite c)
      (fun x h => by simp only [Function.comp_apply,delta_fix c h]),
      estuary_retest c (f:=g) (g:=g ∘ deltaSite c)
      (fun x h => by simp only [Function.comp_apply,delta_fix c h])]
  have t (y : ℕ) : 0 ≤ f y := by
    unfold f
    by_cases v : y ≤ H
    · rw [and_iff_right v,sub_self]
    rw [flag_no (show ¬(y ≤ H ∧ P y) from fun p => v p.1),sub_zero]
    exact (flag_bounds _).1
  refine delta_mono c (fun _ => t _) (fun x => ?_) (fun _ => (flag_bounds _).2)
  change f (deltaSite c x) ≤ g (deltaSite c x)
  generalize e : deltaSite c x = y
  have a : DeltaRegion R y := e ▸ delta_hit c x
  unfold f g
  rw [Function.comp_apply]
  by_cases v : y ≤ H
  · rw [and_iff_right v,sub_self]
    exact (flag_bounds _).1
  have b : DeltaStop y := a.resolve_left (fun h => v (h.trans l))
  rw [delta_fix delta_gate b,flag_yes (lt_of_not_ge v)]
  exact (sub_le_self _ (flag_bounds _).1).trans (flag_bounds _).2

lemma atlas_tail :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℕ, 1 ≤ q →
      deltaMass delta_gate (fun y => flag (2^(2000*q)-1 < y)) ≤ B/2^(23*q) := by
  obtain ⟨B,h,u⟩ := bluff_tail
  refine ⟨B,h,fun q e => ?_⟩
  let L : ℕ := 2^(2000*q)
  have f : (∑ y ∈ range L, deltaAtom delta_gate y) =
      deltaMass delta_gate (fun y => flag (y < L)) := by
    have := bluff_interval 0 L
    simpa only [Nat.Ico_zero_eq_range,mem_range] using this.symm
  have v := u q e
  rw [f,← bluff_event] at v
  have z : 0 < L := by unfold L; positivity
  simpa only [show ∀ y, 2^(2000*q)-1 < y ↔ ¬y<L from by
    intro y
    change L-1 < y ↔ ¬y<L
    omega] using v

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

open MovingLanding (entry immediate entry_above entry_le)

noncomputable def atlasSite (R H x : ℕ) := deltaSite (delta_region R) (entry H x)

lemma atlas_rule (R H : ℕ) (Q : ℕ → Prop) : AboveRule (H+1) (fun x => Q (atlasSite R H x)) := by
  intro x v
  change Q (atlasSite R H (T x)) ↔ Q (atlasSite R H x)
  rw [atlasSite,atlasSite,entry_above v]

/-- First enter below the auxiliary height, then run to the enlarged
    stop. The error is uniform in the event and the added interval. -/
theorem atlas_replay :
    ∃ B : ℝ, 0 < B ∧ ∀ q R : ℕ, 1 ≤ q → R < 2^(2000*q) →
    ∀ P : ℕ → Prop, ∃ ρ : ℝ,
      Tendsto (positiveStartsFraction (fun x => P (atlasSite R (2^(2000*q)-1) x))) atTop (𝓝 ρ) ∧
      deltaMass (delta_region R) (fun y => flag (P y)) ≤ scale*ρ + B/2^(23*q) := by
  obtain ⟨B,h,v⟩ := atlas_tail
  refine ⟨B,h,?_⟩
  intro q R p u P
  have t := atlas_rule R (2^(2000*q)-1) P
  obtain ⟨ρ,m⟩ := AboveRule.limit t
  have b : R ≤ 2^(2000*q)-1 := by omega
  have a := (atlas_high b P).trans (v q p)
  refine ⟨ρ,m,(sub_le_iff_le_add'.mp a).trans (add_le_add (atlas_low b t m ?_) le_rfl)⟩
  intro y i w
  rwa [atlasSite,immediate i]

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

open MovingLanding (entry immediate entry_above entry_le)

lemma atlas_entry (p : ¬LateThrough t L x) :
    ∃ i ≤ 150*L, entry (2^t-1) x = T^[i] x ∧ ∀ j < i, 2^t ≤ T^[j] x := by
  unfold LateThrough at p
  push Not at p
  obtain ⟨i,b,e⟩ := p
  have h : ∃ t₀, T^[t₀] x ≤ 2^t-1 := ⟨i,by omega⟩
  have v : Nat.find h ≤ i := Nat.find_min' h (by omega)
  refine ⟨Nat.find h,v.trans b,?_,?_⟩
  · rw [entry,dite_eq_left h]
  intro j u
  have := Nat.find_min h u
  omega

lemma atlas_length (u : 1 ≤ t) (v : y < 2^t) : kk y ≤ t := by
  by_cases a : y=0
  · simpa [a,kk] using u
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow a
    (v.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)))

lemma atlas_clock (u : 1 ≤ t) (v : R < 2^t) (l : K ≤ R)
    (p : ¬LateThrough t L x) (q : K ≤ atlasSite R (2^t-1) x) :
    ∃ n ≤ 150*L+300*t, T^[n] x = atlasSite R (2^t-1) x ∧
        ∀ j ≤ n, K ≤ T^[j] x := by
  obtain ⟨i,e,d,a⟩ := atlas_entry p
  let c := delta_region R
  let y := entry (2^t-1) x
  have b : y ≤ 2^t-1 := entry_le _ _
  have f := (delta_short c y).trans
    (Nat.mul_le_mul_left 300 (atlas_length u (by omega : y < 2^t)))
  have g : T^[deltaDate c y+i] x = atlasSite R (2^t-1) x := by
    rw [Function.iterate_add_apply,← d]
    rfl
  refine ⟨deltaDate c y+i,by omega,g,?_⟩
  intro j w
  rcases w.eq_or_lt with r|r
  · rwa [r,g]
  by_cases h : j < i
  · exact l.trans (v.le.trans (a j h))
  have z : T^[j] x = T^[j-i] y := by
    change T^[j] x = T^[j-i] (entry (2^t-1) x)
    rw [d,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ j)]
  rw [z]
  by_contra! h'
  have := delta_first c (n:=j-i) (x:=y) (Or.inl (h'.le.trans l))
  omega

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

lemma atlas_atoms (R : ℕ) (S : Finset ℕ) :
    deltaMass (delta_region R) (fun y => flag (y ∈ S)) = ∑ y ∈ S, deltaAtom (delta_region R) y := by
  rw [delta_discrete _ (delta_flag (fun y => y ∈ S)),tsum_eq_sum (s:=S)]
  · exact sum_congr rfl fun y h => by rw [flag_yes h,one_mul]
  intro y h
  rw [flag_no h,zero_mul]

lemma atlas_early (u : 1 ≤ t) (v : R < 2^t) (l : K ≤ R)
    (N L y : ℕ) (e : K ≤ y) :
    (((Ico N (2*N)).filter fun x =>
      atlasSite R (2^t-1) x = y ∧ ¬LateThrough t L x).card:ℝ) ≤
      ((visitPairs (Ico N (2*N)) K (150*L+300*t) y).card:ℝ) := by
  let A := (Ico N (2*N)).filter fun x =>
    atlasSite R (2^t-1) x = y ∧ ¬LateThrough t L x
  have b : A ⊆ (visitPairs (Ico N (2*N)) K (150*L+300*t) y).image Prod.fst := by
    intro x h
    obtain ⟨i,a,r⟩ := mem_filter.mp h
    obtain ⟨n,p,g,j⟩ := atlas_clock u v l r (e.trans a.ge)
    exact mem_image.mpr ⟨(x,n),in_visitPairs.mpr ⟨i,p,g.trans a,j⟩,rfl⟩
  exact Nat.cast_le.mpr ((card_le_card b).trans card_image_le)

lemma atlas_count (u : 1 ≤ t) (v : R < 2^t) (l : K ≤ R)
    (N L : ℕ) (_p : 0 < N) (s : ∀ y ∈ S, K ≤ y) :
    (∑ x ∈ Ico N (2*N), flag (atlasSite R (2^t-1) x ∈ S)) ≤
      ((population (LateThrough t L) (2*N)).card:ℝ) +
      ∑ y ∈ S, ((visitPairs (Ico N (2*N)) K (150*L+300*t) y).card:ℝ) := by
  let f := atlasSite R (2^t-1)
  let A := (Ico N (2*N)).filter fun x => ¬LateThrough t L x
  have b : ((Ico N (2*N)).filter fun x => f x ∈ S) ⊆
      population (LateThrough t L) (2*N) ∪ A.filter (fun x => f x ∈ S) := by
    intro x h
    obtain ⟨a,t₀⟩ := mem_filter.mp h
    by_cases g : LateThrough t L x
    · have := mem_Ico.mp a
      exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr (by omega),g⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨a,g⟩,t₀⟩)
  have m (x : ℕ) : flag (atlasSite R (2^t-1) x ∈ S) = (if f x ∈ S then (1:ℝ) else 0) := by
    change flag (f x ∈ S) = _
    by_cases v : f x ∈ S <;> simp [flag,v]
  simp only [m,sum_boole]
  refine le_trans (Nat.cast_le.mpr ((card_le_card b).trans (card_union_le ..))) ?_
  rw [Nat.cast_add,← sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
  refine add_le_add le_rfl (sum_le_sum fun y h => ?_)
  rw [show A.filter (fun x => f x = y) =
      (Ico N (2*N)).filter fun x => f x = y ∧ ¬LateThrough t L x by
        ext x; simp only [A,mem_filter]; exact and_assoc.trans (and_congr_right (fun _ => and_comm))]
  exact atlas_early u v l N L y (s y h)

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

def atlasWidth (q : ℕ) := 2^(8000*q)
def atlasTime (q : ℕ) := 150*(8000*q+2)+300*(2000*q)

lemma atlas_size (q : ℕ) :
    0 < atlasWidth q ∧ 2^(2000*q) ≤ atlasWidth q ∧
    16^q ≤ atlasWidth q ∧ 2^q*2^(2000*q) ≤ atlasWidth q ∧
    2*atlasWidth q < 2^(8000*q+2) := by
  unfold atlasWidth
  have t : 16^q = 2^(4*q) := by rw [pow_mul];rfl
  rw [t,← pow_add]
  refine ⟨by positivity,Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_le_pow_right (by decide) (by omega),Nat.pow_le_pow_right (by decide) (by omega),?_⟩
  rw [pow_add]
  have z : 0 < 2^(8000*q) := by positivity
  omega

lemma atlas_octave (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R : ℕ, R < 2^(2000*q) →
    ∀ A : Finset ℕ,
    2*(∑ y ∈ A, deltaAtom (delta_region R) y) ≤
      (∑ x ∈ Ico (atlasWidth q) (2*atlasWidth q),
        flag (atlasSite R (2^(2000*q)-1) x ∈ A))/(atlasWidth q:ℝ) + B/(q:ℝ)^a := by
  obtain ⟨D,B,_,b,f⟩ := headland_octave u
  obtain ⟨U,p,g⟩ := atlas_replay
  obtain ⟨C,c,d⟩ := gulf_exp a 1 (by decide)
  refine ⟨B+2*U*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop 1] with q r l
  intro R h A
  obtain ⟨ρ,m,z⟩ := g q R l h (fun y => y ∈ A)
  rw [atlas_atoms] at z
  have t : 0 ≤ ρ := ge_of_tendsto' m fun i => by
    unfold positiveStartsFraction
    positivity
  have e := atlas_rule R (2^(2000*q)-1) (fun y => y ∈ A)
  rw [Nat.sub_add_cancel (show 1 ≤ 2^(2000*q) from Nat.succ_le_of_lt (by positivity))] at e
  obtain ⟨_,_,u₁,u₂,_⟩ := atlas_size q
  let Q := fun x => atlasSite R (2^(2000*q)-1) x ∈ A
  have v := (f q _ _ r u₁ u₂ (fun x => flag (Q x)) (fun _ => (flag_bounds _).1)
    (delta_flag Q) (skerry_stable (P:=Q) e) _ t (skerry_mean (P:=Q) m)).1
  unfold Q at v
  have w := mul_le_mul_of_nonneg_left ((gulf_one l (23*q)).trans
    (d q (23*q) l (by omega))) p.le
  rw [add_div,mul_assoc (2:ℝ),mul_div_assoc (2:ℝ)]
  rw [← mul_div_assoc,← mul_div_assoc,mul_one] at w
  linarith only [v,w,z]

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

lemma atlas_late (a : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℕ, 1 ≤ q →
      ((population (LateThrough (2000*q) (8000*q+2)) (2*atlasWidth q)).card:ℝ) /
       atlasWidth q ≤ B/(q:ℝ)^a := by
  obtain ⟨B,h,v⟩ := late_power
  obtain ⟨C,c,d⟩ := gulf_exp a 1 (by decide)
  refine ⟨B*2*C,by positivity,fun q l => ?_⟩
  let m := 5*(2000*q/350)
  have f := v (2000*q) _ _ (atlas_size q).2.2.2.2
  push_cast at f
  have p := (atlas_size q).1
  refine le_trans (b:=B*2/2^m) ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact f.trans_eq (by ring)
  have w := mul_le_mul_of_nonneg_left ((gulf_one l m).trans
    (d q m l (by unfold m;omega))) (by positivity : 0 ≤ B*2)
  rwa [← mul_div_assoc,← mul_div_assoc,mul_one] at w

noncomputable def atlasOccupation (q K y : ℕ) :=
  ((visitPairs (Ico (atlasWidth q) (2*atlasWidth q)) K (atlasTime q) y).card:ℝ) /
    atlasWidth q

/-- All subsets simultaneously, with just one error for the whole
    set and no dependence on the largest label. -/
theorem atlas_dominate (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R K : ℕ, R < 2^(2000*q) → K ≤ R →
    ∀ A : Finset ℕ, (∀ y ∈ A, K ≤ y) →
    (∑ y ∈ A, deltaAtom (delta_region R) y) ≤
      (∑ y ∈ A, atlasOccupation q K y) + B/(q:ℝ)^a := by
  obtain ⟨B,b,v⟩ := atlas_octave a u
  obtain ⟨C,c,d⟩ := atlas_late a
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [v,eventually_ge_atTop 1] with q r l
  intro R K h p A s
  have g := r R h A
  have e := div_le_div_of_nonneg_right
    (atlas_count (by omega : 1 ≤ 2000*q) h p (atlasWidth q) (8000*q+2) (atlas_size q).1 s)
    (Nat.cast_nonneg (α:=ℝ) (atlasWidth q))
  rw [add_div] at e
  have z : 0 ≤ ∑ y ∈ A, deltaAtom (delta_region R) y :=
    sum_nonneg fun _ _ => delta_atom_nn ..
  unfold atlasOccupation atlasTime
  rw [← sum_div,add_div]
  linarith only [e,g,z,d q l]

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

lemma atlas_time (p : 1 ≤ q) : atlasTime q+1 ≤ 2000000*q := by
  unfold atlasTime
  omega

lemma atlas_peak (p : 1 ≤ q) (l : 2 ≤ K) (h : K < 2^(2000*q)) (y : ℕ) :
    (K:ℝ)*atlasOccupation q K y ≤ (14*2000000^2:ℝ)*q^2 := by
  obtain ⟨u,v,_⟩ := atlas_size q
  have g : K ≤ 2*atlasWidth q := by omega
  have f := visitPairs_peak (Subset.rfl) l g (atlasTime q) y
  have w : (atlasTime q:ℝ)+1 ≤ 2000000*q := by exact_mod_cast atlas_time p
  have d := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w 2)
      (by norm_num : (0:ℝ) ≤ 14)) (Nat.cast_nonneg (α:=ℝ) (atlasWidth q))
  unfold atlasOccupation
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (K:ℝ)]
  exact f.trans (d.trans_eq (by ring))

/-- A single atom can be charged without losing the mass of its
    neighbours. The clock price is quadratic. -/
theorem atlas_single (a : ℕ) (u : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ R : ℕ, 4 ≤ R → R < 2^(2000*q) →
    ∀ y : ℕ, (R:ℝ)*deltaAtom (delta_region R) y ≤ B*(q:ℝ)^2 + R*(B/(q:ℝ)^a) := by
  obtain ⟨C,c,d⟩ := atlas_dominate a u
  let U : ℝ := 14*2000000^2
  have o : 0 ≤ U := by unfold U; positivity
  refine ⟨3*U+C,by positivity,?_⟩
  filter_upwards [d,eventually_ge_atTop 1] with q r l
  intro R h p y
  by_cases v : 2*y ≤ R
  · rw [lagoon_off v, mul_zero];positivity
  let K := R/2
  have i : 2 ≤ K := by unfold K;omega
  have j : K ≤ R := by unfold K;omega
  have e := r R K p j {y} (by simp only [mem_singleton];rintro _ rfl;unfold K;omega)
  simp only [sum_singleton] at e
  have t := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) R)
  have f := atlas_peak l i (j.trans_lt p) y
  have b : (R:ℝ) ≤ 3*K := by exact_mod_cast (show R ≤ 3*K by unfold K;omega)
  have s := mul_le_mul_of_nonneg_right b (show 0 ≤ atlasOccupation q K y by
    unfold atlasOccupation; positivity)
  have m := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (show C ≤ 3*U+C by linarith only [o]) (by positivity : 0 ≤ (q:ℝ)^a))
    (Nat.cast_nonneg (α:=ℝ) R)
  change (K:ℝ)*atlasOccupation q K y ≤ U*q^2 at f
  linarith only [s,m,t,f,mul_nonneg c.le (sq_nonneg (q:ℝ))]

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

/-- Choose the smallest q with q^a large enough to beat the desired
    physical scale. Eventually q^a is below the replay cutoff. -/
lemma atlas_choice (a D : ℕ) (u : 0 < a) :
    ∀ᶠ R : ℕ in atTop, ∃ q : ℕ, D ≤ q ∧ 1 ≤ q ∧
        R ≤ q^a ∧ q^a ≤ 2^a*R ∧ R < 2^(2000*q) := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt a (by norm_num : (1:ℝ) < 2)
  obtain ⟨N,h⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  let M := max 1 (max D N)
  filter_upwards [eventually_gt_atTop (M^a)] with R l
  have p : ∃ n : ℕ, R ≤ n^a := ⟨R,Nat.le_self_pow u.ne' R⟩
  let q := Nat.find p
  have b : R ≤ q^a := Nat.find_spec p
  have v : M < q := by
    by_contra! e
    exact l.not_ge (b.trans (Nat.pow_le_pow_left e a))
  have g : 1 ≤ q := by unfold M at v;omega
  have d : 2 ≤ q := by unfold M at v;omega
  refine ⟨q,by unfold M at v;omega,g,b,?_,?_⟩
  · have s : (q-1)^a < R := lt_of_not_ge (Nat.find_min p (by change q-1 < q;omega))
    have z := Nat.pow_le_pow_left (by omega : q ≤ 2*(q-1)) a
    rw [mul_pow] at z
    exact z.trans (Nat.mul_le_mul_left _ s.le)
  have f : (q:ℝ)^a / 2^q < 1 := h q (by unfold M at v;omega)
  rw [div_lt_iff₀ (by positivity),one_mul] at f
  have e : q^a < 2^q := by exact_mod_cast f
  exact (b.trans_lt e).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

/-- Almost reciprocal peak. For each fixed m>0 the implied constant
    is independent of the stop site and of R. -/
theorem atlas_atom (m : ℕ) (u : 0 < m) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℕ in atTop, ∀ y : ℕ,
      ((R:ℝ)*deltaAtom (delta_region R) y)^m ≤ B*R := by
  obtain ⟨B,h,d⟩ := atlas_single (2*m) (by omega)
  obtain ⟨D,f₀⟩ := eventually_atTop.1 d
  refine ⟨(2*B)^m*2^(2*m),by positivity,?_⟩
  filter_upwards [atlas_choice (2*m) D (by omega),eventually_ge_atTop 4] with R p l
  obtain ⟨q,r,i,b,z,v⟩ := p
  intro y
  let w := deltaAtom (delta_region R) y
  have g : (R:ℝ)*(B/(q:ℝ)^(2*m)) ≤ B := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast b) h.le
  have e : B ≤ B*(q:ℝ)^2 :=
    le_mul_of_one_le_right h.le (one_le_pow₀ (by exact_mod_cast i))
  have a : (R:ℝ)*w ≤ 2*B*q^2 := by
    have := f₀ q r R l v y
    unfold w
    linarith only [g,e,this]
  have p := mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) (show 0 ≤ w from delta_atom_nn ..)
  refine (pow_le_pow_left₀ p a m).trans ?_
  rw [mul_pow,← pow_mul,mul_assoc ((2*B)^m)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast z) (by positivity)

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

lemma atlas_excess (p : 2*K ≤ R) (A : Finset ℕ) {v : ℕ → ℝ} (t : ∀ i, 0 ≤ v i)
    (h : ∀ S : Finset ℕ, (∀ y ∈ S, K ≤ y) →
       (∑ y ∈ S, deltaAtom (delta_region R) y) ≤ (∑ y ∈ S, v y) + ε) :
    (∑ y ∈ A, deltaAtom (delta_region R) y^2) ≤ 2*(∑ y ∈ A, v y^2)+2*ε^2 := by
  let f := deltaAtom (delta_region R)
  let d := fun y => max (f y-v y) 0
  let S := A.filter fun y => v y < f y
  have b (y : ℕ) (u : y ∈ S) : K ≤ y := by
    obtain ⟨_,r⟩ := mem_filter.mp u
    by_contra! a
    unfold f at r
    rw [lagoon_off (by omega : 2*y ≤ R)] at r
    exact r.not_ge (t y)
  have e : (∑ y ∈ A, d y) ≤ ε := by
    have r := sub_le_iff_le_add'.mpr (h S b)
    rw [← sum_sub_distrib] at r
    have g : (∑ y ∈ A, d y) = ∑ y ∈ S, (f y-v y) := by
      unfold S
      rw [sum_filter]
      refine sum_congr rfl fun y _ => ?_
      unfold d
      by_cases a : v y < f y
      · rw [ite_eq_left a,max_eq_left (sub_nonneg.mpr a.le)]
      rw [ite_eq_right a,max_eq_right (sub_nonpos.mpr (le_of_not_gt a))]
    exact g.le.trans r
  have a (y : ℕ) : 0 ≤ d y := le_max_right ..
  have r := (sum_sq_le_sq_sum_of_nonneg (s:=A) fun y _ => a y).trans
    (pow_le_pow_left₀ (sum_nonneg fun y _ => a y) e 2)
  have g : (∑ y ∈ A, f y^2) ≤ ∑ y ∈ A, (2*v y^2+2*d y^2) := by
    refine sum_le_sum fun y _ => ?_
    have q : f y ≤ v y+d y := sub_le_iff_le_add'.mp (le_max_left ..)
    have l := pow_le_pow_left₀ (show 0 ≤ f y from delta_atom_nn ..) q 2
    nlinarith only [l,sq_nonneg (v y-d y)]
  rw [sum_add_distrib,← mul_sum,← mul_sum] at g
  exact g.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left r (by norm_num)))

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

lemma atlas_bits (D : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∃ h q : ℕ,
      175 ≤ h ∧ D ≤ q ∧ 1 ≤ q ∧ R < 2^(2000*q) ∧
      2*2^h ≤ R ∧ R ≤ 4*2^h ∧ atlasTime q+1 ≤ 2^(h/90) ∧ R ≤ (q^180)^2 := by
  filter_upwards [eventually_ge_atTop (2^(180*(D+21)+1))] with R l
  have t := Nat.log_mono_right (b:=2) l
  rw [Nat.log_pow (by decide : 1 < 2)] at t
  let h := Nat.log 2 R - 1
  let n := h/180
  let q := 2^n
  have v : D+21 ≤ n := by unfold n h;omega
  have e : Nat.log 2 R = h+1 := by unfold h;omega
  have r : 180*n ≤ h := by unfold n;omega
  have s : h < 180*(n+1) := by unfold n;omega
  have a : n < q := Nat.lt_two_pow_self
  have b : R < 2^(h+2) := by
    simpa only [e,Nat.succ_eq_add_one,Nat.add_assoc] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
  refine ⟨h,q,by omega,by omega,by omega,b.trans_le (Nat.pow_le_pow_right (by decide)
    (by omega)),?_,?_,?_,?_⟩
  · have g := Nat.pow_log_le_self 2 (show R ≠ 0 from
      (lt_of_lt_of_le (by positivity) l).ne')
    rwa [e,pow_succ,mul_comm] at g
  · rw [pow_add,mul_comm] at b
    exact b.le
  · have i : 2000000 ≤ q := le_trans (by decide : 2000000 ≤ 2^21)
      (Nat.pow_le_pow_right (by decide) (by omega : 21 ≤ n))
    refine (atlas_time (by omega : 1 ≤ q)).trans ((Nat.mul_le_mul_right q i).trans ?_)
    unfold q
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold q
  rw [← pow_mul,← pow_mul]
  exact b.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

lemma atlas_energy : ∃ B : ℝ, 0 < B ∧ ∀ h q : ℕ, 175 ≤ h → atlasTime q+1 ≤ 2^(h/90) →
    ∀ A : Finset ℕ, (2:ℝ)^h * (∑ y ∈ A, atlasOccupation q (2^h) y^2) ≤ B := by
  obtain ⟨B,p,v⟩ := occupation_square
  refine ⟨B,p,?_⟩
  intro h q a u A
  have b := v _ _ (atlasWidth q) a u A
  have e := (atlas_size q).1
  change (2:ℝ)^h * (∑ y ∈ A, (octaveVisits (atlasWidth q) (2^h) (atlasTime q) y /
    (atlasWidth q:ℝ))^2) ≤ B
  simp only [div_pow,← sum_div,← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr b

/-- Sharp reciprocal scale for the unnormalised probability of a
    common first stop. The same constant applies to every finite list. -/
theorem atlas_square :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℕ in atTop, ∀ A : Finset ℕ,
      (R:ℝ) * (∑ y ∈ A, deltaAtom (delta_region R) y^2) ≤ B := by
  obtain ⟨B,p,v⟩ := atlas_energy
  obtain ⟨C,c,d⟩ := atlas_dominate 180 (by decide)
  obtain ⟨D,e⟩ := eventually_atTop.1 d
  refine ⟨8*B+2*C^2,by positivity,?_⟩
  filter_upwards [atlas_bits D] with R f
  obtain ⟨h,q,a,t,l,r,u,w,i,m₀⟩ := f
  intro A
  have g := atlas_excess u A (v:=atlasOccupation q (2^h))
    (fun _ => by unfold atlasOccupation;positivity)
    (e q t R (2^h) r (by omega))
  have b := mul_le_mul_of_nonneg_right
    (show (R:ℝ) ≤ 4*2^h by exact_mod_cast w)
    (sum_nonneg (s:=A) fun y _ => sq_nonneg (atlasOccupation q (2^h) y))
  have s : (R:ℝ)*(C/(q:ℝ)^180)^2 ≤ C^2 := by
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast m₀) (sq_nonneg _)
  have z := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) R)
  linarith only [v h q a i A,b,s,z]

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

lemma atlas_mass (R : ℕ) :
    (∑ y ∈ range (R+1), deltaAtom delta_gate y) ≤
      ∑ y ∈ range (R+1), deltaAtom (delta_region R) y := by
  have b := atlas_high (le_refl R) (fun _ => True)
  have f : (∑ y ∈ range (R+1), deltaAtom delta_gate y) =
      deltaMass delta_gate (fun y => flag (y ≤ R)) := by
    have := bluff_interval 0 (R+1)
    simpa only [Nat.Ico_zero_eq_range,mem_range,Nat.lt_succ_iff] using this.symm
  have t := atlas_atoms R (range (R+1))
  simp only [mem_range,Nat.lt_succ_iff] at t
  rw [f,← t]
  have z : (fun y => flag (R < y)) = (fun y => flag (¬y ≤ R)) := by
    simp only [not_le]
  simp only [and_true,flag_yes True.intro,delta_total,z,bluff_event] at b
  linarith only [b]

/-- The window ending at R holds asymptotically all of the mass.
    There can also be stops above it. -/
theorem atlas_window :
    Tendsto (fun R : ℕ => ∑ y ∈ range (R+1), deltaAtom (delta_region R) y)
      atTop (𝓝 scale) := by
  have v := (delta_point_sum delta_gate).hasSum.tendsto_sum_nat
  rw [delta_point_total] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (v.comp (tendsto_add_atTop_nat 1)) tendsto_const_nhds atlas_mass ?_
  intro R
  change _ ≤ scale
  rw [← delta_point_total (delta_region R)]
  exact (delta_point_sum _).sum_le_tsum _ (fun _ _ => delta_atom_nn ..)

end CollatzConjecture.Ceiling.StopAtomBounds

namespace CollatzConjecture.Ceiling.StopAtomBounds
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux SelectedLandingRates PositiveStopLaw UniformPassagePower PassageCount ComponentContrast AnyDateVisit FullOccupation RareOctaveFlux PrefixLandingLaw PositiveStopTail OrdinarySurvivalLimit ExplicitArrivalMargin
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

lemma atlas_half (R : ℕ) :
    2*(∑ y ∈ range (R+1), deltaAtom (delta_region R) y)^2 ≤
      ((R:ℝ)+1)*(∑ y ∈ range (R+1), deltaAtom (delta_region R) y^2) := by
  let I := Ico (R/2+1) (R+1)
  have s : I ⊆ range (R+1) := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  have b : (∑ y ∈ I, deltaAtom (delta_region R) y) =
      ∑ y ∈ range (R+1), deltaAtom (delta_region R) y := by
    refine sum_subset s ?_
    intro y h u
    simp only [I,mem_range,mem_Ico] at h u
    exact lagoon_off (by omega)
  have v := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (deltaAtom (delta_region R))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,b] at v
  have j : 2*(I.card:ℝ) ≤ R+1 := by
    exact_mod_cast (show 2*I.card ≤ R+1 by unfold I;rw [Nat.card_Ico];omega)
  refine (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul j (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Matching lower scale already on the finite interval.
    After dividing the atoms by scale, use any lower coefficient <2. -/
theorem atlas_lower (p : C < 2*scale^2) :
    ∀ᶠ R : ℕ in atTop, C ≤
      ((R:ℝ)+1)*(∑ y ∈ range (R+1), deltaAtom (delta_region R) y^2) := by
  filter_upwards [((atlas_window.pow 2).const_mul 2).eventually (lt_mem_nhds p)] with R h
  exact h.le.trans (atlas_half R)

end CollatzConjecture.Ceiling.StopAtomBounds
