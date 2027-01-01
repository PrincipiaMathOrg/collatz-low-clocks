import Collatz.Community.Ledger.SharedArrowShell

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
# Off-cycle entrances and first missing sources in one frozen graph

Keep the recorded ordinary arrows of [N,2N) fixed while measuring
1,...,M for M < 2N. No cycle assumption. In addition to high stops,
recognize only those incoming arrows with source a < M outside a
cycle whose successor completes a return within M steps. All arrows
for that verification have to appear in the table. Omit a=8.

* garnet_limit. The sum of squared frequencies of the recorded gates
  tends to the probability of a shared stem into a different cycle,
  uniformly in M < 2N <= 5*2^n as M tends to infinity.
* garnet_both. Combining with high gaps reads the positive parent
  obstruction with weight one and the absolute test with weight two.
* garnet_once, garnet_mass and garnet_peak. The two types of column
  are disjoint. The unit price in integer counts lies between peak^2
  and peak times the number of unmarked inputs on the same prefix.

Uses SharedArrowTransfer, the off-cycle gate theorem from InwardBalance
and the project's common-orbit law. No independent proof of a bound
forcing either limiting contribution to vanish.
-/

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- A stop at a after erasing its outgoing arrow detects visits to a.
No exploration past a missing source is allowed. -/
def garnetHit (S : Finset ℕ) (a x : ℕ) :=
  rubyRun (S.erase a) (S.erase a).card x

lemma garnet_visit (S : Finset ℕ) (a x : ℕ) :
    garnetHit S a x = a ↔ RubyWalk S x a := by
  constructor
  · intro h
    obtain ⟨i,u,v⟩ := ruby_walk (S.erase a) (S.erase a).card x
    exact ⟨i,u.trans h,fun j g => (mem_erase.mp (v j g)).2⟩
  rintro ⟨i,u,v⟩
  have b : ∃ t, collatzStep^[t] x = a := ⟨i,u⟩
  have c := Nat.find_min' b u
  exact ((ruby_stop ..).mp (show RubyStop (S.erase a) x a from
    ⟨notMem_erase _ _,Nat.find b,Nat.find_spec b,fun j g =>
      mem_erase.mpr ⟨Nat.find_min b g,v j (g.trans_le c)⟩⟩)).1

lemma garnet_step (p : x ∈ S) (u : x ≠ a) :
    RubyWalk S (collatzStep x) a ↔ RubyWalk S x a := by
  constructor
  · rintro ⟨i,e,r⟩
    refine ⟨i+1,e,?_⟩
    rintro (_|k) h
    · exact p
    exact r k (Nat.succ_lt_succ_iff.mp h)
  rintro ⟨_|i,e,r⟩
  · exact (u e).elim
  exact ⟨i,e,fun k h => r (k+1) (Nat.succ_lt_succ h)⟩

lemma garnet_rule (v : a < cragH j) :
    AgateRule N n j (fun x => RubyWalk (onyxSources N n) x a) :=
  fun _ b w => garnet_step b (by omega)

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- The gate lies off the cycle. Its successor returns in at most M
steps and every source needed to see the return belongs to S. -/
def garnetDoors (S : Finset ℕ) (M : ℕ) :=
  (range M).filter fun a => a ≠ 8 ∧ ∃ k ∈ range M,
    collatzStep^[k+1] (collatzStep a) = collatzStep a ∧
    collatzStep^[k+1] a ≠ a ∧ ((range (k+2)).filter (fun i => collatzStep^[i] a ∉ S)) = ∅

lemma garnet_known (v : a ∈ garnetDoors S M) : a ∈ shown M := by
  obtain ⟨h,l,k,p,r,u,_⟩ := mem_filter.mp v
  exact mem_filter.mpr ⟨h,l,k,mem_range.mp p,r,u⟩

lemma garnet_inside (v : a ∈ garnetDoors S M) (i : ℕ) :
    collatzStep^[i] a ∈ S := by
  obtain ⟨_,_,k,_,r,_,b⟩ := mem_filter.mp v
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases lt_or_ge i (k+2) with t|t
    · by_contra g
      have c : i ∈ (range (k+2)).filter (fun j => collatzStep^[j] a ∉ S) := mem_filter.mpr ⟨mem_range.mpr t,g⟩
      rw [b] at c
      exact notMem_empty _ c
    have g : collatzStep^[k+2] a = collatzStep a := r
    rw [← Nat.sub_add_cancel t,Function.iterate_add_apply,g]
    exact ih (i-(k+2)+1) (by omega)

lemma garnet_separate (v : a ∈ garnetDoors S M) (h : RubyWalk S x a) :
    ¬RubyStop S x z := by
  obtain ⟨i,rfl,b⟩ := h
  rintro ⟨f,j,rfl,_⟩
  rcases lt_or_ge j i with w|w
  · exact f (b _ w)
  apply f
  rw [← Nat.sub_add_cancel w,Function.iterate_add_apply]
  exact garnet_inside v _

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

lemma garnet_other (q : a ∈ shown K) : ¬One a := by
  obtain ⟨d,l⟩ := shown_spec q
  intro w
  rcases path_eight w with t|t
  · exact d.1 ((show Cyclic 1 from ⟨3,by decide,by decide⟩).forward t)
  exact l (door_unique d main_door ⟨0,rfl⟩ t)

lemma garnet_clean (p : ¬One x) (t : 0 < x) (i : ℕ) :
    4 < collatzStep^[i] x ∧ collatzStep^[i] x ≠ 8 := by
  have r := iterate_collatzStep_pos t i
  have q : ¬One (collatzStep^[i] x) :=
    mt (same_one (same_ancestor (show reachesTarget (collatzStep^[i] x) x from ⟨i,rfl⟩))).mpr p
  generalize collatzStep^[i] x = z at *
  constructor
  · by_contra! h
    interval_cases z
    · exact q ⟨0,rfl⟩
    · exact q ⟨1,by decide⟩
    · exact q ⟨7,by decide⟩
    · exact q ⟨2,by decide⟩
  rintro rfl
  exact q ⟨3,by decide⟩

lemma garnet_path (v : x ∈ Ico N (2*N)) (l : 0 < N) (t : a ∈ shown K)
    (q : 2*N ≤ 5*2^n) (f : OnyxRead N n a x) :
    RubyWalk (onyxSources N n) x a := by
  obtain ⟨i,u,g⟩ := f
  have b := mt (same_one (same_ancestor (show reachesTarget a x from ⟨i,u⟩))).mp (garnet_other t)
  have h := garnet_clean b (l.trans_le (mem_Ico.mp v).1)
  refine ⟨i,u,?_⟩
  intro j r
  exact (onyx_sources ..).mpr (onyx_path v r (g j r) (fun d _ => (h d).2) (h j).1
    (q.trans (Nat.mul_le_mul_right _ (h j).1)))

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

lemma garnet_show (K : ℕ) :
    ∃ B, ∀ M ≥ B, ∀ N n : ℕ, M < 2*N → 2*N ≤ 5*2^n →
      shown K ⊆ garnetDoors (onyxSources N n) M := by
  let L := ((range K) ×ˢ (range (K+1))).sup
    (fun p => collatzStep^[p.2] p.1)
  refine ⟨K+L,?_⟩
  intro M l N n s h a f
  obtain ⟨p,v,k,q,t,r⟩ := mem_filter.mp f
  have g : a < K := mem_range.mp p
  have b : 0 < a := by
    by_contra! e
    have := (shown_spec f).1.1
    rw [show a=0 by omega] at this
    exact this ⟨1,by decide,by decide⟩
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),v,k,mem_range.mpr (by omega),t,r,?_⟩
  apply eq_empty_of_forall_notMem
  intro i e
  obtain ⟨z,o⟩ := mem_filter.mp e
  have d := mem_range.mp z
  have e₁ : (a,i) ∈ (range K) ×ˢ (range (K+1)) :=
    mem_product.mpr ⟨p,mem_range.mpr (show i<K+1 by omega)⟩
  have w : collatzStep^[i] a ≤ L := le_sup
    (f:=fun p : ℕ × ℕ => collatzStep^[p.2] p.1) e₁
  have c := garnet_clean (garnet_other f) b i
  exact o ((onyx_sources ..).mpr (onyx_halves c.1 c.2 (by omega)
    (h.trans (Nat.mul_le_mul_right _ c.1))))

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

def GarnetLoss (N n a x : ℕ) :=
  reachesTarget a x ∧ ¬RubyWalk (onyxSources N n) x a

lemma garnet_loss_rule (y : a < cragH j) :
    AgateRule N n j (GarnetLoss N n a) := by
  intro x f v
  have t : reachesTarget a (collatzStep x) ↔ reachesTarget a x := by
    constructor
    · rintro ⟨i,u⟩
      exact ⟨i+1,u⟩
    rintro ⟨_|i,u⟩
    · change x = a at u
      omega
    exact ⟨i,u⟩
  exact and_congr t (not_congr (garnet_step f (by omega)))

lemma garnet_charge (k : a ∈ shown K) (l : 0 < N) (q : 2*N ≤ 5*2^n) :
    onyxMean N (GarnetLoss N n a) ≤ onyxMean N (RubyLoss K N n) := by
  refine onyx_order ?_
  intro x f h
  exact ⟨a,mem_range.mp (mem_filter.mp k).1,h.1,fun v =>
    h.2 (garnet_path f l k q v)⟩

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- The prefix loses a negligible fraction of paths to each of a fixed
list of genuine off-cycle entrances, uniformly over larger tables. -/
lemma garnet_short (K : ℕ) (u : 0 < ε) :
    ∃ B, ∀ M ≥ B, ∀ N n : ℕ, M < 2*N → 2*N ≤ 5*2^n →
      ∀ a ∈ shown K, positiveStartsFraction (GarnetLoss N n a) M ≤ ε := by
  obtain ⟨C,c,k⟩ := agate_transfer 1 (zero_lt_one : (0:ℝ) < 1)
  have f : 0 < ε/4 := by positivity
  have s : Tendsto (fun j : ℕ => C/(j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨j,⟨t,b⟩,w⟩ := ((k.and (eventually_ge_atTop (K+1))).and
    (s.eventually (gt_mem_nhds f))).exists
  change C/(j:ℝ) < ε/4 at w
  obtain ⟨A,h⟩ := eventually_atTop.1 (ruby_loss K 5 f)
  refine ⟨2*A+2*2^(24*j)+5*2^(33*j),?_⟩
  intro M v N n l d a z
  have q : 33*j ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^(33*j) ≤ 2^n by omega)
  have o : 5 ≤ cragH j := le_trans (by decide : 5 ≤ 8) (beryl_eight (by omega : 1 ≤ j)).le
  have r : a < cragH j :=
    (mem_range.mp (mem_filter.mp z).1).trans_le ((show K ≤ 20*j by omega).trans
      (show 20*j < 2^(20*j) from Nat.lt_two_pow_self).le)
  have x := t N n M (by omega) (d.trans (Nat.mul_le_mul_right _ o)) q (by omega) l _
    (garnet_loss_rule r)
  have g := (garnet_charge z (by omega : 0 < N) d).trans (h N (by omega) n d)
  rw [pow_one,one_mul] at x
  have y := (abs_le.mp (x.trans (add_le_add (min_le_left _ _) le_rfl))).1
  linarith only [y,g,w,u]

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

def garnetCount (N n M a : ℕ) :=
  ((Icc 1 M).filter fun x => garnetHit (onyxSources N n) a x = a).card

def garnetSquare (N n M : ℕ) :=
  ∑ a ∈ garnetDoors (onyxSources N n) M, garnetCount N n M a ^ 2

noncomputable def garnetFreq (N n M a : ℕ) := (garnetCount N n M a:ℝ)/M

lemma garnet_column (N n M a : ℕ) :
    garnetFreq N n M a + positiveStartsFraction (GarnetLoss N n a) M = densitiesAt M a := by
  let S := onyxSources N n
  let P := fun x => garnetHit S a x = a
  have v : (population (reachesTarget a) M) = (population P M ∪ population (GarnetLoss N n a) M) := by
    ext x
    simp only [population,mem_union,mem_filter,P,GarnetLoss,garnet_visit,S]
    constructor
    · rintro ⟨h,t⟩
      by_cases r : RubyWalk (onyxSources N n) x a
      · exact Or.inl ⟨h,r⟩
      exact Or.inr ⟨h,t,r⟩
    rintro (⟨h,t⟩|⟨h,t,_⟩)
    · exact ⟨h,t.reach⟩
    exact ⟨h,t⟩
  have w : Disjoint (population P M) (population (GarnetLoss N n a) M) := by
    refine disjoint_left.mpr fun x h t => ?_
    simp only [population,mem_filter,P,GarnetLoss,garnet_visit,S] at h t
    exact t.2.2 h.2
  have r : garnetCount N n M a = (population P M).card := by
    unfold garnetCount
    apply congrArg Finset.card
    ext x
    simp only [population,P,S,mem_filter]
  rw [densitiesAt,predecessorFraction,← population_rate,← population_rate,v,
    card_union_of_disjoint w,Nat.cast_add,add_div,garnetFreq,r]

lemma garnet_ceil (N n M a : ℕ) : garnetFreq N n M a ≤ densitiesAt M a := by
  rw [← garnet_column N n M a]
  exact le_add_of_nonneg_right (agate_nn _ _).2

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

noncomputable def garnetRate (N n M : ℕ) :=
  (garnetSquare N n M:ℝ)/(M:ℝ)^2

lemma garnet_sum (N n M : ℕ) :
    garnetRate N n M =
      ∑ a ∈ garnetDoors (onyxSources N n) M, garnetFreq N n M a ^ 2 := by
  simp only [garnetRate,garnetSquare,garnetFreq,Nat.cast_sum,Nat.cast_pow,div_pow,← sum_div]

lemma garnet_upper (N n M : ℕ) :
    garnetRate N n M ≤ observation M (KnownFork M) := by
  rw [garnet_sum,known_square_sample]
  refine (sum_le_sum (g:=fun a => densitiesAt M a ^ 2) (fun a _ => pow_le_pow_left₀
    (by unfold garnetFreq;positivity) (garnet_ceil N n M a) 2)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => garnet_known h) (fun _ _ _ => sq_nonneg _)

lemma garnet_delta (h : positiveStartsFraction (GarnetLoss N n a) M ≤ ε) :
    densitiesAt M a ^ 2 ≤ garnetFreq N n M a ^ 2 + 2*ε := by
  have t := garnet_ceil N n M a
  have u : densitiesAt M a ≤ 1 := prob_le _ _
  have g : 0 ≤ garnetFreq N n M a := by unfold garnetFreq;positivity
  have w := garnet_column N n M a
  have d : densitiesAt M a - garnetFreq N n M a ≤ ε := by linarith only [w,h]
  have v := mul_le_mul d (show densitiesAt M a + garnetFreq N n M a ≤ 2 by
    linarith only [u,t]) (add_nonneg (g.trans t) g) ((sub_nonneg.mpr t).trans d)
  linarith only [v]

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

lemma garnet_lower (K : ℕ) (u : 0 < ε) :
    ∃ B, ∀ M ≥ B, ∀ N n : ℕ, M < 2*N → 2*N ≤ 5*2^n →
      observation M (KnownFork K) ≤ garnetRate N n M + ε := by
  let d := ε/(2*(shown K).card+1)
  have f : 0 < d := by unfold d;positivity
  obtain ⟨B,h⟩ := garnet_short K f
  obtain ⟨A,t⟩ := garnet_show K
  refine ⟨B+A,?_⟩
  intro M v N n l b
  rw [known_square_sample,garnet_sum]
  refine (sum_le_sum (g:=fun a => garnetFreq N n M a ^ 2 + 2*d)
    (fun a z => garnet_delta (h M (by omega) N n l b a z))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg (t M (by omega) N n l b)
    (fun _ _ _ => sq_nonneg _)) ?_
  have e : d*(2*(shown K).card+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [e,f]

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- The measured off-cycle gates recover all the second obstruction.
The cycle and the incoming arrow must be visible in the recorded table. -/
theorem garnet_limit (p : CommonLaw μ) (e : 0 < ε) :
    ∃ B, ∀ M ≥ B, ∀ N n : ℕ, M < 2*N → 2*N ≤ 5*2^n →
      |garnetRate N n M - μ OtherFork| ≤ ε := by
  have f : 0 < ε/3 := by positivity
  obtain ⟨A,t⟩ := p _ f
  obtain ⟨K,v⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp (known_limit p)) _ f)
  obtain ⟨B,h⟩ := garnet_lower K f
  refine ⟨A+K+B,?_⟩
  intro M u N n l b
  have g (i : ℕ) (r : K ≤ i) :
      |μ (KnownFork i)-μ OtherFork| < ε/3 := by simpa only [Real.dist_eq] using v i r
  have w := t M (by omega)
  have x := h M (by omega) N n l b
  have y := garnet_upper N n M
  rw [abs_le]
  constructor
  · linarith only [x,(abs_lt.mp (g K le_rfl)).1,(abs_le.mp (w (KnownFork K))).1]
  linarith only [y,(abs_lt.mp (g M (by omega))).2,(abs_le.mp (w (KnownFork M))).2,e]

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- Both price conventions on the same recorded table.
Use w=1 for the positive part and w=2 for the absolute value. -/
def garnetPrice (N n M w : ℕ) :=
  agateSquare N n M + w*garnetSquare N n M

noncomputable def garnetValue (N n M w : ℕ) :=
  (garnetPrice N n M w:ℝ)/(M:ℝ)^2

lemma garnet_value (N n M w : ℕ) :
    garnetValue N n M w = agateRate N n M + (w:ℝ)*garnetRate N n M := by
  simp only [garnetValue,garnetPrice,Nat.cast_add,Nat.cast_mul,agateRate,garnetRate,
    add_div,mul_div_assoc]

/-- Joint observation of the two obstructions, with the original
coefficient two or with unit coefficient. -/
theorem garnet_both (p : CommonLaw μ) (e : 0 < ε) :
    ∃ B, ∀ M ≥ B, ∀ N n : ℕ, M < 2*N → 2*N ≤ 5*2^n →
      |garnetValue N n M 1 - opalValue μ| ≤ ε ∧
      |garnetValue N n M 2 - obstruction μ| ≤ ε := by
  have t : 0 < ε/3 := by positivity
  obtain ⟨A,h⟩ := agate_limit p t
  obtain ⟨B,g⟩ := garnet_limit p t
  refine ⟨A+B,?_⟩
  intro M v N n l b
  have i := abs_le.mp (h M (by omega) N n l b)
  have j := abs_le.mp (g M (by omega) N n l b)
  simp only [garnet_value,Nat.cast_ofNat,Nat.cast_one,one_mul,opalValue,obstruction,abs_le]
  constructor <;> constructor <;> linarith only [i.1,i.2,j.1,j.2,e]

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

def garnetBins (N n M : ℕ) :=
  rubyBins N n ∪ garnetDoors (onyxSources N n) M

def garnetFiber (N n M a : ℕ) :=
  if 2*N ≤ a then (Icc 1 M).filter fun x => rubyEnd N n x = a
  else (Icc 1 M).filter fun x => garnetHit (onyxSources N n) a x = a

def garnetPeak (N n M : ℕ) :=
  (garnetBins N n M).sup fun a => (garnetFiber N n M a).card

lemma garnet_high (a₀ : a ∈ rubyBins N n) :
    2*N ≤ a ∧ garnetFiber N n M a = (Icc 1 M).filter (fun x => rubyEnd N n x = a) := by
  have v := (mem_filter.mp a₀).2.1
  exact ⟨v,ite_eq_left v⟩

lemma garnet_low (l : M < 2*N) (a₀ : a ∈ garnetDoors (onyxSources N n) M) :
    a < 2*N ∧ garnetFiber N n M a =
      (Icc 1 M).filter fun x => garnetHit (onyxSources N n) a x = a := by
  have v : a < 2*N := (mem_range.mp (mem_filter.mp a₀).1).trans l
  exact ⟨v,ite_eq_right v.not_ge⟩

lemma garnet_break (l : M < 2*N) (n : ℕ) :
    garnetPrice N n M 1 =
      ∑ a ∈ garnetBins N n M, (garnetFiber N n M a).card ^ 2 := by
  have b : Disjoint (rubyBins N n) (garnetDoors (onyxSources N n) M) :=
    disjoint_left.mpr fun a v g => ((garnet_low l g).1.not_ge ((mem_filter.mp v).2.1))
  rw [garnetPrice,one_mul,garnetBins,sum_union b,agateSquare,garnetSquare]
  congr 1
  · exact sum_congr rfl fun a h => by rw [(garnet_high (M:=M) h).2,agateSmall]
  exact sum_congr rfl fun a h => by rw [(garnet_low l h).2,garnetCount]

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

lemma garnet_kind (l : M < 2*N) (p : a ∈ garnetBins N n M)
    (u : x ∈ garnetFiber N n M a) :
    x ∈ Icc 1 M ∧ ((2*N ≤ a ∧ RubyStop (onyxSources N n) x a) ∨
      (a ∈ garnetDoors (onyxSources N n) M ∧ RubyWalk (onyxSources N n) x a)) := by
  rcases mem_union.mp p with h|h
  · rw [(garnet_high (M:=M) h).2] at u
    obtain ⟨r,t⟩ := mem_filter.mp u
    obtain ⟨_,g,f⟩ := mem_filter.mp h
    exact ⟨r,Or.inl ⟨g,(ruby_stop ..).mpr ⟨t,f⟩⟩⟩
  rw [(garnet_low l h).2] at u
  obtain ⟨r,t⟩ := mem_filter.mp u
  exact ⟨r,Or.inr ⟨h,(garnet_visit ..).mp t⟩⟩

lemma garnet_once (l : M < 2*N) (p : a ∈ garnetBins N n M)
    (q : z ∈ garnetBins N n M) (u : x ∈ garnetFiber N n M a)
    (v : x ∈ garnetFiber N n M z) : a = z := by
  rcases (garnet_kind l p u).2 with ⟨_,b⟩|⟨d,b⟩ <;>
    rcases (garnet_kind l q v).2 with ⟨_,c⟩|⟨e,c⟩
  · exact b.unique c
  · exact (garnet_separate e c b).elim
  · exact (garnet_separate d b c).elim
  exact door_unique (shown_spec (garnet_known d)).1 (shown_spec (garnet_known e)).1
    b.reach c.reach

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

lemma garnet_stop (h : OnyxMark N n x) :
    RubyStop (onyxSources N n) x 8 := by
  constructor
  · intro p
    obtain ⟨_,_,i,_,e,v⟩ := (onyx_sources ..).mp p
    exact v i le_rfl e
  rw [OnyxMark,topaz_accept] at h
  obtain ⟨i,u,v⟩ := h
  exact ⟨i,u,fun j g => (onyx_sources ..).mpr (v j g)⟩

lemma garnet_mass (u : 8 < 2*N) (l : M < 2*N) (n : ℕ) :
    (∑ a ∈ garnetBins N n M, (garnetFiber N n M a).card) ≤
      (population (fun x => ¬OnyxMark N n x) M).card := by
  have b : Set.PairwiseDisjoint (↑(garnetBins N n M) : Set ℕ) (garnetFiber N n M) := by
    intro a v z w h
    exact disjoint_left.mpr fun _ f g => h (garnet_once l v w f g)
  rw [← card_biUnion b]
  refine card_le_card ?_
  intro x h
  obtain ⟨a,p,q⟩ := mem_biUnion.mp h
  obtain ⟨r,k⟩ := garnet_kind l p q
  simp only [population,mem_filter]
  refine ⟨r,?_⟩
  intro t
  rcases k with ⟨i,v⟩|⟨i,v⟩
  · have := v.unique (garnet_stop t)
    omega
  exact garnet_separate i v (garnet_stop t)

end CollatzConjecture.Ceiling.SharedArrowGates

namespace CollatzConjecture.Ceiling.SharedArrowGates
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold PrefixLandingLaw ComponentContrast SharedArrowThreshold SharedArrowTransfer CertifiedTargetMargin InwardBalance PositiveParentTest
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

variable {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ → Prop} {Q : Set ℕ → Prop}

/-- The two types of column have disjoint support, also across types.
Use the actual number of unmarked inputs on this prefix as multiplier. -/
theorem garnet_peak (u : 8 < 2*N) (l : M < 2*N) (n : ℕ) :
    garnetPeak N n M ^ 2 ≤ garnetPrice N n M 1 ∧
    garnetPrice N n M 1 ≤
      (population (fun x => ¬OnyxMark N n x) M).card * garnetPeak N n M := by
  rw [garnet_break l]
  constructor
  · by_cases b : (garnetBins N n M).Nonempty
    · obtain ⟨z,h,e⟩ := Finset.exists_mem_eq_sup (garnetBins N n M) b
        (fun a => (garnetFiber N n M a).card)
      rw [garnetPeak,e]
      exact single_le_sum (f:=fun a => (garnetFiber N n M a).card ^ 2)
        (fun _ _ => Nat.zero_le _) h
    simp [garnetPeak,not_nonempty_iff_eq_empty.mp b]
  calc
    _ ≤ ∑ a ∈ garnetBins N n M, (garnetFiber N n M a).card * garnetPeak N n M := by
      refine sum_le_sum fun a h => ?_
      rw [sq]
      exact Nat.mul_le_mul_left _ (le_sup (f:=fun a => (garnetFiber N n M a).card) h)
    _ ≤ _ := by
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (garnet_mass u l n)

end CollatzConjecture.Ceiling.SharedArrowGates
