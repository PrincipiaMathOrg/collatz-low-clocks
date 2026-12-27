import Collatz.Community.Ledger.FirstHitDifferences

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
# Reading the infinite common-set probability at a single date

Builds on the community CommonLaw and common_infinite, the first-hit
difference law, the endpoint variation and finite return arguments.
Uses jtsonis's trit and density modules based on work of Lech Mazur,
and the progression method of Eric Hou n-a8a4989b01.

For N=2^m take uniform starts in [1,N] and reciprocal mass 1/y
on [N,3N). Apply the shortcut map to both starts for R(m) steps,
with R(m) eventually at least 8m. Count equal endpoints except those
returning in fewer than m positive steps. No infinite label is tested.

* fjord_approx. A finite list of odd common targets sees the infinite
  common-set probability to any precision. The residual probability
  is small uniformly at every sufficiently large sample size.
* fjord_band. For a band of positive offsets of width delta sqrt(m)
  on the reciprocal side the limiting mass equals the infinite
  common-set probability times log(3) times the Gaussian gap profile.
  Recurrent targets cannot contribute after the finite return test.
* fjord_limit_mass and fjord_score. At a single common date the
  mass times sqrt(m) tends to the infinite common-set probability
  times log(3)/(2 sqrt(pi) gullWidth).
* fjord_test. A zero limit is equivalent to NoDivergentOrbit.

The equality includes the case of other cycles of any lengths.
Proving the required vanishing remains open.
-/

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

lemma fjord_step (x i : ℕ) : reachesTarget (T^[i] x) x :=
  exists_collatzIterate_eq_shortcutIterate i x

lemma fjord_bound (h : reachesTarget y x) : Bounded x ↔ Bounded y := by
  obtain ⟨i,rfl⟩ := h
  exact bounded_stable.iter x i

lemma fjord_recur (h : Function.IsPeriodicPt T (i+1) x) : Bounded x := by
  apply (hasBoundedOrbit_iff_shortcutBound x).mpr
  refine ⟨∑ j ∈ range (i+1), T^[j] x,fun n => ?_⟩
  change T^[n] x ≤ _
  rw [← h.iterate_mod_apply n]
  exact single_le_sum (f:=fun j => T^[j] x) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.mod_lt _ (by omega)))

lemma fjord_loop (h : i < j) (e : T^[i] x = T^[j] x) :
    ∃ k : ℕ, Function.IsPeriodicPt T (k+1) (T^[i] x) := by
  obtain ⟨k,w⟩ := Nat.exists_eq_add_of_lt h
  refine ⟨k,?_⟩
  change T^[k+1] (T^[i] x) = T^[i] x
  rw [← Function.iterate_add_apply,show k+1+i=j by omega,← e]

lemma fjord_injective (v : ¬Bounded x) : Function.Injective (fun i : ℕ => T^[i] x) := by
  intro i j e
  rcases lt_trichotomy i j with u|u|u
  · obtain ⟨_,h⟩ := fjord_loop u e
    exact (v ((fjord_bound (fjord_step ..)).mpr (fjord_recur h))).elim
  · exact u
  obtain ⟨_,h⟩ := fjord_loop u e.symm
  exact (v ((fjord_bound (fjord_step ..)).mpr (fjord_recur h))).elim

lemma fjord_periodic (h : Bounded x) :
    ∃ i j : ℕ, Function.IsPeriodicPt T (j+1) (T^[i] x) := by
  obtain ⟨M,u⟩ := (hasBoundedOrbit_iff_shortcutBound x).mp h
  have t : (range (M+1)).card < (range (M+2)).card := by simp
  obtain ⟨i,_,j,_,n,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun k => T^[k] x) t (fun k _ => mem_range.mpr (Nat.lt_succ_iff.mpr (u k)))
  rcases n.lt_or_gt with b|b
  · exact ⟨i,fjord_loop b e⟩
  exact ⟨j,fjord_loop b e.symm⟩

lemma fjord_visit (o : Odd y) : AshReach {y} x ↔ reachesTarget y x := by
  refine ⟨?_,gull_target o⟩
  rintro ⟨i,b⟩
  rw [← mem_singleton.mp b]
  exact fjord_step ..

end CollatzConjecture.Ceiling.CommonRayCoefficient

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

/-- Representatives in bounded classes are chosen on the cycle. -/
def FjordTip (y : ℕ) :=
  Odd y ∧ (Bounded y → ∃ j : ℕ, Function.IsPeriodicPt T (j+1) y)

lemma fjord_tip (u : 0 < x) : ∃ y, FjordTip y ∧ reachesTarget y x := by
  by_cases h : Bounded x
  · obtain ⟨i,j,e⟩ := fjord_periodic h
    obtain ⟨y,o,d⟩ := gull_odd (gull_pos u i)
    obtain ⟨k,g⟩ := gull_target o d
    have v := e.apply_iterate k
    rw [mem_singleton.mp g] at v
    exact ⟨y,⟨o,fun _ => ⟨j,v⟩⟩,follows (fjord_step ..) d⟩
  obtain ⟨y,o,d⟩ := gull_odd u
  exact ⟨y,⟨o,fun b => (h ((fjord_bound d).mpr b)).elim⟩,d⟩

lemma fjord_tail (x M : ℕ) : ∃ z, reachesTarget z x ∧
    ∀ a ≤ M, Same x a → reachesTarget z a := by
  induction M with
  | zero =>
    by_cases v : Same x 0
    · obtain ⟨z,u,h⟩ := common_nonempty.mpr v
      exact ⟨z,u,fun a q _ => by rwa [show a=0 by omega]⟩
    exact ⟨x,⟨0,rfl⟩,fun a q b => (v (by rwa [show 0=a by omega])).elim⟩
  | succ M ih =>
    obtain ⟨z,e,h⟩ := ih
    by_cases v : Same x (M+1)
    · obtain ⟨y,b,q⟩ := common_nonempty.mpr ((same_ancestor e).symm.trans v)
      refine ⟨y,follows e b,fun a u s => ?_⟩
      rcases u.eq_or_lt with g|g
      · rwa [g]
      exact follows (h _ (by omega) s) b
    exact ⟨z,e,fun a u s => h _ (by by_contra! p;exact v (by rwa [show M+1=a by omega])) s⟩

def FjordChosen (M x z : ℕ) :=
  FjordTip z ∧ ∀ a ≤ M, Same x a → reachesTarget z a

lemma fjord_choose (u : 0 < x) (M : ℕ) : ∃ z, FjordChosen M x z := by
  obtain ⟨y,⟨i,rfl⟩,v⟩ := fjord_tail x M
  obtain ⟨z,t,g⟩ := fjord_tip (iterate_collatzStep_pos u i)
  exact ⟨z,t,fun a b d => follows (v a b d) g⟩

noncomputable def fjordMark (M x : ℕ) := Nat.find (fjord_choose (Nat.succ_pos x) M)

lemma fjord_spec (M x : ℕ) : FjordChosen M (x+1) (fjordMark M x) :=
  Nat.find_spec (fjord_choose (Nat.succ_pos x) M)

lemma fjord_same (M : ℕ) (u : Same (x+1) (y+1)) :
    fjordMark M x = fjordMark M y := by
  unfold fjordMark
  apply Nat.find_congr'
  exact ⟨fun h => ⟨h.1,fun a b s => h.2 a b (u.trans s)⟩,
    fun h => ⟨h.1,fun a b s => h.2 a b (u.symm.trans s)⟩⟩

end CollatzConjecture.Ceiling.CommonRayCoefficient

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

noncomputable def fjordList (M : ℕ) := (range M).image (fjordMark M)

lemma fjord_member (v : p ∈ fjordList M) : FjordTip p := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp v
  exact (fjord_spec M x).1

lemma fjord_mark (h : x < M) : reachesTarget (fjordMark M x) (x+1) :=
  (fjord_spec M x).2 _ h (Same.refl _)

lemma fjord_unique (v : p ∈ fjordList M) (w : q ∈ fjordList M) (h : Same p q) :
    p = q := by
  obtain ⟨x,g,rfl⟩ := mem_image.mp v
  obtain ⟨y,d,rfl⟩ := mem_image.mp w
  exact fjord_same M ((same_cut (fjord_mark (mem_range.mp g)) (fjord_mark (mem_range.mp d))).mpr h)

lemma fjord_only (v : p ∈ fjordList M) (w : q ∈ fjordList M)
    (a : reachesTarget p x) (b : reachesTarget q x) : p = q :=
  fjord_unique v w ((same_ancestor a).symm.trans (same_ancestor b))

def FjordReady (A : Finset ℕ) (m : ℕ) := ∀ p ∈ A, Bounded p →
  ∃ j : ℕ, j+1 < m ∧ Function.IsPeriodicPt T (j+1) p

lemma fjord_ready (M : ℕ) : ∀ᶠ m : ℕ in atTop, FjordReady (fjordList M) m := by
  refine (eventually_all_finset _).mpr ?_
  intro p h
  by_cases b : Bounded p
  · obtain ⟨j,v⟩ := (fjord_member h).2 b
    filter_upwards [eventually_gt_atTop (j+1)] with m u
    exact fun _ => ⟨j,u,v⟩
  exact Eventually.of_forall fun _ w => (b w).elim

def FjordUncovered (A : Finset ℕ) (s : Set ℕ) := s.Nonempty ∧ ∀ p ∈ A, p ∉ s

lemma fjord_base (M : ℕ) : observation M (FjordUncovered (fjordList M)) = 0 := by
  rw [observation,pair_sum]
  suffices h : (∑ z ∈ range M ×ˢ range M,
      Ceiling.bit (FjordUncovered (fjordList M) (Common (z.1+1) (z.2+1)))) = 0 by rw [h,zero_div]
  refine sum_eq_zero fun ⟨x,y⟩ w => ?_
  obtain ⟨i,j⟩ := mem_product.mp w
  change Ceiling.bit (FjordUncovered _ (Common (x+1) (y+1))) = _
  rw [Ceiling.bit,ite_eq_right]
  rintro ⟨q,b⟩
  exact b _ (mem_image_of_mem _ i) ⟨fjord_mark (mem_range.mp i),
    (fjord_spec _ _).2 _ (mem_range.mp j) (common_nonempty.mp q)⟩

end CollatzConjecture.Ceiling.CommonRayCoefficient

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

lemma fjord_pair (Q : ℕ → ℕ → Prop) (N : ℕ) :
    pairFraction Q N =
      (∑ y ∈ Ico 1 (N+1), ∑ x ∈ range N, shoalFlag (Q (x+1)) y)/(N:ℝ)^2 := by
  rw [pair_sum,sum_product,sum_comm,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [add_comm 1]
  rfl

lemma fjord_row (Q : ℕ → ℕ → Prop) (y N : ℕ) :
    0 ≤ ∑ x ∈ range N, shoalFlag (Q (x+1)) y :=
  sum_nonneg fun _ _ => (shoal_flag ..).1

lemma fjord_box (Q : ℕ → ℕ → Prop) (N : ℕ) (u : 0 < N) :
    (∑ y ∈ Ico N (3*N), ((∑ x ∈ range N, shoalFlag (Q (x+1)) y)/(N:ℝ))/(y:ℝ))
      ≤ 16*pairFraction Q (4*N) := by
  rw [fjord_pair,Nat.cast_mul,Nat.cast_ofNat]
  have z (y : ℕ) : (∑ x ∈ range N, shoalFlag (Q (x+1)) y) ≤
      ∑ x ∈ range (4*N), shoalFlag (Q (x+1)) y :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => (shoal_flag ..).1
  have b : Ico N (3*N) ⊆ Ico 1 (4*N+1) := by
    intro i p
    have := mem_Ico.mp p
    exact mem_Ico.mpr (by omega)
  calc
    _ ≤ ∑ y ∈ Ico N (3*N), (∑ x ∈ range (4*N), shoalFlag (Q (x+1)) y)/(N:ℝ)^2 := by
      refine sum_le_sum fun y h => ?_
      rw [div_div,sq]
      have e : (N:ℝ)*N ≤ N*y := by exact_mod_cast Nat.mul_le_mul_left N (mem_Ico.mp h).1
      exact (div_le_div_of_nonneg_right (z y) (by positivity)).trans
        (div_le_div_of_nonneg_left (fjord_row ..) (by positivity) e)
    _ ≤ ∑ y ∈ Ico 1 (4*N+1), (∑ x ∈ range (4*N), shoalFlag (Q (x+1)) y)/(N:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg b fun _ _ _ => div_nonneg (fjord_row ..) (sq_nonneg _)
    _ = _ := by rw [← sum_div];field_simp;norm_num

lemma fjord_box_area (m : ℕ) (Q : ℕ → ℕ → Prop) :
    duneArea m Q ≤ 16*pairFraction Q (2^(m+2)) := by
  rw [pow_add,mul_comm (2^m),show (2:ℕ)^2=4 by decide]
  exact fjord_box _ _ (by positivity)

end CollatzConjecture.Ceiling.CommonRayCoefficient

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

lemma fjord_flag (h : ∀ p ∈ A, ∀ q ∈ A, P p → P q → p = q) :
    Ceiling.bit (∃ p ∈ A, P p) = ∑ p ∈ A, Ceiling.bit (P p) := by
  by_cases a : ∃ p ∈ A, P p
  · rw [Ceiling.bit,ite_eq_left a]
    obtain ⟨p,v,b⟩ := a
    rw [sum_eq_single_of_mem p v]
    · rw [Ceiling.bit,ite_eq_left b]
    exact fun q w e => ite_eq_right (fun k => e (h q w p v k b))
  rw [Ceiling.bit,ite_eq_right a]
  exact (sum_eq_zero fun p v => ite_eq_right (fun b => a ⟨p,v,b⟩)).symm

lemma fjord_union (A : Finset ℕ) (Q : ℕ → ℕ → ℕ → Prop)
    (h : ∀ x y, ∀ p ∈ A, ∀ q ∈ A, Q p x y → Q q x y → p = q) (N : ℕ) :
    pairFraction (fun x y => ∃ p ∈ A, Q p x y) N =
      ∑ p ∈ A, pairFraction (Q p) N := by
  simp only [pair_sum]
  rw [← sum_div,sum_comm (s:=A)]
  exact congrArg (· / (N:ℝ)^2) (sum_congr rfl fun _ _ => fjord_flag (h _ _))

lemma fjord_mixed (A : Finset ℕ) (Q : ℕ → ℕ → ℕ → Prop)
    (h : ∀ x y, ∀ p ∈ A, ∀ q ∈ A, Q p x y → Q q x y → p = q) (m : ℕ) :
    duneArea m (fun x y => ∃ p ∈ A, Q p x y) =
      ∑ p ∈ A, duneArea m (Q p) := by
  unfold duneArea
  rw [sum_comm (s:=A)]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_div,← sum_div,sum_comm (s:=A)]
  congr 2
  exact sum_congr rfl fun _ _ => fjord_flag (h _ _)

lemma fjord_product (P W : ℕ → Prop) (N : ℕ) :
    pairFraction (fun x y => P x ∧ W y) N =
      positiveStartsFraction P N * positiveStartsFraction W N := by
  rw [pair_sum,sum_product,positiveStartsFraction,positiveStartsFraction,← sum_boole,
    ← sum_boole,div_mul_div_comm,sq,sum_mul]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases a : P (x+1) <;> simp [Ceiling.bit,a]

end CollatzConjecture.Ceiling.CommonRayCoefficient

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

noncomputable def fjordFree (M : ℕ) := (fjordList M).filter fun p => ¬Bounded p

def FjordCovered (M : ℕ) (s : Set ℕ) := ∃ p ∈ fjordFree M, p ∈ s

lemma fjord_free (u : p ∈ fjordFree M) : p ∈ fjordList M ∧ ¬Bounded p :=
  mem_filter.mp u

lemma fjord_covered (h : x < M) (l : y < M) :
    FjordCovered M (Common (x+1) (y+1)) ↔ (Common (x+1) (y+1)).Infinite := by
  rw [common_infinite]
  constructor
  · rintro ⟨p,v,a,b⟩
    exact ⟨common_nonempty.mp ⟨p,a,b⟩,fun w => (fjord_free v).2 ((fjord_bound a).mp w)⟩
  rintro ⟨s,w⟩
  have v := fjord_mark h
  exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr h),fun c => w
    ((fjord_bound v).mpr c)⟩,v,(fjord_spec M x).2 _ l s⟩

lemma fjord_exact (M : ℕ) :
    observation M (FjordCovered M) = observation M Set.Infinite := by
  unfold observation
  rw [pair_sum,pair_sum]
  congr 1
  refine sum_congr rfl fun z h => ?_
  obtain ⟨u,v⟩ := mem_product.mp h
  rw [fjord_covered (mem_range.mp u) (mem_range.mp v)]

lemma fjord_density (p : ℕ) : ∃ ρ : ℝ, Odd p →
    Tendsto (positiveStartsFraction (AshReach {p})) atTop (𝓝 ρ) := by
  by_cases o : Odd p
  · obtain ⟨ρ,a,_⟩ := harmonic_law (gull_ash o)
    exact ⟨ρ,fun _ => a⟩
  exact ⟨0,fun h => (o h).elim⟩

noncomputable def fjordWeight (p : ℕ) := (fjord_density p).choose

lemma fjord_limit (o : Odd p) :
    Tendsto (positiveStartsFraction (AshReach {p})) atTop (𝓝 (fjordWeight p)) :=
  (fjord_density p).choose_spec o

lemma fjord_point (o : Odd p) (N : ℕ) :
    pairFraction (fun x y => p ∈ Common x y) N =
      positiveStartsFraction (AshReach {p}) N ^ 2 := by
  rw [sq,← fjord_product]
  have e : AshReach {p} = reachesTarget p := funext fun _ => propext (fjord_visit o)
  rw [e]
  rfl

end CollatzConjecture.Ceiling.CommonRayCoefficient

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

noncomputable def fjordTotal (M : ℕ) := ∑ p ∈ fjordFree M, fjordWeight p ^ 2

lemma fjord_law (h : CommonLaw μ) (M : ℕ) :
    μ (FjordCovered M) = fjordTotal M := by
  apply tendsto_nhds_unique (h.at_event (FjordCovered M))
  have a : ∀ p ∈ fjordFree M, Tendsto (fun n =>
      pairFraction (fun x y => p ∈ Common x y) n) atTop (𝓝 (fjordWeight p ^ 2)) := by
    intro p v
    have o := (fjord_member (fjord_free v).1).1
    exact ((fjord_limit o).pow 2).congr fun n => (fjord_point o n).symm
  refine (tendsto_finsetSum _ a).congr fun n => ?_
  exact (fjord_union (fjordFree M) (fun p x y => p ∈ Common x y)
    (fun _ _ _ u _ v b c => fjord_only (fjord_free u).1 (fjord_free v).1 b.1 c.1) n).symm

lemma fjord_approx (h : CommonLaw μ) (e : 0 < ε) :
    ∃ M, |fjordTotal M-μ Set.Infinite| ≤ 2*ε ∧ ∀ N ≥ M,
      observation N (FjordUncovered (fjordList M)) ≤ 2*ε := by
  obtain ⟨M,a⟩ := h ε e
  have t := a M le_rfl (FjordCovered M)
  rw [fjord_exact,fjord_law h] at t
  have z := a M le_rfl Set.Infinite
  have b := a M le_rfl (FjordUncovered (fjordList M))
  rw [fjord_base] at b
  rw [abs_le] at t z b
  refine ⟨M,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [t.2,z.1]
  · linarith only [t.1,z.2]
  intro N v
  have f := (abs_le.mp (a N v (FjordUncovered (fjordList M)))).2
  linarith only [b.1,f]

end CollatzConjecture.Ceiling.CommonRayCoefficient

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

lemma fjord_late (p : ℕ) (X : ℝ) : ∀ᶠ m : ℕ in atTop, ∀ x ∈ gullRead p X (2^m),
    cedarTime {p} (x+1) ≤ 7*m := by
  have z : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [z.eventually (eventually_ge_atTop (X*gullWidth)),eventually_gt_atTop 0]
    with m b u
  intro x h
  have e := mul_le_mul_of_nonneg_right ((gull_read ..).mp h).2
    (mul_nonneg gull_width.le (Real.sqrt_nonneg (m:ℝ)))
  rw [gull_scaled u,← mul_assoc] at e
  have g := mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg (m:ℝ))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at g
  have a := mul_le_mul_of_nonneg_right gull_center.2 (Nat.cast_nonneg (α:=ℝ) m)
  exact_mod_cast (show (cedarTime {p} (x+1):ℝ) ≤ 7*m by
    linarith only [e,g,a,Nat.cast_nonneg (α:=ℝ) m])

def FjordLate (m p x : ℕ) := AshReach {p} x ∧ 8*m < cedarTime {p} x

lemma fjord_late_bound (u : 14 ≤ m)
    (a : ∀ x ∈ gullRead p X (2^(m+2)), cedarTime {p} (x+1) ≤ 7*(m+2)) :
    positiveStartsFraction (FjordLate m p) (2^(m+2)) ≤
      positiveStartsFraction (AshReach {p}) (2^(m+2)) -
        harborFraction {p} 1 0 X (2^(m+2)) := by
  let V := (range (2^(m+2))).filter fun x => FjordLate m p (x+1)
  have f : V ∪ gullRead p X (2^(m+2)) ⊆ harborHits {p} (2^(m+2)) := by
    intro x h
    rcases mem_union.mp h with e|e
    · obtain ⟨i,b,_⟩ := mem_filter.mp e
      exact mem_filter.mpr ⟨i,b⟩
    exact (mem_filter.mp e).1
  have g : Disjoint V (gullRead p X (2^(m+2))) := by
    refine disjoint_left.mpr fun x h b => ?_
    have v := (mem_filter.mp h).2.2
    have d := a _ b
    omega
  have e := card_le_card f
  rw [card_union_of_disjoint g] at e
  rw [le_sub_iff_add_le,positiveStartsFraction,positiveStartsFraction,harborFraction,
    ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast e

lemma fjord_later (o : Odd p) :
    Tendsto (fun m => positiveStartsFraction (FjordLate m p) (2^(m+2))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  have z := (gull_phi.2.const_mul (fjordWeight p)).const_sub (fjordWeight p)
  rw [mul_one,sub_self] at z
  obtain ⟨X,d⟩ := (z.eventually (gt_mem_nhds u)).exists
  have v : Tendsto (fun m : ℕ => m+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
  have b := (fjord_limit o).sub (harbor_fraction (gull_ash o) (fjord_limit o)
    (show (1:ℝ)+0=1 by norm_num) X)
  filter_upwards [eventually_ge_atTop 14,v.eventually (fjord_late p X),
    (b.comp (gull_infinite.comp v)).eventually (gt_mem_nhds d)] with m a e w
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold positiveStartsFraction;positivity)]
  exact (fjord_late_bound a e).trans_lt w

end CollatzConjecture.Ceiling.CommonRayCoefficient

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

def FjordSlow (M m x : ℕ) := ∃ p ∈ fjordList M, FjordLate m p x

lemma fjord_slow_sum (M m N : ℕ) :
    positiveStartsFraction (FjordSlow M m) N =
      ∑ p ∈ fjordList M, positiveStartsFraction (FjordLate m p) N := by
  simp only [positiveStartsFraction,← sum_boole]
  rw [← sum_div,sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ p ∈ fjordList M, ∀ q ∈ fjordList M,
      FjordLate m p (x+1) → FjordLate m q (x+1) → p = q := by
    intro p u q v a b
    exact fjord_only u v ((fjord_visit (fjord_member u).1).mp a.1)
      ((fjord_visit (fjord_member v).1).mp b.1)
  exact fjord_flag h

lemma fjord_slow (M : ℕ) :
    Tendsto (fun m => positiveStartsFraction (FjordSlow M m) (2^(m+2))) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (f:=fun p m =>
      positiveStartsFraction (FjordLate m p) (2^(m+2))) (fjordList M)
    (fun p u => fjord_later (fjord_member u).1)
  simp only [sum_const_zero] at h
  exact h.congr fun m => (fjord_slow_sum ..).symm

lemma fjord_pair_or (Q R₀ : ℕ → ℕ → Prop) (N : ℕ) :
    pairFraction (fun x y => Q x y ∨ R₀ x y) N ≤ pairFraction Q N + pairFraction R₀ N := by
  simp only [pair_sum,← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ => ?_) (sq_nonneg _)
  by_cases a : Q (z.1+1) (z.2+1) <;> by_cases b : R₀ (z.1+1) (z.2+1) <;>
    norm_num [Ceiling.bit,a,b]

lemma fjord_true (h : 0 < N) : positiveStartsFraction (fun _ => True) N = 1 := by
  simp [positiveStartsFraction,h.ne']

lemma fjord_either (P : ℕ → Prop) (h : 0 < N) :
    pairFraction (fun x y => P x ∨ P y) N ≤ 2*positiveStartsFraction P N := by
  have a := fjord_pair_or (fun x _ => P x ∧ True) (fun _ y => True ∧ P y) N
  rw [fjord_product,fjord_product,fjord_true h,mul_one,one_mul] at a
  simpa only [and_true,true_and,two_mul] using a

end CollatzConjecture.Ceiling.CommonRayCoefficient

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

def FjordWaste (M m x y : ℕ) :=
  FjordUncovered (fjordList M) (Common x y) ∨ (FjordSlow M m x ∨ FjordSlow M m y)

lemma fjord_cost (e : 0 < ε)
    (a : ∀ N ≥ M, observation N (FjordUncovered (fjordList M)) ≤ 2*ε) :
    ∀ᶠ m : ℕ in atTop, duneArea m (FjordWaste M m) ≤ 64*ε := by
  have v : Tendsto (fun m : ℕ => m+2) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
  filter_upwards [(gull_infinite.comp v).eventually (eventually_ge_atTop M),
    (fjord_slow M).eventually (gt_mem_nhds e)] with m h b
  have z := (fjord_pair_or (fun x y => FjordUncovered (fjordList M) (Common x y))
    (fun x y => FjordSlow M m x ∨ FjordSlow M m y) (2^(m+2))).trans
      (add_le_add (a _ h) (fjord_either _ (by positivity)))
  have g : pairFraction (FjordWaste M m) (2^(m+2)) ≤ 4*ε := by
    unfold FjordWaste
    linarith only [b,z]
  exact (fjord_box_area m _).trans (by linarith only [g])

lemma fjord_delta {U : ℕ → ℕ → Prop} (h : ∀ x y, ¬U x y → (Q x y ↔ R₀ x y))
    (m : ℕ) : |duneArea m Q - duneArea m R₀| ≤ duneArea m U := by
  unfold duneArea
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => ?_)
  rw [← sub_div,← sub_div,abs_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg y : (0:ℝ) ≤ y),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2^m:ℕ)),
    ← sum_sub_distrib]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
    (by positivity)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
  by_cases a : U (x+1) y
  · by_cases b : Q (x+1) y <;> by_cases c : R₀ (x+1) y <;>
      norm_num [shoalFlag,a,b,c]
  simp [shoalFlag,h _ _ a,a]

end CollatzConjecture.Ceiling.CommonRayCoefficient

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

def FjordBand (m r n x y : ℕ) :=
  DuneFar m (T^[r] x) ∧ ∃ i < n, T^[r] x = T^[r+1+i] y

lemma fjord_position (u : AshReach {p} x) (t : cedarTime {p} x ≤ r) :
    T^[r] x = T^[r-cedarTime {p} x] p := by
  calc
    _ = T^[r-cedarTime {p} x] (T^[cedarTime {p} x] x) := by
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel t]
    _ = _ := by rw [mem_singleton.mp (cedar_first u).1]

lemma fjord_shift (u : AshReach {p} x) (v : AshReach {p} y)
    (t : cedarTime {p} x ≤ r) (s : cedarTime {p} y ≤ r) (g : ¬Bounded p) (i : ℕ) :
    T^[r] x = T^[r+1+i] y ↔ cedarTime {p} y = cedarTime {p} x + 1 + i := by
  rw [fjord_position u t,fjord_position v (show cedarTime {p} y ≤ r+1+i by omega)]
  constructor
  · intro h
    have := @fjord_injective p g (r-cedarTime {p} x) (r+1+i-cedarTime {p} y) h
    omega
  intro h
  rw [show r-cedarTime {p} x = r+1+i-cedarTime {p} y by omega]

lemma fjord_match (u : AshReach {p} x) (v : AshReach {p} y)
    (t : cedarTime {p} x ≤ r) (s : cedarTime {p} y ≤ r) (g : ¬Bounded p) :
    FjordBand m r n x y ↔ BayTogether {p} n x y := by
  have f : DuneFar m (T^[r] x) := by
    intro i _ h
    exact g ((fjord_bound (fjord_step p (r-cedarTime {p} x))).mpr (by
      rw [← fjord_position u t]
      exact fjord_recur h))
  constructor
  · rintro ⟨_,i,a,b⟩
    have := (fjord_shift u v t s g i).mp b
    exact ⟨u,v,by unfold BayGap;omega⟩
  rintro ⟨_,_,a,b⟩
  refine ⟨f,cedarTime {p} y-(cedarTime {p} x+1),by omega,?_⟩
  exact (fjord_shift u v t s g _).mpr (by omega)

lemma fjord_live (h : FjordReady (fjordList M) m) (q : p ∈ fjordList M)
    (u : AshReach {p} x) (t : cedarTime {p} x ≤ r) (f : DuneFar m (T^[r] x)) :
    ¬Bounded p := by
  intro b
  obtain ⟨j,l,w⟩ := h p q b
  apply f j l
  rw [fjord_position u t]
  exact w.apply_iterate _

end CollatzConjecture.Ceiling.CommonRayCoefficient

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

def FjordPredict (M n x y : ℕ) :=
  ∃ p ∈ fjordFree M, BayTogether {p} n x y

lemma fjord_fast (t : 8*m ≤ r) (q : p ∈ fjordList M) (b : ¬FjordSlow M m x)
    (u : AshReach {p} x) : cedarTime {p} x ≤ r := by
  by_contra! h
  exact b ⟨p,q,u,by omega⟩

lemma fjord_event (t : 8*m ≤ r) (v : FjordReady (fjordList M) m)
    (b : ¬FjordWaste M m x y) :
    FjordBand m r n x y ↔ FjordPredict M n x y := by
  have a : ¬FjordSlow M m x := fun h => b (Or.inr (Or.inl h))
  have c : ¬FjordSlow M m y := fun h => b (Or.inr (Or.inr h))
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := h.2
    have d : ∃ p ∈ fjordList M, p ∈ Common x y := by
      by_contra! w
      exact b (Or.inl ⟨⟨_,fjord_step x r,e.symm ▸ fjord_step y (r+1+i)⟩,w⟩)
    obtain ⟨p,u,g,j⟩ := d
    have z := (fjord_visit (fjord_member u).1).mpr g
    have k := (fjord_visit (fjord_member u).1).mpr j
    have l := fjord_fast t u a z
    have q := fjord_live v u z l h.1
    exact ⟨p,mem_filter.mpr ⟨u,q⟩,(fjord_match z k l (fjord_fast t u c k) q).mp h⟩
  rintro ⟨p,u,g⟩
  obtain ⟨z,k⟩ := fjord_free u
  exact (fjord_match g.1 g.2.1 (fjord_fast t z a g.1)
    (fjord_fast t z c g.2.1) k).mpr g

lemma fjord_predict_sum (M m n : ℕ) :
    duneArea m (FjordPredict M n) = ∑ p ∈ fjordFree M, duneArea m (BayTogether {p} n) := by
  refine fjord_mixed (fjordFree M) (fun p => BayTogether {p} n) ?_ m
  intro x y p u q v a b
  have z := (fjord_free u).1
  have k := (fjord_free v).1
  exact fjord_only z k ((fjord_visit (fjord_member z).1).mp a.1)
    ((fjord_visit (fjord_member k).1).mp b.1)

end CollatzConjecture.Ceiling.CommonRayCoefficient

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

lemma fjord_predict (M : ℕ) (u : 0 ≤ δ) : Tendsto (fun m =>
    duneArea m (FjordPredict M (duneSlots m δ))) atTop
      (𝓝 (fjordTotal M * bayProfile δ * Real.log 3)) := by
  rw [fjordTotal,sum_mul,sum_mul]
  simp only [fjord_predict_sum]
  refine tendsto_finsetSum _ fun p h => ?_
  have o := (fjord_member (fjord_free h).1).1
  exact bay_mixed (gull_ash o) (fjord_limit o) u

lemma fjord_error (u : 0 ≤ δ) (e : |fjordTotal M-ρ| ≤ 2*ε) :
    |fjordTotal M * bayProfile δ * Real.log 3 - ρ * bayProfile δ * Real.log 3| ≤ 4*ε := by
  have v := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have w : Real.log 3 ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_pos v,abs_of_nonneg (bay_profile_nn u)]
  have l := mul_le_of_le_one_right (abs_nonneg (fjordTotal M-ρ)) (bay_profile_le δ)
  exact (mul_le_mul (l.trans e) w v.le ((abs_nonneg _).trans e)).trans_eq (by ring)

theorem fjord_band {R : ℕ → ℕ} (h : CommonLaw μ) (a : ∀ᶠ m in atTop, 8*m ≤ R m)
    (u : 0 ≤ δ) :
    Tendsto (fun m => duneBand m (R m) (R m + 1) δ) atTop
      (𝓝 (μ Set.Infinite * bayProfile δ * Real.log 3)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have t : 0 < ε/70 := by positivity
  obtain ⟨M,w,z⟩ := fjord_approx h t
  have b := fjord_error u w
  filter_upwards [a,dune_slots δ u,fjord_ready M,fjord_cost t z,
    (Metric.tendsto_nhds.mp (fjord_predict M u)) _ t] with m v d r l g
  have p := (fjord_delta (Q:=FjordBand m (R m) (duneSlots m δ))
    (R₀:=FjordPredict M (duneSlots m δ)) (fun _ _ => fjord_event v r) m).trans l
  rw [Real.dist_eq,dune_area d]
  change |duneArea m (FjordBand m (R m) (duneSlots m δ)) - _| < _
  rw [abs_le] at b p
  rw [Real.dist_eq,abs_lt] at g
  rw [abs_lt]
  constructor <;> linarith only [b.1,b.2,p.1,p.2,g.1,g.2,e]

end CollatzConjecture.Ceiling.CommonRayCoefficient

namespace CollatzConjecture.Ceiling.CommonRayCoefficient
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicClockLaw HarmonicParity ParityDriftWindow ParityCommonDates FirstHitGaussian CentralParityBit ParitySurvivors EndpointVariation SameDateAgreement FiniteReturnAgreement FirstHitDifferences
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q R₀ : ℕ → ℕ → Prop} {d₁ : ℕ → ℝ}

lemma fjord_difference {R : ℕ → ℕ} (a : ∀ᶠ m in atTop, 8*m ≤ R m) :
    Tendsto (fun m : ℕ => √(m:ℝ)*dunePair m (R m) (R m+1) -
      √(m:ℝ)*dunePair m (R m) (R m)) atTop (𝓝 0) := by
  obtain ⟨C,c,d⟩ := dune_regular
  have v : Tendsto (fun m : ℕ => C/√(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ v
  filter_upwards [d,a,eventually_gt_atTop 0] with m b l e
  have z : m ≤ R m := by omega
  rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    le_div_iff₀ (by positivity),mul_right_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact (b _ z _ z).2

/-- At every sequence of sufficiently late dates, the finite
mixed histogram reads the infinite common-set probability.
Any other positive cycles, of any lengths, are allowed. -/
theorem fjord_limit_mass {R : ℕ → ℕ} (h : CommonLaw μ) (a : ∀ᶠ m in atTop, 8*m ≤ R m) :
    Tendsto (fun m : ℕ => √(m:ℝ)*dunePair m (R m) (R m)) atTop
      (𝓝 (μ Set.Infinite * bayCoefficient)) := by
  have g : ∀ᶠ m in atTop, m ≤ R m ∧ m ≤ R m+1 := by
    filter_upwards [a] with m v
    omega
  have b := dune_transfer (R:=R) (S:=fun m => R m+1)
    (F:=fun δ => μ Set.Infinite * bayProfile δ * Real.log 3) g
    (fun _ u => fjord_band h a u.le) (bay_derivative _)
  have f := b.sub (fjord_difference a)
  rw [sub_zero] at f
  exact f.congr fun _ => sub_sub_cancel ..

noncomputable def fjordScore (m : ℕ) := √(m:ℝ)*dunePair m (8*m) (8*m)

theorem fjord_score (h : CommonLaw μ) :
    Tendsto fjordScore atTop (𝓝 (μ Set.Infinite *
      (Real.log 3 / (2 * √Real.pi * gullWidth)))) := by
  rw [← bay_slope_eq]
  exact fjord_limit_mass (R:=fun m => 8*m) h (Eventually.of_forall fun _ => le_rfl)

theorem fjord_test : Tendsto fjordScore atTop (𝓝 0) ↔ NoDivergentOrbit := by
  obtain ⟨μ,h⟩ := common_law
  have b := fjord_limit_mass (R:=fun m => 8*m) h (Eventually.of_forall fun _ => le_rfl)
  rw [← h.infinite_zero]
  constructor
  · intro l
    exact (mul_eq_zero.mp (tendsto_nhds_unique b l)).resolve_right bay_coefficient_pos.ne'
  intro l
  rw [l,zero_mul] at b
  exact b

end CollatzConjecture.Ceiling.CommonRayCoefficient
