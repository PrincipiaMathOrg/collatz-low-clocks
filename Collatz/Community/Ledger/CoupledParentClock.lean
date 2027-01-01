import Collatz.Community.Ledger.CentralCommonOrbit
import Collatz.Community.Ledger.CappedParentBalance
import Collatz.Community.Ledger.LifetimeProductLaw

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
# Replacing the whole common-orbit parent vector by a finite clock

This gives the deterministic finite-clock step of n-1941891b0c. It allows
arbitrary couplings of the two starts.
All that is required is a fixed upper bound on the density of each
marginal relative to the uniform law on 1,...,N. Total mass may be
less than one. The date may depend on the pair, as may the test sites.

* timedDelta counts common visits through t and common parents strictly
  before t. signed_rise is the signed sum and timed_variation the
  absolute sum bound of four. The full vector has bound two.
* amice_uniform controls the mean absolute error summed over any lists
  of sites, simultaneously for all the couplings and dates at least
  twelve times floor(log2 N). amice_norm first averages the vector.
* amice_partition chooses the first start uniformly and the second
  uniformly in the same part of an arbitrary partition.
* amice_bins splits the pairs into arbitrary classes and reads a
  separate vector on each class. It bounds the sum of errors with
  their original masses. It does not divide by a rare event.

No Brownian limit or bound on the limiting sign is assumed or asserted.
-/

namespace CollatzConjecture.Ceiling.CoupledParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount CentralCommonOrbit
open RayAccounting (trace_mem ordinary_clock both_escape clock_injective matched_bounded)
open UniformFirstWeight (Timely behind low_clock log_eventually)
open LifetimeProductLaw (verdictTime)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def timedDelta (t x y z : ℕ) :=
  flag (z ∈ prefixCore (t+1) x y) -
    ∑ u ∈ parents (2*z) z, flag (u ∈ prefixCore t x y)

lemma core_forward (f : u ∈ prefixCore t x y) :
    collatzStep u ∈ prefixCore (t+1) x y := by
  have g (a : ℕ) (s : u ∈ prefixSet t a) : collatzStep u ∈ prefixSet (t+1) a := by
    obtain ⟨j,l,rfl⟩ := trace_mem.mp s
    exact trace_mem.mpr ⟨j+1,by omega,Function.iterate_succ_apply' ..⟩
  exact mem_inter.mpr ⟨g x (mem_inter.mp f).1,g y (mem_inter.mp f).2⟩

lemma timed_absent (h : z ∉ prefixCore (t+1) x y) : timedDelta t x y z = 0 := by
  rw [timedDelta,flag_no h,zero_sub,neg_eq_zero]
  refine sum_eq_zero fun u m => flag_no fun f => h ?_
  rw [← (mem_filter.mp m).2]
  exact core_forward f

lemma timed_lower (h : z ∈ prefixCore (t+1) x y) :
    delta (Common x y) z ≤ timedDelta t x y z := by
  rw [delta,timedDelta,flag_yes (core_in_true h),flag_yes h]
  refine sub_le_sub_left (sum_le_sum fun u _ => ?_) _
  by_cases a : u ∈ prefixCore t x y
  · rw [flag_yes a,flag_yes (core_in_true a)]
  rw [flag_no a]
  exact (flag_bounds _).1

lemma old_parent (g : ¬Bounded x) (h : collatzStep u ∈ prefixSet (t+1) x)
    (f : reachesTarget u x) : u ∈ prefixSet t x := by
  obtain ⟨i,rfl⟩ := f
  obtain ⟨j,l,e⟩ := trace_mem.mp h
  have r : j = i+1 := clock_injective ordinary_clock g
    (e.trans (Function.iterate_succ_apply' ..).symm)
  exact trace_mem.mpr ⟨i,by omega,rfl⟩

lemma escape_seen (p : (Common x y).Infinite) (h : z ∈ prefixCore (t+1) x y) :
    timedDelta t x y z = delta (Common x y) z := by
  rw [delta,timedDelta,flag_yes (core_in_true h),flag_yes h]
  refine congrArg ((1:ℝ) - ·) (sum_congr rfl fun u m => ?_)
  have g : u ∈ prefixCore t x y ↔ u ∈ Common x y := by
    refine ⟨core_in_true,fun f => ?_⟩
    rw [← (mem_filter.mp m).2] at h
    obtain ⟨a,b⟩ := both_escape p
    exact mem_inter.mpr ⟨old_parent a (mem_inter.mp h).1 f.1,old_parent b (mem_inter.mp h).2 f.2⟩
  rw [g]

end CollatzConjecture.Ceiling.CoupledParentClock

namespace CollatzConjecture.Ceiling.CoupledParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount CentralCommonOrbit
open RayAccounting (trace_mem ordinary_clock both_escape clock_injective matched_bounded)
open UniformFirstWeight (Timely behind low_clock log_eventually)
open LifetimeProductLaw (verdictTime)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## On a ready pair the whole signed vector is exact
-/

lemma prior_on_escape (p : ¬Bounded x) (h : reachesTarget z x) (q : reachesTarget u z)
    (f : u ∈ prefixSet t x) : z ∈ prefixSet t x := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := q
  obtain ⟨n,l,e⟩ := trace_mem.mp f
  rw [← Function.iterate_add_apply] at e
  have d : n = j+i := clock_injective ordinary_clock p e
  exact trace_mem.mpr ⟨i,by omega,rfl⟩

lemma escape_omitted (p : (Common x y).Infinite) (f : (prefixCore t x y).Nonempty)
    (q : z ∉ prefixCore (t+1) x y) : delta (Common x y) z = 0 := by
  by_cases a : z ∈ Common x y
  case neg => exact delta_absent a
  obtain ⟨u,m⟩ := f
  obtain ⟨b,v,r⟩ := first_common p.nonempty
  have w := r u (core_in_true m)
  obtain ⟨l,h⟩ := both_escape p
  have d : b ∈ prefixCore t x y := mem_inter.mpr
    ⟨prior_on_escape l v.1 w (mem_inter.mp m).1,prior_on_escape h v.2 w (mem_inter.mp m).2⟩
  have s : (feeders (Common x y) z).Nonempty := by
    obtain ⟨j,rfl⟩ := r z a
    cases j with
    | zero => exact (q (core_grows d (by omega))).elim
    | succ i =>
      exact ⟨_,feeder_iff.mpr ⟨common_forward v (show reachesTarget (collatzStep^[i] b) b
        from ⟨i,rfl⟩),(Function.iterate_succ_apply' ..).symm⟩⟩
  exact le_antisymm (delta_nonpos_of_feeder s) (delta_injective (infinite_injective p) z)

theorem timed_exact (f : Fit t x y) (z : ℕ) :
    timedDelta t x y z = delta (Common x y) z := by
  by_cases p : (Common x y).Infinite
  · by_cases s : z ∈ prefixCore (t+1) x y
    · exact escape_seen p s
    rw [timed_absent s,escape_omitted p (f.2.2 (common_nonempty.mp p.nonempty)) s]
  have e (n : ℕ) (u : t ≤ n) (v : ℕ) : v ∈ prefixCore n x y ↔ v ∈ Common x y := by
    refine ⟨core_in_true,fun m => ?_⟩
    have q := common_nonempty.mp (show (Common x y).Nonempty from ⟨_,m⟩)
    have b : Bounded x := by
      by_contra h
      exact p (common_infinite.mpr ⟨q,h⟩)
    exact core_grows (mem_inter.mpr ⟨f.1 b _ m.1,f.2.1 ((matched_bounded q).mp b) _ m.2⟩) u
  simp only [timedDelta,delta,e _ le_rfl,e _ (Nat.le_succ t)]

end CollatzConjecture.Ceiling.CoupledParentClock

namespace CollatzConjecture.Ceiling.CoupledParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount CentralCommonOrbit
open RayAccounting (trace_mem ordinary_clock both_escape clock_injective matched_bounded)
open UniformFirstWeight (Timely behind low_clock log_eventually)
open LifetimeProductLaw (verdictTime)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## The signed total is exactly the growth of the prefix intersection
-/

noncomputable def riseAt (t x y : ℕ) : ℝ :=
  ((prefixCore (t+1) x y).card:ℝ) - (prefixCore t x y).card

lemma prefix_later (f : z ∈ prefixSet (t+1) x) :
    z ∈ prefixSet t x ∨ z = collatzStep^[t] x := by
  obtain ⟨i,l,rfl⟩ := trace_mem.mp f
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with q|r
  · exact Or.inl (trace_mem.mpr ⟨i,q,rfl⟩)
  rw [r]
  exact Or.inr rfl

lemma rise_range (t x y : ℕ) : 0 ≤ riseAt t x y ∧ riseAt t x y ≤ 2 := by
  have g : prefixCore (t+1) x y ⊆ insert (collatzStep^[t] x)
      (insert (collatzStep^[t] y) (prefixCore t x y)) := by
    intro z f
    obtain ⟨a,b⟩ := mem_inter.mp f
    simp only [mem_insert,prefixCore,mem_inter]
    exact (prefix_later a).elim (fun h => Or.inr ((prefix_later b).elim
      (fun q => Or.inr ⟨h,q⟩) Or.inl)) Or.inl
  have v := card_le_card g
  have q := card_insert_le (collatzStep^[t] x) (insert (collatzStep^[t] y) (prefixCore t x y))
  have p := card_insert_le (collatzStep^[t] y) (prefixCore t x y)
  have a : (prefixCore (t+1) x y).card ≤ (prefixCore t x y).card+2 := by omega
  rw [riseAt,sub_nonneg,sub_le_iff_le_add,add_comm (2:ℝ)]
  exact ⟨Nat.cast_le.mpr (card_le_card fun _ h => core_grows h (Nat.le_succ t)),by exact_mod_cast a⟩

lemma count_flags (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ i ∈ S, flag (P i) = ((S.filter P).card:ℝ) := by
  have g : ((S.filter P).card:ℝ) = ∑ _ ∈ S.filter P, (1:ℝ) := by simp
  rw [g,sum_filter]
  exact sum_congr rfl fun i _ => by by_cases a : P i <;> simp [flag,a]

lemma swap_parent (z : ℕ) (S : Finset ℕ) :
    ∑ u ∈ parents (2*z) z, flag (u ∈ S) = ∑ u ∈ S, flag (collatzStep u = z) := by
  have g : (parents (2*z) z).filter (· ∈ S) = S.filter (fun u => collatzStep u = z) := by
    ext u
    rw [mem_filter,mem_filter]
    exact ⟨fun h => ⟨h.2,(mem_filter.mp h.1).2⟩,fun h => ⟨parent_mem h.2,h.1⟩⟩
  rw [count_flags _ (fun u => u ∈ S),count_flags _ (fun u => collatzStep u = z),g]

lemma sum_flag_mem {S U : Finset ℕ} (h : S ⊆ U) :
    ∑ z ∈ U, flag (z ∈ S) = (S.card:ℝ) := by
  have t : U.filter (· ∈ S) = S := by
    ext u
    exact mem_filter.trans ⟨And.right,fun m => ⟨h m,m⟩⟩
  rw [count_flags _ (fun u => u ∈ S),t]

theorem signed_rise {U : Finset ℕ} (h : prefixCore (t+1) x y ⊆ U) :
    ∑ z ∈ U, timedDelta t x y z = riseAt t x y := by
  simp only [timedDelta,swap_parent]
  rw [sum_sub_distrib,sum_flag_mem h,sum_comm]
  have g : ∀ u ∈ prefixCore t x y, (∑ z ∈ U, flag (collatzStep u = z)) = 1 := by
    intro u m
    rw [sum_eq_single_of_mem _ (h (core_forward m)),flag_yes rfl]
    exact fun _ _ f => flag_no (Ne.symm f)
  rw [sum_congr rfl g,sum_const,nsmul_eq_mul,mul_one,riseAt]

end CollatzConjecture.Ceiling.CoupledParentClock

namespace CollatzConjecture.Ceiling.CoupledParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount CentralCommonOrbit
open RayAccounting (trace_mem ordinary_clock both_escape clock_injective matched_bounded)
open UniformFirstWeight (Timely behind low_clock log_eventually)
open LifetimeProductLaw (verdictTime)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A uniform bound for pairs that have not yet settled

The timed negative part never exceeds the genuine negative part.
The timed signed sum grows by at most two. This avoids multiplying
a small exceptional fraction by the number of dates or targets.
-/

lemma true_variation (x y : ℕ) (S : Finset ℕ) :
    ∑ z ∈ S, |delta (Common x y) z| ≤ 2 := by
  let K := S.sup id
  have g : S ⊆ range (K+1) :=
    fun z m => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) m))
  exact (sum_le_sum_of_subset_of_nonneg g (fun _ _ _ => abs_nonneg _)).trans
    ((score_bound K x y).trans (points_upper ..))

lemma timed_variation (t x y : ℕ) (S : Finset ℕ) :
    ∑ z ∈ S, |timedDelta t x y z| ≤ 4 := by
  let U := S ∪ prefixCore (t+1) x y
  let P := fun z => timedDelta t x y z < 0
  have a : ∑ z ∈ U.filter P, delta (Common x y) z ≤
      ∑ z ∈ U.filter P, timedDelta t x y z := by
    refine sum_le_sum fun z m => timed_lower ?_
    have f : timedDelta t x y z < 0 := (mem_filter.mp m).2
    exact Classical.byContradiction fun r => f.ne (timed_absent r)
  have f := (delta_cut x y (U.filter P)).1.trans a
  have g := (signed_rise (t:=t) (x:=x) (y:=y) (U:=U) subset_union_right).le.trans
    (rise_range ..).2
  rw [← sum_filter_add_sum_filter_not U P] at g
  refine le_trans (sum_le_sum_of_subset_of_nonneg (show S ⊆ U from subset_union_left)
    (fun _ _ _ => abs_nonneg _)) ?_
  rw [← sum_filter_add_sum_filter_not U P,
    sum_congr rfl (fun _ m => abs_of_neg (mem_filter.mp m).2),
    sum_congr rfl (fun _ m => abs_of_nonneg (not_lt.mp (mem_filter.mp m).2)),
    sum_neg_distrib]
  linarith only [f,g]

theorem timed_discrepancy (t x y : ℕ) (S : Finset ℕ) :
    ∑ z ∈ S, |timedDelta t x y z - delta (Common x y) z| ≤ 6 := by
  refine le_trans (sum_le_sum fun _ _ => abs_sub ..) ?_
  rw [sum_add_distrib]
  linarith only [timed_variation t x y S,true_variation x y S]

end CollatzConjecture.Ceiling.CoupledParentClock

namespace CollatzConjecture.Ceiling.CoupledParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount CentralCommonOrbit
open RayAccounting (trace_mem ordinary_clock both_escape clock_injective matched_bounded)
open UniformFirstWeight (Timely behind low_clock log_eventually)
open LifetimeProductLaw (verdictTime)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma fee_unless_fit {Y C B : ℕ} (u : ∀ m t, m+B ≤ t → ∀ x y, Timely Y m x →
    Timely Y m y → Fit t x y) (l : C+B ≤ Nat.log 2 N) (k : verdictTime N ≤ t)
    (x y : ℕ) (S : Finset ℕ) :
    ∑ z ∈ S, |timedDelta t x y z - delta (Common x y) z| ≤
      6 * (flag (¬Timely Y (11*Nat.log 2 N+C) x) + flag (¬Timely Y (11*Nat.log 2 N+C) y)) := by
  by_cases a : Timely Y (11*Nat.log 2 N+C) x
  · rw [flag_no (not_not.mpr a),zero_add]
    by_cases b : Timely Y (11*Nat.log 2 N+C) y
    · have h := u _ t (by unfold verdictTime at k; omega) x y a b
      simp only [timed_exact h,sub_self,abs_zero,sum_const_zero,flag_no (not_not.mpr b),
        mul_zero,le_refl]
    rw [flag_yes b,mul_one]
    exact timed_discrepancy ..
  rw [flag_yes a]
  exact (timed_discrepancy ..).trans (le_mul_of_one_le_right (by norm_num)
    (le_add_of_nonneg_right (flag_bounds _).1))

end CollatzConjecture.Ceiling.CoupledParentClock

namespace CollatzConjecture.Ceiling.CoupledParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount CentralCommonOrbit
open RayAccounting (trace_mem ordinary_clock both_escape clock_injective matched_bounded)
open UniformFirstWeight (Timely behind low_clock log_eventually)
open LifetimeProductLaw (verdictTime)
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


/-- Coupling mass on 1,...,N. Either marginal can be dominated by a
fixed multiple of uniform. We do not require total mass one. -/
structure AmiceLoad (N : ℕ) (Λ : ℝ) (ω : ℕ → ℕ → ℝ) : Prop where
  nn : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, 0 ≤ ω x y
  first : ∀ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ω x y ≤ Λ/N
  second : ∀ y ∈ Icc 1 N, ∑ x ∈ Icc 1 N, ω x y ≤ Λ/N

variable {ω : ℕ → ℕ → ℝ} {Λ : ℝ} {v₁ : ℕ → ℕ → ℕ} {S₁ : ℕ → ℕ → Finset ℕ}

lemma amice_judge (w : AmiceLoad N Λ ω) (P : ℕ → Prop) :
    (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ω x y * (flag (P x) + flag (P y))) ≤
      2 * (Λ/N) * (((Icc 1 N).filter P).card : ℝ) := by
  simp only [mul_add,sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  have b : ∑ x ∈ Icc 1 N, Λ/N * flag (P x) =
      Λ/N * (((Icc 1 N).filter P).card : ℝ) := by
    rw [← mul_sum]
    simp [flag,sum_boole]
  rw [two_mul,add_mul,← b]
  apply add_le_add
  · refine sum_le_sum fun x u => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (w.first x u) (flag_bounds _).1
  refine sum_le_sum fun x u => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (w.second x u) (flag_bounds _).1

lemma amice_fit {Y C B : ℕ} (u : ∀ m t, m+B ≤ t → ∀ x y, Timely Y m x →
    Timely Y m y → Fit t x y) (l : C+B ≤ Nat.log 2 N) (w : AmiceLoad N Λ ω)
    (k : ∀ x y, verdictTime N ≤ v₁ x y) (S₁ : ℕ → ℕ → Finset ℕ) :
    (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ω x y *
      ∑ z ∈ S₁ x y, |timedDelta (v₁ x y) x y z - delta (Common x y) z|) ≤
        6 * (2 * (Λ/N) * (behind Y N C).card) := by
  have j := amice_judge w (fun x => ¬Timely Y (11*Nat.log 2 N+C) x)
  have g : (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ω x y *
      (flag (¬Timely Y (11*Nat.log 2 N+C) x) + flag (¬Timely Y (11*Nat.log 2 N+C) y))) ≤
      2 * (Λ/N) * (behind Y N C).card := by
    refine le_trans j ?_
    apply le_of_eq
    congr 3
    ext x
    simp [behind]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 6))
  rw [mul_sum]
  refine sum_le_sum fun x a => ?_
  rw [mul_sum]
  refine sum_le_sum fun y b => ?_
  rw [mul_left_comm 6]
  exact mul_le_mul_of_nonneg_left (fee_unless_fit u l (k x y) x y (S₁ x y)) (w.nn x a y b)

end CollatzConjecture.Ceiling.CoupledParentClock

namespace CollatzConjecture.Ceiling.CoupledParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount CentralCommonOrbit
open RayAccounting (trace_mem ordinary_clock both_escape clock_injective matched_bounded)
open UniformFirstWeight (Timely behind low_clock log_eventually)
open LifetimeProductLaw (verdictTime)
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

variable {ω : ℕ → ℕ → ℝ} {Λ : ℝ} {v₁ : ℕ → ℕ → ℕ} {S₁ : ℕ → ℕ → Finset ℕ}

/-- No independence of the two starts. The early exceptional set
works simultaneously for all choices of weights, dates and lists. -/
theorem amice_uniform (c : 0 < Λ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (ω : ℕ → ℕ → ℝ), AmiceLoad N Λ ω →
      ∀ (v₁ : ℕ → ℕ → ℕ), (∀ x y, verdictTime N ≤ v₁ x y) →
      ∀ S₁ : ℕ → ℕ → Finset ℕ,
      (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ω x y *
        ∑ z ∈ S₁ x y, |timedDelta (v₁ x y) x y z - delta (Common x y) z|) ≤ ε := by
  obtain ⟨Y,C,h⟩ := low_clock (ε/(12*Λ)) (by positivity)
  obtain ⟨B,g⟩ := fit_after Y
  filter_upwards [log_eventually (C+B),eventually_gt_atTop 0] with N l a
  intro ω p v k S
  refine (amice_fit g l p k S).trans ?_
  have n : (0:ℝ) < N := by exact_mod_cast a
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h N)
    (show 0 ≤ 2*(Λ/N) by positivity)) (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_
  field_simp
  ring

noncomputable def amiceRead (N : ℕ) (ω : ℕ → ℕ → ℝ)
    (A : ℕ → ℕ → ℕ → ℝ) (z : ℕ) :=
  ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ω x y * A x y z

lemma amice_joint (w : AmiceLoad N Λ ω) (v₁ : ℕ → ℕ → ℕ) (S : Finset ℕ) :
    (∑ z ∈ S, |amiceRead N ω (fun x y => timedDelta (v₁ x y) x y) z -
      amiceRead N ω (fun x y => delta (Common x y)) z|) ≤
    ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ω x y *
      ∑ z ∈ S, |timedDelta (v₁ x y) x y z - delta (Common x y) z| := by
  simp only [amiceRead,← sum_sub_distrib,← mul_sub]
  conv_rhs =>
    enter [2,x]
    arg 2
    ext y
    rw [mul_sum]
  conv_rhs =>
    enter [2,x]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun z _ => (abs_sum_le_sum_abs ..).trans ?_
  refine sum_le_sum fun x a => (abs_sum_le_sum_abs ..).trans ?_
  refine sum_le_sum fun y b => ?_
  rw [abs_mul,abs_of_nonneg (w.nn x a y b)]

end CollatzConjecture.Ceiling.CoupledParentClock

namespace CollatzConjecture.Ceiling.CoupledParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount CentralCommonOrbit
open RayAccounting (trace_mem ordinary_clock both_escape clock_injective matched_bounded)
open UniformFirstWeight (Timely behind low_clock log_eventually)
open LifetimeProductLaw (verdictTime)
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

variable {ω : ℕ → ℕ → ℝ} {Λ : ℝ} {v₁ : ℕ → ℕ → ℕ} {S₁ : ℕ → ℕ → Finset ℕ}


theorem amice_norm (c : 0 < Λ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (ω : ℕ → ℕ → ℝ), AmiceLoad N Λ ω →
      ∀ (v₁ : ℕ → ℕ → ℕ), (∀ x y, verdictTime N ≤ v₁ x y) →
      ∀ S : Finset ℕ,
      (∑ z ∈ S, |amiceRead N ω (fun x y => timedDelta (v₁ x y) x y) z -
        amiceRead N ω (fun x y => delta (Common x y)) z|) ≤ ε := by
  filter_upwards [amice_uniform c e] with N h
  intro ω p v k S
  exact (amice_joint p v S).trans (h ω p v k fun _ _ => S)

/-- The first coordinate is uniform and the second is uniform on the
part containing the first. No bound on part sizes is needed. -/
noncomputable def amicePair (N : ℕ) (g : ℕ → ℕ) (x y : ℕ) : ℝ :=
  if g x = g y then 1 / N / ((Icc 1 N).filter fun z => g x = g z).card else 0

lemma amice_symmetric (N : ℕ) (g : ℕ → ℕ) (x y : ℕ) :
    amicePair N g x y = amicePair N g y x := by
  by_cases a : g x = g y
  · simp [amicePair,a]
  · simp [amicePair,a,Ne.symm a]

lemma amice_row (g : ℕ → ℕ) (p : x ∈ Icc 1 N) :
    ∑ y ∈ Icc 1 N, amicePair N g x y = 1 / (N:ℝ) := by
  let R := (Icc 1 N).filter fun z => g x = g z
  have t : 0 < R.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨p,rfl⟩⟩
  have q : (R.card:ℝ) ≠ 0 := by positivity
  simp only [amicePair,← sum_filter,sum_const,nsmul_eq_mul]
  change (R.card:ℝ) * (1/N/R.card) = _
  rw [mul_div_cancel₀ _ q]

lemma amice_partition_load (N : ℕ) (g : ℕ → ℕ) : AmiceLoad N 1 (amicePair N g) := by
  constructor
  · intro x a y b
    unfold amicePair
    split <;> positivity
  · intro x a
    exact (amice_row g a).le
  · intro y b
    simp_rw [amice_symmetric N g _ y]
    exact (amice_row g b).le

theorem amice_partition (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (g : ℕ → ℕ),
      ∀ (v₁ : ℕ → ℕ → ℕ), (∀ x y, verdictTime N ≤ v₁ x y) →
      ∀ S₁ : ℕ → ℕ → Finset ℕ,
      (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, amicePair N g x y *
        ∑ z ∈ S₁ x y, |timedDelta (v₁ x y) x y z - delta (Common x y) z|) ≤ ε := by
  filter_upwards [amice_uniform (show (0:ℝ) < 1 by norm_num) e] with N h
  intro g
  exact h _ (amice_partition_load N g)

end CollatzConjecture.Ceiling.CoupledParentClock

namespace CollatzConjecture.Ceiling.CoupledParentClock
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount CentralCommonOrbit
open RayAccounting (trace_mem ordinary_clock both_escape clock_injective matched_bounded)
open UniformFirstWeight (Timely behind low_clock log_eventually)
open LifetimeProductLaw (verdictTime)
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

variable {ω : ℕ → ℕ → ℝ} {Λ : ℝ} {v₁ : ℕ → ℕ → ℕ} {S₁ : ℕ → ℕ → Finset ℕ}

variable {g₂ : ℕ → ℕ → ℕ}

/-- Restrict a coupling to a bin of an arbitrary labelling of the pairs. -/
noncomputable def amiceBin (ω : ℕ → ℕ → ℝ) (g₂ : ℕ → ℕ → ℕ) (i x y : ℕ) :=
  if g₂ x y = i then ω x y else 0

lemma amice_bin_le (h : 0 ≤ ω x y) (i : ℕ) :
    0 ≤ amiceBin ω g₂ i x y ∧ amiceBin ω g₂ i x y ≤ ω x y := by
  unfold amiceBin
  split <;> simp [h]

lemma amice_bin_load (p : AmiceLoad N Λ ω) (g₂ : ℕ → ℕ → ℕ) (i : ℕ) :
    AmiceLoad N Λ (amiceBin ω g₂ i) := by
  constructor
  · intro x a y b
    exact (amice_bin_le (p.nn x a y b) i).1
  · intro x a
    exact (sum_le_sum fun y b => (amice_bin_le (p.nn x a y b) i).2).trans (p.first x a)
  · intro y b
    exact (sum_le_sum fun x a => (amice_bin_le (p.nn x a y b) i).2).trans (p.second y b)

lemma amice_collapse (p : AmiceLoad N Λ ω) (v₁ : ℕ → ℕ → ℕ) (g₂ : ℕ → ℕ → ℕ)
    (B : Finset ℕ) (G : ℕ → Finset ℕ) :
    (∑ i ∈ B, ∑ z ∈ G i,
        |amiceRead N (amiceBin ω g₂ i) (fun x y => timedDelta (v₁ x y) x y) z -
         amiceRead N (amiceBin ω g₂ i) (fun x y => delta (Common x y)) z|) ≤
    ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ω x y *
      ∑ z ∈ G (g₂ x y), |timedDelta (v₁ x y) x y z - delta (Common x y) z| := by
  refine (sum_le_sum fun i _ => amice_joint (amice_bin_load p g₂ i) v₁ (G i)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun x a => ?_
  rw [sum_comm]
  refine sum_le_sum fun y b => ?_
  simp only [amiceBin,ite_mul,zero_mul,sum_ite_eq]
  split
  · exact le_rfl
  · exact mul_nonneg (p.nn x a y b) (sum_nonneg fun _ _ => abs_nonneg _)

/-- Costs are charged after averaging each bin separately. The sum of
bin errors is small even when different sites are read in each bin.
Bins may grow in number and may use the full trajectories. -/
theorem amice_bins (c : 0 < Λ) (e : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (ω : ℕ → ℕ → ℝ), AmiceLoad N Λ ω →
      ∀ (v₁ : ℕ → ℕ → ℕ), (∀ x y, verdictTime N ≤ v₁ x y) →
      ∀ (g₂ : ℕ → ℕ → ℕ) (B : Finset ℕ) (G : ℕ → Finset ℕ),
      (∑ i ∈ B, ∑ z ∈ G i,
        |amiceRead N (amiceBin ω g₂ i) (fun x y => timedDelta (v₁ x y) x y) z -
         amiceRead N (amiceBin ω g₂ i) (fun x y => delta (Common x y)) z|) ≤ ε := by
  filter_upwards [amice_uniform c e] with N h
  intro ω p v k g B G
  exact (amice_collapse p v g B G).trans (h ω p v k fun x y => G (g x y))

end CollatzConjecture.Ceiling.CoupledParentClock
