import Collatz.Community.Ledger.CappedParentBalance
import Collatz.Community.Ledger.MovingOddLevels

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
# Actual incoming weights for the capped balance

For a finite set S take each odd x in S with reciprocal weight 1/x.
Generation index n in spoolRow means that n+1 odd departures have
been made. Count the whole final halving run including its odd end.
The dummy entry at 0 is 1 on all dates and cancels in its balance.

* spool_conserved. At generation n+2 the uncapped row is the push
  through the ordinary map of spoolFeed S n. The latter uses n+1
  departures for odd parents and n+2 for even ones.
* spool_off, spool_paid. One upper bound by C times ordinary visit
  density applies to every nonperiodic target, including even ones.
  The input set and the generation are arbitrary. Use disjointness
  of visits to contributing inputs, the unit floor from MovingOddLevels
  and the replacement of 3-divisible x by 4*x+1.
* spool_gain_eq, spool_score_eq. Both totals are finite, and the
  signed one is a difference of two sums on odd targets alone.
* spool_data, spool_gain, spool_score, spool_test. The two fixed-row
  conditions in SpoolSettled now suffice for the conclusions of
  CappedParentBalance.

This is the finite and off-cycle part of n-13fdb2d004. The asymptotic
fixed-row conditions for a given input sequence are separate. No
estimate proving the cofinal upper is asserted.
-/

namespace CollatzConjecture.Ceiling.OddGenerationRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels IntegerTritTrace OddTableSquare SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem)
open HarmonicLevels (AshHit)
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



/-- At generation n+1, the last odd departure is from the nth odd target.
All the halving vertices including both ends of that run count. -/
def SpoolHit (n x z : ℕ) :=
  Odd x ∧ ∃ i : ℕ, 3 * oddAdvance^[n] x + 1 = 2^i * z

noncomputable def spoolMass (S : Finset ℕ) (n z : ℕ) :=
  ∑ x ∈ S, if SpoolHit n x z then 1/(x:ℝ) else 0

/-- The extra constant at zero cancels against the unique parent of zero. -/
noncomputable def spoolRow (S : Finset ℕ) (n z : ℕ) :=
  if z = 0 then (1:ℝ) else spoolMass S n z

noncomputable def spoolFeed (S : Finset ℕ) (n z : ℕ) :=
  if Odd z then spoolRow S n z else spoolRow S (n+1) z

lemma spool_stem (a x : ℕ) : oddStem (2^a*x) = oddStem x := by
  induction a with
  | zero => simp
  | succ a h =>
    rw [pow_succ',mul_assoc,← stem_even (even_two_mul _),T_even,h]

lemma spool_factor (x : ℕ) : ∃ a : ℕ, x = 2^a * oddStem x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl|b
    · exact ⟨0,by simp [oddStem]⟩
    rcases Nat.even_or_odd x with ⟨u,h⟩|o
    · have r : x = 2*u := by omega
      obtain ⟨a,t⟩ := ih u (by omega)
      refine ⟨a+1,?_⟩
      rw [r,← stem_even (even_two_mul u),T_even,pow_succ',mul_assoc,← t]
    exact ⟨0,by rw [stem_odd o];simp⟩

lemma spool_odd (o : Odd x) (n : ℕ) : Odd (oddAdvance^[n] x) := by
  induction n with
  | zero => exact o
  | succ n h =>
    rw [Function.iterate_succ_apply',oddAdvance]
    exact visits_odd_stem (t_pos h.pos)

lemma spool_next (o : Odd x) : oddStem (3*x+1) = oddAdvance x := by
  have a : 3*x+1 = 2*T x := (T_odd o).symm
  rw [a,← stem_even (even_two_mul _),T_even,oddAdvance]

lemma spool_position (h : SpoolHit n x z) : oddAdvance^[n+1] x = oddStem z := by
  obtain ⟨o,i,r⟩ := h
  rw [Function.iterate_succ_apply',← spool_next (spool_odd o _),r,spool_stem]

lemma spool_hit_odd (o : Odd z) (v : Odd x) :
    SpoolHit n x z ↔ oddAdvance^[n+1] x = z := by
  refine ⟨fun h => (spool_position h).trans (stem_odd o),fun h => ?_⟩
  obtain ⟨i,u⟩ := spool_factor (3*oddAdvance^[n] x+1)
  rw [spool_next (spool_odd v _),← Function.iterate_succ_apply' oddAdvance n x,h] at u
  exact ⟨v,i,u⟩

end CollatzConjecture.Ceiling.OddGenerationRows

namespace CollatzConjecture.Ceiling.OddGenerationRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels IntegerTritTrace OddTableSquare SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem)
open HarmonicLevels (AshHit)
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



lemma spool_down (i z : ℕ) : collatzStep^[i] (2^i*z) = z := by
  induction i with
  | zero => simp
  | succ i h =>
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc,show
      collatzStep (2*(2^i*z))=2^i*z by simp [collatzStep],h]

lemma spool_run (h : SpoolHit n x z) :
    ∃ i : ℕ, 0 < i ∧ collatzStep^[i] (oddAdvance^[n] x) = z := by
  obtain ⟨o,i,r⟩ := h
  refine ⟨i+1,by omega,?_⟩
  rw [Function.iterate_succ_apply,collatzStep,
    ite_eq_right (Nat.not_even_iff_odd.mpr (spool_odd o n)),r,spool_down]

lemma spool_reach (h : SpoolHit n x z) : reachesTarget z x := by
  obtain ⟨i,_,a⟩ := spool_run h
  exact follows (clock_reach odd_advance_clock x n) ⟨i,a⟩

lemma spool_between (h : SpoolHit n x z) (q : oddPath a i = x)
    (b : SpoolHit n y z) (r : oddPath a j = y) (l : i < j) : Cyclic z := by
  have e : oddPath a (i+(n+1)) = oddStem z := (dahlia_chain q _).trans (spool_position h)
  have f : reachesTarget (oddAdvance^[n] y) (oddStem z) := by
    have d := dahlia_chain e (j-(i+1))
    rw [show i+(n+1)+(j-(i+1)) = j+n by omega,dahlia_chain r] at d
    rw [d]
    exact clock_reach odd_advance_clock _ _
  have t : reachesTarget (oddStem z) z := odd_reached z 0
  obtain ⟨u,s⟩ := follows t f
  obtain ⟨v,p,c⟩ := spool_run b
  exact ⟨v+u,by omega,by rw [Function.iterate_add_apply,s,c]⟩

lemma spool_disjoint (v : ¬Cyclic z) (h : SpoolHit n x z) (b : SpoolHit n y z)
    (l : reachesTarget x a) (r : reachesTarget y a) : x = y := by
  obtain ⟨i,q⟩ := (dahlia_odd h.1 _).mp l
  obtain ⟨j,t⟩ := (dahlia_odd b.1 _).mp r
  rcases lt_trichotomy i j with u|u|u
  · exact (v (spool_between h q b t u)).elim
  · subst j
    exact q.symm.trans t
  exact (v (spool_between b t h q u)).elim

end CollatzConjecture.Ceiling.OddGenerationRows

namespace CollatzConjecture.Ceiling.OddGenerationRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels IntegerTritTrace OddTableSquare SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem)
open HarmonicLevels (AshHit)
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



lemma spool_flags (v : ¬Cyclic z) (h : ∀ x ∈ S, SpoolHit n x z) (a : ℕ) :
    (∑ x ∈ S, flag (reachesTarget x a)) ≤ flag (reachesTarget z a) := by
  by_cases e : ∃ x ∈ S, reachesTarget x a
  · obtain ⟨x,m,r⟩ := e
    rw [sum_eq_single_of_mem x m,flag_yes r,flag_yes (follows r (spool_reach (h x m)))]
    intro y t d
    exact flag_no fun g => d (spool_disjoint v (h y t) (h x m) g r)
  rw [sum_eq_zero fun x m => flag_no fun r => e ⟨x,m,r⟩]
  exact (flag_bounds _).1

lemma spool_pack (p : DensityList f) (v : ¬Cyclic z) (h : ∀ x ∈ S, SpoolHit n x z) :
    (∑ x ∈ S, f x) ≤ f z := by
  refine le_of_tendsto_of_tendsto'
    (tendsto_finsetSum (f:=fun a => predecessorFraction a) S (fun a _ => p a)) (p z) ?_
  intro N
  change (∑ x ∈ S, positiveStartsFraction (reachesTarget x) N) ≤
    positiveStartsFraction (reachesTarget z) N
  simp only [← total_norm,← sum_div,total]
  rw [sum_comm]
  exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => spool_flags v h a) (Nat.cast_nonneg _)

lemma spool_units (p : DensityList f) (v : ¬Cyclic z) (c : DahliaFloor C)
    (h : ∀ x ∈ S, SpoolHit n x z ∧ ¬3 ∣ x) :
    (∑ x ∈ S, 1/(x:ℝ)) ≤ C*f z := by
  have t := spool_pack (S:=S) (n:=n) p v fun x m => (h x m).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t c.1.le)
  rw [mul_sum]
  exact sum_le_sum fun x m => c.2 _ p x (h x m).1.1 (h x m).2

lemma spool_sibling (h : SpoolHit n x z) : SpoolHit n (4*x+1) z := by
  refine ⟨Nat.odd_iff.mpr (by omega),?_⟩
  obtain ⟨o,i,r⟩ := h
  cases n with
  | zero =>
    simp only [Function.iterate_zero_apply] at r ⊢
    exact ⟨i+2,by rw [pow_add,mul_comm (2^i),mul_assoc,← r];ring⟩
  | succ n =>
    rw [Function.iterate_succ_apply] at r ⊢
    rw [violet_quad o]
    exact ⟨i,r⟩

end CollatzConjecture.Ceiling.OddGenerationRows

namespace CollatzConjecture.Ceiling.OddGenerationRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels IntegerTritTrace OddTableSquare SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem)
open HarmonicLevels (AshHit)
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



lemma spool_three (p : DensityList f) (v : ¬Cyclic z) (c : DahliaFloor C)
    (h : ∀ x ∈ S, SpoolHit n x z ∧ 3 ∣ x) :
    (∑ x ∈ S, 1/(x:ℝ)) ≤ 5*(C*f z) := by
  let r (x : ℕ) := 4*x+1
  have u : Function.Injective r := by intro x y b;unfold r at b;omega
  have e (x : ℕ) (hx : x ∈ S.image r) : SpoolHit n x z ∧ ¬3 ∣ x := by
    obtain ⟨y,l,rfl⟩ := mem_image.mp hx
    have b := (h y l).2
    exact ⟨spool_sibling (h y l).1,by unfold r;omega⟩
  have w := spool_units p v c e
  rw [sum_image u.injOn] at w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 5))
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  have a := (h y hy).1.1.pos
  have l : 0 < r y := by unfold r;omega
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show r y ≤ 5*y by unfold r;omega)

lemma spool_mass_nn (S : Finset ℕ) (n z : ℕ) : 0 ≤ spoolMass S n z := by
  apply sum_nonneg
  intro x _
  split <;> positivity

lemma spool_nonzero (v : ¬Cyclic z) : z ≠ 0 := by
  rintro rfl
  exact v ⟨1,by decide,by decide⟩

lemma spool_row_nn (S : Finset ℕ) (n z : ℕ) : 0 ≤ spoolRow S n z := by
  rw [spoolRow]
  split
  · exact zero_le_one
  exact spool_mass_nn _ _ _

theorem spool_off (p : DensityList f) (v : ¬Cyclic z) (c : DahliaFloor C)
    (S : Finset ℕ) (n : ℕ) : spoolRow S n z ≤ 6*C*f z := by
  let R := S.filter fun x => SpoolHit n x z
  have h : ∀ x ∈ R, SpoolHit n x z := fun _ h => (mem_filter.mp h).2
  rw [spoolRow,ite_eq_right (spool_nonzero v),spoolMass,← sum_filter]
  change (∑ x ∈ R, 1/(x:ℝ)) ≤ _
  rw [← sum_filter_add_sum_filter_not R (fun x => 3 ∣ x)]
  have l := spool_three p v c (n:=n) (S:=R.filter fun x => 3 ∣ x)
    (fun x m => ⟨h x (mem_filter.mp m).1,(mem_filter.mp m).2⟩)
  have r := spool_units p v c (n:=n) (S:=R.filter fun x => ¬3 ∣ x)
    (fun x m => ⟨h x (mem_filter.mp m).1,(mem_filter.mp m).2⟩)
  linarith only [l,r]

theorem spool_paid (p : DensityList f) (c : DahliaFloor C)
    (S : Finset ℕ) (n : ℕ) : LoomPaid f (spoolFeed S n) (6*C) := by
  intro u
  rw [spoolFeed]
  split <;> exact ⟨spool_row_nn _ _ _,fun h => spool_off p h c _ _⟩

end CollatzConjecture.Ceiling.OddGenerationRows

namespace CollatzConjecture.Ceiling.OddGenerationRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels IntegerTritTrace OddTableSquare SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem)
open HarmonicLevels (AshHit)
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



lemma spool_up (h : SpoolHit n x (2*z)) : SpoolHit n x z := by
  obtain ⟨o,i,r⟩ := h
  exact ⟨o,i+1,by rw [pow_succ,mul_assoc,r]⟩

lemma spool_split (h : SpoolHit (n+1) x z) :
    SpoolHit (n+1) x (2*z) ∨ ∃ u, Odd u ∧ z = 3*u+1 ∧ SpoolHit n x u := by
  obtain ⟨o,i,r⟩ := h
  cases i with
  | zero =>
    simp only [pow_zero,one_mul] at r
    have q := spool_odd o (n+1)
    exact Or.inr ⟨_,q,r.symm,(spool_hit_odd q o).mpr rfl⟩
  | succ i =>
    rw [pow_succ,mul_assoc] at r
    exact Or.inl ⟨o,i,r⟩

lemma spool_only (h : parents (2*z) z = {2*z}) :
    SpoolHit (n+1) x z ↔ SpoolHit (n+1) x (2*z) := by
  refine ⟨fun a => ?_,spool_up⟩
  rcases spool_split a with b|⟨u,o,r,_⟩
  · exact b
  have t : collatzStep u = z := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),← r]
  have k := loom_par.mpr t
  rw [h,mem_singleton] at k
  omega

lemma spool_branch (d : u ≠ 2*z) (h : parents (2*z) z = {u,2*z}) :
    Odd u ∧ z = 3*u+1 := by
  have t := loom_par.mp (show u ∈ parents (2*z) z by rw [h];simp)
  simp only [collatzStep,Nat.even_iff] at t
  rw [Nat.odd_iff]
  split at t <;> omega

lemma spool_parent (o : Odd u) (b : SpoolHit n x u) :
    SpoolHit (n+1) x (3*u+1) ∧ ¬SpoolHit (n+1) x (2*(3*u+1)) := by
  have e := (spool_hit_odd o b.1).mp b
  refine ⟨⟨b.1,0,by rw [e,pow_zero,one_mul]⟩,?_⟩
  rintro ⟨_,i,r⟩
  rw [e] at r
  have a : 2*(3*u+1) ≤ 2^i*(2*(3*u+1)) := Nat.le_mul_of_pos_left _ (by positivity)
  omega

lemma spool_pair (o : Odd u) (r : z = 3*u+1) (n x : ℕ) :
    (if SpoolHit (n+1) x z then 1/(x:ℝ) else 0) =
      (if SpoolHit n x u then 1/(x:ℝ) else 0) +
      (if SpoolHit (n+1) x (2*z) then 1/(x:ℝ) else 0) := by
  subst z
  by_cases a : SpoolHit n x u
  · have g := spool_parent o a
    rw [ite_eq_left a,ite_eq_left g.1,ite_eq_right g.2,add_zero]
  have t : SpoolHit (n+1) x (3*u+1) ↔ SpoolHit (n+1) x (2*(3*u+1)) := by
    refine ⟨fun h => ?_,spool_up⟩
    rcases spool_split h with s|⟨y,_,b,d⟩
    · exact s
    exact (a ((show y=u by omega) ▸ d)).elim
  rw [ite_eq_right a,zero_add]
  simp only [t]

end CollatzConjecture.Ceiling.OddGenerationRows

namespace CollatzConjecture.Ceiling.OddGenerationRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels IntegerTritTrace OddTableSquare SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem)
open HarmonicLevels (AshHit)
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



lemma spool_even (e : Even z) (S : Finset ℕ) (n : ℕ) :
    spoolFeed S n z = spoolRow S (n+1) z := by
  rw [spoolFeed,ite_eq_right (Nat.not_odd_iff_even.mpr e)]

theorem spool_conserved (S : Finset ℕ) (n : ℕ) :
    LoomConserved (spoolRow S (n+1)) (spoolFeed S n) := by
  intro z
  rcases loom_options z with h|⟨u,d,h⟩
  · rw [h,sum_singleton,spool_even (even_two_mul _)]
    by_cases v : z=0
    · simp [v]
    rw [spoolRow,spoolRow,ite_eq_right v,ite_eq_right (by omega : 2*z ≠ 0)]
    exact sum_congr rfl fun x _ => by simp only [spool_only h]
  obtain ⟨o,r⟩ := spool_branch d h
  rw [h,sum_pair d,spool_even (even_two_mul _),spoolFeed,ite_eq_left o,
    spoolRow,spoolRow,spoolRow,ite_eq_right (by omega : z ≠ 0),ite_eq_right o.pos.ne',
    ite_eq_right (by omega : 2*z ≠ 0)]
  unfold spoolMass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => spool_pair o r n x

lemma spool_feed_nn (S : Finset ℕ) (n z : ℕ) : 0 ≤ spoolFeed S n z := by
  rw [spoolFeed]
  split <;> exact spool_row_nn _ _ _

lemma spool_along (S : Finset ℕ) (n u : ℕ) :
    spoolFeed S n u ≤ spoolRow S (n+1) (collatzStep u) := by
  rw [spool_conserved S n _]
  exact single_le_sum (f:=spoolFeed S n) (fun u _ => spool_feed_nn S n u) (loom_par.mpr rfl)

end CollatzConjecture.Ceiling.OddGenerationRows

namespace CollatzConjecture.Ceiling.OddGenerationRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels IntegerTritTrace OddTableSquare SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem)
open HarmonicLevels (AshHit)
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



def spoolBound (S : Finset ℕ) (n : ℕ) := 1 + ∑ x ∈ S, (3*oddAdvance^[n] x+1)
def spoolStop (S : Finset ℕ) (n : ℕ) := spoolBound S n + spoolBound S (n+1)
def spoolEnd (S : Finset ℕ) (n : ℕ) := 4 * spoolStop S n + 2

lemma spool_zero (a : spoolBound S n ≤ z) : spoolRow S n z = 0 := by
  have t : 0 < spoolBound S n := by unfold spoolBound;omega
  rw [spoolRow,ite_eq_right (by omega : z ≠ 0)]
  refine sum_eq_zero fun x m => ite_eq_right ?_
  rintro ⟨_,i,h⟩
  have b : z ≤ 2^i*z := Nat.le_mul_of_pos_left _ (by positivity)
  have e := single_le_sum (f:=fun x => 3*oddAdvance^[n] x+1)
    (fun _ _ => Nat.zero_le _) m
  unfold spoolBound at a
  omega

lemma spool_both (a : spoolStop S n ≤ z) :
    spoolRow S (n+1) z = 0 ∧ spoolFeed S n z = 0 := by
  unfold spoolStop at a
  have q := spool_zero (by omega : spoolBound S (n+1) ≤ z)
  exact ⟨q,by rw [spoolFeed];split;exact spool_zero (by omega);exact q⟩

lemma spool_cap_zero : loomCap 0 = 0 := by simp [loomCap]

lemma spool_large (a : spoolEnd S n ≤ z) (u : ℕ) (e : u ∈ parents (2*z) z) :
    loomCap (spoolFeed S n u) = 0 := by
  have v := loom_par.mp e
  have b : spoolStop S n ≤ u := by
    unfold collatzStep at v
    unfold spoolEnd at a
    split at v <;> omega
  rw [(spool_both b).2,spool_cap_zero]

lemma spool_outside (a : spoolEnd S n ≤ z) :
    loomRead (spoolRow S (n+1)) (spoolFeed S n) z = 0 := by
  have b : spoolStop S n ≤ z := by unfold spoolEnd at a;omega
  rw [loomRead,(spool_both b).1,spool_cap_zero,sum_eq_zero (spool_large a),sub_zero]

noncomputable def spoolScore (S : Finset ℕ) (n : ℕ) :=
  (∑ z ∈ range (spoolEnd S n), |loomRead (spoolRow S (n+1)) (spoolFeed S n) z|) -
     2*|loomRead (spoolRow S (n+1)) (spoolFeed S n) 4|

theorem spool_score_eq (S : Finset ℕ) (n : ℕ) :
    loomScore (spoolRow S (n+1)) (spoolFeed S n) = spoolScore S n := by
  rw [loomScore,spoolScore,tsum_eq_sum (s:=range (spoolEnd S n))]
  intro z h
  rw [spool_outside (Nat.le_of_not_gt (fun b => h (mem_range.mpr b))),abs_zero]

end CollatzConjecture.Ceiling.OddGenerationRows

namespace CollatzConjecture.Ceiling.OddGenerationRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels IntegerTritTrace OddTableSquare SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem)
open HarmonicLevels (AshHit)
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



lemma spool_trim (S : Finset ℕ) (n z : ℕ) :
    (∑ u ∈ parents (2*z) z, loomCap (spoolFeed S n u)) =
    ∑ u ∈ (range (spoolStop S n)).filter (fun u => collatzStep u = z),
      loomCap (spoolFeed S n u) := by
  symm
  apply sum_subset
  · exact fun _ h => loom_par.mpr (mem_filter.mp h).2
  intro u m h
  have a : spoolStop S n ≤ u :=
    Nat.le_of_not_gt fun b => h (mem_filter.mpr ⟨mem_range.mpr b,loom_par.mp m⟩)
  rw [(spool_both a).2,spool_cap_zero]

lemma spool_fibers (S : Finset ℕ) (n : ℕ) :
    (∑ z ∈ range (spoolEnd S n), ∑ u ∈ parents (2*z) z, loomCap (spoolFeed S n u)) =
    ∑ u ∈ range (spoolEnd S n), loomCap (spoolFeed S n u) := by
  have h : ∀ i ∈ range (spoolStop S n), collatzStep i ∈ range (spoolEnd S n) := by
    intro i m
    rw [mem_range] at m ⊢
    unfold collatzStep spoolEnd
    split <;> omega
  simp_rw [spool_trim]
  rw [sum_fiberwise_of_maps_to h]
  refine sum_subset (range_mono (by unfold spoolEnd;omega)) ?_
  intro u _ q
  rw [(spool_both (Nat.le_of_not_gt (fun b => q (mem_range.mpr b)))).2,spool_cap_zero]

noncomputable def spoolGain (S : Finset ℕ) (n : ℕ) :=
  ∑ z ∈ (range (spoolEnd S n)).filter Odd,
    (loomCap (spoolRow S (n+1) z) - loomCap (spoolRow S n z))

theorem spool_gain_eq (S : Finset ℕ) (n : ℕ) :
    (∑' z, loomRead (spoolRow S (n+1)) (spoolFeed S n) z) = spoolGain S n := by
  rw [tsum_eq_sum (s:=range (spoolEnd S n)) (fun _ q => spool_outside
    (Nat.le_of_not_gt (fun b => q (mem_range.mpr b)))),spoolGain,sum_filter]
  unfold loomRead
  rw [sum_sub_distrib,spool_fibers,← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by by_cases o : Odd z <;> simp [spoolFeed,o]

end CollatzConjecture.Ceiling.OddGenerationRows

namespace CollatzConjecture.Ceiling.OddGenerationRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance MovingOddLevels IntegerTritTrace OddTableSquare SameOddDateMass
open CertifiedTargetMargin (total total_norm)
open RayAccounting (clock_reach oddStem)
open HarmonicLevels (AshHit)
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



variable {V₁ : ℕ → Finset ℕ} {μ : (Set ℕ → Prop) → ℝ}

def SpoolSettled (f : ℕ → ℝ) (ρ : ℝ) (S : ℕ → Finset ℕ) :=
  LoomSettles f ρ (fun n => spoolRow (S n) n) ∧
  LoomSettles f ρ (fun n => spoolRow (S n) (n+1))

theorem spool_data (p : DensityList f) (s : SpoolSettled f ρ V₁) :
    LoomData f ρ (fun n => spoolRow (V₁ n) (n+1)) (fun n => spoolFeed (V₁ n) n) := by
  obtain ⟨C,c⟩ := dahlia_floor
  refine ⟨s.2,?_,6*C,mul_nonneg (by norm_num) c.1.le,Eventually.of_forall
    fun n => ⟨spool_conserved _ _,spool_paid p c _ _⟩⟩
  intro z
  by_cases o : Odd z
  · simpa only [spoolFeed,ite_eq_left o] using s.1 z
  simpa only [spoolFeed,ite_eq_right o] using s.2 z

theorem spool_gain (p : DensityList f) (w : CommonLaw μ) (s : SpoolSettled f ρ V₁) :
    Tendsto (fun n => spoolGain (V₁ n) n) atTop (𝓝 (ρ^2 * μ Set.Infinite)) :=
  (loom_signed p w (spool_data p s)).congr fun n => spool_gain_eq (V₁ n) n

theorem spool_score (p : DensityList f) (w : CommonLaw μ) (s : SpoolSettled f ρ V₁) :
    Tendsto (fun n => spoolScore (V₁ n) n) atTop (𝓝 (ρ^2 * obstruction μ)) :=
  (loom_score p w (spool_data p s)).congr fun n => spool_score_eq (V₁ n) n

theorem spool_test (p : DensityList f) (r : 0 < ρ) (s : SpoolSettled f ρ V₁) :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, spoolScore (V₁ n) n < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  simpa only [spool_score_eq] using loom_test p r (spool_data p s)

end CollatzConjecture.Ceiling.OddGenerationRows
