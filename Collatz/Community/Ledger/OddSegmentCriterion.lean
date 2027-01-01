import Collatz.Community.Ledger.OddRaySegment
import Collatz.Community.Ledger.MedianGenerationBalance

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
# One signed segment for each odd start in 5 mod 12

The two bounded cases of n-a26aac1d41 and their combination with
OddRaySegment. The central sample at m=n+2 contains each odd x
with 3^m*x <= 4^m at weight 1/x. twillGain on this sample sums the
signed later-minus-earlier mass over the SET of k odd endpoints of
a starting at U^m a and omitting 1.

* lace_first extends the first-hit limit to any finite odd set with
  a known visit density. The quantile argument adapts the singleton
  proofs in MedianGenerationBalance.
* lace_cross. On a closed odd set the change equals the reciprocal
  first-hit mass of the set. This gives the whole cycle case without
  enumerating any gates.
* lace_foreign, lace_good and twill_gain. For k tending to infinity
  the limit on a foreign cycle is log(4/3)/4 times its basin density,
  on arrival at 1 it is zero, and on escape it is the entire mass of
  same-date partners.
* lace_both allows arbitrarily late choices of both date and length
  for each start separately. lace_test needs just one pair n,k >= a
  with gain below 1/a for each a = 5 mod 12. This condition is equivalent
  to both project obligations. It is open.

The last reduction uses the sibling construction from SameOddDateMass.
Adaptations of silk_compare and silk_tv use the community clock law.
-/

namespace CollatzConjecture.Ceiling.OddSegmentCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance SameOddDateMass OddRaySegment MedianGenerationBalance
open RayAccounting (clock_reach clock_moves)
open FourthLevelFlux (scale scale_pos)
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
lemma lace_pick (s : AshSet S) (v : AshHit S k x) :
    ∃ y ∈ S, AshHit {y} k x ∧ cedarTime S x = cedarTime {y} x := by
  obtain ⟨b,z⟩ := (ash_date s k x).mp v
  let y := T^[cedarTime S x] x
  have a : y ∈ S := (cedar_first b).1
  have c : AshReach {y} x := ⟨_,mem_singleton.mpr rfl⟩
  have f := cedar_first c
  have d : cedarTime S x = cedarTime {y} x := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
    · exact (cedar_first b).2 _ h (by rw [mem_singleton.mp f.1];exact a)
    exact f.2 _ h (mem_singleton.mpr rfl)
  have o := dahlia_set (s y a)
  refine ⟨y,a,(ash_date o k x).mpr ⟨c,?_⟩,d⟩
  rw [← fir_dates o c,← d,fir_dates s b,z]

lemma lace_floor (s : AshSet S) (i : ℕ) :
    ∃ d : ℕ, ∀ {k x : ℕ}, AshHit S k x →
      ((cedarTime S x + d < 2*k → 3^(k+i) * x ≤ 4^(k+i)) ∧
       (3^(k+i) * x ≤ 4^(k+i) → cedarTime S x < 2*k+d)) := by
  choose h a using fun y (b : y ∈ S) => silk_floor (s y b) i
  let g y := if b : y ∈ S then h y b else 0
  refine ⟨S.sup g,fun {k x} v => ?_⟩
  obtain ⟨y,b,q,r⟩ := lace_pick s v
  have e : h y b ≤ S.sup g := by
    have d := Finset.le_sup (f:=g) b
    simpa only [g,dite_eq_left b] using d
  rw [r]
  obtain ⟨l,u⟩ := a y b q
  exact ⟨fun z => l (by omega),fun z => (u z).trans_le (by omega)⟩

end CollatzConjecture.Ceiling.OddSegmentCriterion

namespace CollatzConjecture.Ceiling.OddSegmentCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance SameOddDateMass OddRaySegment MedianGenerationBalance
open RayAccounting (clock_reach clock_moves)
open FourthLevelFlux (scale scale_pos)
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
noncomputable def laceHits (S : Finset ℕ) (n k : ℕ) :=
  ∑ x ∈ silkSample n, ashWeight S k x

lemma lace_nn (k x : ℕ) : 0 ≤ ashWeight S k x := by
  rw [ashWeight]
  split <;> positivity

lemma lace_compare (s : AshSet S) (i : ℕ) :
    ∃ d : ℕ, ∀ n : ℕ, i ≤ n+2 →
      cedarMass S (n+2-i) 0 (silkEarly d (n+2-i)) ≤ laceHits S n (n+2-i) ∧
      laceHits S n (n+2-i) ≤ cedarMass S (n+2-i) 0 (silkLate d (n+2-i)) := by
  obtain ⟨d,h⟩ := lace_floor s i
  refine ⟨d,fun n a => ?_⟩
  let k := n+2-i
  have b : k+i=n+2 := Nat.sub_add_cancel a
  constructor
  · rw [cedarMass,tsum_eq_sum (s:=silkSample n)]
    · refine sum_le_sum fun x _ => ?_
      rw [cedarWeight,ite_eq_left (Nat.zero_le _)]
      exact mul_le_of_le_one_right (lace_nn (S:=S) ..) (silk_early_test _ _ _).2
    intro x m
    rw [cedarWeight,ite_eq_left (Nat.zero_le _)]
    by_cases v : AshHit S k x
    · have l : ¬ cedarTime S x + d < 2*k := fun t =>
        m ((silk_mem ..).mpr (by rw [← b]; exact (h v).1 t))
      rw [silkEarly,silkBefore,ite_eq_right l,mul_zero]
    simp [ashWeight,show ¬ AshHit S (n+2-i) x from v]
  have z := cedar_sum S k 0 (pine_test (silk_late_test d k))
  refine le_trans ?_ (z.sum_le_tsum (silkSample n) ?_)
  · refine sum_le_sum fun x m => ?_
    rw [cedarWeight,ite_eq_left (Nat.zero_le _)]
    by_cases v : AshHit S k x
    · have l : cedarTime S x < 2*k+d :=
        (h v).2 (by rw [b];exact (silk_mem ..).mp m)
      rw [silkLate,silkBefore,ite_eq_left l,mul_one]
    simp [ashWeight,k] at v ⊢
    simp [v]
  intro x _
  rw [cedarWeight,ite_eq_left (Nat.zero_le _)]
  exact mul_nonneg (lace_nn (S:=S) ..) (silk_late_test _ _ _).1

end CollatzConjecture.Ceiling.OddSegmentCriterion

namespace CollatzConjecture.Ceiling.OddSegmentCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance SameOddDateMass OddRaySegment MedianGenerationBalance
open RayAccounting (clock_reach clock_moves)
open FourthLevelFlux (scale scale_pos)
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
lemma lace_tv (s : AshSet S)
    (p : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (g : ℕ → ℕ → ℝ)
    (b : ∀ k, PineTest (g k))
    (l : Tendsto (fun k => pineClock k (g k) 0) atTop (𝓝 (1/2))) :
    Tendsto (fun k => cedarMass S k 0 (g k)) atTop (𝓝 (scale/2 * ρ)) := by
  have t : Tendsto (fun k => cedarMass S k 0 (g k) - scale * ρ * pineClock k (g k) 0)
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [harmonic_clock_tv s p e] with k a
    rw [Real.dist_eq,sub_zero]
    exact a _ (b k)
  have w := t.add (l.const_mul (scale * ρ))
  simpa only [sub_add_cancel,zero_add,show scale * ρ * (1/2) = scale/2 * ρ by ring] using w

theorem lace_limits (s : AshSet S)
    (p : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (d : ℕ) :
    Tendsto (fun k => cedarMass S k 0 (silkEarly d k)) atTop (𝓝 (scale/2 * ρ)) ∧
    Tendsto (fun k => cedarMass S k 0 (silkLate d k)) atTop (𝓝 (scale/2 * ρ)) :=
  ⟨lace_tv s p _ (silk_early_test d) (silk_tend d _ fun v => silk_early v d),
   lace_tv s p _ (silk_late_test d) (silk_tend d _ fun v => silk_late v d)⟩


theorem lace_first (s : AshSet S)
    (p : Tendsto (positiveStartsFraction (AshReach S)) atTop (𝓝 ρ)) (i : ℕ) :
    Tendsto (fun n => laceHits S n (n+2-i)) atTop (𝓝 (scale/2 * ρ)) := by
  have t : Tendsto (fun n : ℕ => n+2-i) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k+i)] with n a
    omega
  obtain ⟨d,h⟩ := lace_compare s i
  obtain ⟨r,s⟩ := lace_limits s p d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (r.comp t) (s.comp t) ?_ ?_
  · filter_upwards [eventually_ge_atTop i] with n a
    exact (h n (by omega)).1
  filter_upwards [eventually_ge_atTop i] with n a
  exact (h n (by omega)).2

end CollatzConjecture.Ceiling.OddSegmentCriterion

namespace CollatzConjecture.Ceiling.OddSegmentCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance SameOddDateMass OddRaySegment MedianGenerationBalance
open RayAccounting (clock_reach clock_moves)
open FourthLevelFlux (scale scale_pos)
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
def LaceClosed (S : Finset ℕ) := ∀ y ∈ S, oddAdvance y ∈ S

lemma lace_closed (c : LaceClosed S) (m : x ∈ S) (j : ℕ) :
    oddAdvance^[j] x ∈ S := by
  induction j with
  | zero => exact m
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact c _ ih

lemma lace_ash (c : LaceClosed S) (o : Odd x) (j : ℕ) :
    AshHit S (j+1) x ↔ oddAdvance^[j+1] x ∈ S ∧ oddAdvance^[j] x ∉ S := by
  simp only [AshHit,oddPath,stem_odd o]
  refine ⟨fun a => ⟨a.1,a.2 j (by omega)⟩,fun a => ⟨a.1,fun i l m => a.2 ?_⟩⟩
  have b := lace_closed c m (j-i)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ j)] at b

lemma lace_row (s : AshSet S) (n : ℕ) (A : Finset ℕ) :
    ∑ y ∈ S, spoolRow A n y =
      ∑ x ∈ A, if Odd x ∧ oddAdvance^[n+1] x ∈ S then 1/(x:ℝ) else 0 := by
  have w (y : ℕ) (m : y ∈ S) : spoolRow A n y =
      ∑ x ∈ A, if SpoolHit n x y then 1/(x:ℝ) else 0 := by
    rw [spoolRow,ite_eq_right (s y m).pos.ne',spoolMass]
  rw [sum_congr rfl w,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases o : Odd x
  · have g (y : ℕ) (m : y ∈ S) :
        (if SpoolHit n x y then 1/(x:ℝ) else 0) =
        if oddAdvance^[n+1] x = y then 1/(x:ℝ) else 0 := by
      exact if_congr (spool_hit_odd (s y m) o) rfl rfl
    rw [sum_congr rfl g]
    simp [o]
  rw [ite_eq_right (fun k => o k.1)]
  exact sum_eq_zero fun y _ => ite_eq_right (fun k => o k.1)

theorem lace_cross (s : AshSet S) (c : LaceClosed S) (n : ℕ) :
    ∑ z ∈ S, (spoolRow (silkSample n) (n+1) z - spoolRow (silkSample n) n z) =
      laceHits S n (n+2) := by
  rw [sum_sub_distrib,lace_row s,lace_row s,← sum_sub_distrib,laceHits]
  refine sum_congr rfl fun x _ => ?_
  by_cases o : Odd x
  · by_cases g : oddAdvance^[n+1] x ∈ S
    · have h : oddAdvance^[n+2] x ∈ S := by rw [Function.iterate_succ_apply'];exact c _ g
      simp only [ashWeight,lace_ash c o,o,true_and,g,h,not_true_eq_false,ite_true,ite_false,
        sub_self]
    simp only [ashWeight,lace_ash c o,o,true_and,g,ite_false,sub_zero,not_false_eq_true,and_true]
  simp [ashWeight,o]

end CollatzConjecture.Ceiling.OddSegmentCriterion

namespace CollatzConjecture.Ceiling.OddSegmentCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance SameOddDateMass OddRaySegment MedianGenerationBalance
open RayAccounting (clock_reach clock_moves)
open FourthLevelFlux (scale scale_pos)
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
lemma lace_loop (g : Bounded a) :
    ∃ i, Cyclic (oddAdvance^[i] a) := by
  obtain ⟨B,h⟩ := g
  have t (j : ℕ) : oddAdvance^[j] a ≤ B := by
    obtain ⟨k,w⟩ := clock_reach odd_advance_clock a j
    rw [← w]
    exact h k
  let F (i : ℕ) : Fin (B+1) := ⟨oddAdvance^[i] a, Nat.lt_succ_of_le (t i)⟩
  have r (i j : ℕ) (l : i < j) (q : F i=F j) : Cyclic (oddAdvance^[i] a) := by
    have u : oddAdvance^[i] a=oddAdvance^[j] a := congrArg Fin.val q
    obtain ⟨k,v,e⟩ := clock_moves odd_advance_clock (oddAdvance^[i] a) (j-i)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel l.le,← u] at e
    exact ⟨k,by omega,e⟩
  obtain ⟨i,j,v,q⟩ := Finite.exists_ne_map_eq_of_infinite F
  rcases lt_or_gt_of_ne v with l|l
  · exact ⟨i,r i j l q⟩
  exact ⟨j,r j i l q.symm⟩

def laceBlock (y m t : ℕ) := (range t).image fun i => oddAdvance^[m+i] y

lemma lace_block_closed (p : 0 < t) (h : oddAdvance^[t] y = y) (m : ℕ) :
    LaceClosed (laceBlock y m t) := by
  intro z a
  obtain ⟨i,l,rfl⟩ := mem_image.mp a
  rw [← Function.iterate_succ_apply' oddAdvance (m+i) y]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt (mem_range.mp l)) with b|b
  · exact mem_image.mpr ⟨i+1,mem_range.mpr b,by rw [← Nat.add_assoc]⟩
  refine mem_image.mpr ⟨0,mem_range.mpr p,?_⟩
  rw [Nat.add_zero,show (m+i).succ=m+t by omega,Function.iterate_add_apply,h]

lemma lace_block_start (y m : ℕ) (p : 0 < t) : oddAdvance^[m] y ∈ laceBlock y m t :=
  mem_image.mpr ⟨0,mem_range.mpr p,rfl⟩

lemma lace_turn (p : 0 < t) (h : oddAdvance^[t] y = y) (m : ℕ) : y ∈ laceBlock y m t := by
  have a : ∀ i : ℕ, oddAdvance^[t*i] y = y := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ,Function.iterate_add_apply,h,ih]
  have v := lace_closed (lace_block_closed p h m) (lace_block_start y m p) (t*m-m)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ p),a] at v

end CollatzConjecture.Ceiling.OddSegmentCriterion

namespace CollatzConjecture.Ceiling.OddSegmentCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance SameOddDateMass OddRaySegment MedianGenerationBalance
open RayAccounting (clock_reach clock_moves)
open FourthLevelFlux (scale scale_pos)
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
lemma lace_block_eq (p : 0 < t) (h : oddAdvance^[t] y = y) (m : ℕ) (u : t ≤ k) :
    laceBlock y m k = laceBlock y 0 t := by
  ext z
  constructor
  · intro l
    obtain ⟨i,_,rfl⟩ := mem_image.mp l
    exact lace_closed (lace_block_closed p h 0) (lace_turn p h 0) (m+i)
  intro l
  obtain ⟨i,_,rfl⟩ := mem_image.mp l
  have b := lace_closed (lace_block_closed p h m) (lace_turn p h m) (0+i)
  exact Finset.image_mono _ (range_mono u) b

lemma lace_set (o : Odd y) (t : ℕ) : AshSet (laceBlock y 0 t) := by
  intro z l
  obtain ⟨i,_,rfl⟩ := mem_image.mp l
  exact spool_odd o _

lemma lace_reaches (o : Odd y) (v : Cyclic y) (p : 0 < t) (h : oddAdvance^[t] y=y) :
    AshReach (laceBlock y 0 t) = reachesTarget y := by
  funext x
  apply propext
  rw [ash_reach (lace_set o t)]
  constructor
  · rintro ⟨i,l⟩
    have r := (dahlia_odd (lace_set o t _ l) x).mpr ⟨i,rfl⟩
    obtain ⟨j,_,b⟩ := mem_image.mp l
    have d : reachesTarget (oddPath x i) y := by
      rw [← b]
      exact clock_reach odd_advance_clock _ _
    exact follows r (weft_back v d)
  intro r
  obtain ⟨i,w⟩ := (dahlia_odd o x).mp r
  exact ⟨i,by rw [w];exact lace_turn p h 0⟩

lemma lace_segment (p : 0 < t) (h : oddAdvance^[t] (oddAdvance^[i] a)=oddAdvance^[i] a)
    (u : t ≤ k) (v : i ≤ n+2) :
    twillSegment a n k = (laceBlock (oddAdvance^[i] a) 0 t).erase 1 := by
  rw [← lace_block_eq p h (n+2-i) u,twillSegment,laceBlock]
  congr 1
  refine image_congr fun j _ => ?_
  rw [twillRay,← Function.iterate_add_apply,show n+2-i+j+i=n+2+j by omega]

end CollatzConjecture.Ceiling.OddSegmentCriterion

namespace CollatzConjecture.Ceiling.OddSegmentCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance SameOddDateMass OddRaySegment MedianGenerationBalance
open RayAccounting (clock_reach clock_moves)
open FourthLevelFlux (scale scale_pos)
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
lemma lace_unit : oddAdvance 1 = 1 := by
  have b := T_odd (odd_one : Odd (1:ℕ))
  rw [oddAdvance,show T 1 = 2^1*1 by omega,spool_stem,stem_odd (odd_one : Odd (1:ℕ))]

lemma lace_event (o : Odd a) (r : reachesTarget 1 a) :
    ∀ᶠ n in atTop, ∀ k, twillSegment a n k = ∅ := by
  obtain ⟨i,t⟩ := (dahlia_odd odd_one a).mp r
  filter_upwards [eventually_ge_atTop i] with n b k
  refine eq_empty_iff_forall_notMem.mpr fun z m => ?_
  obtain ⟨v,q⟩ := mem_erase.mp m
  obtain ⟨j,_,rfl⟩ := mem_image.mp q
  exact v (by
    rw [twillRay,show n+2+j=n+2+j-i+i by omega,Function.iterate_add_apply]
    have w : oddAdvance^[i] a = 1 := by
      rwa [oddPath,stem_odd o] at t
    rw [w,Function.iterate_fixed lace_unit])

lemma lace_away (d : ¬ reachesTarget 1 a) (i t : ℕ) :
    1 ∉ laceBlock (oddAdvance^[i] a) 0 t := by
  intro l
  obtain ⟨j,_,b⟩ := mem_image.mp l
  apply d
  rw [← Function.iterate_add_apply] at b
  have g := clock_reach odd_advance_clock a (0+j+i)
  rwa [b] at g

theorem lace_foreign (p : DensityList f) (o : Odd a)
    (d : ¬ reachesTarget 1 a) (g : Cyclic (oddAdvance^[i] a))
    {K : ℕ → ℕ} (u : Tendsto K atTop atTop) :
    Tendsto (fun n => twillGain (silkSample n) a n (K n)) atTop
      (𝓝 (scale/2 * f (oddAdvance^[i] a))) := by
  obtain ⟨t,l,r⟩ := weft_loop (spool_odd o i) g
  have w := lace_set (spool_odd o i) t
  have v : Tendsto (positiveStartsFraction (AshReach (laceBlock (oddAdvance^[i] a) 0 t)))
      atTop (𝓝 (f (oddAdvance^[i] a))) := by
    rw [lace_reaches (spool_odd o i) g l r]
    exact p _
  refine (lace_first w v 0).congr' ?_
  filter_upwards [u.eventually (eventually_ge_atTop t),eventually_ge_atTop i] with n m h
  rw [twillGain,lace_segment l r m (by omega),erase_eq_of_notMem (lace_away d i t),
    lace_cross w (lace_block_closed l r 0),Nat.sub_zero]

end CollatzConjecture.Ceiling.OddSegmentCriterion

namespace CollatzConjecture.Ceiling.OddSegmentCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance SameOddDateMass OddRaySegment MedianGenerationBalance
open RayAccounting (clock_reach clock_moves)
open FourthLevelFlux (scale scale_pos)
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
lemma lace_covers : TwillCovers silkSample := by
  intro x
  have t := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4/3)).comp
    (tendsto_add_atTop_nat 2)
  filter_upwards [t.eventually (eventually_ge_atTop (x:ℝ))] with n a
  change (x:ℝ) ≤ (4/3:ℝ)^(n+2) at a
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm] at a
  rw [silk_mem]
  exact_mod_cast a

lemma lace_good (o : Odd a) (e : reachesTarget 1 a) (K : ℕ → ℕ) :
    ∀ᶠ n in atTop, twillGain (silkSample n) a n (K n) = 0 := by
  filter_upwards [lace_event o e] with n h
  rw [twillGain,h,sum_empty]

theorem lace_positive (o : Odd a) (d : ¬ reachesTarget 1 a)
    {K : ℕ → ℕ} (u : Tendsto K atTop atTop) :
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun n => twillGain (silkSample n) a n (K n)) atTop (𝓝 b) := by
  by_cases q : Bounded a
  · obtain ⟨i,g⟩ := lace_loop q
    obtain ⟨f,p⟩ := density_list
    exact ⟨_,mul_pos (half_pos scale_pos) (weft_positive p (spool_odd o i) g),
      lace_foreign p o d g u⟩
  have b := (one_div_pos.mpr (Nat.cast_pos.mpr o.pos : 0 < (a:ℝ))).trans_le (twill_lower o q)
  exact ⟨_,b,twill_gain o q lace_covers u⟩

theorem lace_target (o : Odd a) {K : ℕ → ℕ} (u : Tendsto K atTop atTop) :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, twillGain (silkSample n) a n (K n) < ε) ↔
      reachesTarget 1 a := by
  constructor
  · intro h
    by_contra v
    obtain ⟨b,e,g⟩ := lace_positive o v u
    obtain ⟨N,l⟩ := eventually_atTop.1 (g.eventually (lt_mem_nhds (half_lt_self e)))
    obtain ⟨n,k,r⟩ := h _ (half_pos e) N
    exact r.not_gt (l n k)
  intro v ε e N
  obtain ⟨n,d,w⟩ := ((eventually_ge_atTop N).and (lace_good o v K)).exists
  exact ⟨n,d,w.trans_lt e⟩

end CollatzConjecture.Ceiling.OddSegmentCriterion

namespace CollatzConjecture.Ceiling.OddSegmentCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance SameOddDateMass OddRaySegment MedianGenerationBalance
open RayAccounting (clock_reach clock_moves)
open FourthLevelFlux (scale scale_pos)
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
lemma lace_escape (o : Odd a) (v : ¬Bounded a) :
    ∃ b : ℝ, 0 < b ∧ ∃ N, ∀ n ≥ N, ∀ k ≥ N, b < twillGain (silkSample n) a n k := by
  have t := (one_div_pos.mpr (Nat.cast_pos.mpr o.pos : 0 < (a:ℝ))).trans_le (twill_lower o v)
  have w : 0 < woadTotal a / 3 := by positivity
  obtain ⟨N,l⟩ := eventually_atTop.1 (twill_uniform o v lace_covers w)
  obtain ⟨H,j⟩ := eventually_atTop.1 ((woad_vanish o v).eventually (gt_mem_nhds w))
  refine ⟨_,w,max N H,fun n u k q => ?_⟩
  have z := (abs_lt.mp (l n ((le_max_left ..).trans u) k)).1
  have y := j k ((le_max_right ..).trans q)
  linarith only [z,y]

theorem lace_bad (o : Odd a) (d : ¬ reachesTarget 1 a) :
    ∃ b : ℝ, 0 < b ∧ ∃ N, ∀ n ≥ N, ∀ k ≥ N, b < twillGain (silkSample n) a n k := by
  by_cases q : Bounded a
  · obtain ⟨i,g⟩ := lace_loop q
    obtain ⟨t,l,r⟩ := weft_loop (spool_odd o i) g
    obtain ⟨b,e,w⟩ := lace_positive o d (K:=id) tendsto_id
    obtain ⟨N,h⟩ := eventually_atTop.1 (w.eventually (lt_mem_nhds (half_lt_self e)))
    refine ⟨_,half_pos e,N+i+t,fun n u k j => ?_⟩
    have z := h n (by omega)
    change b/2 < twillGain (silkSample n) a n n at z
    rw [twillGain,lace_segment l r (by omega : t ≤ n) (by omega)] at z
    rwa [twillGain,lace_segment l r (by omega : t ≤ k) (by omega)]
  exact lace_escape o q

theorem lace_both (o : Odd a) :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, ∃ k ≥ N, twillGain (silkSample n) a n k < ε) ↔
      reachesTarget 1 a := by
  constructor
  · intro h
    by_contra v
    obtain ⟨b,e,N,j⟩ := lace_bad o v
    obtain ⟨n,u,k,l,w⟩ := h _ e N
    exact w.not_gt (j n u k l)
  intro v ε e N
  obtain ⟨n,u,j⟩ := ((eventually_ge_atTop N).and (lace_good o v id)).exists
  exact ⟨n,u,n,u,j.trans_lt e⟩

end CollatzConjecture.Ceiling.OddSegmentCriterion

namespace CollatzConjecture.Ceiling.OddSegmentCriterion
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower OddGenerationRows IntegerTritTrace IntegerEntryTrace MovingOddLevels OddTableSquare HarmonicLevels HarmonicClockLaw HarmonicCentral MaximalOccupation PassageCount AdjacentGenerationBalance SameOddDateMass OddRaySegment MedianGenerationBalance
open RayAccounting (clock_reach clock_moves)
open FourthLevelFlux (scale scale_pos)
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
lemma lace_copy (o : Odd a) (H : ℕ) :
    ∃ z ≥ H, z%12=5 ∧ Odd z ∧ oddAdvance z = oddAdvance a := by
  induction H with
  | zero =>
    exact ⟨_,Nat.zero_le _,(violet_peak (x:=a) rfl).2,violet_odd ..,violet_keep o _⟩
  | succ H ih =>
    obtain ⟨x,b,_,l,r⟩ := ih
    obtain ⟨q,j⟩ := violet_peak (x:=x) rfl
    exact ⟨_,by omega,j,violet_odd ..,(violet_keep l _).trans r⟩

lemma lace_same (d : oddAdvance x=oddAdvance a) (n k : ℕ) (S : Finset ℕ) :
    twillGain S x n k = twillGain S a n k := by
  have t : twillRay x n = twillRay a n := by
    funext j
    rw [twillRay,twillRay,show n+2+j=n+1+j+1 by omega,
      Function.iterate_succ_apply,Function.iterate_succ_apply,d]
  rw [twillGain,twillSegment,t,twillGain,twillSegment]

theorem lace_single (H : ℕ → ℕ) (E : ℕ → ℝ)
    (u : Tendsto H atTop atTop) (v : Tendsto E atTop (𝓝 0)) (p : ∀ a, a%12=5 → 0 < E a) :
    (∀ a, a%12=5 → ∃ n ≥ H a, ∃ k ≥ H a, twillGain (silkSample n) a n k < E a) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  constructor
  · intro h x l
    have r : reachesTarget 1 (oddPath x 0) := by
      apply (lace_both (visits_odd l 0)).mp
      intro ε e N
      obtain ⟨M,w⟩ := eventually_atTop.1
        ((u.eventually (eventually_ge_atTop N)).and (v.eventually (gt_mem_nhds e)))
      obtain ⟨z,b,q,_,d⟩ := lace_copy (visits_odd l 0) M
      obtain ⟨n,j,k,l,t⟩ := h z q
      rw [lace_same d] at t
      obtain ⟨g,i⟩ := w z b
      exact ⟨n,g.trans j,k,g.trans l,t.trans i⟩
    exact follows (odd_reached x 0) r
  intro h a q
  have o : Odd a := Nat.odd_iff.mpr (by omega)
  exact (lace_both o).mpr (h a o.pos) _ (p a q) _

theorem lace_test :
    (∀ a : ℕ, a%12=5 → ∃ n ≥ a, ∃ k ≥ a, twillGain (silkSample n) a n k < 1/(a:ℝ)) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  refine lace_single id (fun a => 1/(a:ℝ)) tendsto_id ?_ ?_
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  intro a q
  have l : 0 < a := by omega
  positivity

end CollatzConjecture.Ceiling.OddSegmentCriterion
