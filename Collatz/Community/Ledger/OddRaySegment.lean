import Collatz.Community.Ledger.OddGenerationRows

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
# Signed changes on all lengths of a moving odd segment

This is the escape case in n-a26aac1d41. Start at odd a with unbounded
orbit and take the set of k successive odd values from U^(n+2) a,
omitting 1. Use any sequence of finite samples eventually including
every input, each odd y given weight 1/y. Both histograms are from the
same sample, at odd dates n+1 and n+2. Sum the signed changes over
the segment to obtain twillGain.

Let s(a) be the entire reciprocal mass of the same-date class of a
from SameOddDateMass. This is finite along the ray.

* twill_split and twill_bound. For the total mass of new partners on
  these k rows, the payment by visit density increments telescopes.
  Its upper is 6*C*(sup_i b(U^i a)-b(U^(n+1) a)), independent of k.
* twill_uniform. The signed gain equals s(a)-s(U^k a) up to an error
  tending to zero uniformly in k. In particular every k tending to
  infinity gives the limit s(a) >= 1/a.
* twill_force. At some fixed restart on each escaping path, a positive
  lower holds for ALL positive segment lengths at ALL sufficiently
  large dates. The restart and bound work for every exhausting sample.

The bounded cases and the conjectured upper bound are separate.
-/

namespace CollatzConjecture.Ceiling.OddRaySegment
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels
open RayAccounting (rowOdd clock_reach clock_injective escaping_later)
open FourthLevelFlux (flag_no)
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
noncomputable def twillAt (S : Finset ℕ) (a n : ℕ) :=
  ∑ x ∈ S, ashOdd 0 (WoadAt a n) x

lemma twill_entry (o : Odd a) (n : ℕ) (x : ℕ) :
    (if SpoolHit n x (oddAdvance^[n+1] a) then 1/(x:ℝ) else 0) =
      ashOdd 0 (WoadAt a (n+1)) x := by
  by_cases u : Odd x
  · have e := spool_hit_odd (n:=n) (spool_odd o (n+1)) u
    by_cases q : oddAdvance^[n+1] x = oddAdvance^[n+1] a
    · rw [ite_eq_left (e.mpr q),woad_write u q]
    rw [ite_eq_right (mt e.mp q),ashOdd,flag_no (mt (woad_odd u a (n+1)).mp q),zero_mul]
  rw [ite_eq_right (fun k => u k.1),ashOdd,rowOdd,ite_eq_right u,mul_zero]

lemma twill_row (o : Odd a) (n : ℕ) (S : Finset ℕ) :
    spoolRow S n (oddAdvance^[n+1] a) = twillAt S a (n+1) := by
  rw [spoolRow,ite_eq_right (spool_odd o (n+1)).pos.ne',spoolMass,twillAt]
  exact sum_congr rfl fun x _ => twill_entry o n x

lemma twill_nn (S : Finset ℕ) (a n : ℕ) : 0 ≤ twillAt S a n :=
  sum_nonneg fun _ _ => (ash_odd_range ..).1

lemma twill_le (o : Odd a) (v : ¬Bounded a) (S : Finset ℕ) (n : ℕ) :
    twillAt S a n ≤ woadTotal a := by
  refine le_trans ?_ (woad_below (woad_escape o v) n)
  have g : Summable (ashOdd 0 (WoadAt a n)) := woad_light ..
  exact g.sum_le_tsum S (fun _ _ => (ash_odd_range ..).1)

lemma twill_self (o : Odd a) (h : a ∈ S) (n : ℕ) : 1/(a:ℝ) ≤ twillAt S a n :=
  (woad_write (n:=n) (a:=a) o rfl).symm.trans_le
    (single_le_sum (f:=ashOdd 0 (WoadAt a n)) (fun _ _ => (ash_odd_range ..).1) h)

theorem twill_lower (o : Odd a) (v : ¬Bounded a) : 1/(a:ℝ) ≤ woadTotal a :=
  (twill_self o (mem_singleton_self a) 0).trans (twill_le o v _ _)

end CollatzConjecture.Ceiling.OddRaySegment

namespace CollatzConjecture.Ceiling.OddRaySegment
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels
open RayAccounting (rowOdd clock_reach clock_injective escaping_later)
open FourthLevelFlux (flag_no)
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
def TwillCovers (D : ℕ → Finset ℕ) := ∀ x, ∀ᶠ n in atTop, x ∈ D n

variable {V₁ : ℕ → Finset ℕ}

theorem twill_at (o : Odd a) (v : ¬Bounded a) (h : TwillCovers V₁)
    {r : ℕ → ℕ} (u : Tendsto r atTop atTop) :
    Tendsto (fun n => twillAt (V₁ n) a (r n)) atTop (𝓝 (woadTotal a)) := by
  refine tendsto_order.mpr ⟨fun b l => ?_,fun b l => ?_⟩
  · obtain ⟨S,t⟩ := ((woad_escape o v).hasSum.eventually (lt_mem_nhds l)).exists
    have d : ∀ᶠ n in atTop, ∀ x ∈ S, x ∈ V₁ n ∧
        ashOdd 0 (WoadAt a (r n)) x = woadWeight a x :=
      (Finset.eventually_all S).mpr fun x _ => (h x).and (u.eventually (woad_complete a x))
    filter_upwards [d] with n q
    refine lt_of_lt_of_le t ?_
    have m : S ⊆ V₁ n := fun x j => (q x j).1
    rw [← sum_congr (s₁:=S) rfl (fun x j => (q x j).2)]
    exact sum_le_sum_of_subset_of_nonneg m (fun _ _ _ => (ash_odd_range ..).1)
  exact Eventually.of_forall fun _ => (twill_le o v _ _).trans_lt l

theorem twill_tail (o : Odd a) (v : ¬Bounded a) (V₁ : ℕ → Finset ℕ) (r : ℕ → ℕ)
    {k : ℕ → ℕ} (u : Tendsto k atTop atTop) :
    Tendsto (fun n => twillAt (V₁ n) (oddAdvance^[k n] a) (r n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((woad_vanish o v).comp u) (fun _ => twill_nn ..) (fun n => ?_)
  exact twill_le (spool_odd o _) (escaping_later v (clock_reach odd_advance_clock _ _)) _ _

end CollatzConjecture.Ceiling.OddRaySegment

namespace CollatzConjecture.Ceiling.OddRaySegment
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels
open RayAccounting (rowOdd clock_reach clock_injective escaping_later)
open FourthLevelFlux (flag_no)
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
lemma twill_hit (v : ¬Bounded a) (n x : ℕ) :
    ashOdd 0 (WoadAt a n) x = ashWeight {oddAdvance^[n] a} n x := by
  rw [ash_equal]
  by_cases u : Odd x
  · rw [ashOdd,ashOdd,show AshHit {oddAdvance^[n] a} n x = WoadAt a n x from
      propext ((dahlia_time u (dahlia_off v _) _).trans (woad_odd u ..).symm)]
  simp [ashOdd,rowOdd,u]

theorem twill_fee (p : DensityList f) (o : Odd a) (v : ¬Bounded a)
    (c : DahliaFloor C) (S : Finset ℕ) (n : ℕ) :
    0 ≤ twillAt S a (n+2) - twillAt S a (n+1) ∧
    twillAt S a (n+2) - twillAt S a (n+1) ≤
      6*C * (f (oddAdvance^[n+2] a) - f (oddAdvance^[n+1] a)) := by
  let y := oddAdvance^[n+1] a
  have b : ¬Cyclic (oddAdvance^[1] y) := by
    unfold y
    rw [← Function.iterate_add_apply]
    exact dahlia_off v _
  have g : twillAt S a (n+2) - twillAt S a (n+1) =
      ∑ x ∈ S.filter (DahliaNew y (n+1) 1), 1/(x:ℝ) := by
    rw [twillAt,twillAt,← sum_sub_distrib,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [twill_hit v,twill_hit v,Function.iterate_succ_apply' oddAdvance (n+1)]
    exact dahlia_row b _ x
  rw [g]
  refine ⟨sum_nonneg (fun _ _ => by positivity),?_⟩
  have z := dahlia_cut p (spool_odd o (n+1)) b c (Nat.succ_pos n)
    (S:=S.filter (DahliaNew y (n+1) 1)) (fun _ h => (mem_filter.mp h).2)
  rw [Function.iterate_succ_apply' oddAdvance (n+1)]
  exact z

end CollatzConjecture.Ceiling.OddRaySegment

namespace CollatzConjecture.Ceiling.OddRaySegment
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels
open RayAccounting (rowOdd clock_reach clock_injective escaping_later)
open FourthLevelFlux (flag_no)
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
def twillRay (a n i : ℕ) := oddAdvance^[n+2+i] a
def twillSegment (a n k : ℕ) := ((range k).image (twillRay a n)).erase 1

noncomputable def twillGain (S : Finset ℕ) (a n k : ℕ) :=
  ∑ z ∈ twillSegment a n k, (spoolRow S (n+1) z - spoolRow S n z)

noncomputable def twillExtra (S : Finset ℕ) (a n k : ℕ) :=
  ∑ i ∈ range k, (twillAt S (oddAdvance^[i] a) (n+2) - twillAt S (oddAdvance^[i] a) (n+1))

lemma twill_inj (v : ¬Bounded a) (n : ℕ) : Function.Injective (twillRay a n) := by
  intro i j h
  have t := clock_injective odd_advance_clock v
  exact Nat.add_left_cancel (t h)

lemma twill_set (v : ¬Bounded a) (n k : ℕ) :
    twillSegment a n k = (range k).image (twillRay a n) := by
  refine erase_eq_of_notMem ?_
  intro h
  obtain ⟨i,_,u⟩ := mem_image.mp h
  have t := dahlia_off v (n+2+i)
  rw [← show twillRay a n i = oddAdvance^[n+2+i] a from rfl,u] at t
  exact t ⟨3,by decide,by decide⟩

lemma twill_point (o : Odd a) (S : Finset ℕ) (n i : ℕ) :
    spoolRow S (n+1) (twillRay a n i) - spoolRow S n (twillRay a n i) =
      (twillAt S (oddAdvance^[i] a) (n+2)-twillAt S (oddAdvance^[i] a) (n+1)) +
      (twillAt S (oddAdvance^[i] a) (n+1)-twillAt S (oddAdvance^[i+1] a) (n+1)) := by
  rw [← twill_row (spool_odd o i) (n+1),← twill_row (spool_odd o (i+1)) n,
    ← Function.iterate_add_apply,← Function.iterate_add_apply,
    show n+1+(i+1)=n+2+i by omega,twillRay]
  ring

theorem twill_split (o : Odd a) (v : ¬Bounded a) (S : Finset ℕ) (n k : ℕ) :
    twillGain S a n k = twillExtra S a n k +
      (twillAt S a (n+1) - twillAt S (oddAdvance^[k] a) (n+1)) := by
  rw [twillGain,twill_set v,sum_image (twill_inj v n).injOn]
  simp_rw [twill_point o S n]
  rw [sum_add_distrib,sum_range_sub' (fun i => twillAt S (oddAdvance^[i] a) (n+1))]
  rfl

end CollatzConjecture.Ceiling.OddRaySegment

namespace CollatzConjecture.Ceiling.OddRaySegment
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels
open RayAccounting (rowOdd clock_reach clock_injective escaping_later)
open FourthLevelFlux (flag_no)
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
lemma twill_piece (p : DensityList f) (o : Odd a) (v : ¬Bounded a) (c : DahliaFloor C)
    (S : Finset ℕ) (n i : ℕ) :
    0 ≤ twillAt S (oddAdvance^[i] a) (n+2) - twillAt S (oddAdvance^[i] a) (n+1) ∧
    twillAt S (oddAdvance^[i] a) (n+2) - twillAt S (oddAdvance^[i] a) (n+1) ≤
      6*C * (f (oddAdvance^[n+1+(i+1)] a) - f (oddAdvance^[n+1+i] a)) := by
  have t := twill_fee p (spool_odd o i) (escaping_later v
    (clock_reach odd_advance_clock a i)) c S n
  rwa [← Function.iterate_add_apply,← Function.iterate_add_apply,
    show n+2+i=n+1+(i+1) by omega] at t

theorem twill_bound (p : DensityList f) (o : Odd a) (v : ¬Bounded a) (c : DahliaFloor C)
    (S : Finset ℕ) (n k : ℕ) :
    0 ≤ twillExtra S a n k ∧ twillExtra S a n k ≤
      6*C * (dahliaMass f a - f (oddAdvance^[n+1] a)) := by
  refine ⟨sum_nonneg fun i _ => (twill_piece p o v c S n i).1,?_⟩
  have t := sum_le_sum (s:=range k) fun i _ => (twill_piece p o v c S n i).2
  rw [← mul_sum,sum_range_sub (fun i => f (oddAdvance^[n+1+i] a))] at t
  exact t.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (dahlia_bound p a _) _)
    (mul_nonneg (by norm_num) c.1.le))

theorem twill_extra (o : Odd a) (v : ¬Bounded a) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (S : Finset ℕ), twillExtra S a n k < ε := by
  obtain ⟨f,p⟩ := density_list
  obtain ⟨C,c⟩ := dahlia_floor
  have t : Tendsto (fun n => 6*C * (dahliaMass f a - f (oddAdvance^[n+1] a)))
      atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero,Function.comp_apply] using
      (((dahlia_density p a).comp (tendsto_add_atTop_nat 1)).const_sub
        (dahliaMass f a)).const_mul (6*C)
  filter_upwards [t.eventually (gt_mem_nhds e)] with n h k S
  exact (twill_bound p o v c S n k).2.trans_lt h

end CollatzConjecture.Ceiling.OddRaySegment

namespace CollatzConjecture.Ceiling.OddRaySegment
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels
open RayAccounting (rowOdd clock_reach clock_injective escaping_later)
open FourthLevelFlux (flag_no)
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
variable {V₁ : ℕ → Finset ℕ}

lemma twill_error (o : Odd a) (v : ¬Bounded a) (h : TwillCovers V₁)
    (e : 0 < ε) : ∀ᶠ n in atTop, ∀ k : ℕ,
    |twillAt (V₁ n) (oddAdvance^[k] a) (n+1) - woadTotal (oddAdvance^[k] a)| < ε := by
  obtain ⟨K,b⟩ := eventually_atTop.1 ((woad_vanish o v).eventually (gt_mem_nhds e))
  have t : ∀ᶠ n in atTop, ∀ k ∈ range K,
      |twillAt (V₁ n) (oddAdvance^[k] a) (n+1) - woadTotal (oddAdvance^[k] a)| < ε := by
    refine (Finset.eventually_all _).mpr fun k _ => ?_
    have l := twill_at (spool_odd o k) (escaping_later v
      (clock_reach odd_advance_clock _ k)) h (tendsto_add_atTop_nat 1)
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp l ε e)
  filter_upwards [t] with n q k
  rcases lt_or_ge k K with l|l
  · exact q k (mem_range.mpr l)
  have w := twill_le (spool_odd o k) (escaping_later v (clock_reach odd_advance_clock _ k))
    (V₁ n) (n+1)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr w)]
  exact (sub_le_self _ (twill_nn ..)).trans_lt (b k l)

theorem twill_uniform (o : Odd a) (v : ¬Bounded a) (h : TwillCovers V₁)
    (e : 0 < ε) : ∀ᶠ n in atTop, ∀ k : ℕ,
    |twillGain (V₁ n) a n k - (woadTotal a - woadTotal (oddAdvance^[k] a))| < ε := by
  obtain ⟨f,p⟩ := density_list
  obtain ⟨C,c⟩ := dahlia_floor
  have g : 0 < ε/3 := by positivity
  filter_upwards [twill_error o v h g,twill_extra o v g] with n b t k
  have w := abs_lt.mp (b 0)
  rw [Function.iterate_zero_apply] at w
  rw [twill_split o v,abs_lt]
  have z := (twill_bound p o v c (V₁ n) n k).1
  constructor <;> linarith only [w,abs_lt.mp (b k),z,t k (V₁ n)]

end CollatzConjecture.Ceiling.OddRaySegment

namespace CollatzConjecture.Ceiling.OddRaySegment
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels
open RayAccounting (rowOdd clock_reach clock_injective escaping_later)
open FourthLevelFlux (flag_no)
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
variable {V₁ : ℕ → Finset ℕ}

theorem twill_gain (o : Odd a) (v : ¬Bounded a) (h : TwillCovers V₁)
    {k : ℕ → ℕ} (u : Tendsto k atTop atTop) :
    Tendsto (fun n => twillGain (V₁ n) a n (k n)) atTop (𝓝 (woadTotal a)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have l := (woad_vanish o v).comp u
  filter_upwards [twill_uniform o v h (half_pos e),
    Metric.tendsto_nhds.mp l _ (half_pos e)] with n t b
  rw [Real.dist_eq,sub_zero,Function.comp_apply] at b
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [abs_lt.mp (t (k n)),abs_lt.mp b]

theorem twill_fixed (o : Odd a) (v : ¬Bounded a) (h : TwillCovers V₁) (k : ℕ) :
    Tendsto (fun n => twillGain (V₁ n) a n k) atTop
      (𝓝 (woadTotal a - woadTotal (oddAdvance^[k] a))) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [twill_uniform o v h e] with n t
  rw [Real.dist_eq]
  exact t k

lemma twill_jump {w : ℕ → ℝ} (p : 0 < w 0) (t : Tendsto w atTop (𝓝 0)) :
    ∃ i, 0 < w i ∧ ∀ k > 0, w (i+k) < w i := by
  by_contra q
  push Not at q
  have b (n : ℕ) : ∃ i ≥ n, w 0 ≤ w i := by
    induction n with
    | zero => exact ⟨0,le_rfl,le_rfl⟩
    | succ n ih =>
      obtain ⟨i,u,l⟩ := ih
      obtain ⟨k,v,e⟩ := q i (p.trans_le l)
      exact ⟨i+k,by omega,l.trans e⟩
  obtain ⟨N,h⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds p))
  obtain ⟨i,u,l⟩ := b N
  exact l.not_gt (h i u)

end CollatzConjecture.Ceiling.OddRaySegment

namespace CollatzConjecture.Ceiling.OddRaySegment
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels
open RayAccounting (rowOdd clock_reach clock_injective escaping_later)
open FourthLevelFlux (flag_no)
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
lemma twill_gap {w : ℕ → ℝ} (p : 0 < w 0) (t : Tendsto w atTop (𝓝 0)) :
    ∃ i, ∃ δ : ℝ, 0 < δ ∧ ∀ k > 0, δ ≤ w i - w (i+k) := by
  obtain ⟨i,u,v⟩ := twill_jump p t
  obtain ⟨N,l⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (half_pos u)))
  let s := Icc 1 (N+1)
  have a : s.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨j,m,h⟩ := s.exists_max_image (fun k => w (i+k)) a
  refine ⟨i,min (w i/2) (w i-w (i+j)),lt_min (half_pos u)
    (sub_pos.mpr (v j (mem_Icc.mp m).1)),fun k b => ?_⟩
  rcases le_or_gt k (N+1) with g|g
  · exact (min_le_right ..).trans (sub_le_sub_left (h k (mem_Icc.mpr ⟨b,g⟩)) _)
  exact (min_le_left ..).trans (by linarith only [l (i+k) (by omega)])

theorem twill_force (o : Odd a) (v : ¬Bounded a) :
    ∃ i, ∃ δ : ℝ, 0 < δ ∧ ∀ V₁, TwillCovers V₁ →
      ∀ᶠ n in atTop, ∀ k > 0, δ < twillGain (V₁ n) (oddAdvance^[i] a) n k := by
  have t : 0 < woadTotal (oddAdvance^[0] a) :=
    (one_div_pos.mpr (Nat.cast_pos.mpr o.pos : 0 < (a:ℝ))).trans_le (twill_lower o v)
  obtain ⟨i,δ,b,h⟩ := twill_gap (w:=fun j => woadTotal (oddAdvance^[j] a)) t (woad_vanish o v)
  refine ⟨i,δ/2,half_pos b,fun V₁ j => ?_⟩
  have l := twill_uniform (spool_odd o i) (escaping_later v
    (clock_reach odd_advance_clock _ i)) j (half_pos b)
  filter_upwards [l] with n q k r
  have g := (abs_lt.mp (q k)).1
  rw [← Function.iterate_add_apply,Nat.add_comm k i] at g
  linarith only [g,h k r]

end CollatzConjecture.Ceiling.OddRaySegment
