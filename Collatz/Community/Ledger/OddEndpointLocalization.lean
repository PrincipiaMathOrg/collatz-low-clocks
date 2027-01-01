import Collatz.Community.Ledger.OddBoundaryTransfer
import Collatz.Community.Ledger.OddEndpointTest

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
# Any arbitrarily slowly growing list of fixed starts suffices

Use the central reciprocal sample of OddEndpointTest at m=n+2 and its
two odd histograms. The positive increase at a row z is its new mass
less its old mass, with negative values replaced by zero. Exclude row 1.
reelAt x n reads this increase at the single endpoint U^m x.
reelPositive n totals it over all rows by label.

* reel_local and reel_vanish. For any L tending to infinity the total
  positive increase outside the endpoints of odd x < L(n) tends to zero.
  This is unconditional. Apply the fixed boundary in OddBoundaryTransfer
  to a test for positive change off finitely many endpoints.
* reel_check, reel_trace, reel_thin. The conjecture is equivalent to an
  arbitrarily small cofinal maximum over the endpoints of odd x < L(n).
  It is also equivalent to vanishing for each single fixed odd x.
* reel_force. Failure implies a uniform positive lower on one of
  finitely many moving rows at every sufficiently large date.
* reel_scalar. The original OddEndpointTest score is bounded by twice
  the total positive increase.

The conjectured upper on the selected rows remains open. This test
uses actual labels. Sorting the two histograms is a separate question.
-/

namespace CollatzConjecture.Ceiling.OddEndpointLocalization
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddTableSquare MovingOddLevels OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer
open RayAccounting (oddStem)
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
def reelCut (n : ℕ) := 4^(n+2)/3^(n+2)+1

theorem reel_sample (n : ℕ) : silkSample n = range (reelCut n) := by
  ext x
  rw [silk_mem,mem_range,reelCut,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by positivity),
    mul_comm x]

theorem reel_ceiling (n : ℕ) : reelCut n ≤ 16^(n+1) := by
  have a : 4^(n+2) ≤ 16^(n+1) := by
    rw [show (16:ℕ)=4^2 by norm_num,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [reelCut,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by positivity)]
  exact lt_of_le_of_lt a (lt_mul_of_one_lt_right (by positivity)
    (one_lt_pow₀ (by decide) (by omega)))

lemma reel_floor (n : ℕ) : (n+3)*3^(n+2) ≤ 3*4^(n+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ 3 (n+2),pow_succ 4 (n+2)]
    nlinarith only [ih,Nat.mul_le_mul_right (3^(n+2)) (show 3*(n+1+3) ≤ 4*(n+3) by omega)]

theorem reel_late (H : ℕ) : ∀ᶠ n in atTop, H ≤ reelCut n := by
  filter_upwards [eventually_ge_atTop (3*H)] with n a
  have t := (Nat.mul_le_mul_right (3^(n+2)) (by omega : 3*H ≤ n+3)).trans (reel_floor n)
  rw [mul_assoc] at t
  exact Nat.le_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).mpr
    (Nat.le_of_mul_le_mul_left t (by decide)))

end CollatzConjecture.Ceiling.OddEndpointLocalization

namespace CollatzConjecture.Ceiling.OddEndpointLocalization
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddTableSquare MovingOddLevels OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer
open RayAccounting (oddStem)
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
lemma reel_one : oddAdvance 1 = 1 := by
  have p := T_odd (odd_one : Odd (1:ℕ))
  rw [oddAdvance,show T 1 = 2^1*1 by omega,spool_stem,stem_odd (odd_one : Odd (1:ℕ))]

lemma reel_hits (h : ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1)
    (x : ℕ) (o : Odd x) : ∀ᶠ n in atTop, oddPath x n = 1 := by
  obtain ⟨i,l⟩ := (dahlia_odd odd_one x).mp (h x o.pos)
  filter_upwards [eventually_ge_atTop i] with n a
  simpa only [Nat.add_sub_of_le a,Function.iterate_fixed reel_one]
    using dahlia_chain l (n-i)

theorem reel_zero (h : ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1) (H : ℕ) :
    ∀ᶠ n in atTop, ∀ f : ℕ → ℝ, f 1 = 0 →
      ∀ R ≤ H, skeinOdd f n R = 0 := by
  have a : ∀ᶠ n in atTop, ∀ x ∈ (range H).filter Odd, oddPath x n = 1 :=
    (Finset.eventually_all _).mpr fun x m => reel_hits h x (mem_filter.mp m).2
  filter_upwards [a] with n v f e R b
  refine sum_eq_zero fun x m => ?_
  by_cases o : Odd x
  · rw [ite_eq_left o,skeinRead,v x (mem_filter.mpr ⟨range_mono b m,o⟩),e,zero_div]
  exact ite_eq_right o

theorem reel_adaptive (h : ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1)
    (e : 0 < ε) : ∀ᶠ n in atTop, ∀ f : ℕ → ℝ, f 1 = 0 →
    (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
    skeinOdd f (n+2) (reelCut n) - skeinOdd f (n+1) (reelCut n) ≤ ε := by
  obtain ⟨H,k,w⟩ := skein_fixed e
  obtain ⟨N,l⟩ := eventually_atTop.1 (reel_zero h H)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop N,reel_late H] with n a b v f g p q
  have t := w (n+1) _ (by omega) v (reel_ceiling n) f p q
  rw [skeinJump,l _ (by omega : N ≤ n+1+1) f g H le_rfl,
    l _ (by omega : N ≤ n+1) f g (3*H/4) (by omega),sub_zero,zero_add] at t
  exact t

end CollatzConjecture.Ceiling.OddEndpointLocalization

namespace CollatzConjecture.Ceiling.OddEndpointLocalization
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddTableSquare MovingOddLevels OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer
open RayAccounting (oddStem)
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
lemma reel_target (o : Odd x) (m : x ∈ S) (n : ℕ) :
    oddAdvance^[n+1] x < spoolBound S n := by
  let z := oddAdvance^[n+1] x
  have v := spool_odd o (n+1)
  obtain ⟨_,i,h⟩ := (spool_hit_odd (n:=n) v o).mpr rfl
  change 3*oddAdvance^[n] x+1=2^i*z at h
  have b : z ≤ 2^i*z := Nat.le_mul_of_pos_left _ (by positivity)
  have e := single_le_sum (f:=fun x => 3*oddAdvance^[n] x+1)
    (fun _ _ => Nat.zero_le _) m
  unfold spoolBound
  change z < _
  omega

lemma reel_entry (o : Odd z) (S : Finset ℕ) (n : ℕ) :
    spoolRow S n z =
      ∑ x ∈ S.filter Odd with oddAdvance^[n+1] x = z, 1/(x:ℝ) := by
  rw [spoolRow,ite_eq_right o.pos.ne',spoolMass,sum_filter,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases v : Odd x
  · by_cases a : oddAdvance^[n+1] x=z
    · rw [ite_eq_left v,ite_eq_left a,ite_eq_left ((spool_hit_odd o v).mpr a)]
    rw [ite_eq_left v,ite_eq_right a,ite_eq_right (mt (spool_hit_odd o v).mp a)]
  rw [ite_eq_right v,ite_eq_right (show ¬ SpoolHit n x z from fun a => v a.1)]

lemma reel_rows (f : ℕ → ℝ) (n H R : ℕ) (a : spoolBound (range R) n ≤ H) :
    ∑ y ∈ (range H).filter Odd, f y * spoolRow (range R) n y =
      skeinOdd f (n+1) R := by
  have t : ∀ x ∈ (range R).filter Odd, oddAdvance^[n+1] x ∈ (range H).filter Odd := by
    intro x m
    obtain ⟨l,o⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_range.mpr ((reel_target o l n).trans_le a),spool_odd o _⟩
  rw [skeinOdd,← sum_filter]
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to t (fun x => skeinRead f (n+1) x/(x:ℝ)))
  refine sum_congr rfl fun y m => ?_
  rw [reel_entry (mem_filter.mp m).2,mul_sum]
  refine sum_congr rfl fun x l => ?_
  obtain ⟨w,e⟩ := mem_filter.mp l
  rw [skeinRead,oddPath,stem_odd (mem_filter.mp w).2,e,mul_one_div]

end CollatzConjecture.Ceiling.OddEndpointLocalization

namespace CollatzConjecture.Ceiling.OddEndpointLocalization
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddTableSquare MovingOddLevels OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer
open RayAccounting (oddStem)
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
def reelRows (n : ℕ) := ((range (spoolEnd (silkSample n) n)).filter Odd).erase 1

noncomputable def reelDelta (n z : ℕ) :=
  spoolRow (silkSample n) (n+1) z - spoolRow (silkSample n) n z

noncomputable def reelPositive (n : ℕ) :=
  ∑ z ∈ reelRows n, max 0 (reelDelta n z)

theorem reel_gain (f : ℕ → ℝ) (g : f 1 = 0) (n : ℕ) :
    (∑ z ∈ reelRows n, f z * reelDelta n z) =
    skeinOdd f (n+2) (reelCut n) - skeinOdd f (n+1) (reelCut n) := by
  let L := spoolEnd (silkSample n) n
  have a : ∑ z ∈ ((range L).filter Odd).erase 1, f z * reelDelta n z =
      ∑ z ∈ (range L).filter Odd, f z * reelDelta n z := by
    refine sum_subset (erase_subset _ _) fun z m q => ?_
    have h : z=1 := by by_contra v;exact q (mem_erase.mpr ⟨v,m⟩)
    rw [h,g,zero_mul]
  have b : spoolBound (range (reelCut n)) n ≤ L := by
    rw [← reel_sample]
    unfold L spoolEnd spoolStop
    omega
  have c : spoolBound (range (reelCut n)) (n+1) ≤ L := by
    rw [← reel_sample]
    unfold L spoolEnd spoolStop
    omega
  rw [← reel_rows f (n+1) L _ c,← reel_rows f n L _ b,← sum_sub_distrib]
  refine a.trans (sum_congr rfl fun z m => ?_)
  rw [reelDelta,reel_sample,mul_sub]

noncomputable def reelPick (n : ℕ) (S : Finset ℕ) (z : ℕ) : ℝ :=
  if z ∈ S ∧ 0 < reelDelta n z then 1 else 0

lemma reel_pick (l : S ⊆ reelRows n) :
    reelPick n S 1=0 ∧ (∀ i, 0 ≤ reelPick n S i) ∧ (∀ i, reelPick n S i ≤ 1) := by
  have a : 1 ∉ S := fun m => (mem_erase.mp (l m)).1 rfl
  exact ⟨by simp [reelPick,a],by intro i;unfold reelPick;split <;> simp,
    by intro i;unfold reelPick;split <;> simp⟩

lemma reel_select (l : S ⊆ reelRows n) :
    ∑ z ∈ S, max 0 (reelDelta n z) =
    skeinOdd (reelPick n S) (n+2) (reelCut n) - skeinOdd (reelPick n S) (n+1) (reelCut n) := by
  rw [← reel_gain _ (reel_pick l).1]
  refine Eq.trans ?_ (sum_subset l (f:=fun z => reelPick n S z * reelDelta n z)
    (fun z _ m => by simp [reelPick,m]))
  refine sum_congr rfl fun z m => ?_
  unfold reelPick
  rcases le_or_gt (reelDelta n z) 0 with b|b
  · rw [max_eq_left b,ite_eq_right (fun k => b.not_gt k.2),zero_mul]
  rw [max_eq_right b.le,ite_eq_left ⟨m,b⟩,one_mul]

lemma reel_from (n : ℕ) (h : ∀ f : ℕ → ℝ, f 1 = 0 →
    (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
    skeinOdd f (n+2) (reelCut n) - skeinOdd f (n+1) (reelCut n) ≤ ε) :
    reelPositive n ≤ ε := by
  have a := reel_pick (n:=n) (S:=reelRows n) (fun _ m => m)
  rw [reelPositive,reel_select (n:=n) (fun _ m => m)]
  exact h _ a.1 a.2.1 a.2.2

theorem reel_total (h : ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1) (e : 0 < ε) :
    ∀ᶠ n in atTop, reelPositive n ≤ ε := by
  filter_upwards [reel_adaptive h e] with n a
  exact reel_from n a

end CollatzConjecture.Ceiling.OddEndpointLocalization

namespace CollatzConjecture.Ceiling.OddEndpointLocalization
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddTableSquare MovingOddLevels OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer
open RayAccounting (oddStem)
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
lemma reel_H (x y : ℝ) (u : 0 ≤ x) (v : 0 ≤ y) :
    warpH x - warpH y ≤ 2*max 0 (x-y) := by
  unfold warpH
  rcases le_or_gt x y with q|q
  · rw [max_eq_left (sub_nonpos.mpr q),mul_zero,sub_nonpos]
    exact mul_le_mul q (min_le_min_left _ q) (by positivity) v
  rw [max_eq_right (sub_nonneg.mpr q.le)]
  rcases le_total x 1 with a|a
  · rw [min_eq_right a,min_eq_right (q.le.trans a)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr q.le) (show 0 ≤ 2-x-y by linarith)]
  rw [min_eq_left a,mul_one]
  rcases le_total y 1 with b|b
  · rw [min_eq_right b]
    nlinarith only [a,sq_nonneg (1-y)]
  rw [min_eq_left b,mul_one]
  linarith

theorem reel_scalar (n : ℕ) : feltScore n ≤ 2*reelPositive n := by
  rw [feltScore,warpGain,reelPositive,reelRows,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [reelDelta]
  exact reel_H _ _ (spool_row_nn ..) (spool_row_nn ..)

lemma reel_equiv (s t : ℕ → ℝ) (p : Prop) (b : ∀ n, t n ≤ 2*s n)
    (u : (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, t n < ε) ↔ p)
    (c : p → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, s n ≤ ε) :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, s n < ε) ↔ p := by
  constructor
  · intro h
    apply u.mp
    intro ε e N
    obtain ⟨n,a,v⟩ := h _ (half_pos e) N
    exact ⟨n,a,by linarith only [v,b n]⟩
  intro h ε e N
  obtain ⟨n,a,d⟩ := ((eventually_ge_atTop N).and (c h _ (half_pos e))).exists
  exact ⟨n,a,d.trans_lt (half_lt_self e)⟩

theorem reel_test :
    (∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, reelPositive n < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 :=
  reel_equiv reelPositive feltScore _ reel_scalar felt_upper (fun h _ => reel_total h)

theorem reel_adaptive_iff :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f : ℕ → ℝ, f 1 = 0 →
    (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
    skeinOdd f (n+2) (reelCut n) - skeinOdd f (n+1) (reelCut n) ≤ ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  refine ⟨fun a => reel_test.mp ?_,fun h _ => reel_adaptive h⟩
  intro ε e N
  obtain ⟨n,v,t⟩ := ((eventually_ge_atTop N).and (a _ (half_pos e))).exists
  exact ⟨n,v,(reel_from n t).trans_lt (half_lt_self e)⟩

end CollatzConjecture.Ceiling.OddEndpointLocalization

namespace CollatzConjecture.Ceiling.OddEndpointLocalization
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddTableSquare MovingOddLevels OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer
open RayAccounting (oddStem)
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
def reelSeen (H n : ℕ) :=
  ((range H).filter Odd).image (oddAdvance^[n+2])

noncomputable def reelLeak (H n : ℕ) :=
  ∑ z ∈ reelRows n \ reelSeen H n, max 0 (reelDelta n z)

lemma reel_hide (H n : ℕ) :
    skeinOdd (reelPick n (reelRows n \ reelSeen H n)) (n+2) H = 0 := by
  refine sum_eq_zero fun x m => ?_
  by_cases o : Odd x
  · have a : oddAdvance^[n+2] x ∈ reelSeen H n :=
      mem_image_of_mem _ (mem_filter.mpr ⟨m,o⟩)
    have j : oddAdvance^[n+2] x ∉ reelRows n \ reelSeen H n :=
      fun w => (mem_sdiff.mp w).2 a
    rw [ite_eq_left o,skeinRead,oddPath,stem_odd o,reelPick,
      ite_eq_right (fun k => j k.1),zero_div]
  exact ite_eq_right o

lemma reel_nn (a : ∀ i, 0 ≤ f i) (n H : ℕ) : 0 ≤ skeinOdd f n H := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact div_nonneg (a _) (by positivity)
  exact le_rfl

theorem reel_local (e : 0 < ε) : ∃ H, ∀ᶠ n in atTop, reelLeak H n ≤ ε := by
  obtain ⟨H,k,w⟩ := skein_fixed e
  refine ⟨H,?_⟩
  filter_upwards [eventually_ge_atTop k,reel_late H] with n a v
  have t : reelRows n \ reelSeen H n ⊆ reelRows n := sdiff_subset
  have b := reel_pick t
  have g := w (n+1) _ (by omega) v (reel_ceiling n) _ b.2.1 b.2.2
  rw [reelLeak,reel_select t]
  refine g.trans ?_
  rw [skeinJump,reel_hide,zero_sub]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (reel_nn b.2.1 _ _))

end CollatzConjecture.Ceiling.OddEndpointLocalization

namespace CollatzConjecture.Ceiling.OddEndpointLocalization
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddTableSquare MovingOddLevels OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer
open RayAccounting (oddStem)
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
noncomputable def reelAt (x n : ℕ) :=
  if oddAdvance^[n+2] x = 1 then 0 else max 0 (reelDelta n (oddAdvance^[n+2] x))

lemma reel_nonneg (n : ℕ) : 0 ≤ reelPositive n := sum_nonneg fun _ _ => le_max_left _ _

lemma reel_point (o : Odd x) (n : ℕ) : reelAt x n ≤ reelPositive n := by
  let z := oddAdvance^[n+2] x
  by_cases a : z=1
  · rw [reelAt,ite_eq_left a]
    exact reel_nonneg _
  rw [reelAt,ite_eq_right a]
  rcases lt_or_ge z (spoolEnd (silkSample n) n) with m|m
  · have l : z ∈ reelRows n :=
      mem_erase.mpr ⟨a,mem_filter.mpr ⟨mem_range.mpr m,spool_odd o _⟩⟩
    exact single_le_sum (f:=fun i => max 0 (reelDelta n i)) (fun _ _ => le_max_left _ _) l
  have b : spoolBound (silkSample n) (n+1) ≤ z ∧ spoolBound (silkSample n) n ≤ z := by
    unfold spoolEnd spoolStop at m
    omega
  change max 0 (reelDelta n z) ≤ _
  rw [reelDelta,spool_zero b.1,spool_zero b.2,sub_self,max_self]
  exact reel_nonneg _

lemma reel_sum (e : 0 ≤ ε) (a : ∀ x < H, Odd x → reelAt x n ≤ ε) :
    reelPositive n ≤ reelLeak H n + H*ε := by
  let W := (reelRows n) ∩ reelSeen H n
  have l : #W ≤ H := by
    have d : W ⊆ reelSeen H n := inter_subset_right
    exact (card_le_card d).trans (card_image_le.trans
      ((card_filter_le _ _).trans_eq (card_range H)))
  have g : ∀ z ∈ W, max 0 (reelDelta n z) ≤ ε := by
    intro z m
    obtain ⟨k,v⟩ := mem_inter.mp m
    obtain ⟨x,h,rfl⟩ := mem_image.mp v
    obtain ⟨t,o⟩ := mem_filter.mp h
    have q := a x (mem_range.mp t) o
    rwa [reelAt,ite_eq_right (mem_erase.mp k).1] at q
  have u := sum_le_sum g
  rw [sum_const,nsmul_eq_mul] at u
  refine le_trans ?_ (add_le_add_right
    (u.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) e)) (reelLeak H n))
  unfold reelPositive reelLeak W
  have b : reelRows n \ reelSeen H n = reelRows n \ (reelRows n ∩ reelSeen H n) := by
    refine Finset.ext fun z => ?_
    exact ⟨fun h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1,
      fun m => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp m).2⟩,
      fun h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1,
      fun m => (Finset.mem_sdiff.mp h).2
        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1,m⟩)⟩⟩
  rw [b,sum_sdiff inter_subset_left]

end CollatzConjecture.Ceiling.OddEndpointLocalization

namespace CollatzConjecture.Ceiling.OddEndpointLocalization
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddTableSquare MovingOddLevels OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer
open RayAccounting (oddStem)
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
def ReelCheck :=
  ∀ (H : ℕ) (δ : ℝ), 0 < δ → ∀ N, ∃ n ≥ N, ∀ x < H, Odd x → reelAt x n ≤ δ

lemma reel_price (H : ℕ) (e : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ε/3 + H*δ < ε := by
  refine ⟨ε/3/(H+1),by positivity,?_⟩
  have a : (H:ℝ) * (ε/3/(H+1)) ≤ ε/3 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem reel_check : ReelCheck ↔ ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  constructor
  · intro h
    apply reel_test.mp
    intro ε e N
    obtain ⟨H,v⟩ := reel_local (div_pos e (by norm_num : (0:ℝ)<3))
    obtain ⟨D,w⟩ := eventually_atTop.1 v
    obtain ⟨δ,p,u⟩ := reel_price H e
    obtain ⟨n,k,t⟩ := h H δ p (max D N)
    refine ⟨n,(le_max_right D N).trans k,(reel_sum p.le t).trans_lt ?_⟩
    exact (add_le_add_left (w n ((le_max_left D N).trans k)) _).trans_lt u
  intro h H δ e N
  obtain ⟨n,v,t⟩ := ((eventually_ge_atTop N).and (reel_total h e)).exists
  exact ⟨n,v,fun x _ o => (reel_point o n).trans t⟩

theorem reel_trace :
    (∀ x, Odd x → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, reelAt x n ≤ δ) ↔
    ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  constructor
  · intro h
    apply reel_check.mp
    intro H δ e N
    have q : ∀ᶠ n in atTop, ∀ x ∈ (range H).filter Odd, reelAt x n ≤ δ :=
      (Finset.eventually_all _).mpr fun x m => h x (mem_filter.mp m).2 δ e
    obtain ⟨n,v,t⟩ := ((eventually_ge_atTop N).and q).exists
    exact ⟨n,v,fun x a o => t x (mem_filter.mpr ⟨mem_range.mpr a,o⟩)⟩
  intro h x o δ e
  filter_upwards [reel_total h e] with n a
  exact (reel_point o n).trans a

end CollatzConjecture.Ceiling.OddEndpointLocalization

namespace CollatzConjecture.Ceiling.OddEndpointLocalization
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier OddTableSquare MovingOddLevels OddGenerationRows MedianGenerationBalance OddThresholdGain OddEndpointTest OddBoundaryTransfer
open RayAccounting (oddStem)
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
theorem reel_force (h : ¬ ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1) :
    ∃ (H : ℕ) (δ : ℝ), 0 < δ ∧ ∃ N, ∀ n ≥ N, ∃ x < H, Odd x ∧ δ < reelAt x n := by
  have a : ¬ ReelCheck := mt reel_check.mp h
  unfold ReelCheck at a
  push Not at a
  exact a

theorem reel_thin (L : ℕ → ℕ) (v : Tendsto L atTop atTop) :
    (∀ δ : ℝ, 0 < δ → ∀ N, ∃ n ≥ N, ∀ x < L n, Odd x → reelAt x n ≤ δ) ↔
      ∀ x : ℕ, 0 < x → ∃ j, collatzStep^[j] x = 1 := by
  constructor
  · intro h
    apply reel_check.mp
    intro H δ e N
    obtain ⟨k,w⟩ := eventually_atTop.1 (v.eventually (eventually_ge_atTop H))
    obtain ⟨n,a,t⟩ := h δ e (max N k)
    have b := w n ((le_max_right N k).trans a)
    exact ⟨n,(le_max_left N k).trans a,fun x c => t x (c.trans_le b)⟩
  intro h δ e N
  obtain ⟨n,a,t⟩ := ((eventually_ge_atTop N).and (reel_total h e)).exists
  exact ⟨n,a,fun x _ o => (reel_point o n).trans t⟩

theorem reel_vanish (L : ℕ → ℕ) (v : Tendsto L atTop atTop) :
    Tendsto (fun n => reelLeak (L n) n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a l => ?_,fun b u => ?_⟩
  · exact Eventually.of_forall fun _ => lt_of_lt_of_le l
      (sum_nonneg fun _ _ => le_max_left _ _)
  obtain ⟨H,d⟩ := reel_local (half_pos u)
  filter_upwards [d,v.eventually (eventually_ge_atTop H)] with n r t
  refine lt_of_le_of_lt ?_ (r.trans_lt (half_lt_self u))
  refine sum_le_sum_of_subset_of_nonneg (fun z m => ?_) (fun _ _ _ => le_max_left _ _)
  obtain ⟨g,f⟩ := Finset.mem_sdiff.mp m
  refine Finset.mem_sdiff.mpr ⟨g,fun h => f ?_⟩
  exact Finset.image_mono _ (filter_subset_filter _ (range_mono t)) h

end CollatzConjecture.Ceiling.OddEndpointLocalization
