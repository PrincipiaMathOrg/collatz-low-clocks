import Collatz.Community.Ledger.FirstArrivalCredit
import Collatz.Community.Ledger.StoppingDateMargin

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
# First arrival credit for the natural densities with an explicit finite price

Combine PositiveStopLaw, StoppingDateMargin and FirstArrivalCredit.
For K>=4 take j>=1, 2K<=R<3^(150j), r>=45300j. Stop the shortcut
on DeltaStop or any integer <=R. Keep the sources making their first
stop at r+1 and landing at y<M. Their weights are TaoDensity.H.
Write w(y) for that finite histogram (lagoonWeight), A for its total,
lambda=log(4/3)/2 and
    E=270*ledgerC/j^5 + 149600/16^j.

* lagoon_explicit. On all y<M the sum of absolute errors relative
  to the exact stop atoms is <=E, independently of M, R, r. Adding
  the low interval shortens the clock. Its extra boundary fee at
  the required date vanishes. The true stop law is zero at 2y<=R.
* lagoon_first. From each y run n ordinary steps. Let G be the total
  w-weight observing 8 by n, and Q(z) the squared w-weight visiting z
  minus the sum of squared w-weights first entering z via each parent.
  No normalization. For any finite S above K, the UNRESTRICTED b obey
    lambda^2 T_K(b) <= 2(lambda-G+E)^2 - sum_{z in S} Q(z)
                           + 2(A+lambda)E.
* lagoon_certificate. One passing finite list and pair of dates
  suffice for the sign at K. lagoon_meet also gives the one-credit
  version with price (A+lambda)E.

No measured date or list length enters the price. No effective
smallness of ledgerC, actual passing witnesses or enlarged certified
range is asserted. Thanks to Eric Hou, Matthew Hart, jtsonis,
Lech Mazur and the common orbit and local visit groups.
-/

namespace CollatzConjecture.Ceiling.ExplicitArrivalMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

/-- The extra stop interval can only shorten the first clock. -/
lemma lagoon_earlier (R x : ℕ) :
    deltaDate (delta_region R) x ≤ deltaDate delta_gate x :=
  delta_first (delta_region R) (Or.inr (delta_hit delta_gate x))

lemma lagoon_fee (p : 1 ≤ j) (l : R < 3^(150*j)) (v : 45300*j ≤ r) (x : ℕ) :
    jettyCost (delta_region R) r x ≤ jettyCost delta_gate r x := by
  have a (i : ℕ) :
      flag (r < deltaDate (delta_region R) i) ≤ flag (r < deltaDate delta_gate i) := by
    by_cases h : r < deltaDate (delta_region R) i
    · rw [flag_yes (h.trans_le (lagoon_earlier R i))]
      exact (flag_bounds _).2
    rw [flag_no h]
    exact (flag_bounds _).1
  unfold jettyCost
  refine add_le_add (mul_le_mul_of_nonneg_right (a x) (abs_nonneg _)) ?_
  by_cases t : x ≤ R
  · have u := jetty_next (t.trans_lt l)
    have b := delta_short (delta_region R) (T x)
    rw [FourthLevelFlux.flag_no (by omega : ¬ r < deltaDate (delta_region R) (T x)),zero_mul]
    exact mul_nonneg (flag_bounds _).1 (delta_positive ..)
  have e : deltaMark (DeltaRegion R) x = deltaMark DeltaStop x := by
    simp only [deltaMark,DeltaRegion,t,false_or]
  rw [e]
  exact mul_le_mul_of_nonneg_right (a (T x)) (delta_positive ..)

/-- The explicit price at scale j works simultaneously for the full
    range of enlarged stop sets below 3^(150j). -/
theorem lagoon_price (u : 1 ≤ j) (l : R < 3^(150*j)) (v : 45300*j ≤ r) :
    jettyError (delta_region R) r ≤ jettyPrice ledgerC j := by
  exact (Summable.tsum_le_tsum (lagoon_fee u l v) (jetty_sum (delta_region R) r)
    (jetty_sum delta_gate r)).trans (jetty_explicit u v)

noncomputable def lagoonWeight (R r M y : ℕ) :=
  ∑ x ∈ range (2*(2^r*M)), jettyTerm (delta_region R) r (fun z => flag (z=y)) x

lemma lagoon_nn (R r M y : ℕ) : 0 ≤ lagoonWeight R r M y := by
  refine sum_nonneg fun x _ => mul_nonneg (mul_nonneg (flag_bounds _).1 (flag_bounds _).1) ?_
  exact H_nonneg _

end CollatzConjecture.Ceiling.ExplicitArrivalMargin

namespace CollatzConjecture.Ceiling.ExplicitArrivalMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

lemma lagoon_collect (R r M : ℕ) (f : ℕ → ℝ) :
    (∑ y ∈ range M, f y * lagoonWeight R r M y) =
      ∑ x ∈ range (2*(2^r*M)), jettyTerm (delta_region R) r (deltaHead f M) x := by
  simp only [lagoonWeight,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let y := deltaSite (delta_region R) x
  by_cases a : y < M
  · rw [sum_eq_single_of_mem y (mem_range.mpr a)]
    · change _ * (_ * flag (y=y) * _) = _ * (if y<M then f y else 0) * _
      rw [flag_yes rfl,ite_eq_left a]
      ring
    intro z _ h
    simp only [jettyTerm,flag_no (show deltaSite (delta_region R) x ≠ z from Ne.symm h),
      mul_zero,zero_mul]
  have z (i : ℕ) (s : i ∈ range M) : deltaSite (delta_region R) x ≠ i := by
    change y ≠ i
    have := mem_range.mp s
    omega
  have v : deltaHead f M y = 0 := ite_eq_right a
  change deltaHead f M (deltaSite (delta_region R) x) = 0 at v
  rw [jettyTerm,v,mul_zero,zero_mul]
  exact sum_eq_zero fun i s => by simp only [jettyTerm,flag_no (z i s),mul_zero,zero_mul]

lemma lagoon_dual (R r M : ℕ) (a : ∀ i, |f i| ≤ 1) :
    |(∑ y ∈ range M, f y * deltaAtom (delta_region R) y)-
      (∑ y ∈ range M, f y * lagoonWeight R r M y)| ≤ jettyError (delta_region R) r := by
  rw [delta_finite _ a,lagoon_collect]
  exact jetty_uniform (delta_region R) (delta_head_bound a M)
    (fun _ q => ite_eq_right (not_lt.mpr q)) r

lemma lagoon_variation (R r M : ℕ) :
    (∑ y ∈ range M, |deltaAtom (delta_region R) y-lagoonWeight R r M y|) ≤
      jettyError (delta_region R) r := by
  let d (y : ℕ) := deltaAtom (delta_region R) y-lagoonWeight R r M y
  let f (y : ℕ) := if 0 ≤ d y then (1:ℝ) else -1
  have a (i : ℕ) : |f i| ≤ 1 := by unfold f; split <;> norm_num
  have b (y : ℕ) : |d y| = f y*deltaAtom (delta_region R) y-f y*lagoonWeight R r M y := by
    rw [← mul_sub]
    change |d y| = f y*d y
    unfold f
    split
    · rename_i h
      rw [abs_of_nonneg h,one_mul]
    rename_i h
    rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  change (∑ y ∈ range M, |d y|) ≤ _
  rw [sum_congr rfl (fun y _ => b y),sum_sub_distrib]
  exact (le_abs_self _).trans (lagoon_dual R r M a)

theorem lagoon_explicit (p : 1 ≤ j) (l : R < 3^(150*j)) (v : 45300*j ≤ r) (M : ℕ) :
    (∑ y ∈ range M, |deltaAtom (delta_region R) y-lagoonWeight R r M y|) ≤
      jettyPrice ledgerC j :=
  (lagoon_variation R r M).trans (lagoon_price p l v)

end CollatzConjecture.Ceiling.ExplicitArrivalMargin

namespace CollatzConjecture.Ceiling.ExplicitArrivalMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

lemma lagoon_site (p : deltaDate (delta_region R) x = r+1) :
    R < 2*deltaSite (delta_region R) x := by
  by_contra! h
  have v := lower_clock (T^[r] x) 1
  rw [deltaSite,p,Function.iterate_succ_apply'] at h
  have q : DeltaRegion R (T^[r] x) := Or.inl (v.trans h)
  have := delta_first (delta_region R) q
  omega

lemma lagoon_small (p : 2*y ≤ R) (r M : ℕ) : lagoonWeight R r M y = 0 := by
  refine sum_eq_zero fun x _ => ?_
  by_cases a : deltaDate (delta_region R) x = r+1
  · have t := lagoon_site a
    have e : deltaSite (delta_region R) x ≠ y := by omega
    rw [jettyTerm,flag_no e,mul_zero,zero_mul]
  rw [jettyTerm,FourthLevelFlux.flag_no a,zero_mul,zero_mul]

/-- With all stops through R included, the law has no mass up to R/2.
    A first arrival there would have an earlier stop. -/
theorem lagoon_off (p : 2*y ≤ R) : deltaAtom (delta_region R) y = 0 := by
  have h (r : ℕ) : |deltaAtom (delta_region R) y| ≤ jettyError (delta_region R) r := by
    have u := single_le_sum (f:=fun i => |deltaAtom (delta_region R) i-lagoonWeight R r (y+1) i|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_self y))
    rw [lagoon_small p,sub_zero] at u
    exact u.trans (lagoon_variation R r (y+1))
  have g : |deltaAtom (delta_region R) y| ≤ 0 :=
    ge_of_tendsto' (jetty_series (delta_region R)).tendsto_atTop_zero h
  exact abs_nonpos_iff.mp g

end CollatzConjecture.Ceiling.ExplicitArrivalMargin

namespace CollatzConjecture.Ceiling.ExplicitArrivalMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

/-- Unnormalised finite weighted expectation. -/
noncomputable def lagoonRead (M : ℕ) (w : ℕ → ℝ) (P : ℕ → Prop) :=
  ∑ x ∈ range M, flag (P x) * w x

noncomputable def lagoonPair (M : ℕ) (w : ℕ → ℝ) (g : ℕ → ℕ → ℝ) :=
  ∑ x ∈ range M, ∑ y ∈ range M, g x y * (w x*w y)

lemma lagoon_product (M : ℕ) (w f h : ℕ → ℝ) :
    lagoonPair M w (fun x y => f x*h y) =
      (∑ x ∈ range M, f x*w x)*(∑ y ∈ range M, h y*w y) := by
  rw [lagoonPair,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => mul_mul_mul_comm ..

lemma lagoon_square (M : ℕ) (w : ℕ → ℝ) (P : ℕ → Prop) :
    lagoonPair M w (fun x y => flag (P x)*flag (P y)) = lagoonRead M w P ^ 2 := by
  rw [lagoon_product,sq,lagoonRead]

lemma lagoon_difference (M : ℕ) (w : ℕ → ℝ) (g h : ℕ → ℕ → ℝ) :
    lagoonPair M w (fun x y => g x y-h x y) = lagoonPair M w g-lagoonPair M w h := by
  simp only [lagoonPair,sub_mul,sum_sub_distrib]

lemma lagoon_multiple (M : ℕ) (w : ℕ → ℝ) (C : ℝ) (g : ℕ → ℕ → ℝ) :
    lagoonPair M w (fun x y => C*g x y) = C*lagoonPair M w g := by
  simp only [lagoonPair,mul_sum,mul_assoc]

lemma lagoon_series (M : ℕ) (w : ℕ → ℝ) (S : Finset ℕ) (g : ℕ → ℕ → ℕ → ℝ) :
    lagoonPair M w (fun x y => ∑ z ∈ S, g z x y) = ∑ z ∈ S, lagoonPair M w (g z) := by
  simp only [lagoonPair,sum_mul]
  rw [sum_comm (s:=S)]
  exact sum_congr rfl fun _ _ => sum_comm

lemma lagoon_pos {h : ℕ → ℕ → ℝ} (M : ℕ) (t : ∀ i, 0 ≤ w i) (a : ∀ x y, 0 ≤ h x y) :
    0 ≤ lagoonPair M w h :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (a x y) (mul_nonneg (t x) (t y))

lemma lagoon_order {h : ℕ → ℕ → ℝ} (M : ℕ) (t : ∀ i, 0 ≤ w i) (u : ∀ i ≤ 4, w i=0)
    (a : ∀ x y, 4 < x → 4 < y → g x y ≤ h x y) :
    lagoonPair M w g ≤ lagoonPair M w h := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases b : x ≤ 4
  · simp only [u x b,zero_mul,mul_zero,le_refl]
  by_cases c : y ≤ 4
  · simp only [u y c,mul_zero,le_refl]
  exact mul_le_mul_of_nonneg_right (a x y (lt_of_not_ge b) (lt_of_not_ge c)) (mul_nonneg (t x) (t y))

end CollatzConjecture.Ceiling.ExplicitArrivalMargin

namespace CollatzConjecture.Ceiling.ExplicitArrivalMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

noncomputable def lagoonVisits (M : ℕ) (w : ℕ → ℝ) (z : ℕ) :=
  lagoonRead M w (reachesTarget z)

lemma lagoon_hit (M : ℕ) (w : ℕ → ℝ) (z : ℕ) :
    lagoonPair M w (fun x y => flag (z ∈ Common x y)) = lagoonVisits M w z ^ 2 := by
  have b (x y : ℕ) : flag (z ∈ Common x y) = flag (reachesTarget z x)*flag (reachesTarget z y) := by
    change flag (_ ∧ _) = _
    by_cases h : reachesTarget z x <;> simp [h,flag]
  simp only [b,lagoon_square,lagoonVisits]

lemma lagoon_parent (M : ℕ) (w : ℕ → ℝ) (z : ℕ) :
    lagoonPair M w (fun x y => delta (Common x y) z) = targetBalance (lagoonVisits M w) z := by
  unfold delta
  rw [lagoon_difference,lagoon_hit,lagoon_series M w _ (fun u x y => flag (u ∈ Common x y))]
  simp only [lagoon_hit,targetBalance]

lemma lagoon_neg (M : ℕ) (w : ℕ → ℝ) (g : ℕ → ℕ → ℝ) :
    lagoonPair M w (fun x y => -g x y) = -lagoonPair M w g := by
  simpa only [neg_one_mul] using lagoon_multiple M w (-1) g

lemma lagoon_absolute (M : ℕ) (t : ∀ i, 0 ≤ w i) (z : ℕ) :
    lagoonPair M w (fun x y => |delta (Common x y) z|) = |targetBalance (lagoonVisits M w) z| := by
  rw [← lagoon_parent]
  by_cases p : Cyclic z
  · have h : 0 ≤ lagoonPair M w (fun x y => -delta (Common x y) z) :=
      lagoon_pos M t fun x y => neg_nonneg.mpr (delta_periodic p x y)
    rw [lagoon_neg,neg_nonneg] at h
    simp only [abs_of_nonpos (delta_periodic p _ _),abs_of_nonpos h,lagoon_neg]
  have h := lagoon_pos M t (fun x y => delta_transient p x y)
  simp only [abs_of_nonneg (delta_transient p _ _),abs_of_nonneg h]

lemma lagoon_score (k : 4 ≤ K) (M : ℕ) (t : ∀ i, 0 ≤ w i) :
    lagoonPair M w (fun x y => pearlScore K (Common x y)) =
      targetExcess K (lagoonVisits M w) := by
  have m : 4 ∈ range (K+1) := mem_range.mpr (by omega)
  have f : targetBalance (lagoonVisits M w) 4 = -(lagoonVisits M w 8 ^ 2) := by
    rw [← lagoon_parent,← lagoon_hit,← lagoon_neg]
    simp only [delta_four]
  unfold pearlScore headSum
  rw [lagoon_difference,lagoon_multiple,lagoon_hit,
    lagoon_series M w _ (fun z x y => |delta (Common x y) z|)]
  simp only [lagoon_absolute M t]
  rw [← add_sum_erase _ _ m,f,abs_neg,abs_of_nonneg (sq_nonneg _),targetExcess]
  ring

end CollatzConjecture.Ceiling.ExplicitArrivalMargin

namespace CollatzConjecture.Ceiling.ExplicitArrivalMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

/-- Perturbing one arm costs the total variation times the mass
    on the other arm. No factor for the number of bins. -/
lemma lagoon_loss_point {a b c d f : ℝ} (p : 0 ≤ a) (q : 0 ≤ d)
    (u : 0 ≤ f) (v : f ≤ C) :
    f*(a*b)-f*(c*d) ≤ C*(a * |b-d| + |a-c| * d) := by
  have t := mul_le_mul_of_nonneg_left (le_abs_self (b-d)) p
  have w := mul_le_mul_of_nonneg_right (le_abs_self (a-c)) q
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (show a*b-c*d ≤ a * |b-d| + |a-c| * d by
    linarith only [t,w]) u |>.trans
    (mul_le_mul_of_nonneg_right v (add_nonneg (mul_nonneg p (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) q)))

noncomputable def lagoonTotal (M : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range M, f i

lemma lagoon_plus (M : ℕ) (w : ℕ → ℝ) (g h : ℕ → ℕ → ℝ) :
    lagoonPair M w (fun x y => g x y+h x y) = lagoonPair M w g+lagoonPair M w h := by
  simp only [lagoonPair,add_mul,sum_add_distrib]

lemma lagoon_loss (M : ℕ) (p : ∀ i, 0 ≤ f i) (q : ∀ i, 0 ≤ w i)
    (u : ∀ x y, 0 ≤ g x y) (v : ∀ x y, g x y ≤ C) :
    lagoonPair M f g-lagoonPair M w g ≤
      C*((lagoonTotal M f+lagoonTotal M w)*(∑ i ∈ range M, |f i-w i|)) := by
  let d (i : ℕ) := |f i-w i|
  have e : (∑ x ∈ range M, ∑ y ∈ range M, C*(f x*d y + d x*w y)) =
      C*((lagoonTotal M f+lagoonTotal M w)*(∑ i ∈ range M, d i)) := by
    have row (x : ℕ) :
        (∑ y ∈ range M, C*(f x*d y + d x*w y)) =
         C*(f x*lagoonTotal M d + d x*lagoonTotal M w) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
      rfl
    rw [sum_congr rfl (fun x _ => row x),← mul_sum,sum_add_distrib,← sum_mul,← sum_mul]
    change C*(lagoonTotal M f*lagoonTotal M d + lagoonTotal M d * lagoonTotal M w) =
      C*((lagoonTotal M f+lagoonTotal M w)*lagoonTotal M d)
    rw [add_mul,mul_comm (lagoonTotal M w)]
  rw [← e,lagoonPair,lagoonPair,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_sub_distrib]
  exact sum_le_sum fun y _ => lagoon_loss_point (p x) (q y) (u x y) (v x y)

lemma lagoon_lost (M : ℕ) (P : ℕ → Prop) (w f : ℕ → ℝ) :
    lagoonRead M w P-lagoonRead M f P ≤ ∑ i ∈ range M, |f i-w i| := by
  rw [lagoonRead,lagoonRead,← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub,abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (flag_bounds _).1).trans
    (mul_le_of_le_one_left (abs_nonneg _) (flag_bounds _).2)

end CollatzConjecture.Ceiling.ExplicitArrivalMargin

namespace CollatzConjecture.Ceiling.ExplicitArrivalMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

lemma lagoon_more (h : M ≤ N) (t : ∀ i, 0 ≤ w i) (p : ∀ x y, 0 ≤ g x y) :
    lagoonPair M w g ≤ lagoonPair N w g := by
  refine le_trans (b:=∑ x ∈ range M, ∑ y ∈ range N, g x y*(w x*w y))
    (sum_le_sum fun x _ => ?_) ?_
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun y _ _ =>
      mul_nonneg (p x y) (mul_nonneg (t x) (t y))
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun x _ _ =>
    sum_nonneg fun y _ => mul_nonneg (p x y) (mul_nonneg (t x) (t y))

lemma lagoon_left (h : M ≤ N) (t : ∀ i, 0 ≤ w i) (P : ℕ → Prop) :
    lagoonRead M w P ≤ lagoonRead N w P :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => mul_nonneg (flag_bounds _).1 (t i)

lemma lagoon_part (M : ℕ) (t : ∀ i, 0 ≤ w i) (P : ℕ → Prop) :
    lagoonRead M w P ≤ lagoonTotal M w :=
  sum_le_sum fun i _ => mul_le_of_le_one_left (t i) (flag_bounds _).2

lemma lagoon_residual (M : ℕ) (w : ℕ → ℝ) (P : ℕ → Prop) :
    lagoonPair M w (fun x y => (1-flag (P x))*(1-flag (P y))) =
      (lagoonTotal M w-lagoonRead M w P)^2 := by
  rw [lagoon_product,sq,lagoonTotal,lagoonRead]
  simp only [sub_mul,one_mul,sum_sub_distrib]

lemma lagoon_deterministic (k : 4 ≤ K) (N n : ℕ)
    (t : ∀ i, 0 ≤ w i) (a : ∀ i ≤ 4, w i=0)
    (h : ∀ x y, 4 < x → 4 < y →
      pearlScore K (Common x y) ≤ 2*((1-flag (PearlHit n x))*(1-flag (PearlHit n y))) - g x y) :
    targetExcess K (lagoonVisits N w) ≤
      2*(lagoonTotal N w-lagoonRead N w (PearlHit n))^2-lagoonPair N w g := by
  have v := lagoon_order N t a h
  rw [lagoon_score k N t,lagoon_difference,lagoon_multiple,lagoon_residual] at v
  exact v

end CollatzConjecture.Ceiling.ExplicitArrivalMargin

namespace CollatzConjecture.Ceiling.ExplicitArrivalMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

/-- The measured mass, settled mass and meeting credit with a price E
    for replacing the true law on the whole measured list. -/
noncomputable def lagoonBill (M n : ℕ) (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (C E : ℝ) :=
  2*(scale-lagoonRead M f (PearlHit n)+E)^2 - lagoonPair M f g +
    C*((lagoonTotal M f+scale)*E)

lemma lagoon_perturb (k : 4 ≤ K) (m : M ≤ N) (n : ℕ)
    (t : ∀ i, 0 ≤ w i) (a : ∀ i ≤ 4, w i=0)
    (b : lagoonTotal M w ≤ scale) (b' : lagoonTotal N w ≤ scale) (p : ∀ i, 0 ≤ f i)
    (d : (∑ i ∈ range M, |w i-f i|) ≤ ε)
    (c : 0 ≤ C) (u : ∀ x y, 0 ≤ g x y) (v : ∀ x y, g x y ≤ C)
    (h : ∀ x y, 4 < x → 4 < y →
      pearlScore K (Common x y) ≤ 2*((1-flag (PearlHit n x))*(1-flag (PearlHit n y))) - g x y) :
    targetExcess K (lagoonVisits N w) ≤ lagoonBill M n f g C ε := by
  have e := (lagoon_lost M (PearlHit n) f w).trans d
  have l : lagoonTotal N w-lagoonRead N w (PearlHit n) ≤
      scale-lagoonRead M f (PearlHit n)+ε := by
    linarith only [e,b',lagoon_left m t (PearlHit n)]
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sub_nonneg.mpr (lagoon_part N t (PearlHit n))) l 2) (by norm_num : (0:ℝ) ≤ 2)
  have z : 0 ≤ lagoonTotal M f := sum_nonneg fun i _ => p i
  have r := lagoon_loss M p t u v
  have y : lagoonPair M f g - lagoonPair M w g ≤ C*((lagoonTotal M f+scale)*ε) := by
    refine r.trans (mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add le_rfl b) ?_
      (sum_nonneg fun _ _ => abs_nonneg _) (add_nonneg z scale_pos.le)) c)
    simpa only [abs_sub_comm] using d
  unfold lagoonBill
  linarith only [q,y,lagoon_more m t u,lagoon_deterministic k N n t a h]

end CollatzConjecture.Ceiling.ExplicitArrivalMargin

namespace CollatzConjecture.Ceiling.ExplicitArrivalMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

lemma lagoon_total (R M : ℕ) :
    lagoonTotal M (deltaAtom (delta_region R)) ≤ scale := by
  rw [← delta_point_total (delta_region R)]
  exact (delta_point_sum (delta_region R)).sum_le_tsum (range M)
    (fun i _ => delta_atom_nn _ _)

lemma lagoon_visits (R z : ℕ) :
    Tendsto (fun N => lagoonVisits N (deltaAtom (delta_region R)) z) atTop
      (𝓝 (deltaVisit R z)) := by
  let c := delta_region R
  have v : Summable (fun i => flag (reachesTarget z i)*deltaAtom c i) := by
    refine Summable.of_nonneg_of_le (fun i =>
      mul_nonneg (flag_bounds _).1 (delta_atom_nn c i)) ?_ (delta_point_sum c)
    exact fun i => mul_le_of_le_one_left (delta_atom_nn c i) (flag_bounds _).2
  rw [deltaVisit,delta_discrete _ (delta_flag (reachesTarget z))]
  exact v.hasSum.tendsto_sum_nat

lemma lagoon_limit (p : DensityList f) (h : 2*K ≤ R) (u : 8 ≤ R) :
    Tendsto (fun N => targetExcess K (lagoonVisits N (deltaAtom (delta_region R)))) atTop
      (𝓝 (scale^2 * targetExcess K f)) := by
  rw [← delta_matrix p h u]
  unfold targetExcess targetBalance
  refine Tendsto.sub (tendsto_finsetSum _ fun z _ => ?_) ((lagoon_visits R 8).pow 2)
  exact ((lagoon_visits R z |>.pow 2).sub
    (tendsto_finsetSum _ fun i _ => (lagoon_visits R i).pow 2)).abs

/-- A finite certificate for the natural-density inequality with no
    unspecified onset. The list of starts at the stop has length M. -/
theorem lagoon_bound (p : DensityList f) (k : 4 ≤ K) (h : 2*K ≤ R) (l : R < 3^(150*j))
    (u : 1 ≤ j) (v : 45300*j ≤ r) (M n : ℕ)
    (c : 0 ≤ C) (a : ∀ x y, 0 ≤ g x y) (b : ∀ x y, g x y ≤ C)
    (q : ∀ x y, 4 < x → 4 < y →
      pearlScore K (Common x y) ≤ 2*((1-flag (PearlHit n x))*(1-flag (PearlHit n y))) - g x y) :
    scale^2 * targetExcess K f ≤
      lagoonBill M n (lagoonWeight R r M) g C (jettyPrice ledgerC j) := by
  have z : 8 ≤ R := by omega
  refine le_of_tendsto (lagoon_limit p h z) ?_
  filter_upwards [eventually_ge_atTop M] with N e
  exact lagoon_perturb k e n (delta_atom_nn (delta_region R))
    (fun i m => lagoon_off (by omega)) (lagoon_total R M) (lagoon_total R N)
    (lagoon_nn R r M) (lagoon_explicit u l v M) c a b q

end CollatzConjecture.Ceiling.ExplicitArrivalMargin

namespace CollatzConjecture.Ceiling.ExplicitArrivalMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower PositiveStopLaw StoppingDateMargin CertifiedPrefixBalance ObservedMeetingCredit FirstArrivalCredit
open FourthLevelFlux (ledgerC scale scale_pos lower_clock)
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

noncomputable def lagoonQ (M n : ℕ) (w : ℕ → ℝ) (z : ℕ) :=
  lagoonRead M w (ConchHit n z)^2 -
    ∑ u ∈ parents (2*z) z, lagoonRead M w (ConchVia n z u)^2

lemma lagoon_qsum (M n : ℕ) (w : ℕ → ℝ) (S : Finset ℕ) :
    lagoonPair M w (fun x y => ((S.filter (ConchSeen n x y)).card:ℝ)) =
      ∑ z ∈ S, lagoonQ M n w z := by
  have v (x y : ℕ) : ((S.filter (ConchSeen n x y)).card:ℝ) =
      ∑ z ∈ S, flag (ConchSeen n x y z) := by simp [flag,sum_boole]
  simp only [v]
  rw [lagoon_series M w S (fun z x y => flag (ConchSeen n x y z))]
  refine sum_congr rfl fun z _ => ?_
  simp only [conch_count]
  rw [lagoon_difference,lagoon_square,lagoon_series M w _
    (fun u x y => flag (ConchVia n z u x)*flag (ConchVia n z u y))]
  simp only [lagoonQ,lagoon_square]

theorem lagoon_meet (p : DensityList f) (k : 4 ≤ K) (h : 2*K ≤ R) (l : R < 3^(150*j))
    (u : 1 ≤ j) (v : 45300*j ≤ r) (M n : ℕ) :
    scale^2 * targetExcess K f ≤
      lagoonBill M n (lagoonWeight R r M) (fun x y => flag (CoralMeet K n x y)) 1
        (jettyPrice ledgerC j) :=
  lagoon_bound p k h l u v M n (by norm_num) (fun _ _ => (flag_bounds _).1)
    (fun _ _ => (flag_bounds _).2) (fun _ _ a b => coral_upper a b K n)

/-- Uniform explicit budget for the original unrestricted density
    inequality, using a finite first-arrival histogram. -/
theorem lagoon_first (p : DensityList f) (k : 4 ≤ K) (h : 2*K ≤ R) (l : R < 3^(150*j))
    (u : 1 ≤ j) (v : 45300*j ≤ r) (M n : ℕ) (S : Finset ℕ) (s : ∀ z ∈ S, K < z) :
    let w := lagoonWeight R r M
    let E := jettyPrice ledgerC j
    scale^2 * targetExcess K f ≤
      2*(scale-lagoonRead M w (PearlHit n)+E)^2 - (∑ z ∈ S, lagoonQ M n w z) +
        2*((lagoonTotal M w+scale)*E) := by
  have z := lagoon_bound p k h l u v M n (C:=2) (g:=fun x y =>
    ((S.filter (ConchSeen n x y)).card:ℝ)) (by norm_num) (fun _ _ => by positivity)
    (fun x y => by exact_mod_cast conch_two x y n S) (fun _ _ a b => conch_cost a b n K S s)
  rw [lagoonBill,lagoon_qsum] at z
  exact z

theorem lagoon_certificate (p : DensityList f) (k : 4 ≤ K) (h : 2*K ≤ R)
    (l : R < 3^(150*j)) (u : 1 ≤ j) (v : 45300*j ≤ r) (M n : ℕ)
    (S : Finset ℕ) (s : ∀ z ∈ S, K < z)
    (e : let w := lagoonWeight R r M
         let E := jettyPrice ledgerC j
         2*(scale-lagoonRead M w (PearlHit n)+E)^2 + 2*((lagoonTotal M w+scale)*E) ≤
          ∑ z ∈ S, lagoonQ M n w z) :
    targetExcess K f ≤ 0 := by
  have a := lagoon_first p k h l u v M n S s
  dsimp only at a e
  exact nonpos_of_mul_nonpos_right (by linarith only [a,e] : scale^2*targetExcess K f ≤ 0)
    (pow_pos scale_pos _)

end CollatzConjecture.Ceiling.ExplicitArrivalMargin
