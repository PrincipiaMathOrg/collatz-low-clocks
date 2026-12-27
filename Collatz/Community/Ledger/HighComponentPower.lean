import Collatz.Community.Ledger.TritCollision
import Collatz.Community.Ledger.PassageCount
import Collatz.Community.Ledger.ComponentContrast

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
# A power saving for the mass and contrast deadlines of high components

Combines the checked elementary stage of Eric Hou n-470c81cb72,
the community trit flux and mixing, and Christian Kudeba's
stationary component problem n-43ae3f0bb1. Compare Anton
n-11bdcbd5b3 on minima. No priority claim. All rates here come
from the constants in the imported proofs.

* passage_transfer estimates the limiting density of any label
  respecting shortcut steps at or above 2^h, using two depths.
  A ternary octave at depth L >= h incurs O(L^-5) boundary error.
  Energy charges the square root of the local marked fraction.
  first_entrance_count controls that fraction from the low marks.
* passage_dyadic gives O(2^(-h/70)) density provided at most
  2^(h-14*floor(h/350)) endpoints in [2^(h-1),2^h) are marked.
* high_power applies to ALL components with no positive member
  below 2^h together, including any cycles. high_uniform bounds
  the fraction at every initial sample size by the same order.
* deadline_power gives the corresponding bound for the sum of
  first contrast deadlines weighted by inverse minimum squared.
* local_deadlines is stronger. Let a denote the least positive
  member of an escaping component, X_a its first contrast witness
  from ComponentContrast at a fixed survival floor. Then
       X_a = O(a^(2-1/25) log^2(a)),
       sum over a >= H of X_a/a^2 = O(H^(-1/25) log^3(H)).
  The precise bounds use localCost and localBand. Use the
  trivial population bound once to locate a peak, then charge
  the half octave ending there via the finite entrance count.
  The aggregate version spends harmonic sums over disjoint
  components. This last argument needs no trit power estimate.

The estimate permits individual components of positive density
at any fixed height. Both open steps remain open.
-/

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {C : ℝ}

lemma trit_abs (y : ℕ) :
    |supply y| ≤ changeUp y + fall y + unitGain y := by
  have a : -supply y ≤ fall y := le_max_left ..
  have b : changeAt y ≤ changeUp y := le_max_left ..
  rw [abs_le]
  constructor <;> linarith only [a,b,source_split y,unitGain_nonneg y,
    changeUp_nonneg y,fall_nonneg y]

lemma variation_outside (c : AdjacentBound C) (l : 1 ≤ L) (u : 2*3^L ≤ K+1)
    (r : K+1 ≤ N) :
    ∑ y ∈ Ico (K+1) N, |supply y| ≤ boundaryError C L := by
  have e : N ≤ 3^(L+N) := (show N ≤ L+N by omega).trans
    (Nat.lt_pow_self (by decide : 1 < 3)).le
  have s : Ico (K+1) N ⊆ Ico (3^L) (3^(L+N)) :=
    Ico_subset_Ico (by omega) e
  have a := finite_up c l N
  have d := finite_fall c l N
  have t : 3^L ≤ 3^(L+N) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← sum_range_add_sum_Ico _ t] at a d
  have f := c.1
  have v : 0 ≤ allowance C (L+N) := by unfold allowance;positivity
  refine (sum_le_sum (fun y _ => trit_abs y)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,boundaryError]
  refine add_le_add ?_ (gain_outside r u)
  have q := sum_le_sum_of_subset_of_nonneg (f:=changeUp) s fun y _ _ => changeUp_nonneg y
  have g := sum_le_sum_of_subset_of_nonneg (f:=fall) s fun y _ _ => fall_nonneg y
  linarith only [a,d,v,q,g]

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A label read at the two boundary windows

The endpoint on an exit is evaluated at T x. This distinction
matters for a first landing, which need not be invariant at x.
-/

noncomputable def lowerIn (K : ℕ) (P : ℕ → Prop) :=
  ∑ x ∈ Ico (K+1) (2*(K+1)), if T x ≤ K then flag (P (T x))*TaoDensity.H x else 0

noncomputable def lowerOut (K : ℕ) (P : ℕ → Prop) :=
  ∑ x ∈ range (K+1), if K < T x then flag (P (T x))*TaoDensity.H x else 0

noncomputable def beyondSupply (K : ℕ) (P : ℕ → Prop) :=
  signedBill P - ∑ x ∈ range (K+1), flag (P x)*supply x

variable {P : ℕ → Prop} {d : ℝ}

lemma lowerIn_nonneg (K : ℕ) (P : ℕ → Prop) : 0 ≤ lowerIn K P := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact mul_nonneg (flag_bounds _).1 (H_nonneg _)
  exact le_rfl

lemma lowerOut_nonneg (K : ℕ) (P : ℕ → Prop) : 0 ≤ lowerOut K P := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact mul_nonneg (flag_bounds _).1 (H_nonneg _)
  exact le_rfl

theorem boundary_local (K : ℕ) (P : ℕ → Prop) :
    (∑ x ∈ range (K+1), flag (P x)*supply x) - ∑ x ∈ range (K+1), fluxToll P x =
    lowerIn K P - lowerOut K P := by
  let f := fun x => if x < K+1 then flag (P x) else 0
  have a : ∑ x ∈ range (K+1), flag (P x)*supply x =
      ∑ x ∈ range (K+1), f x*supply x :=
    sum_congr rfl fun x m => by simp only [f,ite_eq_left (mem_range.mp m)]
  rw [a,finite_transport (fun x (r : K+1 ≤ x) => ite_eq_right (not_lt.mpr r)) (le_refl _)]
  rw [← sum_range_add_sum_Ico _ (by omega : K+1 ≤ 2*(K+1)),add_comm,add_sub_assoc,
    sub_eq_add_neg (lowerIn K P)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x m => ?_) ?_
  · have l := (mem_Ico.mp m).1
    rw [ite_eq_right (not_lt.mpr l),sub_zero,ite_mul,zero_mul]
    exact if_congr Nat.lt_succ_iff rfl rfl
  rw [← sum_sub_distrib,lowerOut,← sum_neg_distrib]
  refine sum_congr rfl fun x m => ?_
  have l := mem_range.mp m
  rw [fluxToll]
  rw [ite_eq_left l]
  by_cases t : T x ≤ K
  · rw [ite_eq_left (Nat.lt_succ_of_le t),ite_eq_right (not_lt.mpr t),sub_self,neg_zero]
  rw [ite_eq_right (not_lt.mpr (not_le.mp t)),ite_eq_left (not_le.mp t)]
  ring

theorem boundary_law (r : ∀ x > K, P (T x) ↔ P x)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) :
    scale*d = lowerIn K P - lowerOut K P + beyondSupply K P := by
  have t := eventual_flux r u
  have f : ∑ x ∈ range (K+1), fluxToll P x =
      ∑ x ∈ range (2*(K+1)), fluxToll P x := by
    refine sum_subset (range_mono (by omega)) fun x _ h => ?_
    have a := not_lt.mp (mt mem_range.mpr h)
    rw [fluxToll,r x a,sub_self,zero_mul]
  rw [← f] at t
  rw [← t,← boundary_local,beyondSupply]
  ring

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {C d : ℝ} {P : ℕ → Prop} {S : Finset ℕ}

theorem tail_selection (c : AdjacentBound C) (l : 1 ≤ L) (u : 2*3^L ≤ K+1)
    (P : ℕ → Prop) : |beyondSupply K P| ≤ boundaryError C L := by
  let f := fun y => flag (P y)*supply y
  have t : Summable f := label_summable (fun _ => (flag_bounds _).1)
    (fun _ => (flag_bounds _).2)
  refine le_of_tendsto
    ((t.hasSum.tendsto_sum_nat.sub_const (∑ x ∈ range (K+1), f x)).abs) ?_
  filter_upwards [eventually_ge_atTop (K+1)] with n r
  rw [← sum_range_add_sum_Ico f r,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (f:=fun i => |f i|) (g:=fun i => |supply i|) fun i _ => ?_).trans
      (variation_outside c l u r))
  unfold f
  rw [abs_mul,abs_of_nonneg (flag_bounds _).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (flag_bounds _).2

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k b h : ℕ}

variable {C v d : ℝ}

lemma lowerIn_marks (a : AboveRule (K+1) P) :
    lowerIn K P ≤ ∑ y ∈ upperMarks (K+1) P, TaoDensity.H y := by
  rw [lowerIn,upperMarks,sum_filter]
  refine sum_le_sum fun y p => ?_
  rw [a _ (mem_Ico.mp p).1]
  by_cases b : P y
  · rw [flag_yes b,ite_eq_left b,one_mul]
    split
    · exact le_rfl
    exact H_nonneg _
  rw [flag_no b,ite_eq_right b,zero_mul,ite_self]

lemma marks_domination (a : AboveRule N P)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d))
    (c : AdjacentBound C) (l : 1 ≤ L) (q : 2*3^L ≤ N) :
    scale*d ≤ (∑ y ∈ upperMarks N P, TaoDensity.H y) + boundaryError C L := by
  obtain _|K := N
  · have : 0 < (2:ℕ)*3^L := by positivity
    omega
  rw [boundary_law (K:=K) a u]
  exact add_le_add ((sub_le_self _ (lowerOut_nonneg ..)).trans (lowerIn_marks a))
    ((le_abs_self _).trans (tail_selection c l q P))

theorem octave_energy (v : S ⊆ Ico (3^k) (2*3^k)) :
    ∑ y ∈ S, TaoDensity.H y ≤
      3 * ((3/2:ℝ)*(k+2)) * Real.sqrt (S.card/(3:ℝ)^k) := by
  have a : S ⊆ range (3^(k+1)) := by
    intro x h
    exact mem_range.mpr ((mem_Ico.mp (v h)).2.trans_le (by rw [pow_succ];omega))
  have g : (∑ y ∈ S, TaoDensity.H y) ≤ ∑ y ∈ S, TaoDensity.h (k+1) y / (3:ℝ)^k := by
    refine sum_le_sum fun y p => ?_
    have e : 3^k ≤ y := (mem_Ico.mp (v p)).1
    change TaoDensity.h (Nat.log 3 y+1) y / (y:ℝ) ≤ _
    rw [shell_kk e (mem_range.mp (a p))]
    exact div_le_div_of_nonneg_left (h_nonneg _ _) (by positivity) (by exact_mod_cast e)
  rw [← sum_div] at g
  refine g.trans ?_
  have q := trit_card_scaled le_rfl a
  rw [Nat.cast_succ,add_assoc,one_add_one_eq_two] at q
  rw [mul_assoc]
  have z : ((∑ y ∈ S, TaoDensity.h (k+1) y)/(3:ℝ)^k) =
      3*((∑ y ∈ S, TaoDensity.h (k+1) y)/(3:ℝ)^(k+1)) := by
    rw [pow_succ];field_simp
  rw [z]
  exact mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)))) (by positivity))) (by norm_num)

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k b h : ℕ}

variable {C v d : ℝ}

noncomputable def lowerCost (h : ℕ) (P : ℕ → Prop) :=
  2*((lowerMarks (2^h) P).card:ℝ)/2^h + 310/2^(6*(h/150))

lemma lowerCost_nn (h : ℕ) (P : ℕ → Prop) : 0 ≤ lowerCost h P := by
  unfold lowerCost
  positivity

lemma power_octave (L : ℕ) : 2*3^(L+1) ≤ (2:ℕ)^(2*L+3) := by
  rw [show 2*L+3=1+2*(L+1) by omega,pow_add (2:ℕ),pow_one,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

lemma trit_above (r : h ≤ L) : 2^h ≤ (3:ℕ)^(L+1) :=
  (Nat.pow_le_pow_left (by decide : 2 ≤ 3) h).trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma mark_sqrt (q : 150 ≤ h) (g : h ≤ L) (a : AboveRule (2^h) P) :
    Real.sqrt (((upperMarks (3^(L+1)) P).card:ℝ)/3^(L+1)) ≤
      2300*L*Real.sqrt (lowerCost h P) := by
  have v := upper_marks_count q (trit_above g) (power_octave L) a
  push_cast at v
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (lowerCost_nn h P),
    div_le_iff₀ (by positivity)]
  have l : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have f : 6*(150*(2*(L:ℝ)+3)+1)^2 ≤ (2300*L)^2 := by
    refine le_trans (b:=(3*(150*(2*(L:ℝ)+3)+1))^2) ?_ ?_
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine v.trans ?_
  rw [mul_right_comm _ ((3:ℝ)^(L+1))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f
    (lowerCost_nn h P)) (by positivity)

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k b h : ℕ}

variable {C v d : ℝ}

lemma AboveRule.stronger (a : AboveRule H P) (r : H ≤ N) : AboveRule N P :=
  fun x p => a x (r.trans p)

theorem passage_transfer (q : 150 ≤ h) (g : h ≤ L) (a : AboveRule (2^h) P)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) (c : AdjacentBound C) :
    scale*d ≤ 41400*L^2*Real.sqrt (lowerCost h P) + boundaryError C L := by
  have b : 2*3^L ≤ (3:ℕ)^(L+1) := by rw [pow_succ];omega
  have t := marks_domination (AboveRule.stronger a (trit_above g)) u c (by omega) b
  refine t.trans (add_le_add (le_trans (octave_energy (filter_subset ..)) ?_) le_rfl)
  have f : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have e : (3:ℝ)*(3/2*((↑(L+1:ℕ):ℝ)+2)) ≤ 18*L := by
    rw [Nat.cast_succ];linarith
  refine (mul_le_mul e (mark_sqrt q g a) (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  ring

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k b h : ℕ}

variable {C v d : ℝ}

/-!
## A discrete parameter for trading endpoint cost against depth

If the bottom marks cost at most 2^(-14n) of the threshold,
the rare-site term is of the same order as soon as h >= 350n.
We can then afford trit depth of order 2^n.
-/

def FewMarks (h n : ℕ) (P : ℕ → Prop) :=
  ((lowerMarks (2^h) P).card:ℝ) * 2^(14*n) ≤ 2^h

lemma rare_round (u : 350*n ≤ h) :
    (2:ℝ)^(14*n) ≤ 16*2^(6*(h/150)) := by
  rw [show (16:ℝ) = 2^4 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma few_cost (u : 350*n ≤ h) (g : FewMarks h n P) :
    lowerCost h P * 2^(14*n) ≤ 71^2 := by
  unfold lowerCost
  rw [add_mul]
  have e : 2*((lowerMarks (2^h) P).card:ℝ)/2^h * 2^(14*n) ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left g (by norm_num)
  have f : (310:ℝ)/2^(6*(h/150))*2^(14*n) ≤ 310*16 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [rare_round u]
  linarith only [e,f]

lemma few_sqrt (u : 350*n ≤ h) (g : FewMarks h n P) :
    Real.sqrt (lowerCost h P) * 2^(7*n) ≤ 71 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,Real.sq_sqrt (lowerCost_nn h P),← pow_mul,show 7*n*2=14*n by omega]
  exact few_cost u g

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k b h : ℕ}

variable {C v d : ℝ}

lemma boundary_scale (c : AdjacentBound C) (a : 2^n ≤ L) (b : 5*n ≤ L) :
    boundaryError C L * 2^(5*n) ≤ 2*C+2 := by
  have t := c.1
  have r : 0 < L := lt_of_lt_of_le (by positivity) a
  have e : allowance C L * 2^(5*n) ≤ C := by
    have g : (2:ℝ)^(5*n) ≤ L^5 := by
      rw [mul_comm 5,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast a) _
    rw [allowance,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left g t.le,
      (by positivity : 0 ≤ C*(L:ℝ)^5)]
  have w : (1/3:ℝ)^L*2^(5*n) ≤ 1 := by
    rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) b).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  unfold boundaryError
  linarith only [e,w]

def longDepth (n : ℕ) := 350*2^n

lemma long_ge (n : ℕ) : 350*(n+1) ≤ longDepth n :=
  Nat.mul_le_mul_left _ (Nat.lt_pow_self (by decide : 1 < 2))

lemma long_error (c : AdjacentBound C) (n : ℕ) :
    boundaryError C (longDepth n) * 2^(5*n) ≤ 2*C+2 :=
  boundary_scale c (by unfold longDepth;omega) (by have := long_ge n;omega)

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S B : Finset ℕ} {P : ℕ → Prop} {k b h : ℕ}

variable {C v d : ℝ}

noncomputable def passagePrice (C : ℝ) :=
  41400*350^2*71 + (2*C+2)

lemma passagePrice_pos (c : AdjacentBound C) : 0 < passagePrice C := by
  have t := c.1
  unfold passagePrice
  positivity

theorem passage_power (q : 150 ≤ h) (e : 350*n ≤ h) (f : h ≤ longDepth n)
    (a : AboveRule (2^h) P) (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d))
    (c : AdjacentBound C) (g : FewMarks h n P) :
    scale*d*2^(5*n) ≤ passagePrice C := by
  have r := mul_le_mul_of_nonneg_right (passage_transfer q f a u c)
    (show (0:ℝ) ≤ 2^(5*n) by positivity)
  rw [add_mul] at r
  refine r.trans (add_le_add ?_ (long_error c n))
  have b := mul_le_mul_of_nonneg_left (few_sqrt e g)
    (show (0:ℝ) ≤ 41400*350^2 by norm_num)
  rw [show 7*n=n*2+5*n by omega,pow_add,pow_mul] at b
  unfold longDepth
  push_cast
  linarith only [b]

theorem passage_dyadic (q : 150 ≤ h)
    (a : AboveRule (2^h) P) (u : Tendsto (positiveStartsFraction P) atTop (𝓝 d))
    (c : AdjacentBound C) (g : FewMarks h (h/350) P) :
    scale*d*2^(5*(h/350)) ≤ passagePrice C :=
  passage_power q (by omega) ((show h ≤ 350*(h/350+1) by omega).trans
    (long_ge _)) a u c g

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

/-!
## Simultaneous control of all high components

The high-component event asks whether the whole component avoids
the small positive integers. A shortcut of the start preserves it.
This includes both escaping and periodic components.
-/

def HighComponent (H x : ℕ) :=
  ∀ y, 0 < y → InComponent y x → H ≤ y

lemma high_closed (H : ℕ) : ClosedUnderSteps (HighComponent H) :=
  fun x => ⟨fun a y q e => a y q ((component_closed y x).mpr e),
    fun a y q e => a y q ((component_closed y x).mp e)⟩

lemma high_low (a : HighComponent H x) (q : 0 < x) : H ≤ x :=
  a x q (inComponent_self x)

lemma no_marks (a : ∀ x, 0 < x → P x → 2^h ≤ x) (n : ℕ) : FewMarks h n P := by
  have t : lowerMarks (2^h) P = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x v => ?_
    obtain ⟨f,l,p⟩ := mem_filter.mp v
    have r : 0 < (2:ℕ)^h := by positivity
    exact (mem_range.mp f).not_ge (a x (by omega) p)
  simp only [FewMarks,t,card_empty,Nat.cast_zero,zero_mul]
  positivity

theorem absent_low (q : 150 ≤ h) (p : ClosedUnderSteps P)
    (a : ∀ x, 0 < x → P x → 2^h ≤ x)
    (u : Tendsto (positiveStartsFraction P) atTop (𝓝 D)) (c : AdjacentBound C) :
    scale*D*2^(5*(h/350)) ≤ passagePrice C :=
  passage_dyadic q (fun x _ => (p x).symm) u c (no_marks a _)

theorem high_power (q : 150 ≤ h) (c : AdjacentBound C) :
    ∃ D, Tendsto (positiveStartsFraction (HighComponent (2^h))) atTop (𝓝 D) ∧
      scale*D*2^(5*(h/350)) ≤ passagePrice C := by
  obtain ⟨D,u⟩ := (high_closed (2^h)).density
  exact ⟨D,u,absent_low q (high_closed _) (fun _ x p => high_low p x) u c⟩

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

lemma ray_in_high (p : LeastRay a) (q : H ≤ a) (v : InComponent a x) :
    HighComponent H x := fun _ l e =>
  q.trans (p.2.2 _ l (together_trans v (together_flip e)))

lemma ray_mass_below (w : ∀ a ∈ S, LeastRay a) (u : ∀ a ∈ S, H ≤ a) (N : ℕ) :
    ∑ a ∈ S, positiveStartsFraction (InComponent a) N ≤
      positiveStartsFraction (HighComponent H) N := by
  simp_rw [← population_rate,population,← sum_boole]
  rw [← sum_div,sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  by_cases e : HighComponent H x
  · rw [ite_eq_left e]
    exact at_most_one w x
  rw [ite_eq_right e]
  exact le_of_eq (sum_eq_zero fun a p => ite_eq_right fun r =>
    e (ray_in_high (w a p) (u a p) r))

theorem ray_family_power (q : 150 ≤ h) (c : AdjacentBound C)
    (w : ∀ a ∈ S, LeastRay a) (u : ∀ a ∈ S, 2^h ≤ a) :
    scale * (∑ a ∈ S, componentMass a)*2^(5*(h/350)) ≤ passagePrice C := by
  obtain ⟨D,t,r⟩ := high_power q c
  have v := le_of_tendsto_of_tendsto' (tendsto_finsetSum
    (f:=fun a => positiveStartsFraction (InComponent a)) S (fun a _ => component_mass_limit a))
    t (ray_mass_below w u)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v scale_pos.le)
    (by positivity)).trans r

theorem high_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ h : ℕ, 150 ≤ h → ∀ N : ℕ,
      ((population (HighComponent (2^h)) N).card:ℝ)*2^(5*(h/350)) ≤ B*N := by
  obtain ⟨C,c⟩ := some_bound
  obtain ⟨A,t,g⟩ := maximal_population
  have r := passagePrice_pos c
  have p := scale_pos
  refine ⟨A*passagePrice C/scale,by positivity,fun h q N => ?_⟩
  obtain ⟨D,v,w⟩ := high_power q c
  refine (mul_le_mul_of_nonneg_right (g _ (high_closed _) _ v N) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  linarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ A*N by positivity)]

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

theorem price_power (m : WitnessBound c B) (p : 0 < B) (g : AdjacentBound C)
    (q : 150 ≤ h) (e : ∀ a ∈ S, 2^h ≤ a) :
    scale * (∑ a ∈ S, witnessPrice c a)*2^(5*(h/350)) ≤ B*passagePrice C := by
  have v := ray_family_power q g (S:=S.filter LeastRay) (fun _ r => (mem_filter.mp r).2)
    (fun a r => e a (mem_filter.mp r).1)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (price_sum_le m S) scale_pos.le) (by positivity)).trans ?_
  rw [mul_left_comm scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left v p.le

theorem deadline_power (m : WitnessBound c B) (p : 0 < B) (g : AdjacentBound C)
    (q : 150 ≤ h) :
    scale * (∑' a : ℕ, witnessPrice c (a+2^h))*2^(5*(h/350)) ≤ B*passagePrice C := by
  have s := summable_of_sum_le (price_nonneg c) (price_total m p)
  have f := (summable_nat_add_iff (2^h)).mpr s
  refine le_of_tendsto' ((f.hasSum.tendsto_sum_nat.const_mul scale).mul_const _) fun n => ?_
  have e : ∑ i ∈ range n, witnessPrice c (i+2^h) =
      ∑ a ∈ (range n).image (fun i => i+2^h), witnessPrice c a :=
    (sum_image (by intro i _ j _ z;dsimp at z;omega)).symm
  rw [e]
  apply price_power m p g q
  intro a t
  obtain ⟨i,_,rfl⟩ := mem_image.mp t
  omega

theorem individual_power (m : WitnessBound c B) (p : 0 < B) (g : AdjacentBound C)
    (b : LeastRay a) (q : 150 ≤ h) (e : 2^h ≤ a) :
    scale * (firstContrast c a:ℝ) * 2^(5*(h/350)) ≤ B*passagePrice C*a^2 := by
  have v := price_power m p g q (S:={a}) (by simpa using e)
  rw [sum_singleton,witnessPrice,ite_eq_left b,← mul_div_assoc,div_mul_eq_mul_div] at v
  have z := b.1
  exact (div_le_iff₀ (by positivity)).mp v

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

/-!
## A stronger local deadline for each harmonic profile

The signed contrast uses one finite octave. Use the profile's own
lowest site to eliminate ALL low endpoints in the finite count.
No density hypothesis and no limit interchange are necessary.
-/

lemma harmonic_active (q : HarmonicStationary f) : ClosedUnderSteps (fun n => 0 < f n) := by
  intro n
  rcases Nat.even_or_odd n with e|o
  · have z := Nat.even_iff.mp e
    change 0 < f n ↔ 0 < f (shortcutStep n)
    rw [shortcutStep,ite_eq_left e,← q.1 (n/2),show 2*(n/2)=n by omega]
  have z := o.pos
  have v : 0 < shortcutStep n := by
    have := step_floor n
    change 0 < T n
    omega
  have e := q.2 n o
  have a : (0:ℝ) < n := by exact_mod_cast z
  have b : (0:ℝ) < shortcutStep n := by exact_mod_cast v
  change 0 < f n ↔ 0 < f (shortcutStep n)
  rw [← div_pos_iff_of_pos_right a,e,mul_pos_iff_of_pos_left (by norm_num),
    div_pos_iff_of_pos_right b]

lemma support_blank (g : 2^h ≤ a) (v : ∀ n, 0 < n → n < a → f n = 0) :
    lowerMarks (2^h) (fun n => 0 < f n) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x w => ?_
  obtain ⟨e,l,p⟩ := mem_filter.mp w
  have z : 0 < (2:ℕ)^h := by positivity
  exact p.ne' (v x (by omega) ((mem_range.mp e).trans_le g))

noncomputable def localCost (h L : ℕ) :=
  6*(150*(L:ℝ)+1)^2*(310/2^(6*(h/150)))

lemma local_count (q : HarmonicStationary f) (g : 2^h ≤ a)
    (v : ∀ n, 0 < n → n < a → f n = 0)
    (u : 150 ≤ h) (e : 2^h ≤ N) (l : 2*N ≤ 2^L) :
    ((upperMarks N (fun n => 0 < f n)).card:ℝ) ≤ localCost h L*N := by
  have p := harmonic_active q
  have b : AboveRule (2^h) (fun n => 0 < f n) := fun x _ => (p x).symm
  have r := upper_marks_count u e l b
  rw [support_blank g v,card_empty,Nat.cast_zero,mul_zero,zero_div,zero_add,mul_right_comm] at r
  exact r

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

lemma local_shell (q : HarmonicStationary f) (w : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (g : 2^h ≤ a)
    (v : ∀ n, 0 < n → n < a → f n = 0)
    (u : 150 ≤ h) (e : a ≤ x) (l : 2*x ≤ 2^L) :
    harmonicSum f x ≤ harmonicSum f (x/2) + 2*localCost h L := by
  let N := max (2^h) (x/2+1)
  have z : 0 < (2:ℕ)^h := by positivity
  have b : N ≤ x := by unfold N;omega
  have n : 2^h ≤ N := le_max_left ..
  have t : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  rw [harmonic_half_shell]
  apply add_le_add_right
  calc
    _ ≤ ∑ j ∈ Ioc (x/2) x, if 0 < f j then 2/(x:ℝ) else 0 := by
      refine sum_le_sum fun j r => ?_
      obtain ⟨i,k⟩ := mem_Ioc.mp r
      by_cases p : 0 < f j
      · rw [ite_eq_left p]
        have c : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
        rw [div_le_div_iff₀ c t]
        exact (mul_le_of_le_one_left t.le (w j).2).trans
          (by exact_mod_cast (show x ≤ 2*j by omega))
      rw [ite_eq_right p,le_antisymm (not_lt.mp p) (w j).1,zero_div]
    _ ≤ ∑ _j ∈ upperMarks N (fun y => 0 < f y), 2/(x:ℝ) := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j r
      obtain ⟨i,k⟩ := mem_filter.mp r
      obtain ⟨d,y⟩ := mem_Ioc.mp i
      have m : a ≤ j := le_of_not_gt (fun z => k.ne' (v j (by omega) z))
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by unfold N;omega,by unfold N;omega⟩,k⟩
    _ ≤ 2*localCost h L := by
      have c := (local_count q g v u n (by omega : 2*N ≤ 2^L)).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) (by unfold localCost;positivity))
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ t]
      linarith only [c]

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

/-- Run the old maximum argument once with the trivial population bound.
At the maximizing argument itself we can use the stronger local estimate. -/
theorem local_contrast (q : HarmonicStationary f) (w : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (t : 0 < f a) (g : 2^h ≤ a) (u : 150 ≤ h)
    (v : ∀ n, 0 < n → n < a → f n = 0)
    (cut : 16*(a:ℝ)^2 ≤ f a * 2^L) :
    ∃ X : ℕ, (a ≤ X ∧ f a ≤ 168*a*harmonicResidueContrast f X) ∧
      f a * (X:ℝ) ≤ 16*(a:ℝ)^2*localCost h L := by
  have b : 16 ≤ a :=
    le_trans (by decide : 16 ≤ (2:ℕ)^4) ((Nat.pow_le_pow_right (by decide) (by omega)).trans g)
  have e : a ≤ 2^L := by
    have r := cut.trans (mul_le_of_le_one_left (by positivity) (w a).2)
    have z : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have d : (a:ℝ) ≤ 2^L := by nlinarith only [r,z]
    exact_mod_cast d
  obtain ⟨x,M,i,r,p,y,j,base⟩ := shell_peak b e w t v
  have low : 0 < x := by omega
  have a1 := j (x/2) (by omega)
  have z : ∀ N, ((population (fun _ => True) N).card : ℝ) ≤ 1*N := by
    intro N
    simp [population]
  have k := peak_location w (fun _ _ => trivial) z low p y a1
  have lx : 2*x ≤ 2^L := by
    have d : 2*(x:ℝ) ≤ 2^L := by
      apply le_of_mul_le_mul_left _ t
      linarith only [cut,mul_le_mul_of_nonneg_right base (Nat.cast_nonneg x : (0:ℝ) ≤ x),
        mul_le_mul_of_nonneg_left k (sq_nonneg (a:ℝ))]
    exact_mod_cast d
  have m : M*x ≤ 4*localCost h L := by
    have z := mul_le_mul_of_nonneg_left (half_gap a x) p.le
    linarith only [y,a1,z,local_shell q w g v u i lx]
  have n : ((3*x+1)/2:ℕ) ≤ 2*x := by omega
  refine ⟨(3*x+1)/2,⟨by omega,contrast_at_peak b i q p y a1 (j _ (by omega)) base⟩,?_⟩
  refine (mul_le_mul_of_nonneg_left (show (↑((3*x+1)/2:ℕ):ℝ) ≤ 2*x by exact_mod_cast n) t.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right base (Nat.cast_nonneg x : (0:ℝ) ≤ x),
    mul_le_mul_of_nonneg_left m (sq_nonneg (a:ℝ))]

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

lemma local_cut (w : (64:ℝ) ≤ f a * 2^j) (r : a < 2^(h+1)) :
    16*(a:ℝ)^2 ≤ f a * 2^(2*h+j) := by
  have l : (a:ℝ) ≤ 2^h*2 := by rw [← pow_succ];exact_mod_cast r.le
  have u := pow_le_pow_left₀ (by positivity) l 2
  rw [pow_add,mul_comm 2 h,pow_mul]
  linarith only [u,mul_le_mul_of_nonneg_right w (sq_nonneg ((2:ℝ)^h))]

theorem local_witness (p : LeastRay a) (g : 2^h ≤ a) (r : a < 2^(h+1))
    (u : 150 ≤ h) (e : c ≤ componentProfile a a)
    (t : 0 < c) (l : 64 ≤ c*2^j) :
    AtContrast c a (firstContrast c a) ∧
      c * (firstContrast c a:ℝ) ≤ 16*(a:ℝ)^2*localCost h (2*h+j) := by
  have b (n : ℕ) (f : 0 < n) (q : n < a) : componentProfile a n = 0 := by
    have d : ¬InComponent a n := fun m => q.not_ge (p.2.2 n f m)
    simp [componentProfile,d]
  have z : (64:ℝ) ≤ componentProfile a a*2^j :=
    l.trans (mul_le_mul_of_nonneg_right e (by positivity))
  obtain ⟨X,⟨d,v⟩,m⟩ := local_contrast (harmonicStationary_of_survival (componentProfile_step a))
    (componentProfile_bounds a) (t.trans_le e) g u b (local_cut z r)
  have f : AtContrast c a X := ⟨d,e.trans v⟩
  have k : ∃ X, AtContrast c a X := ⟨_,f⟩
  rw [firstContrast,dite_eq_left k]
  exact ⟨Nat.find_spec k,(mul_le_mul e (Nat.cast_le.mpr (Nat.find_min' k f))
    (by positivity) (t.trans_le e).le).trans m⟩

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

/-- The selected common clock is paid for by harmonic mass in a finite interval.
The bound at the maximum uses only the linear part of the barrier. -/
theorem local_invoice (p : LeastRay a) (e : c ≤ componentProfile a a)
    (t : 0 < c) (cut : 16*(a:ℝ)^2 ≤ c * 2^L) :
    c * witnessPrice c a ≤ 4 * harmonicSum (componentProfile a) (2^L) := by
  let f := componentProfile a
  have b := p.floor
  have w := componentProfile_bounds a
  have q := harmonicStationary_of_survival (componentProfile_step a)
  have v (n : ℕ) (u : 0 < n) (r : n < a) : f n = 0 := by
    have d : ¬InComponent a n := fun m => r.not_ge (p.2.2 n u m)
    simp [f,componentProfile,d]
  have z : a ≤ 2^L := by
    have r := cut.trans (mul_le_of_le_one_left (by positivity) (e.trans (w a).2))
    have y : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have d : (a:ℝ) ≤ 2^L := by nlinarith only [r,y]
    exact_mod_cast d
  obtain ⟨x,M,i,r,l,y,j,base⟩ := shell_peak b z w (t.trans_le e) v
  have low : 0 < x := by omega
  have a1 := j (x/2) (by omega)
  have w1 : ∀ N, ((population (fun _ => True) N).card : ℝ) ≤ 1*N := by
    intro N
    simp [population]
  have k := peak_location w (fun _ _ => trivial) w1 low l y a1
  have lx : 2*x ≤ 2^L := by
    have d : 2*(x:ℝ) ≤ 2^L := by
      apply le_of_mul_le_mul_left _ t
      linarith only [cut,mul_le_mul_of_nonneg_right (e.trans base) (Nat.cast_nonneg x : (0:ℝ) ≤ x),
        mul_le_mul_of_nonneg_left k (sq_nonneg (a:ℝ))]
    exact_mod_cast d
  have X : AtContrast c a ((3*x+1)/2) :=
    ⟨by omega,e.trans (contrast_at_peak b i q l y a1 (j _ (by omega)) base)⟩
  have ex : ∃ X, AtContrast c a X := ⟨_,X⟩
  have u : (↑(Nat.find ex):ℝ) ≤ 2*x := by
    exact_mod_cast (Nat.find_min' ex X).trans (show (3*x+1)/2 ≤ 2*x by omega)
  have m : M*x ≤ harmonicSum (componentProfile a) (2^L) := by
    calc
      _ ≤ M*scaleBarrier a x := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) l.le
      _ = _ := y.symm
      _ ≤ harmonicSum (componentProfile a) (2^L) := by
        exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl r) fun n _ _ =>
          div_nonneg (w n).1 (by positivity)
  have pos := p.1
  rw [witnessPrice,ite_eq_left p,firstContrast,dite_eq_left ex,
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul (e.trans base) u (by positivity) (by positivity),
    mul_le_mul_of_nonneg_right m (sq_nonneg (a:ℝ))]

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

noncomputable def highTerm (h y : ℕ) :=
  if HighComponent (2^h) y then 1/(y:ℝ) else 0

lemma highTerm_nonneg (h y : ℕ) : 0 ≤ highTerm h y := by
  unfold highTerm
  split <;> positivity

lemma high_block (u : 150 ≤ h) (g : 0 < N) (l : 2*N ≤ 2^L)
    (b : 2^h ≤ N ∨ 2*N ≤ 2^h) :
    ∑ y ∈ Ico N (2*N), highTerm h y ≤ localCost h L := by
  rcases b with b|b
  · have a : AboveRule (2^h) (HighComponent (2^h)) := fun x _ => (high_closed _ x).symm
    have r := upper_marks_count u b l a
    have e : lowerMarks (2^h) (HighComponent (2^h)) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x v => ?_
      obtain ⟨f,p,t⟩ := mem_filter.mp v
      have z : 0 < (2:ℕ)^h := by positivity
      exact (mem_range.mp f).not_ge (high_low t (by omega))
    rw [e,card_empty,Nat.cast_zero,mul_zero,zero_div,zero_add,mul_right_comm] at r
    unfold highTerm
    rw [← sum_filter]
    refine (sum_le_sum (g:=fun _ => 1/(N:ℝ)) fun x w => ?_).trans ?_
    · exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (mem_Ico.mp (mem_filter.mp w).1).1)
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact r
  · refine (sum_eq_zero (s:=Ico N (2*N)) (f:=highTerm h) ?_).trans_le (by unfold localCost;positivity)
    intro x w
    obtain ⟨d,k⟩ := mem_Ico.mp w
    exact ite_eq_right fun e => (k.trans_le b).not_ge (high_low e (g.trans_le d))

lemma high_dyadic {k : ℕ} (u : 150 ≤ h) (q : k ≤ L) :
    ∑ y ∈ Ico 1 (2^k), highTerm h y ≤ (k:ℝ)*localCost h L := by
  induction k with
  | zero => simp
  | succ k ih =>
    have p : 0 < (2:ℕ)^k := by positivity
    have b : 2^h ≤ 2^k ∨ 2*2^k ≤ (2:ℕ)^h := by
      rcases le_or_gt h k with v|v
      · exact Or.inl (Nat.pow_le_pow_right (by decide) v)
      right
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) v
    have z := high_block u p (L:=L) (by rw [mul_comm,← pow_succ]; exact Nat.pow_le_pow_right (by decide) q) b
    rw [pow_succ',← sum_Ico_consecutive _ p (by omega),Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (by omega)) z

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

lemma local_invoice_sum (w : ∀ a ∈ S, LeastRay a) (g : ∀ a ∈ S, 2^h ≤ a)
    (u : 150 ≤ h) (e : ∀ a ∈ S, 16*(a:ℝ)^2 ≤ c*2^L)
    (t : 0 < c) (l : ∀ a ∈ S, c ≤ componentProfile a a) :
    c * (∑ a ∈ S, witnessPrice c a) ≤ 4*((L:ℝ)+1)*localCost h (L+1) := by
  rw [mul_sum]
  refine (sum_le_sum (fun a r => local_invoice (w a r) (l a r) t (e a r))).trans ?_
  simp_rw [← mul_sum,harmonicSum]
  rw [sum_comm,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have v := high_dyadic u (le_refl (L+1))
  rw [Nat.cast_succ] at v
  refine le_trans ?_ v
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=Icc 1 (2^L)) ?_
    (fun y _ _ => highTerm_nonneg h y))
  · refine sum_le_sum fun y _ => ?_
    rw [← sum_div]
    by_cases q : HighComponent (2^h) y
    · rw [highTerm,ite_eq_left q]
      refine div_le_div_of_nonneg_right ((sum_le_sum ?_).trans (at_most_one w y)) (by positivity)
      intro a _
      by_cases r : InComponent a y
      · rw [ite_eq_left r]
        exact (componentProfile_bounds a y).2
      simp [componentProfile,r]
    rw [highTerm,ite_eq_right q]
    have b : ∑ a ∈ S, componentProfile a y = 0 := by
      refine sum_eq_zero fun a r => ?_
      have z : ¬InComponent a y := fun m => q (ray_in_high (w a r) (g a r) m)
      simp [componentProfile,z]
    rw [b,zero_div]
  intro y r
  obtain ⟨i,k⟩ := mem_Icc.mp r
  exact mem_Ico.mpr ⟨i,by rw [pow_succ];omega⟩

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

noncomputable def localBand (j m : ℕ) :=
  let L := 2*(150*(m+1))+j
  4*((L:ℝ)+1)*localCost (150*m) (L+1)

lemma localBand_nonneg (j m : ℕ) : 0 ≤ localBand j m := by
  dsimp [localBand,localCost]
  positivity

lemma band_ratio (j m : ℕ) : 8 * localBand j (m+1) ≤ localBand j m := by
  let L (n : ℕ) : ℝ := ↑(2*(150*(n+1))+j : ℕ)+1
  have lp : ∀ n : ℕ, 0 < L n := fun n => by unfold L; positivity
  have a : L (m+1) ≤ 2 * L m := by
    unfold L
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) m]
  have b : 150*L (m+1)+1 ≤ 2*(150*L m+1) := by linarith only [a]
  have l := lp (m+1)
  have w := mul_le_mul a (pow_le_pow_left₀ (by positivity) b 2)
    (sq_nonneg _) (mul_nonneg (by norm_num) (lp m).le)
  dsimp [localBand,localCost]
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 150),Nat.mul_div_cancel_left _ (by decide : 0 < 150)]
  simp only [Nat.cast_succ]
  change 8*(4*L (m+1)*(6*(150*L (m+1)+1)^2*(310/2^(6*(m+1))))) ≤
    4*L m*(6*(150*L m+1)^2*(310/2^(6*m)))
  rw [Nat.mul_succ,pow_add]
  field_simp
  linarith only [w]

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

def ComponentFloor (c : ℝ) :=
  ∀ a : ℕ, LeastRay a → c ≤ componentProfile a a

lemma local_range (p : ComponentFloor c) (l : 64 ≤ c*2^j) (t : 0 < c)
    (u : 1 ≤ m) (g : ∀ a ∈ S, 2^(150*m) ≤ a)
    (b : ∀ a ∈ S, a < 2^(150*(m+1))) :
    c * (∑ a ∈ S, witnessPrice c a) ≤ localBand j m := by
  let L := 2*(150*(m+1))+j
  have v (a : ℕ) (r : a ∈ S) : 16*(a:ℝ)^2 ≤ c*2^L := by
    refine local_cut (f:=fun _ => c) l ?_
    exact (b a r).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← sum_subset (filter_subset LeastRay S) (fun a z y =>
    show witnessPrice c a = 0 from ite_eq_right fun q => y (mem_filter.mpr ⟨z,q⟩))]
  exact local_invoice_sum (fun _ q => (mem_filter.mp q).2) (fun a q => g a (mem_filter.mp q).1)
    (by omega) (fun a q => v a (mem_filter.mp q).1) t (fun a q => p a (mem_filter.mp q).2)

lemma local_ranges (p : ComponentFloor c) (l : 64 ≤ c*2^j) (t : 0 < c)
    (u : 1 ≤ m) (g : ∀ a ∈ S, 2^(150*m) ≤ a)
    (b : ∀ a ∈ S, a < 2^(150*(m+n))) :
    c * (∑ a ∈ S, witnessPrice c a) ≤ 2*localBand j m := by
  induction n generalizing S m with
  | zero =>
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun a r => (b a r).not_ge (g a r)
    rw [e,sum_empty,mul_zero]
    exact mul_nonneg (by norm_num) (localBand_nonneg ..)
  | succ n ih =>
    let A (a : ℕ) := a < 2^(150*(m+1))
    have z := local_range p l t u (S:=S.filter A) (fun a r => g a (mem_filter.mp r).1)
      (fun _ r => (mem_filter.mp r).2)
    have v := ih (m:=m+1) (S:=S.filter (fun a => ¬ A a)) (by omega)
      (fun _ r => le_of_not_gt (mem_filter.mp r).2)
      (fun a r => by rw [show m+1+n=m+n.succ by omega];exact b a (mem_filter.mp r).1)
    rw [← sum_filter_add_sum_filter_not S A,mul_add]
    linarith only [z,v,band_ratio j m,localBand_nonneg j (m+1)]

end CollatzConjecture.Ceiling.HighComponentPower

namespace CollatzConjecture.Ceiling.HighComponentPower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux StationaryShell IntegerTritTrace IntegerEntryTrace TritCollision PassageCount ComponentContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

lemma local_family (p : ComponentFloor c) (l : 64 ≤ c*2^j) (t : 0 < c)
    (u : 150 ≤ h) (g : ∀ a ∈ S, 2^h ≤ a) :
    c * (∑ a ∈ S, witnessPrice c a) ≤ 2*localBand j (h/150) := by
  obtain ⟨n,v⟩ := exists_nat_subset_range S
  refine local_ranges (n:=n) p l t (by omega)
    (fun a r => (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans (g a r)) ?_
  intro a r
  exact ((mem_range.mp (v r)).trans Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem local_series (p : ComponentFloor c) (l : 64 ≤ c*2^j) (t : 0 < c)
    (u : 150 ≤ h) :
    Summable (fun a : ℕ => witnessPrice c (a+2^h)) ∧
      c * (∑' a : ℕ, witnessPrice c (a+2^h)) ≤ 2*localBand j (h/150) := by
  have v (S : Finset ℕ) :
      ∑ a ∈ S, witnessPrice c (a+2^h) ≤ (2*localBand j (h/150))/c := by
    have e : ∑ i ∈ S, witnessPrice c (i+2^h) =
        ∑ a ∈ S.image (fun i => i+2^h), witnessPrice c a :=
      (sum_image (by intro i _ k _ z;dsimp at z;omega)).symm
    rw [e,le_div_iff₀ t,mul_comm]
    refine local_family p l t u ?_
    intro a r
    obtain ⟨i,_,rfl⟩ := mem_image.mp r
    omega
  have s := summable_of_sum_le (f:=fun a : ℕ => witnessPrice c (a+2^h))
    (fun _ => price_nonneg c _) v
  refine ⟨s,?_⟩
  rw [mul_comm,← le_div_iff₀ t]
  exact le_of_tendsto' s.hasSum v

/-- Single and aggregate bounds for the same contrast threshold. -/
theorem local_deadlines :
    ∃ c : ℝ, 0 < c ∧ ∃ j : ℕ, ∀ h : ℕ, 150 ≤ h →
      (∀ a, LeastRay a → 2^h ≤ a → a < 2^(h+1) →
        AtContrast c a (firstContrast c a) ∧
          c * (firstContrast c a:ℝ) ≤ 16*(a:ℝ)^2*localCost h (2*h+j)) ∧
      Summable (fun a : ℕ => witnessPrice c (a+2^h)) ∧
      c * (∑' a : ℕ, witnessPrice c (a+2^h)) ≤ 2*localBand j (h/150) := by
  obtain ⟨c,t,f⟩ := shortcutStationarySurvival_uniform_floor_of_unbounded
  obtain ⟨j,l⟩ := pow_unbounded_of_one_lt (64/c) (by norm_num : (1:ℝ)<2)
  have p : ComponentFloor c := by
    intro a q
    simpa only [componentProfile,ite_eq_left (inComponent_self a)] using f a q.1 q.2.1
  have d : 64 ≤ c*2^j := by rw [mul_comm,← div_le_iff₀ t];exact l.le
  exact ⟨c,t,j,fun h u => ⟨fun a q g r => local_witness q g r u (p a q) t d,
    local_series p d t u⟩⟩

end CollatzConjecture.Ceiling.HighComponentPower
