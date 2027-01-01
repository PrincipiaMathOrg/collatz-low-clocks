import Collatz.Community.Ledger.FirstEntranceSquare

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
# Any visit before a floor. A uniform cost and a clock from every date

For the limitation about record estimates in Anton Shakov n-a9bd8a5d1a.
This uses Eric Hou's observation on the width of equal-time preimages
(n-470c81cb72), the project trit estimates and FirstEntranceSquare.

Use T = shortcut. Take 1 <= n and 175*n <= h. All estimates are in
the original N, with arbitrary positive inputs through N.

* clear_frequency, ClearPath.any_date. Except on O(N/2^(5*n))
  inputs, the following holds for ALL dates s and ALL R >= h.
  If T^s x < 2^L and the path has not previously gone strictly
  below 2^R, it does so within

    150*(L-R) + 175*(n + floor(log2(1 + floor((L-h)/175))))

  further shortcuts, including the current position. Differences
  in this display are truncated at zero. The initial date s need
  not be a date of a record. For a single shell we also give a
  sharper time bound. No price for the number of dates tested.

* arbitrary_visit. If A is ANY finite target set, the fraction
  visiting at least one of its members before first crossing
  below H=2^h is

    O( (n+1)^2 * 2^(2*n) * |A|/H + 2^(-5*n) ).

  This has no clock cut and no upper restriction on the targets.
  Count each original x once. An input may have passed below its
  target any number of times, but it must have stayed at least H.

The main step is to cut at the first descent into the dyadic shell
of the running minimum. This is a true first entrance. Its age at
the chosen visit is bounded except for the common exceptional set.
From that entrance up to the visit the entire prefix stays above
the shell floor. For starts in [M,2M) staying at least M, each
value at a fixed age t has at most 12*t+1 preimages by a width
bound using that floor. Apply the first-entrance estimate to these
sets of origins, then sum the geometric shell costs.

This counts original inputs with at least one marked visit. A
bound for all occurrences, or an arithmetic saving after passing
below every large floor, would require further work. Both open
Collatz steps and the signed estimate are unchanged.
-/

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

/-!
## A time bound from every point before the first crossing

Allow a different number of extra bits on each shell. The allowance
grows logarithmically in the number of bits above the requested floor.
-/

def bandExtra (h j : ℕ) := Nat.log 2 (1+(j-h)/175)

def bandBits (h n j : ℕ) := 175*(n+bandExtra h j)

lemma bandExtra_le (h j : ℕ) : bandExtra h j ≤ (j-h)/175 := by
  have v := Nat.log_lt_self 2 (show 1+(j-h)/175 ≠ 0 by omega)
  unfold bandExtra
  omega

lemma bandBits_le (b : 175*n ≤ h) (e : h ≤ j) :
    bandBits h n j ≤ j := by
  have := bandExtra_le h j
  unfold bandBits
  omega

lemma bandBits_mono (h n : ℕ) (e : i ≤ j) :
    bandBits h n i ≤ bandBits h n j := by
  unfold bandBits bandExtra
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.log_mono_right
    (by omega : 1+(i-h)/175 ≤ 1+(j-h)/175)) _)

def bandSteps (h n j : ℕ) := bandBits h n j / 150

def stalls (h n j : ℕ) := (Ico (2^j) (2^(j+1))).filter fun x =>
  93*bandSteps h n j < shortcutOddCount (150*bandSteps h n j) x

lemma stalls_card (b : 175*n ≤ h) (e : h ≤ j) :
    ((stalls h n j).card:ℝ) * 2^(6*bandSteps h n j) ≤ 2^(j+1) := by
  let m := bandSteps h n j
  have l := bandBits_le b e
  have f : 150*m ≤ j := by unfold m bandSteps;omega
  let a := 2^(j+1-150*m)
  have d : (2:ℕ)^(150*m)*a = 2^(j+1) := by
    unfold a
    rw [← pow_add,show 150*m+(j+1-150*m)=j+1 by omega]
  have u : stalls h n j ⊆ range (2^(150*m)*a) := by
    rw [d]
    exact fun _ t => mem_range.mpr (mem_Ico.mp (mem_filter.mp t).1).2
  exact (rare_150 u (fun _ t => (mem_filter.mp t).2)).trans_eq (by exact_mod_cast d)

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

def MarkedStall (h n j : ℕ) :=
  HalfAbove (2^(j+1)) (SelectedBelow (2^(j+1)) (stalls h n j))

lemma stall_price (b : 175*n ≤ h) (e : h ≤ j) :
    targetPrice (2^(j+1)) (n+bandExtra h j)
        (SelectedBelow (2^(j+1)) (stalls h n j)) ≤ 33 := by
  let u := n+bandExtra h j
  have v := targetPrice_count u (show 0 < (2:ℕ)^(j+1) by positivity) (stalls h n j)
  have f : 7*u ≤ 6*bandSteps h n j + 5 := by
    unfold u bandSteps bandBits
    omega
  have a : ((stalls h n j).card:ℝ) * 2^(7*u) ≤ 2^(j+1)*32 := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) f)
      (by positivity)) ?_
    rw [pow_add,← mul_assoc,show (2:ℝ)^5=32 by norm_num]
    exact mul_le_mul_of_nonneg_right (stalls_card b e) (by norm_num)
  push_cast at v
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(j+1) by positivity)
  change targetPrice (2^(j+1)) u _ * _ ≤ _
  linarith only [v,a]

def StallCost (B : ℝ) :=
  ∀ h n j : ℕ, 1 ≤ n → 175*n ≤ h → h ≤ j → ∀ N,
    ((population (MarkedStall h n j) N).card:ℝ)*2^(5*(n+bandExtra h j)) ≤ B*N

theorem stall_cost : ∃ B, 0 < B ∧ StallCost B := by
  obtain ⟨B,p,c⟩ := local_sample
  refine ⟨B*33,by positivity,fun h n j r b e N => ?_⟩
  have a := bandBits_le b e
  unfold bandBits at a
  refine (c (j+1) (2^(j+1)) (n+bandExtra h j) (by omega) (by omega) _
    ⟨Nat.pow_le_pow_right (by decide) (by omega),le_rfl,selected_rule _ _⟩ N).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (stall_price b e) p.le) (by positivity)

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

noncomputable def stallReserve (h j : ℕ) : ℝ := 122500/((↑(j-h):ℝ)+1)

lemma bandExtra_ctrl (h j : ℕ) :
    (↑(j-h):ℝ)+2 ≤ 350*2^(bandExtra h j) := by
  have v := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (1+(j-h)/175)
  rw [pow_succ] at v
  unfold bandExtra
  exact_mod_cast (show j-h+2 ≤ 350*2^(Nat.log 2 (1+(j-h)/175)) by omega)

lemma stall_pay (e : h ≤ j) :
    1/(2:ℝ)^(5*bandExtra h j) ≤ stallReserve h j - stallReserve h (j+1) := by
  let d : ℝ := ↑(j-h)
  have f : 0 ≤ d := by unfold d;positivity
  have b : d+2 ≤ 350*2^(bandExtra h j) := bandExtra_ctrl h j
  have g : (d+1)*(d+2) ≤ 122500*(2:ℝ)^(5*bandExtra h j) := by
    refine le_trans (mul_le_mul (by linarith : d+1 ≤ 350*2^(bandExtra h j))
      b (by positivity) (by positivity)) ?_
    rw [← sq,mul_pow,← pow_mul,show (350:ℝ)^2=122500 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
  rw [stallReserve,stallReserve,show j+1-h=j-h+1 by omega,Nat.cast_succ]
  change 1/(2:ℝ)^(5*bandExtra h j) ≤ 122500/(d+1)-122500/(d+1+1)
  have r : 122500/(d+1)-122500/(d+1+1) = 122500/((d+1)*(d+2)) := by
    field_simp
    ring
  rw [r,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact g

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

lemma stall_one (p : 0 < B) (a : StallCost B) (r : 1 ≤ n) (b : 175*n ≤ h)
    (l : h ≤ j) (N : ℕ) :
    ((population (MarkedStall h n j) N).card:ℝ)*2^(5*n) ≤
      B*N * (stallReserve h j - stallReserve h (j+1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (stall_pay l) (by positivity))
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity),mul_assoc,← pow_add,← mul_add]
  exact a h n j r b l N

lemma stall_total (p : 0 < B) (a : StallCost B) (r : 1 ≤ n) (b : 175*n ≤ h)
    (l : h ≤ L) (N : ℕ) :
    (∑ j ∈ Ico h L, ((population (MarkedStall h n j) N).card:ℝ))*2^(5*n) ≤
      122500*B*N := by
  have v : (∑ j ∈ Ico h L, ((population (MarkedStall h n j) N).card:ℝ))*2^(5*n) ≤
      B*N * ∑ j ∈ Ico h L, (stallReserve h j - stallReserve h (j+1)) := by
    rw [mul_sum,sum_mul]
    exact sum_le_sum fun j u => stall_one p a r b (mem_Ico.mp u).1 N
  rw [sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub _ l,neg_sub] at v
  have u : 0 ≤ stallReserve h L := by unfold stallReserve;positivity
  have f : stallReserve h h = 122500 := by simp [stallReserve]
  rw [f] at v
  exact v.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ u)
    (by positivity)).trans_eq (by ring))

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

def ClearPath (h n x : ℕ) := ∀ j ≥ h, ¬MarkedStall h n j x

lemma passage_chain (a : DropsBelow K t x y) (b : DropsBelow H i y z) (p : H ≤ K) :
    DropsBelow H (i+t) x z := by
  refine ⟨by rw [Function.iterate_add_apply,a.1,b.1],b.2.1,fun k e => ?_⟩
  rcases lt_or_ge k t with q|q
  · exact p.trans (a.2.2 _ q)
  have f := b.2.2 (k-t) (by omega)
  rwa [← a.1,← Function.iterate_add_apply,Nat.sub_add_cancel q] at f

lemma passage_shell (a : DropsBelow (2^L) t x y) (q : 2^j ≤ y) :
    DropsBelow (2^(j+1)) t x y ∨ 2^(j+1) ≤ y := by
  rcases lt_or_ge y (2^(j+1)) with v|v
  · have l : j < L := lt_of_not_ge (fun e => a.2.1.not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 2) e).trans q))
    exact Or.inl ⟨a.1,v,fun i r => (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.succ_le_of_lt l)).trans (a.2.2 i r)⟩
  exact Or.inr v

lemma ClearPath.jump (g : ClearPath h n x) (l : h ≤ j)
    (a : DropsBelow (2^L) t x y) (q : 2^j ≤ y) (r : y < 2^(j+1)) :
    shortcutOddCount (150*bandSteps h n j) y ≤ 93*bandSteps h n j := by
  by_contra! p
  have b := (passage_shell a q).resolve_right r.not_ge
  have w : y ∈ stalls h n j := mem_filter.mpr ⟨mem_Ico.mpr ⟨q,r⟩,p⟩
  have v : 2^(j+1) ≤ 2*x := by
    have := PassageCount.RecordAt.start (PassageCount.DropsBelow.record b)
    rw [pow_succ]
    omega
  exact g j l ⟨v,(UniformPassagePower.DropsBelow.carries b le_rfl (selected_rule _ _)).mp ((selected_immediate r).mpr w)⟩

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

lemma in_pop : x ∈ population P N ↔ x ∈ Icc 1 N ∧ P x := mem_filter

lemma stall_cover (h n N : ℕ) :
    population (fun x => ¬ClearPath h n x) N ⊆
      (Ico h (N+h)).biUnion fun j => population (MarkedStall h n j) N := by
  intro x r
  obtain ⟨l,p⟩ := in_pop.mp r
  change ¬ClearPath h n x at p
  unfold ClearPath at p
  push Not at p
  obtain ⟨j,b,v⟩ := p
  have z : j < N := by
    have := (mem_Icc.mp l).2
    have a := v.1
    rw [pow_succ] at a
    have : j < 2^j := Nat.lt_two_pow_self
    omega
  exact mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨b,by omega⟩,mem_filter.mpr ⟨l,v⟩⟩

theorem clear_frequency :
    ∃ B : ℝ, 0 < B ∧ ∀ h n N : ℕ, 1 ≤ n → 175*n ≤ h →
      ((population (fun x => ¬ClearPath h n x) N).card:ℝ)*2^(5*n) ≤ B*N := by
  obtain ⟨B,p,a⟩ := stall_cost
  refine ⟨122500*B,by positivity,fun h n N r b => ?_⟩
  have w := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (stall_cover h n N)).trans card_biUnion_le)
  rw [Nat.cast_sum] at w
  exact (mul_le_mul_of_nonneg_right w (by positivity)).trans (stall_total p a r b (by omega) N)

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

/-- The extra cost is paid only once, on the last descent. -/
theorem ClearPath.cross (g : ClearPath h n x) (p : 1 ≤ n) (b : 175*n ≤ h)
    (u : h ≤ R) (a : DropsBelow (2^L) t x y) :
    ∃ i ≤ 150*(L-R) + bandBits h n L, T^[i] y < 2^R := by
  induction L using Nat.strong_induction_on generalizing t y with
  | ind L ih =>
    rcases lt_or_ge y (2^R) with e|e
    · exact ⟨0,Nat.zero_le _,e⟩
    let j := Nat.log 2 y
    have d : 0 < y := lt_of_lt_of_le (by positivity) e
    have f : 2^j ≤ y := Nat.pow_log_le_self _ d.ne'
    have v : y < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
    have l : R ≤ j := Nat.le_log_of_pow_le (by decide) e
    have w : j < L := lt_of_not_ge (fun r => a.2.1.not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 2) r).trans f))
    let m := bandSteps h n j
    have r : 1 ≤ m := by unfold m bandSteps bandBits;omega
    have z : 150*m ≤ bandBits h n j := Nat.mul_div_le _ _
    have o := bandBits_mono h n w.le
    rcases le_total (j+1) (R+m) with k|k
    · obtain ⟨i,q,c⟩ := good_crossing v k (by omega) (g.jump (by omega) a f v)
      exact ⟨i,by omega,c⟩
    let J := j+1-m
    have c : R ≤ J := by unfold J;omega
    have s : J ≤ j := by unfold J;omega
    have e' : 2^J ≤ y := (Nat.pow_le_pow_right (by decide) s).trans f
    obtain ⟨i,q,z',a',_⟩ := drops_first e'
      (good_crossing v (show j+1 ≤ J+m by unfold J;omega) (by omega) (g.jump (by omega) a f v))
    obtain ⟨i',q',z''⟩ := ih J (by omega)
      (passage_chain a a' (Nat.pow_le_pow_right (by decide) (by omega)))
    have := bandBits_mono h n s
    exact ⟨i'+i,by unfold J at *;omega,by rw [Function.iterate_add_apply,a'.1];exact z''⟩

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

lemma drops_by (u : T^[s] x < H) : ∃ t ≤ s, ∃ y, DropsBelow H t x y := by
  rcases lt_or_ge x H with q|q
  · exact ⟨0,Nat.zero_le _,x,rfl,q,fun _ e => by omega⟩
  obtain ⟨t,b,y,p,_⟩ := drops_first q (D:=s) ⟨s,le_rfl,u⟩
  exact ⟨t,b,y,p⟩

/-- At every date s and at every level R above the selected floor.
The restart need not be a record. All earlier values must still be
above or at the target. -/
theorem ClearPath.any_date (g : ClearPath h n x) (p : 1 ≤ n) (b : 175*n ≤ h)
    (u : h ≤ R) (a : ∀ i < s, 2^R ≤ T^[i] x) (w : T^[s] x < 2^L) :
    ∃ i ≤ 150*(L-R) + bandBits h n L, T^[i] (T^[s] x) < 2^R := by
  obtain ⟨t,q,y,r⟩ := drops_by w
  obtain ⟨i,z,e⟩ := g.cross p b u r
  rw [← r.1,← Function.iterate_add_apply] at e
  have v : s ≤ i+t := Nat.le_of_not_gt fun f => e.not_ge (a _ f)
  exact ⟨i+t-s,by omega,by rwa [← Function.iterate_add_apply,Nat.sub_add_cancel v]⟩

theorem ClearPath.one_level (g : ClearPath h n x) (p : 1 ≤ n) (b : 175*n ≤ h)
    (u : h ≤ j) (a : ∀ i ≤ s, 2^j ≤ T^[i] x) (w : T^[s] x < 2^(j+1)) :
    ∃ i ≤ bandBits h n j, T^[i] (T^[s] x) < 2^j := by
  obtain ⟨t,q,y,r⟩ := drops_by w
  have v := g.jump u r (r.1 ▸ a t q : 2^j ≤ y) r.2.1
  have m : 1 ≤ bandSteps h n j := by unfold bandSteps bandBits;omega
  obtain ⟨i,z,e⟩ := good_crossing r.2.1 (show j+1 ≤ j+bandSteps h n j by omega)
    (by omega) v
  have l : 150*bandSteps h n j ≤ bandBits h n j := Nat.mul_div_le _ _
  rw [← r.1,← Function.iterate_add_apply] at e
  have f : s ≤ i+t := Nat.le_of_not_gt fun k => e.not_ge (a _ k.le)
  exact ⟨i+t-s,by omega,by rwa [← Function.iterate_add_apply,Nat.sub_add_cancel f]⟩

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

/-!
## A preimage estimate at an arbitrary visit above a floor

Only a bound on the prefixes is needed. The endpoint can be
arbitrarily large relative to the starting octave.
-/

def AboveVisit (K t x y : ℕ) := T^[t] x = y ∧ ∀ i ≤ t, K < T^[i] x

lemma AboveVisit.floor (a : AboveVisit K t x y) : K ≤ y :=
  a.1 ▸ (a.2 t le_rfl).le

lemma AboveVisit.prior (a : AboveVisit K t x y) : ∀ i < t, K < T^[i] x :=
  fun i r => a.2 i r.le

lemma AboveVisit.scale (a : AboveVisit K t x y) :
    3^(odds t x)*(x:ℝ) = pathWeight x t * (2^t * (y:ℝ)) := by
  rw [← fee_numerator,a.1]

lemma AboveVisit.large (a : AboveVisit K t x y) (l : 3*t < K) :
    2 < 3*pathWeight x t := by
  have g : 3*(t:ℝ) < K := by exact_mod_cast l
  have r : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  apply lt_of_mul_lt_mul_right _ r.le
  linarith only [path_loss a.prior,g]

lemma AboveVisit.odds_le (f : AboveVisit K t x y) (g : AboveVisit K t z y)
    (u : x ≤ 2*z) (q : 3*t < K) : odds t z ≤ odds t x := by
  by_contra! h
  have v : (3:ℝ)^(odds t x+1) ≤ 3^odds t z := pow_le_pow_right₀ (by norm_num) h
  have e : (x:ℝ) ≤ 2*z := by exact_mod_cast u
  have s : 3 * (3^(odds t x)*(x:ℝ)) ≤ 2 * (3^(odds t z)*(z:ℝ)) := by
    rw [pow_succ] at v
    linarith only [mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 3^(odds t x) by positivity),
      mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) z)]
  rw [f.scale,g.scale,← mul_assoc,← mul_assoc (2:ℝ)] at s
  have p := le_of_mul_le_mul_right s (show (0:ℝ) < 2^t*y from
    mul_pos (by positivity) (by exact_mod_cast (show 0<y from lt_of_lt_of_le (by omega : 0 < K) f.floor)))
  linarith only [p,f.large q,(path_range z t).2]

theorem above_width (f : AboveVisit K t x y) (g : AboveVisit K t z y)
    (a : z ≤ 2*x) (b : x ≤ 2*z) :
    (K:ℝ)*z ≤ K*(x:ℝ) + 3*t*z := by
  rcases le_or_gt K (3*t) with u|u
  · have l : (K:ℝ) ≤ 3*t := by exact_mod_cast u
    exact (mul_le_mul_of_nonneg_right l (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  have p := le_antisymm (f.odds_le g b u) (g.odds_le f a u)
  have e : pathWeight x t*(z:ℝ) = pathWeight z t*(x:ℝ) := by
    apply mul_right_cancel₀ (show (2:ℝ)^t*y ≠ 0 from
      (mul_pos (by positivity) (by exact_mod_cast (show 0<y from lt_of_lt_of_le (by omega : 0 < K) f.floor))).ne')
    rw [mul_right_comm,← f.scale,mul_right_comm (pathWeight z t),← g.scale,p]
    ring
  have l := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) x) (path_range z t).2
  rw [← e] at l
  linarith only [mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) K),
    mul_le_mul_of_nonneg_right (path_loss f.prior) (Nat.cast_nonneg (α:=ℝ) z),
    (by positivity : 0 ≤ (t:ℝ)*z)]

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

lemma visit_count (v : S ⊆ Ico N (2*N)) (l : 0 < K)
    (e : ∀ x ∈ S, AboveVisit K t x y) :
    (S.card:ℝ)*K ≤ K + 6*(t:ℝ)*N := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero,zero_mul];positivity
  let a := S.min' h
  let b := S.max' h
  have m : a ∈ S := min'_mem S h
  have n : b ∈ S := max'_mem S h
  have u := mem_Ico.mp (v m)
  have f := mem_Ico.mp (v n)
  have p : a ≤ b := min'_le S b n
  have w := above_width (e a m) (e b n) (by omega) (by omega)
  have d : S ⊆ Icc a b :=
    fun x r => mem_Icc.mpr ⟨min'_le S x r,le_max' S x r⟩
  have c := card_le_card d
  rw [Nat.card_Icc] at c
  have j : (S.card:ℝ)+a ≤ b+1 := by exact_mod_cast (show S.card+a ≤ b+1 by omega)
  have r : (b:ℝ) ≤ 2*N := by exact_mod_cast f.2.le
  linarith only [mul_le_mul_of_nonneg_right j (Nat.cast_nonneg (α:=ℝ) K),w,
    mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) t)]

noncomputable def visitSources (N t y : ℕ) :=
  (Ico N (2*N)).filter fun x => AboveVisit (N-1) t x y

lemma visit_sources_card (p : 2 ≤ N) (t y : ℕ) :
    (visitSources N t y).card ≤ 12*t+1 := by
  have e := visit_count (S:=visitSources N t y) (N:=N) (filter_subset ..)
    (by omega : 0 < N-1) (t:=t) (y:=y) (fun _ q => (mem_filter.mp q).2)
  have f : (N:ℝ) ≤ 2*(↑(N-1):ℝ) := by exact_mod_cast (show N ≤ 2*(N-1) by omega)
  have a : (0:ℝ) < ↑(N-1) := by exact_mod_cast (show 0<N-1 by omega)
  have g : ((visitSources N t y).card:ℝ) ≤ 12*t+1 := by
    apply le_of_mul_le_mul_right _ a
    linarith only [e,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) t)]
  exact_mod_cast g

noncomputable def shortSources (N L : ℕ) (A : Finset ℕ) :=
  (range (L+1)).biUnion fun t => A.biUnion (visitSources N t)

lemma short_sources_card (p : 2 ≤ N) (L : ℕ) (A : Finset ℕ) :
    (shortSources N L A).card ≤ 12*(L+1)^2*A.card := by
  have f : (shortSources N L A).card ≤ ∑ _t ∈ range (L+1), ∑ _y ∈ A, 12*(L+1) := by
    refine card_biUnion_le.trans (sum_le_sum fun t q =>
      card_biUnion_le.trans (sum_le_sum fun y _ => (visit_sources_card p t y).trans ?_))
    have := mem_range.mp q
    omega
  rw [sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul] at f
  exact f.trans_eq (by ring)

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

/-- At time t, choose the dyadic shell containing the running minimum. -/
lemma shell_minimum (p : ∀ i ≤ t, 2^h ≤ T^[i] x) :
    ∃ j ≥ h, (∀ i ≤ t, 2^j ≤ T^[i] x) ∧ ∃ i ≤ t, T^[i] x < 2^(j+1) := by
  let S := (range (t+1)).image (fun i => T^[i] x)
  have f : S.Nonempty := ⟨x,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  let y := S.min' f
  obtain ⟨i,u,v⟩ := mem_image.mp (min'_mem S f)
  have k : i ≤ t := Nat.le_of_lt_succ (mem_range.mp u)
  have g : 2^h ≤ y := (p i k).trans_eq v
  have b : 0 < y := lt_of_lt_of_le (by positivity) g
  refine ⟨Nat.log 2 y,Nat.le_log_of_pow_le (by decide) g,?_,i,k,?_⟩
  · intro j r
    have e : T^[j] x ∈ S := mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
    exact (Nat.pow_log_le_self _ b.ne').trans (min'_le S _ e)
  rw [v]
  exact Nat.lt_pow_succ_log_self (by decide) _

lemma ClearPath.shell_age (g : ClearPath h n x) (q : 1 ≤ n) (b : 175*n ≤ h)
    (u : h ≤ j) (p : ∀ i ≤ t, 2^j ≤ T^[i] x) (e : s ≤ t)
    (v : T^[s] x < 2^(j+1)) :
    t-s < bandBits h n j := by
  obtain ⟨i,l,a⟩ := g.one_level q b u (fun k r => p k (r.trans e)) v
  rw [← Function.iterate_add_apply] at a
  have f : t < i+s := lt_of_not_ge (fun z => a.not_ge (p _ z))
  omega

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

noncomputable def shortList (h n j : ℕ) (A : Finset ℕ) :=
  shortSources (2^j) (bandBits h n j) A

lemma band_near (h n j : ℕ) :
    bandBits h n j + 1 ≤ 176*(n+1)*2^(bandExtra h j) := by
  let l := bandExtra h j
  change 175*(n+l)+1 ≤ 176*(n+1)*2^l
  have p := Nat.lt_two_pow_self (n:=l)
  exact le_trans (by nlinarith only [Nat.zero_le (n*l)] :
    175*(n+l)+1 ≤ 176*(n+1)*(l+1)) (Nat.mul_le_mul_left _ p)

lemma shortList_budget (l : 175*n ≤ h) (r : 1 ≤ n) (e : h ≤ j) (A : Finset ℕ) :
    (shortList h n j A).card * 2^(7*(n+bandExtra h j)) * 2^h ≤
      371712*(n+1)^2 * A.card * 2^(7*n) * 2^(j+1) := by
  have k : 2 ≤ 2^j := by exact (Nat.le_self_pow (by omega : j ≠ 0) 2)
  have f : 9*bandExtra h j+h ≤ j+1 := by have := bandExtra_le h j;omega
  calc
    _ ≤ 12*(176*(n+1)*2^(bandExtra h j))^2*A.card * 2^(7*(n+bandExtra h j))*2^h := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((short_sources_card k _ _).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (band_near ..) _)))))
    _ = 371712*(n+1)^2*A.card*2^(7*n)*2^(9*bandExtra h j+h) := by
      rw [mul_pow,mul_pow,← pow_mul (2:ℕ),mul_add 7,pow_add _ (7*n),pow_add _ (9*_),
        show 9*bandExtra h j = bandExtra h j*2+7*bandExtra h j by omega,pow_add _ (_*2)]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) f)

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

def BeforeFloor (h : ℕ) (A : Finset ℕ) (x : ℕ) :=
  ∃ t, (∀ i ≤ t, 2^h ≤ T^[i] x) ∧ T^[t] x ∈ A

def ListedAt (h n j : ℕ) (A : Finset ℕ) :=
  HalfAbove (2^(j+1)) (SelectedBelow (2^(j+1)) (shortList h n j A))

theorem ClearPath.locate (g : ClearPath h n x) (q : 1 ≤ n) (b : 175*n ≤ h)
    (u : BeforeFloor h A x) : ∃ j ≥ h, j < x ∧ ListedAt h n j A x := by
  obtain ⟨t,a,r⟩ := u
  obtain ⟨j,l,p,i,e,v⟩ := shell_minimum a
  obtain ⟨s,o,y,c⟩ := drops_by v
  have w : s ≤ t := o.trans e
  have f : 2^j ≤ y := (p s w).trans_eq c.1
  have z : t-s < bandBits h n j := g.shell_age q b l p w (by rw [c.1];exact c.2.1)
  have k : T^[t-s] y = T^[t] x := by rw [← c.1,← Function.iterate_add_apply,Nat.sub_add_cancel w]
  have h₁ : ∀ i ≤ t-s, 2^j-1 < T^[i] y := by
    intro m d
    rw [← c.1,← Function.iterate_add_apply]
    have := p (m+s) (by omega)
    have : 0 < (2:ℕ)^j := by positivity
    omega
  have h₂ : y ∈ shortList h n j A := by
    exact mem_biUnion.mpr ⟨t-s,mem_range.mpr (by omega),mem_biUnion.mpr ⟨T^[t] x,r,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨f,by rw [← pow_succ'];exact c.2.1⟩,k,h₁⟩⟩⟩
  have h₃ : 2^j ≤ x := p 0 (Nat.zero_le _)
  exact ⟨j,l,Nat.lt_two_pow_self.trans_le h₃,by rw [pow_succ];omega,
    (UniformPassagePower.DropsBelow.carries c le_rfl (selected_rule _ _)).mp ((selected_immediate c.2.1).mpr h₂)⟩

lemma before_cover (q : 1 ≤ n) (b : 175*n ≤ h) (A : Finset ℕ) (N : ℕ) :
    population (BeforeFloor h A) N ⊆ population (fun x => ¬ClearPath h n x) N ∪
      (Ico h (N+h)).biUnion fun j => population (ListedAt h n j A) N := by
  intro x r
  obtain ⟨l,u⟩ := in_pop.mp r
  by_cases g : ClearPath h n x
  · obtain ⟨j,a,p,v⟩ := g.locate q b u
    have := (mem_Icc.mp l).2
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨a,by omega⟩,in_pop.mpr ⟨l,v⟩⟩)
  exact mem_union_left _ (in_pop.mpr ⟨l,g⟩)

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

noncomputable def visitPrice (h n : ℕ) (A : Finset ℕ) : ℝ :=
  371712*(n+1:ℝ)^2*A.card*2^(7*n)+2^h

lemma visitPrice_le (r : 1 ≤ n) (b : 175*n ≤ h) (e : h ≤ j) (A : Finset ℕ) :
    targetPrice (2^(j+1)) (n+bandExtra h j)
        (SelectedBelow (2^(j+1)) (shortList h n j A)) * 2^h ≤ visitPrice h n A := by
  have v := targetPrice_count (n+bandExtra h j) (show 0<(2:ℕ)^(j+1) by positivity)
    (shortList h n j A)
  push_cast at v
  have f : ((shortList h n j A).card:ℝ) * 2^(7*(n+bandExtra h j))*2^h ≤
      371712*(n+1:ℝ)^2*A.card*2^(7*n)*2^(j+1) := by
    exact_mod_cast shortList_budget b r e A
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<2^(j+1) by positivity)
  unfold visitPrice
  linarith only [f,mul_le_mul_of_nonneg_right v (show (0:ℝ) ≤ 2^h by positivity)]

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

def ListCost (B : ℝ) :=
  ∀ h n j : ℕ, 1 ≤ n → 175*n ≤ h → h ≤ j → ∀ A N,
    ((population (ListedAt h n j A) N).card:ℝ)*2^(5*(n+bandExtra h j))*2^h ≤
      B*visitPrice h n A*N

theorem list_cost : ∃ B, 0 < B ∧ ListCost B := by
  obtain ⟨B,p,c⟩ := local_sample
  refine ⟨B,p,fun h n j r b e A N => ?_⟩
  have a := bandBits_le b e
  unfold bandBits at a
  have f := c (j+1) (2^(j+1)) (n+bandExtra h j) (by omega) (by omega) _
    ⟨Nat.pow_le_pow_right (by decide) (by omega),le_rfl,selected_rule _ (shortList h n j A)⟩ N
  refine (mul_le_mul_of_nonneg_right f (by positivity)).trans ?_
  rw [mul_right_comm, mul_assoc B _ ((2:ℝ)^h)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (visitPrice_le r b e A) p.le) (by positivity)

lemma list_one (p : 0 < B) (a : ListCost B) (r : 1 ≤ n) (b : 175*n ≤ h)
    (l : h ≤ j) (A : Finset ℕ) (N : ℕ) :
    ((population (ListedAt h n j A) N).card:ℝ)*2^(5*n)*2^h ≤
      B*visitPrice h n A*N * (stallReserve h j - stallReserve h (j+1)) := by
  have u : 0 ≤ visitPrice h n A := by unfold visitPrice;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (stall_pay l) (by positivity))
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity),mul_right_comm _ ((2:ℝ)^h),
    mul_assoc _ ((2:ℝ)^(5*n)), ← pow_add, ← mul_add]
  exact a h n j r b l A N

end CollatzConjecture.Ceiling.AnyDateVisit

namespace CollatzConjecture.Ceiling.AnyDateVisit
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

lemma list_total (p : 0 < B) (a : ListCost B) (r : 1 ≤ n) (b : 175*n ≤ h)
    (l : h ≤ L) (A : Finset ℕ) (N : ℕ) :
    (∑ j ∈ Ico h L, ((population (ListedAt h n j A) N).card:ℝ))*2^(5*n)*2^h ≤
      122500*B*visitPrice h n A*N := by
  have v : (∑ j ∈ Ico h L, ((population (ListedAt h n j A) N).card:ℝ))*2^(5*n)*2^h ≤
      B*visitPrice h n A*N * ∑ j ∈ Ico h L, (stallReserve h j - stallReserve h (j+1)) := by
    rw [mul_sum,sum_mul,sum_mul]
    exact sum_le_sum fun j u => list_one p a r b (mem_Ico.mp u).1 A N
  rw [sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub _ l,neg_sub] at v
  have u : 0 ≤ stallReserve h L := by unfold stallReserve;positivity
  have k : 0 ≤ visitPrice h n A := by unfold visitPrice;positivity
  have f : stallReserve h h = 122500 := by simp [stallReserve]
  rw [f] at v
  exact v.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ u)
    (by positivity)).trans_eq (by ring))

/-- The probability of a visit, at any time and at any height, before
the first drop below 2^h. The target set and sample may move together.
This includes the entire path if the lower level is never crossed. -/
theorem arbitrary_visit :
    ∃ B : ℝ, 0 < B ∧ ∀ h n N : ℕ, 1 ≤ n → 175*n ≤ h → ∀ A,
      ((population (BeforeFloor h A) N).card:ℝ)*2^(5*n)*2^h ≤
        B*visitPrice h n A*N := by
  obtain ⟨B,p,a⟩ := list_cost
  obtain ⟨C,c,d⟩ := clear_frequency
  refine ⟨C+122500*B,by positivity,fun h n N r b A => ?_⟩
  have v := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (before_cover r b A N)).trans
      ((card_union_le _ _).trans (Nat.add_le_add (le_refl _) card_biUnion_le)))
  rw [Nat.cast_add,Nat.cast_sum] at v
  have e : (2:ℝ)^h ≤ visitPrice h n A := le_add_of_nonneg_left (by positivity)
  have f := mul_le_mul (d h n N r b) e (by positivity) (by positivity)
  have g := list_total p a r b (show h ≤ N+h by omega) A N
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right v
    (by positivity : 0 ≤ (2:ℝ)^(5*n))) (by positivity)).trans ?_
  linarith only [f,g]

end CollatzConjecture.Ceiling.AnyDateVisit
