import Collatz.Community.Ledger.AnyDateVisit
import Collatz.Community.Ledger.ShortcutSparsity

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
# Occupation before a floor, including all repetitions

For the limitation about record methods in Anton Shakov n-a9bd8a5d1a.
Uses the record width of Eric Hou n-470c81cb72, the project trit
bounds, FirstEntranceSquare, AnyDateVisit and ShortcutSparsity.

* occupation_square. In [N,2N) take ALL start/date pairs (x,s)
  with 0 <= s <= t, T^i x >= H = 2^h for every 0 <= i <= s.
  Let W_y count pairs with T^s x = y, where T is the shortcut map.
  If h >= 175 and t+1 <= 2^floor(h/90), then

    H * sum_{y in A} W_y^2 <= C * N^2

  for every finite target set A, with an absolute C. In particular
  one can use all visited targets. Two dates in the square need
  not agree. Returns count again even on a cycle. One can discard
  arbitrary pairs on the left. The scale on the right is still N.

* delay_bound. At the first landing below 2^(j+1), the fraction of
  starts that do not drop below 2^j within the next 20*(j/20+1)
  steps is O((j+1)^5 * 2^(-5*floor(j/140))). This includes inputs
  with no landing. First use the record estimate on starts up to
  the doubled bit length. That deals with every intermediate level.
  Now apply local_sample at the higher cutoff.

For occupation, group dates by the binary order j of the running
minimum. A delayed row is paid for by the last estimate times the
deadline cubed, using visitPairs_peak and visitPairs_mass. At a
short age a after first entrance below 2^(j+1), the fraction of
eligible rows decays geometrically in a by clear_frequency. This
saves in the first-entrance square by first_entrance_quota. Pushing
forward a more steps costs only 12*a+1 by visit_sources_card.
Use a weighted Cauchy inequality to add ages and then again to add
levels. No loss for the number of dates or levels remains.

This does not give a square normalized by the size of a rare
selection, or deal with dates after the first low visit.
-/

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

/-!
## A rare first landing with a long wait to the very next bit

A second application of the entry estimate, one window higher,
strengthens the upper bound when the set is very sparse.
-/

def testSpan (j : ℕ) := 20*(j/20+1)

def delayedSites (j : ℕ) :=
  (Ico (2^j) (2^(j+1))).filter fun y =>
    429*(j/20+1) < 34*(shortcutOddCount (testSpan j) y+14)

lemma testSpan_bounds (j : ℕ) : j+1 ≤ testSpan j ∧ testSpan j ≤ j+20 := by
  unfold testSpan
  omega

lemma delayed_card (j : ℕ) :
    (delayedSites j).card * 2^(j/20) ≤ 1700*2^20*2^j := by
  have v : delayedSites j ⊆ range (2^(20*(j/20+1))) := by
    intro x e
    exact mem_range.mpr ((mem_Ico.mp (mem_filter.mp e).1).2.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have g := rare_twenty v (fun _ e => (mem_filter.mp e).2)
  calc
    _ ≤ 1700*524272^(j/20+1)*2^(j/20) := Nat.mul_le_mul_right _ g
    _ ≤ 1700*((2:ℕ)^19)^(j/20+1)*2^(j/20+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
        (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := by
      rw [← pow_mul,mul_assoc,← pow_add,mul_assoc 1700,← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma fast_half (p : 2^j ≤ y) (q : y < 2^(j+1)) (e : y ∉ delayedSites j) :
    T^[testSpan j] y < 2^j := by
  have f : 34*(shortcutOddCount (testSpan j) y+14) ≤ 429*(j/20+1) :=
    le_of_not_gt fun l => e (mem_filter.mpr ⟨mem_Ico.mpr ⟨p,q⟩,l⟩)
  exact (drops_twenty (q.trans_le (Nat.pow_le_pow_right (by decide) (testSpan_bounds j).1)) f).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

def DelayedLanding (j : ℕ) := SelectedBelow (2^(j+1)) (delayedSites j)

def aboveDelays (h L : ℕ) := (Icc h L).biUnion delayedSites

lemma aboveDelays_mono (h : ℕ) (u : L ≤ M) : aboveDelays h L ⊆ aboveDelays h M :=
  fun _ e => by
    obtain ⟨j,l,a⟩ := mem_biUnion.mp e
    exact mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨(mem_Icc.mp l).1,(mem_Icc.mp l).2.trans u⟩,a⟩

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

lemma detect_delay (e : DelayedLanding h x) (q : x < 2^(L+1)) (l : h ≤ L) :
    ∃ t ≤ 20*(L+1)^2, ∃ y ∈ aboveDelays h L, RecordAt t x y := by
  induction L,l using Nat.le_induction generalizing x with
  | base =>
    have u := (selected_immediate q).mp e
    exact ⟨0,Nat.zero_le _,x,mem_biUnion.mpr ⟨h,mem_Icc.mpr ⟨le_rfl,le_rfl⟩,u⟩,rfl,
      fun i a => by omega⟩
  | succ L l ih =>
    have a : 20*(L+1)^2+testSpan (L+1) ≤ 20*(L+1+1)^2 := by
      have := (testSpan_bounds (L+1)).2
      nlinarith
    rcases lt_or_ge x (2^(L+1)) with c|c
    · obtain ⟨t,p,y,f,r⟩ := ih e c
      exact ⟨t,by omega,y,aboveDelays_mono h (by omega) f,r⟩
    by_cases v : x ∈ delayedSites (L+1)
    · exact ⟨0,Nat.zero_le _,x,mem_biUnion.mpr ⟨L+1,mem_Icc.mpr ⟨by omega,le_rfl⟩,v⟩,
        rfl,fun i z => by omega⟩
    obtain ⟨t,p,y,f,_⟩ := drops_first c (D:=testSpan (L+1)) ⟨_,le_rfl,fast_half c q v⟩
    have d : DelayedLanding h y :=
      (UniformPassagePower.DropsBelow.carries f (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h+1 ≤ L+1))
        (selected_rule _ _)).mpr e
    obtain ⟨s,o,z,g,w⟩ := ih d f.2.1
    exact ⟨s+t,by omega,z,aboveDelays_mono h (by omega) g,PassageCount.DropsBelow.before f w⟩

lemma delayed_fee (j h : ℕ) (g : h ≤ j) :
    targetFee (delayedSites j) * 2^(h/20) ≤ 1700*2^20 := by
  have p : targetFee (delayedSites j) ≤
      ∑ _y ∈ delayedSites j, 1/(2:ℝ)^j := by
    refine sum_le_sum fun y a => one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast (mem_Ico.mp (mem_filter.mp a).1).1
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at p
  refine (mul_le_mul p (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show h/20 ≤ j/20 by omega)) (by positivity) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact_mod_cast delayed_card j

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

lemma aboveDelays_fee (h L : ℕ) (g : h ≤ L) :
    targetFee (aboveDelays h L) * 2^(h/20) ≤ 1700*2^20*(L+1:ℝ) := by
  induction L,g using Nat.le_induction with
  | base =>
    have u : aboveDelays h h = delayedSites h := by simp [aboveDelays]
    rw [u]
    exact (delayed_fee h h le_rfl).trans (le_mul_of_one_le_right (by positivity) (by simp))
  | succ L l ih =>
    have p : aboveDelays h (L+1) ⊆ aboveDelays h L ∪ delayedSites (L+1) := by
      intro y a
      obtain ⟨j,e,b⟩ := mem_biUnion.mp a
      obtain ⟨v,q⟩ := mem_Icc.mp e
      rcases le_or_gt j L with o|o
      · exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨v,o⟩,b⟩)
      rw [show j=L+1 by omega] at b
      exact mem_union_right _ b
    have e := mul_le_mul_of_nonneg_right ((target_smaller p).trans (target_union _ _))
        (show (0:ℝ) ≤ 2^(h/20) by positivity)
    rw [Nat.cast_succ]
    linarith only [e,ih,delayed_fee (L+1) h (by omega)]

lemma delay_positive (e : y ∈ aboveDelays h L) : 0 < y := by
  obtain ⟨j,_,r⟩ := mem_biUnion.mp e
  exact lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^j) (mem_Ico.mp (mem_filter.mp r).1).1

lemma delay_record (s : S ⊆ Ico N (2*N)) (l : h ≤ L) (q : 2*N ≤ 2^(L+1))
    (p : ∀ x ∈ S, DelayedLanding h x) :
    (S.card:ℝ)*2^(h/20) ≤ (6*21^2*(1700*2^20))*((L:ℝ)+1)^5*N := by
  have v := records_charge s (B:=aboveDelays h L) (fun _ r => delay_positive r)
    (fun x r => detect_delay (p _ r) ((mem_Ico.mp (s r)).2.trans_le q) l)
  push_cast at v
  have g : 20*((L:ℝ)+1)^2+1 ≤ 21*(L+1:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) L]
  refine (mul_le_mul_of_nonneg_right v (by positivity)).trans ?_
  rw [mul_assoc _ (targetFee _)]
  refine le_trans (b:=6*(21*(L+1:ℝ)^2)^2*N*(1700*2^20*(L+1:ℝ))) ?_ (by exact le_of_eq (by ring))
  exact mul_le_mul (by gcongr) (aboveDelays_fee _ _ l)
    (mul_nonneg (targetFee_nn _) (by positivity)) (by positivity)

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

noncomputable def delayBill (h : ℕ) : ℝ :=
  (6*21^2*(1700*2^20))*((2*h:ℝ)+1)^5+1

lemma delayBill_pos (h : ℕ) : 0 < delayBill h := by unfold delayBill;positivity

lemma delay_window (s : S ⊆ Ico N (2*N)) (l : N ≤ 2^(2*h))
    (p : ∀ x ∈ S, DelayedLanding h x) :
    (S.card:ℝ)*2^(7*(h/140)) ≤
      (6*21^2*(1700*2^20))*((2*h:ℝ)+1)^5*N := by
  have v := delay_record s (show h ≤ 2*h by omega) (by rw [pow_succ'];omega) p
  push_cast at v
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (show 7*(h/140) ≤ h/20 by omega)) (by positivity)) v

lemma delay_price (h : ℕ) :
    targetPrice (2^(2*h+1)) (h/140) (DelayedLanding h) ≤ delayBill h := by
  let S := lowerMarks (2^(2*h+1)) (DelayedLanding h)
  have f : S ⊆ Ico (2^(2*h)) (2*2^(2*h)) := by
    intro x e
    obtain ⟨l,r,_⟩ := mem_filter.mp e
    have := mem_range.mp l
    rw [pow_succ'] at r this
    exact mem_Ico.mpr ⟨by omega,this⟩
  have v := delay_window f le_rfl (fun _ q => (mem_filter.mp q).2.2)
  push_cast at v
  rw [targetPrice,targetFraction,delayBill]
  refine add_le_add ?_ le_rfl
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  push_cast
  refine v.trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

lemma delay_rule (h : ℕ) : ScaledRule (2*h+1) (2^(2*h+1)) (DelayedLanding h) :=
  ⟨Nat.pow_le_pow_right (by decide) (by omega),le_rfl,fun x u =>
    selected_rule _ _ x ((Nat.pow_le_pow_right (by decide) (by omega : h+1 ≤ 2*h+1)).trans u)⟩

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

/-- Marks first entries below 2^(h+1) whose next drop below
2^h is more than testSpan h steps away. A missing first
entry may be counted as well. This is measured in original
starts, even if the first descent has no prescribed deadline. -/
theorem delay_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ h N : ℕ, 75 ≤ h →
      ∀ S ⊆ Ico N (2*N), (∀ x ∈ S, DelayedLanding h x) →
        (S.card:ℝ)*2^(5*(h/140)) ≤ B*delayBill h*N := by
  obtain ⟨B,p,a⟩ := local_sample
  refine ⟨1+2*B,by positivity,fun h N l S w u => ?_⟩
  have v := delayBill_pos h
  rcases le_total N (2^(2*h)) with d|d
  · have g := delay_window w d u
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (show 5*(h/140) ≤ 7*(h/140) by omega)) (by positivity)) (g.trans ?_)
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_left v.le (by linarith))) (by positivity)
  have f : S ⊆ population (HalfAbove (2^(2*h+1)) (DelayedLanding h)) (2*N) := by
    intro x e
    obtain ⟨r,j⟩ := mem_Ico.mp (w e)
    have : 0 < (2:ℕ)^(2*h) := by positivity
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,j.le⟩,by rw [pow_succ'];omega,u x e⟩
  have g := a (2*h+1) _ (h/140) (by omega) (by omega) _ (delay_rule h) (2*N)
  rw [Nat.cast_mul,Nat.cast_ofNat] at g
  have z := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card f))
      (by positivity)).trans g
  refine z.trans ?_
  have e := mul_le_mul_of_nonneg_left (delay_price h)
      (show (0:ℝ) ≤ 2*B*N by positivity)
  linarith only [e,mul_nonneg v.le (Nat.cast_nonneg (α:=ℝ) N)]

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

noncomputable def tollFactor (b i : ℕ) : ℝ := 1/2^(i/b)

lemma tollFactor_pos (b i : ℕ) : 0 < tollFactor b i := by unfold tollFactor;positivity

noncomputable def tollRest (b i : ℕ) : ℝ :=
  (2*b-(↑(i%b):ℝ))*tollFactor b i

lemma tollRest_nn (u : 0 < b) (i : ℕ) : 0 ≤ tollRest b i := by
  have e := Nat.cast_le (α:=ℝ) |>.mpr (Nat.mod_lt i u).le
  exact mul_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) b]) (tollFactor_pos ..).le

lemma tollRest_next (u : 0 < b) (i : ℕ) :
    tollFactor b i ≤ tollRest b i - tollRest b (i+1) := by
  have k := Nat.mod_add_div i b
  have p := Nat.mod_lt i u
  by_cases a : i%b+1=b
  · have v : i+1=b*(i/b+1) := by rw [mul_add,mul_one];omega
    have d : (i+1)%b=0 := by rw [v,Nat.mul_mod_right]
    have g : (i+1)/b=i/b+1 := by rw [v,Nat.mul_div_cancel_left _ u]
    have l : (↑(i%b):ℝ)+1 = b := by exact_mod_cast a
    unfold tollRest tollFactor
    rw [d,g,pow_succ,Nat.cast_zero]
    field_simp
    linarith
  have e : i+1=i%b+1+b*(i/b) := by omega
  have d : (i+1)%b=i%b+1 := by rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have g : (i+1)/b=i/b := by
    rw [e,Nat.add_mul_div_left _ _ u,Nat.div_eq_of_lt (by omega),zero_add]
  unfold tollRest tollFactor
  rw [d,g,Nat.cast_succ]
  linarith

lemma tollFactor_range (u : 0 < b) (L : ℕ) :
    ∑ i ∈ range L, tollFactor b i ≤ 2*b := by
  have g := sum_le_sum (s:=range L) fun i _ => tollRest_next u i
  rw [sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_range_sub,neg_sub] at g
  exact (g.trans (sub_le_self _ (tollRest_nn u L))).trans_eq
    (by simp [tollRest,tollFactor])

lemma tollFactor_slice (u : 0 < b) (L h : ℕ) :
    ∑ j ∈ Ico h L, tollFactor b (j-h) ≤ 2*b := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact tollFactor_range u _

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

/-- Combine estimates in squared norm using a summable column factor. -/
lemma sum_columns {G : ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (l : 0 ≤ X) (p : 0 ≤ B)
    (u : ∀ i ∈ S, 0 < w i) (e : ∑ i ∈ S, w i ≤ D)
    (a : ∀ i ∈ S, X*(∑ y ∈ A, G i y^2) ≤ B*(w i)^2) :
    X*(∑ y ∈ A, (∑ i ∈ S, G i y)^2) ≤ B*D^2 := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h]
    simp only [sum_empty,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,sum_const_zero,mul_zero]
    positivity
  have v := sum_pos u h
  have f : ∀ y, (∑ i ∈ S, G i y)^2 ≤ (∑ i ∈ S, G i y^2/w i)*(∑ i ∈ S, w i) :=
    fun y => (div_le_iff₀ v).mp (sq_sum_div_le_sum_sq_div S (fun i => G i y) u)
  have z : X * (∑ y ∈ A, ∑ i ∈ S, G i y^2/w i) ≤ B * (∑ i ∈ S, w i) := by
    rw [sum_comm,mul_sum,mul_sum]
    refine sum_le_sum fun i q => ?_
    rw [← sum_div,← mul_div_assoc,div_le_iff₀ (u i q),mul_assoc,← sq]
    exact a _ q
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => f y) l) ?_
  rw [← sum_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right z v.le).trans ?_
  rw [mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.le e _) p

lemma square_pair (A : Finset ℕ) {G W : ℕ → ℝ} (f : ∀ y ∈ A, 0 ≤ F y)
    (u : ∀ y ∈ A, F y ≤ G y + W y) :
    ∑ y ∈ A, F y^2 ≤ 2*(∑ y ∈ A, G y^2)+2*(∑ y ∈ A, W y^2) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y e => (pow_le_pow_left₀ (f y e) (u y e) 2).trans ?_
  nlinarith only [sq_nonneg (G y-W y)]

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

lemma fifth_two (m : ℕ) : (m+1)^5 ≤ 8^5*2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases lt_or_ge m 7 with e|e
    · exact (Nat.pow_le_pow_left (by omega : m+1+1 ≤ 8) 5).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    have v := Nat.pow_le_pow_left (show 8*(m+1+1) ≤ 9*(m+1) by omega) 5
    rw [mul_pow,mul_pow] at v
    rw [pow_succ (2:ℕ) m]
    omega

noncomputable def tollBase : ℝ := (6*21^2*(1700*2^20))*(840^5*8^5)+1

lemma tollBase_pos : 0 < tollBase := by unfold tollBase; positivity

lemma delayBound_fifth (j : ℕ) :
    delayBill j ≤ tollBase*2^(j/420) := by
  have v : (2*(j:ℝ)+1)^5 ≤ (840^5*8^5:ℝ)*2^(j/420) := by
    have e : (2*j+1)^5 ≤ (840*(j/420+1))^5 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow] at e
    exact_mod_cast e.trans ((Nat.mul_le_mul_left _ (fifth_two (j/420))).trans_eq
      (mul_assoc (840^5) (8^5) _).symm)
  unfold delayBill tollBase
  have p := mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 6*21^2*(1700*2^20) by positivity)
  linarith only [p,one_le_pow₀ (n:=j/420) (show (1:ℝ) ≤ 2 by norm_num)]

lemma delayBound_time (a : t+1 ≤ 2^(j/90)) :
    delayBill j*(t+1:ℝ)^3 ≤ 32*tollBase*2^(5*(j/140)) := by
  have p := tollBase_pos
  have w : (t+1:ℝ)^3 ≤ 2^(3*(j/90)) := by
    rw [mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast a) _
  refine (mul_le_mul (delayBound_fifth j) w (by positivity) (by positivity)).trans ?_
  rw [mul_assoc, ← pow_add, mul_comm 32, mul_assoc,show (32:ℝ)=2^5 by norm_num,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) p.le

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

/-!
## First entry and the age at a subsequent visit
-/

noncomputable def cutIndex (j x : ℕ) :=
  if v : ∃ t, T^[t] x < 2^(j+1) then Nat.find v else 0

noncomputable def cutValue (j x : ℕ) := T^[cutIndex j x] x

lemma cut_first (v : ∃ t, T^[t] x < 2^(j+1)) :
    DropsBelow (2^(j+1)) (cutIndex j x) x (cutValue j x) := by
  refine ⟨rfl,?_,?_⟩
  · rw [cutValue,cutIndex,dite_eq_left v]
    exact Nat.find_spec v
  intro i r
  rw [cutIndex,dite_eq_left v] at r
  exact not_lt.mp (Nat.find_min v r)

lemma cut_by (v : T^[s] x < 2^(j+1)) : cutIndex j x ≤ s := by
  rw [cutIndex,dite_eq_left (show ∃ t, T^[t] x < 2^(j+1) from ⟨s,v⟩)]
  exact Nat.find_min' _ v

def AtLevel (j s x : ℕ) :=
  (∀ i ≤ s, 2^j ≤ T^[i] x) ∧ ∃ i ≤ s, T^[i] x < 2^(j+1)

lemma AtLevel.cut (v : AtLevel j s x) :
    DropsBelow (2^(j+1)) (cutIndex j x) x (cutValue j x) := by
  obtain ⟨i,_,e⟩ := v.2
  exact cut_first ⟨i,e⟩

lemma AtLevel.before (v : AtLevel j s x) : cutIndex j x ≤ s := by
  obtain ⟨i,r,e⟩ := v.2
  exact (cut_by e).trans r

lemma AtLevel.origin (v : AtLevel j s x) : 2^j ≤ x := v.1 0 (Nat.zero_le _)

lemma AtLevel.after (v : AtLevel j s x) (q : i ≤ s-cutIndex j x) :
    2^j ≤ T^[i] (cutValue j x) := by
  have := v.before
  rw [cutValue,← Function.iterate_add_apply]
  exact v.1 _ (by omega)

lemma AtLevel.recent (v : AtLevel j s x) (r : ¬DelayedLanding j x) :
    s-cutIndex j x < testSpan j := by
  have e : cutValue j x ∉ delayedSites j := by
    intro w
    exact r ((UniformPassagePower.DropsBelow.carries v.cut le_rfl (selected_rule _ _)).mp
      ((selected_immediate v.cut.2.1).mpr w))
  exact lt_of_not_ge fun f =>
    (fast_half (v.1 _ v.before) v.cut.2.1 e).not_ge (v.after f)

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

/-- Original starts belonging to a fixed age at a shell. -/
noncomputable def ageRows (N t j a : ℕ) :=
  (Ico N (2*N)).filter fun x => ∃ s ≤ t, AtLevel j s x ∧ s-cutIndex j x = a

lemma ageRows_entry (N j t a : ℕ) :
    EntryTable (2^(j+1)) (max N (2^j)) t (ageRows N t j a) (cutValue j) := by
  refine ⟨by positivity,by rw [pow_succ'];omega,?_,?_⟩
  · intro x r
    obtain ⟨l,s,_,u,_⟩ := mem_filter.mp r
    obtain ⟨b,c⟩ := mem_Ico.mp l
    have := u.origin
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  intro x r
  obtain ⟨_,s,l,u,_⟩ := mem_filter.mp r
  exact ⟨_,u.before.trans l,u.cut⟩

lemma ageRows_late (r : x ∈ ageRows N t j a) (p : 1 ≤ i) (b : 175*i ≤ j)
    (e : 175*i ≤ a) : ¬ ClearPath j i x := by
  intro g
  obtain ⟨_,s,_,u,w⟩ := mem_filter.mp r
  have f := g.shell_age p b le_rfl u.1 u.before u.cut.2.1
  have v : bandBits j i j = 175*i := by simp [bandBits,bandExtra]
  omega

lemma ageRows_size :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j t a N : ℕ, 175*(a/600) ≤ j →
      ((ageRows N t j a).card:ℝ)*2^(5*(a/600)) ≤ B*(↑(max N (2^j)):ℝ) := by
  obtain ⟨B,p,c⟩ := clear_frequency
  refine ⟨1+2*B,by linarith,fun j t a N e => ?_⟩
  have v : (N:ℝ) ≤ ↑(max N (2^j)) := Nat.cast_le.mpr (le_max_left ..)
  rcases Nat.eq_zero_or_pos (a/600) with z|z
  · have f : (ageRows N t j a).card ≤ N :=
      (card_le_card (filter_subset ..)).trans (by rw [Nat.card_Ico];omega)
    rw [z,mul_zero,pow_zero,mul_one]
    exact ((Nat.cast_le.mpr f).trans v).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have g : ageRows N t j a ⊆ population (fun x => ¬ClearPath j (a/600) x) (2*N) := by
    intro x r
    obtain ⟨l,b⟩ := mem_Ico.mp (mem_filter.mp r).1
    exact in_pop.mpr ⟨mem_Icc.mpr ⟨by omega,b.le⟩,ageRows_late r z e (by omega)⟩
  have f := c j (a/600) (2*N) z e
  rw [Nat.cast_mul,Nat.cast_ofNat] at f
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card g))
    (by positivity)).trans (f.trans ?_)
  linarith only [mul_le_mul_of_nonneg_left v p.le,Nat.cast_nonneg (α:=ℝ) (max N (2^j))]

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

lemma weight_quota (q : 0 < N) (A : Finset ℕ) (f : ℕ → ℕ)
    (e : (S.card:ℝ)*2^(5*i) ≤ D*N) (H : ℕ) :
    (∑ y ∈ A, entryWeight H N S f y)*2^(5*i) ≤ D*H := by
  have v := Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (filter_subset (fun x => f x ∈ A) S))
  rw [entryWeight_sum,entryCount_sum,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right v (by positivity)).trans e) (by positivity)).trans_eq (by ring)

lemma ColumnPrice.expand (a : ColumnPrice S F B X n) (p : 0 ≤ B) (v : 0 ≤ X) (w : 1 ≤ D) :
    ColumnPrice S F B (D*X) n :=
  fun i r A e => (a i r A e).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (le_mul_of_one_le_left v w)) p)

theorem first_entrance_quota :
    ∃ B : ℝ, 0 < B ∧ ∀ h H n N t i : ℕ, 151 ≤ h → 175*n+1 ≤ h → 2^(h-1) ≤ H →
      H ≤ 2^h → i ≤ n → ∀ S f, EntryTable H N t S f →
        ∀ D : ℝ, 1 ≤ D → (S.card:ℝ)*2^(5*i) ≤ D*N →
        (H:ℝ)*(∑ y ∈ range H, entryCount S f y^2) ≤
          B*((1/8:ℝ)^i+(t+1:ℝ)^2/2^(5*n))*D*N^2 := by
  obtain ⟨B,p,b⟩ := entry_price
  refine ⟨24*B+20*B^2,by positivity,fun h H n N t i q u lo hi a S f r D v w => ?_⟩
  have g : 0 < N := by have := r.1;have := r.2.1;omega
  have l : 0 ≤ D := by linarith
  have y := ColumnPrice.expand (b h H n N t q u lo hi _ _ r) p.le (by positivity) v
  have e := price_from y p.le (by positivity)
    (fun _ _ => entryWeight_nn ..) a (weight_quota g _ _ w H) (by positivity)
    (fun z _ => r.peak_weight z)
  rw [← mul_assoc _ D] at e
  refine (weight_back g r.1 _ S f e).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ l) (by positivity)
  rw [mul_div_assoc,mul_div_assoc]
  have z := div_nonneg (sq_nonneg ((t:ℝ)+1)) (show (0:ℝ) ≤ 2^(5*n) by positivity)
  linarith only [mul_nonneg (sq_nonneg B) z,
    (by positivity : 0 ≤ B*(1/8:ℝ)^i)]

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

noncomputable def ageCount (N t j a y : ℕ) : ℝ :=
  entryCount (ageRows N t j a) (fun x => T^[a] (cutValue j x)) y

lemma ageCount_nn (N t j a y : ℕ) : 0 ≤ ageCount N t j a y := by
  unfold ageCount entryCount
  positivity

lemma ageCount_origin (N t j a y : ℕ) :
    ageCount N t j a y ≤
      ∑ v ∈ visitSources (2^j) a y, entryCount (ageRows N t j a) (cutValue j) v := by
  rw [entryCount_sum]
  refine Nat.cast_le.mpr (card_le_card fun x r => ?_)
  obtain ⟨q,e⟩ := mem_filter.mp r
  obtain ⟨_,s,_,u,c⟩ := mem_filter.mp q
  exact mem_filter.mpr ⟨q,mem_filter.mpr ⟨mem_Ico.mpr
    ⟨u.1 _ u.before,by rw [← pow_succ'];exact u.cut.2.1⟩,
    e,fun i l => by
      have := u.after (show i ≤ s-cutIndex j x by omega)
      have : 0 < (2:ℕ)^j := by positivity
      omega⟩⟩

lemma ageCount_sq (q : 2 ≤ 2^j) (N t a y : ℕ) :
    ageCount N t j a y^2 ≤
      (12*a+1:ℝ)*(∑ v ∈ visitSources (2^j) a y, entryCount (ageRows N t j a) (cutValue j) v^2) := by
  let V := visitSources (2^j) a y
  let F := entryCount (ageRows N t j a) (cutValue j)
  have f : (V.card:ℝ) ≤ 12*a+1 := by exact_mod_cast visit_sources_card q a y
  have p : (∑ v ∈ V, F v)^2 ≤ (V.card:ℝ)*(∑ v ∈ V, F v^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℝ)) F
  exact ((pow_le_pow_left₀ (ageCount_nn ..) (ageCount_origin ..) 2).trans p).trans
    (mul_le_mul_of_nonneg_right f (sum_nonneg fun _ _ => sq_nonneg _))

lemma origin_disjoint (A : Finset ℕ) (j a : ℕ) (F : ℕ → ℝ) :
    (∑ y ∈ A, ∑ v ∈ visitSources (2^j) a y, F v^2) ≤
      ∑ v ∈ range (2^(j+1)), F v^2 := by
  have u : ∀ y, visitSources (2^j) a y ⊆
      (range (2^(j+1))).filter fun v => T^[a] v = y := by
    intro y v r
    obtain ⟨q,p⟩ := mem_filter.mp r
    exact mem_filter.mpr ⟨mem_range.mpr (by rw [pow_succ'];exact (mem_Ico.mp q).2),p.1⟩
  refine (sum_le_sum (s:=A) fun y _ =>
    sum_le_sum_of_subset_of_nonneg (f:=fun v => F v^2) (u y) (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)

theorem age_push (q : 2 ≤ 2^j) (N t a : ℕ) (A : Finset ℕ) :
    ∑ y ∈ A, ageCount N t j a y^2 ≤
      (12*a+1:ℝ)*(∑ v ∈ range (2^(j+1)), entryCount (ageRows N t j a) (cutValue j) v^2) := by
  refine (sum_le_sum (s:=A) fun y _ => ageCount_sq q N t a y).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (origin_disjoint A j a _) (by positivity)

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

lemma age_exponent (w : a < testSpan j) :
    a/600 ≤ j/175 ∧ 2*(j/90)+3*(a/600) ≤ 5+5*(j/175) := by
  have := (testSpan_bounds j).2
  omega

lemma age_tail (p : t+1 ≤ 2^(j/90)) (w : a < testSpan j) :
    (1/8:ℝ)^(a/600)+(t+1:ℝ)^2/2^(5*(j/175)) ≤ 33*(1/8:ℝ)^(a/600) := by
  have e : (t+1:ℝ)^2 ≤ 2^(2*(j/90)) := by
    rw [mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast p) _
  have f : (t+1:ℝ)^2/2^(5*(j/175)) ≤ 32*(1/8:ℝ)^(a/600) := by
    rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
    rw [show (32:ℝ)=2^5 by norm_num,show (8:ℝ)=2^3 by norm_num,← pow_mul,
        ← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (age_exponent w).2
  linarith only [f]

lemma age_factor (a : ℕ) :
    (12*a+1:ℝ)*(1/8:ℝ)^(a/600) ≤ 7200*(tollFactor 600 a)^2 := by
  have e : (12*a+1:ℝ) ≤ 7200*2^(a/600) := by
    exact_mod_cast (show 12*a+1 ≤ 7200*2^(a/600) by
      have : a/600 < 2^(a/600) := Nat.lt_two_pow_self
      omega)
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans_eq ?_
  unfold tollFactor
  rw [show (8:ℝ)=2^3 by norm_num,div_pow,one_pow,← pow_mul,
    mul_comm 3,pow_mul]
  field_simp

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

lemma age_input_sq :
    ∃ B : ℝ, 0 < B ∧ ∀ j t a N : ℕ, 175 ≤ j → t+1 ≤ 2^(j/90) →
      a < testSpan j → 2^j < 2*N →
      (2:ℝ)^j*(∑ v ∈ range (2^(j+1)), entryCount (ageRows N t j a) (cutValue j) v^2)
        ≤ B*(1/8:ℝ)^(a/600)*N^2 := by
  obtain ⟨B,p,b⟩ := first_entrance_quota
  obtain ⟨D,g,d⟩ := ageRows_size
  have v : 0 < D := by linarith
  refine ⟨132*B*D,by positivity,fun j t a N q u w l => ?_⟩
  have r := (age_exponent w).1
  have e := b (j+1) _ (j/175) _ t (a/600) (by omega) (by omega) (by
    simp only [Nat.add_sub_cancel]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ j))
    le_rfl r _ _ (ageRows_entry N j t a) D g (d j t a N (by omega))
  have s : (2:ℝ)^j ≤ ↑(2^(j+1):ℕ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j)
  have f : (↑(max N (2^j)):ℝ) ≤ 2*N := by
    exact_mod_cast (show max N (2^j) ≤ 2*N by omega)
  refine (mul_le_mul_of_nonneg_right s (sum_nonneg fun _ _ => sq_nonneg _)).trans (e.trans ?_)
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (age_tail u w) p.le)
    v.le) (pow_le_pow_left₀ (by positivity) f 2) (by positivity) (by positivity)).trans_eq (by ring)

lemma age_square :
    ∃ B : ℝ, 0 < B ∧ ∀ j t a N : ℕ, 175 ≤ j → t+1 ≤ 2^(j/90) →
      a < testSpan j → 2^j < 2*N → ∀ A : Finset ℕ,
      (2:ℝ)^j*(∑ y ∈ A, ageCount N t j a y^2)
        ≤ B*N^2*(tollFactor 600 a)^2 := by
  obtain ⟨B,p,b⟩ := age_input_sq
  refine ⟨7200*B,by positivity,fun j t a N q u w l A => ?_⟩
  have g : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ j by omega)
  refine (mul_le_mul_of_nonneg_left (age_push g N t a A) (by positivity)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (b j t a N q u w l) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (age_factor a) (show 0 ≤ B*N^2 by positivity)]

noncomputable def earlyCount (N t j y : ℕ) :=
  ∑ a ∈ range (testSpan j), ageCount N t j a y

theorem early_square :
    ∃ B : ℝ, 0 < B ∧ ∀ j t N : ℕ, 175 ≤ j → t+1 ≤ 2^(j/90) →
      2^j < 2*N → ∀ A : Finset ℕ,
      (2:ℝ)^j*(∑ y ∈ A, earlyCount N t j y^2) ≤ B*N^2 := by
  obtain ⟨B,p,b⟩ := age_square
  refine ⟨B*1200^2,by positivity,fun j t N q u l A => ?_⟩
  have e := sum_columns (G:=ageCount N t j) (X:=(2:ℝ)^j) (B:=B*N^2) (A:=A)
    (by positivity) (by positivity) (fun a _ => tollFactor_pos 600 a)
    (tollFactor_range (by decide) (testSpan j))
    (fun a r => b j t a N q u (mem_range.mp r) l A)
  exact e.trans_eq (by push_cast;ring)

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

/-- Start and time pairs that visit y before dropping below height L. -/
noncomputable def visitPairs (S : Finset ℕ) (L t y : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ range (t+1)).filter fun z =>
    T^[z.2] z.1 = y ∧ ∀ i ≤ z.2, L ≤ T^[i] z.1

lemma in_visitPairs :
    (x,s) ∈ visitPairs S L t y ↔
      x ∈ S ∧ s ≤ t ∧ T^[s] x = y ∧ ∀ i ≤ s, L ≤ T^[i] x := by
  simp [visitPairs,and_assoc]

lemma visitPairs_mass (S : Finset ℕ) (L t : ℕ) (A : Finset ℕ) :
    (∑ y ∈ A, ((visitPairs S L t y).card:ℝ)) ≤ S.card*(t+1:ℝ) := by
  let Z := S ×ˢ range (t+1)
  let f := fun z : ℕ × ℕ => T^[z.2] z.1
  have v : ∀ y, visitPairs S L t y ⊆ Z.filter (fun z => f z = y) :=
    fun _ _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.1⟩
  have g : (∑ y ∈ A, (visitPairs S L t y).card) ≤ S.card*(t+1) := by
    refine (sum_le_sum (s:=A) fun y _ => card_le_card (v y)).trans ?_
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le ..).trans_eq (by simp [Z])
  exact_mod_cast g

noncomputable def lateRows (N j : ℕ) :=
  (Ico N (2*N)).filter (DelayedLanding j)

noncomputable def delayedCount (N t j y : ℕ) : ℝ :=
  (visitPairs (lateRows N j) (2^j) t y).card

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

lemma visitPairs_slice (v : S ⊆ Ico N (2*N)) (l : 2 ≤ L) (g : L ≤ 2*N)
    (s t y : ℕ) (u : s ≤ t) :
    (↑((visitPairs S L t y).filter (fun z => z.2 = s)).card:ℝ)*L ≤ 14*(t+1:ℝ)*N := by
  let R := (visitPairs S L t y).filter (fun z => z.2 = s)
  let A := R.image Prod.fst
  have eq : A.card = R.card := by
    refine card_image_of_injOn ?_
    intro z e w f a
    exact Prod.ext a ((mem_filter.mp e).2.trans (mem_filter.mp f).2.symm)
  have f : ∀ x ∈ A, x ∈ S ∧ AboveVisit (L-1) s x y := by
    intro x e
    obtain ⟨⟨b,i⟩,q,rfl⟩ := mem_image.mp e
    obtain ⟨r,h⟩ := mem_filter.mp q
    change i = s at h
    subst i
    obtain ⟨p,_,a,w⟩ := in_visitPairs.mp r
    exact ⟨p,a,fun k r => lt_of_lt_of_le (by omega) (w k r)⟩
  have e := visit_count (S:=A) (fun x z => v (f x z).1)
    (show 0 < L-1 by omega) (t:=s) (y:=y) (fun x z => (f x z).2)
  have d : (L:ℝ) ≤ 2*(↑(L-1):ℝ) := by exact_mod_cast (show L ≤ 2*(L-1) by omega)
  have b : (↑(L-1):ℝ) ≤ 2*N := by exact_mod_cast (show L-1 ≤ 2*N by omega)
  have a : (s:ℝ) ≤ t := by exact_mod_cast u
  change (R.card:ℝ)*L ≤ _
  rw [← eq]
  linarith only [e,mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) A.card),b,
    mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N, (by positivity : 0 ≤ (t:ℝ)*N)]

lemma visitPairs_peak (v : S ⊆ Ico N (2*N)) (l : 2 ≤ L) (g : L ≤ 2*N) (t y : ℕ) :
    ((visitPairs S L t y).card:ℝ)*L ≤ 14*(t+1:ℝ)^2*N := by
  have a : (visitPairs S L t y).filter (fun z => z.2 ∈ range (t+1)) =
      visitPairs S L t y := filter_true_of_mem fun z e =>
    (mem_product.mp (mem_filter.mp e).1).2
  have e := sum_le_sum (s:=range (t+1)) fun s u => visitPairs_slice v l g s t y
    (Nat.le_of_lt_succ (mem_range.mp u))
  rw [← sum_mul,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,a,
    sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at e
  exact e.trans_eq (by ring)

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

lemma lateRows_cube :
    ∃ B : ℝ, 0 < B ∧ ∀ j t N : ℕ, 75 ≤ j → t+1 ≤ 2^(j/90) →
      ((lateRows N j).card:ℝ)*(t+1:ℝ)^3 ≤ B*N := by
  obtain ⟨B,p,b⟩ := delay_bound
  have l := tollBase_pos
  refine ⟨32*B*tollBase,by positivity,fun j t N q u => ?_⟩
  have g := b j N q (lateRows N j) (filter_subset ..) (fun _ r => (mem_filter.mp r).2)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(5*(j/140)) by positivity)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right g (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (delayBound_time u) (show 0 ≤ B*N by positivity)]

theorem delayed_square :
    ∃ B : ℝ, 0 < B ∧ ∀ j t N : ℕ, 175 ≤ j → t+1 ≤ 2^(j/90) →
      2^j < 2*N → ∀ A : Finset ℕ,
      (2:ℝ)^j*(∑ y ∈ A, delayedCount N t j y^2) ≤ B*N^2 := by
  obtain ⟨B,p,b⟩ := lateRows_cube
  refine ⟨14*B,by positivity,fun j t N q u l A => ?_⟩
  have g : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ j by omega)
  have f : ∀ y, (2:ℝ)^j*delayedCount N t j y^2 ≤
      (14*(t+1:ℝ)^2*N)*delayedCount N t j y := by
    intro y
    have e := visitPairs_peak (S:=lateRows N j) (filter_subset ..) g l.le t y
    rw [Nat.cast_pow,Nat.cast_ofNat] at e
    unfold delayedCount
    rw [sq,← mul_assoc,mul_comm ((2:ℝ)^j)]
    exact mul_le_mul_of_nonneg_right e (by positivity)
  rw [mul_sum]
  refine (sum_le_sum (s:=A) fun y _ => f y).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (visitPairs_mass (lateRows N j) (2^j) t A)
    (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (b j t N (by omega) u) (Nat.cast_nonneg (α:=ℝ) N)]

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

/-- Assign (start,date) to the unique dyadic interval of its running minimum. -/
noncomputable def levelSheet (N t j y : ℕ) :=
  (Ico N (2*N) ×ˢ range (t+1)).filter fun z =>
    T^[z.2] z.1 = y ∧ AtLevel j z.2 z.1

lemma in_levelSheet :
    (x,s) ∈ levelSheet N t j y ↔
      x ∈ Ico N (2*N) ∧ s ≤ t ∧ T^[s] x = y ∧ AtLevel j s x := by
  simp [levelSheet,and_assoc]

noncomputable def levelCount (N t j y : ℕ) : ℝ := (levelSheet N t j y).card

lemma levelCount_zero (p : 2*N ≤ 2^j) (t y : ℕ) :
    levelCount N t j y = 0 := by
  have g : levelSheet N t j y = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro ⟨x,s⟩ e
    obtain ⟨u,_,_,v⟩ := in_levelSheet.mp e
    exact (mem_Ico.mp u).2.not_ge (p.trans v.origin)
  simp [levelCount,g]

lemma level_split (N t j y : ℕ) :
    levelCount N t j y ≤ earlyCount N t j y + delayedCount N t j y := by
  let Z := visitPairs (lateRows N j) (2^j) t y
  let W := fun a => (ageRows N t j a).filter (fun x => T^[a] (cutValue j x) = y)
  let A := fun a => (W a).image (fun x => (x,a+cutIndex j x))
  have g : levelSheet N t j y ⊆ (range (testSpan j)).biUnion A ∪ Z := by
    rintro ⟨x,s⟩ e
    obtain ⟨u,l,r,v⟩ := in_levelSheet.mp e
    by_cases w : DelayedLanding j x
    · exact mem_union_right _ (in_visitPairs.mpr ⟨mem_filter.mpr ⟨u,w⟩,l,r,v.1⟩)
    have h := Nat.sub_add_cancel v.before
    refine mem_union_left _ (mem_biUnion.mpr ⟨_,mem_range.mpr (v.recent w),?_⟩)
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨u,s,l,v,rfl⟩,?_⟩,Prod.ext rfl h⟩
    rw [cutValue,← Function.iterate_add_apply,h]
    exact r
  have a : (levelSheet N t j y).card ≤ (∑ i ∈ range (testSpan j), (W i).card) + Z.card :=
    (card_le_card g).trans ((card_union_le ..).trans
      (add_le_add (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) le_rfl))
  unfold levelCount earlyCount ageCount entryCount delayedCount
  exact_mod_cast a

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

theorem level_square :
    ∃ B : ℝ, 0 < B ∧ ∀ j t N : ℕ, 175 ≤ j → t+1 ≤ 2^(j/90) →
      ∀ A : Finset ℕ, (2:ℝ)^j*(∑ y ∈ A, levelCount N t j y^2) ≤ B*N^2 := by
  obtain ⟨B,p,b⟩ := early_square
  obtain ⟨C,c,d⟩ := delayed_square
  refine ⟨2*B+2*C,by positivity,fun j t N q u A => ?_⟩
  rcases lt_or_ge (2^j) (2*N) with l|l
  · have e := square_pair (F:=levelCount N t j) A
      (fun _ _ => by unfold levelCount;positivity) (fun y _ => level_split N t j y)
    refine (mul_le_mul_of_nonneg_left e (by positivity)).trans ?_
    linarith only [b j t N q u l A,d j t N q u l A]
  have e : (∑ y ∈ A, levelCount N t j y^2) = 0 :=
    sum_eq_zero fun y _ => by rw [levelCount_zero l,zero_pow (by decide : 2≠0)]
  rw [e,mul_zero]
  positivity

lemma level_discount (q : h ≤ j) :
    (2:ℝ)^h ≤ 2^j*(tollFactor 2 (j-h))^2 := by
  unfold tollFactor
  rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity),← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end CollatzConjecture.Ceiling.FullOccupation

namespace CollatzConjecture.Ceiling.FullOccupation
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower FirstEntranceSquare AnyDateVisit ShortcutSparsity
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {k h b : ℕ} {C D d : ℝ}

variable {F : ℕ → ℝ} {A : Finset ℕ} {B X : ℝ}

variable {f : ℕ → ℕ}

variable {U V W p e : ℕ}

variable {Y Z : ℕ} {a₁ a₂ : ℝ}

/-- Number of start/date pairs visiting y through date t, including date zero.
The path must have stayed at least L through the visit. All repetitions count. -/
noncomputable def octaveVisits (N L t y : ℕ) : ℝ :=
  (visitPairs (Ico N (2*N)) L t y).card

lemma octaveVisits_le (N h t y : ℕ) :
    octaveVisits N (2^h) t y ≤ ∑ j ∈ Ico h (2*N), levelCount N t j y := by
  have g : visitPairs (Ico N (2*N)) (2^h) t y ⊆
      (Ico h (2*N)).biUnion fun j => levelSheet N t j y := by
    rintro ⟨x,s⟩ e
    obtain ⟨u,l,r,v⟩ := in_visitPairs.mp e
    obtain ⟨j,p,w⟩ := shell_minimum v
    have d : 2^j ≤ x := w.1 0 (Nat.zero_le _)
    have f : j < 2^j := Nat.lt_two_pow_self
    exact mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨p,(f.trans_le d).trans (mem_Ico.mp u).2⟩,
      in_levelSheet.mpr ⟨u,l,r,w⟩⟩
  unfold octaveVisits levelCount
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((card_le_card g).trans card_biUnion_le)

/-- Unconditional occupation square including returns and completely
asynchronous dates. The denominator is the original octave width N. -/
theorem occupation_square :
    ∃ B : ℝ, 0 < B ∧ ∀ h t N : ℕ, 175 ≤ h → t+1 ≤ 2^(h/90) →
      ∀ A : Finset ℕ, (2:ℝ)^h*(∑ y ∈ A, octaveVisits N (2^h) t y^2) ≤ B*N^2 := by
  obtain ⟨B,p,b⟩ := level_square
  refine ⟨B*4^2,by positivity,fun h t N q u A => ?_⟩
  have g : ∀ j ∈ Ico h (2*N), (2:ℝ)^h*(∑ y ∈ A, levelCount N t j y^2)
      ≤ B*N^2*(tollFactor 2 (j-h))^2 := by
    intro j e
    have r := (mem_Ico.mp e).1
    have f := b j t N (by omega)
      (u.trans (Nat.pow_le_pow_right (by decide) (by omega))) A
    refine le_trans (mul_le_mul_of_nonneg_right (level_discount r)
      (sum_nonneg fun _ _ => sq_nonneg _)) ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right f (sq_nonneg _)
  have f := sum_columns (G:=levelCount N t) (X:=(2:ℝ)^h) (B:=B*N^2)
    (w:=fun j => tollFactor 2 (j-h)) (by positivity) (by positivity)
    (fun _ _ => tollFactor_pos ..) (tollFactor_slice (by decide) _ _) g
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s:=A) fun y _ =>
    pow_le_pow_left₀ (by unfold octaveVisits;positivity) (octaveVisits_le N h t y) 2)
    (by positivity)) (f.trans_eq ?_)
  push_cast
  ring

end CollatzConjecture.Ceiling.FullOccupation
