import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314InteriorOneStep

namespace CollatzConjecture.Row314InteriorUpperSquare

open Row314ConditionalInterior (Transition)
open Row314CriticalOriginal (old L)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CommonRank (Below Paid parent)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

abbrev g (x : ℕ) := 9*x-1
abbrev x (p : ℕ) := 6854+19683*(p/147456)

private theorem segment (k a s d b e u : ℕ)
    (hs : s = 2^k*d) (ha : shortcutStep^[k] a = b) (hd : shortcutSlope k a * d = e) :
    shortcutStep^[k] (a+s*u) = b+e*u := by
  rw [hs,Nat.mul_assoc,shortcutIterate_add_pow,ha,← Nat.mul_assoc,hd]

private theorem parentLow (u : ℕ) :
    shortcutStep^[14] (51346+147456*u) = 20564+59049*u := by
  rw [show 14=6+8 by decide, Function.iterate_add_apply]
  rw [segment 8 51346 147456 576 16247 46656 u (by decide) (by decide +kernel) (by decide +kernel)]
  exact segment 6 16247 46656 729 20564 59049 u (by decide) (by decide +kernel) (by decide +kernel)

private theorem childLow (u : ℕ) :
    shortcutStep^[10] (28882+82944*u) = 20564+59049*u := by
  rw [show 10=2+8 by decide, Function.iterate_add_apply]
  rw [segment 8 28882 82944 324 27418 78732 u (by decide) (by decide +kernel) (by decide +kernel)]
  exact segment 2 27418 78732 19683 20564 59049 u (by decide) (by decide +kernel) (by decide +kernel)

private theorem parentUpper (u : ℕ) :
    shortcutStep^[14] (462113+1327104*u) = 6854+19683*u := by
  rw [show 14=6+8 by decide, Function.iterate_add_apply]
  rw [segment 8 462113 1327104 5184 146216 419904 u (by decide) (by decide +kernel) (by decide +kernel)]
  exact segment 6 146216 419904 6561 6854 19683 u (by decide) (by decide +kernel) (by decide +kernel)

private theorem childUpper (u : ℕ) :
    shortcutStep^[10] (259937+746496*u) = 555164+1594323*u := by
  rw [show 10=2+8 by decide, Function.iterate_add_apply]
  rw [segment 8 259937 746496 2916 246739 708588 u (by decide) (by decide +kernel) (by decide +kernel)]
  exact segment 2 246739 708588 177147 555164 1594323 u (by decide) (by decide +kernel) (by decide +kernel)

private theorem exampleParentLow (u : ℕ) :
    shortcutStep^[8] (1729608501394+4174708211712*u) = 547258939895+1320903770112*u := by
  exact segment 8 1729608501394 4174708211712 16307453952 547258939895 1320903770112 u (by decide) (by decide +kernel) (by decide +kernel)

private theorem exampleChildLow (u : ℕ) :
    shortcutStep^[4] (972904782034+2348273369088*u) = 547258939895+1320903770112*u := by
  exact segment 4 972904782034 2348273369088 146767085568 547258939895 1320903770112 u (by decide) (by decide +kernel) (by decide +kernel)

private theorem exampleParentHigh (u : ℕ) :
    shortcutStep^[34] (15566476512545+37572373905408*u) = 39004125371+94143178827*u := by
  rw [show 34=26+8 by decide, Function.iterate_add_apply]
  rw [segment 8 15566476512545 37572373905408 146767085568 4925330459048 11888133931008 u (by decide) (by decide +kernel) (by decide +kernel)]
  rw [show 26=18+8 by decide, Function.iterate_add_apply]
  rw [segment 8 4925330459048 11888133931008 46438023168 57718716317 139314069504 u (by decide) (by decide +kernel) (by decide +kernel)]
  rw [show 18=10+8 by decide, Function.iterate_add_apply]
  rw [segment 8 57718716317 139314069504 544195584 54787687757 132239526912 u (by decide) (by decide +kernel) (by decide +kernel)]
  rw [show 10=2+8 by decide, Function.iterate_add_apply]
  rw [segment 8 54787687757 132239526912 516560652 17335166831 41841412812 u (by decide) (by decide +kernel) (by decide +kernel)]
  exact segment 2 17335166831 41841412812 10460353203 39004125371 94143178827 u (by decide) (by decide +kernel) (by decide +kernel)

private theorem exampleChildHigh (u : ℕ) :
    shortcutStep^[30] (8756143038305+21134460321792*u) = 39004125371+94143178827*u := by
  rw [show 30=22+8 by decide, Function.iterate_add_apply]
  rw [segment 8 8756143038305 21134460321792 82556485632 8311495149643 20061226008576 u (by decide) (by decide +kernel) (by decide +kernel)]
  rw [show 22=14+8 by decide, Function.iterate_add_apply]
  rw [segment 8 8311495149643 20061226008576 78364164096 876603004064 2115832430592 u (by decide) (by decide +kernel) (by decide +kernel)]
  rw [show 14=6+8 by decide, Function.iterate_add_apply]
  rw [segment 8 876603004064 2115832430592 8264970432 10272691454 24794911296 u (by decide) (by decide +kernel) (by decide +kernel)]
  exact segment 6 10272691454 24794911296 387420489 39004125371 94143178827 u (by decide) (by decide +kernel) (by decide +kernel)

/-- Four ordinary heads on every actual interior transition. -/
theorem heads {p c : ℕ} (step : Transition p c) :
    shortcutStep^[14] p = 3*x p+2 ∧ shortcutStep^[10] c = 3*x p+2 ∧
    shortcutStep^[14] (g p) = x p ∧ shortcutStep^[10] (g c) = g (g (x p)) := by
  obtain ⟨pr,_,eq⟩ := Row314InteriorOneStep.shape step
  let v := p/147456
  have hp : p=51346+147456*v := by dsimp [v]; omega
  have hc : c=28882+82944*v := by omega
  have xp : x p=6854+19683*v := rfl
  have gp : g p=462113+1327104*v := by dsimp [g]; omega
  have gc : g c=259937+746496*v := by dsimp [g]; omega
  rw [xp,gp,gc]
  refine ⟨?_,?_,?_,?_⟩
  · calc shortcutStep^[14] p = 20564+59049*v := (congrArg (shortcutStep^[14]) hp).trans (parentLow v)
         _ = _ := by omega
  · calc shortcutStep^[10] c = 20564+59049*v := (congrArg (shortcutStep^[10]) hc).trans (childLow v)
         _ = _ := by omega
  · exact parentUpper v
  · rw [childUpper]; dsimp [g]; omega

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (inv _)

/-- Strict original price comes from the parent shield and its absence of a discount. -/
theorem cheaper {p c : ℕ} (step : Transition p c) (held : Shield p) (nd : ¬Discounted p) :
    old c < old p := by
  obtain ⟨pr,cr,_⟩ := Row314InteriorOneStep.shape step
  have childShield : Shield c := Row314CarrySixShield.Shield.next held step
  rw [Row314CriticalOriginal.at_shield (b := p) (by omega) held nd]
  exact (Row314CriticalOriginal.cap_shield (b := c) (by omega) childShield).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Row314InteriorOneStep.strictly_smaller step) Row314CriticalOriginal.lp)

/-- The child's two arms are bought at the original parent, using its actual price. -/
theorem square_of_price {p c : ℕ} {P : ℕ → Prop}
    (step : Transition p c) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P p) (less : old c < old p) :
    Q P p ↔ (P (x p) ↔ P (g (g (x p)))) := by
  obtain ⟨_,cr,_⟩ := Row314InteriorOneStep.shape step
  obtain ⟨pl,cl,pu,cu⟩ := heads step
  have purchased : P c ↔ P (g c) := below c (by omega) (by omega) less
  have same : P p ↔ P c := (label inv 14 p).trans ((pl.trans cl.symm) ▸ (label inv 10 c).symm)
  have left : P p ↔ P (g (g (x p))) :=
    (same.trans purchased).trans ((label inv 10 (g c)).trans (cu ▸ Iff.rfl))
  have right : P (g p) ↔ P (x p) := (label inv 14 (g p)).trans (pu ▸ Iff.rfl)
  change (P p ↔ P (g p)) ↔ _
  exact (iff_congr left right).trans iff_comm

theorem square {p c : ℕ} {P : ℕ → Prop}
    (step : Transition p c) (held : Shield p) (nd : ¬Discounted p)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P p) :
    Q P p ↔ (P (x p) ↔ P (g (g (x p)))) :=
  square_of_price step inv below (cheaper step held nd)

/-- A meeting at the upper square buys the original parent by a single straight comparison. -/
theorem paid_of_upper {h c : ℕ} (step : Transition (parent h) c)
    (less : old c < old (parent h)) (join : Meets (x (parent h)) (g (g (x (parent h))))) :
    Paid old h := by
  obtain ⟨_,cr,_⟩ := Row314InteriorOneStep.shape step
  obtain ⟨pl,cl,pu,cu⟩ := heads step
  refine Or.inr (Or.inr (Or.inl ⟨c,by omega,by omega,less,⟨14,10,pl.trans cl.symm⟩,?_⟩))
  obtain ⟨i,j,hit⟩ := join
  refine ⟨i+14,j+10,?_⟩
  change shortcutStep^[i+14] (g (parent h)) = shortcutStep^[j+10] (g c)
  simpa only [Function.iterate_add_apply,pu,cu] using
    (show shortcutStep^[i] (x (parent h)) = shortcutStep^[j] (g (g (x (parent h)))) from hit)

abbrev sampleParent (u : ℕ) := 1729608501394+4174708211712*u
abbrev sampleChild (u : ℕ) := 972904782034+2348273369088*u

theorem sample_joins (u : ℕ) :
    shortcutStep^[8] (sampleParent u) = shortcutStep^[4] (sampleChild u) ∧
    shortcutStep^[34] (g (sampleParent u)) = shortcutStep^[30] (g (sampleChild u)) := by
  have gp : g (sampleParent u) = 15566476512545+37572373905408*u := by dsimp [g,sampleParent]; omega
  have gc : g (sampleChild u) = 8756143038305+21134460321792*u := by dsimp [g,sampleChild]; omega
  exact ⟨(exampleParentLow u).trans (exampleChildLow u).symm, by
    rw [gp,gc]; exact (exampleParentHigh u).trans (exampleChildHigh u).symm⟩

private theorem sample_paid_at (u : ℕ) {h : ℕ} (address : parent h=sampleParent u)
    (less : old (sampleChild u) < old (sampleParent u)) : Paid old h := by
  obtain ⟨lo,hi⟩ := sample_joins u
  refine Or.inr (Or.inr (Or.inl ⟨sampleChild u,by dsimp [sampleChild]; omega,
    by dsimp [sampleChild]; omega,?_,?_,?_⟩))
  · rwa [address]
  · rw [address]; exact ⟨8,4,lo⟩
  · rw [address]; exact ⟨34,30,hi⟩

/-- A whole natural progression of actual parent indices with only its source-side
price comparison as a premise. -/
theorem sample_paid (u : ℕ) (less : old (sampleChild u) < old (sampleParent u)) :
    Paid old (6005585074+14495514624*u) :=
  sample_paid_at u (by dsimp [parent,sampleParent]; omega) less

#print axioms heads
#print axioms cheaper
#print axioms square_of_price
#print axioms square
#print axioms paid_of_upper
#print axioms sample_joins
#print axioms sample_paid

end CollatzConjecture.Row314InteriorUpperSquare
