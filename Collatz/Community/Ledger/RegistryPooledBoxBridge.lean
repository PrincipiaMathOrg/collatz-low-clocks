import Collatz.Community.Ledger.RegistryPooledPhysicalInput
import Collatz.Community.Ledger.RegistryPooledPhysicalOutput
import Collatz.Community.Ledger.RowZeroResidualShare

/-! The logical conclusion of the pooled calculation. The finite arithmetic
checker supplies each box inequality, with an explicit final unbounded cell. -/
namespace CollatzConjecture.RegistryPooledBoxBridge

open Finset Classical TriplingMersenneSupport TriplingOneFamilySparseRequests
open RegistryParentCover RegistryRowZeroWordCount RegistryTiedForwardCap
open RegistrySignatureAPI RegistryWeightTable RegistryHistogramFold RegistryRunAggregation
open RegistryPooledPhysicalInput RegistryPooledPhysicalOutput
open RegistrySplicePrice RegistryTransferNumerics RegistrySpliceFamilies

attribute [local irreducible] paperRequests

def groups (untied : Bool) : List (Entry × ℕ) :=
  if untied then RegistryUntiedSignature.refRuns.map (fun u => (entries.getD u.1 ⟨0,0,0,0,0⟩,u.2))
  else entries.map fun e => (e,e.mult)

def mass (untied : Bool) (B : ℕ) (M : ℚ) (H : Option ℚ) : ℕ :=
  ((groups untied).map fun (e,n) => n*price B M H e).sum

private theorem valid_groups (u : Bool) : ∀ e ∈ groups u, e.1 ∈ entries := by
  cases u with
  | false =>
    intro e h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact hv
  | true =>
    have checked : (groups true).all (fun e => decide (e.1 ∈ entries))=true := by decide +kernel
    exact fun e he => of_decide_eq_true (List.all_eq_true.mp checked e he)

private theorem rep_runs (xs : List Run) (f : ℕ → ℕ) :
    ((xs.flatMap emit).map f).sum = (xs.map fun u => u.2*f (lookupTag u.1)).sum := by
  induction xs with
  | nil => rfl
  | cons u xs ih => simp [emit,ih]

theorem mass_sum {u : Bool}
    (hist : (paperRequests.tail.filterMap RegistryUntiedSignature.keep).Perm
      (RegistryUntiedSignature.refRuns.flatMap emit))
    (B : ℕ) (M : ℚ) (H : Option ℚ) :
    ((paperRequests.tail.filterMap (sig u)).map fun k => price B M H (pick k)).sum=mass u B M H := by
  let f := fun k => price B M H (pick k)
  cases u with
  | false =>
    change ((paperRequests.tail.filterMap tag).map f).sum = _
    rw [RegistryCanonicalHistogram.sum_weights]
    simp only [mass,groups,Bool.false_eq_true,if_false,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    rw [show f (entryTag e)=price B M H e by unfold f; rw [pick_entry he]]
  | true =>
    change ((paperRequests.tail.filterMap RegistryUntiedSignature.keep).map f).sum = _
    rw [(hist.map f).sum_eq,rep_runs]
    simp only [mass,groups,if_true,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    have h : (entries.getD v.1 ⟨0,0,0,0,0⟩, v.2) ∈ groups true := List.mem_map.mpr ⟨v,hv,rfl⟩
    have mem := valid_groups true _ h
    simp only [f,lookupTag,pick_entry mem]

def needGrid (i : ℕ) : ℚ := ((17:ℚ)/16)^i
def heightGrid (j : ℕ) : ℚ := ((9:ℚ)/8)^j

theorem starts_small : entries.all (fun e => decide (sourceStart e.a e.o < needGrid 81))=true := by
  decide +kernel

private theorem empty_price (u : Bool) (B : ℕ) (M : ℚ) (large : needGrid 81 ≤ M) :
    mass u B M none=0 := by
  unfold mass
  suffices eq : ((groups u).map fun (e,n) => n*price B M none e)=(groups u).map (fun _=>0) by
    rw [eq]
    simp
  apply List.map_congr_left
  intro p hp
  have h : sourceStart p.1.a p.1.o < needGrid 81 :=
    of_decide_eq_true (List.all_eq_true.mp starts_small p.1 (valid_groups u p hp))
  have hn : ¬M ≤ sourceStart p.1.a p.1.o := not_le.mpr (h.trans_le large)
  simp [price,hn]

structure Boxes (untied : Bool) (B C : ℕ) where
  last : ℕ → ℕ
  gap : ℕ → ℕ → ℕ
  wide : ∀ i < 81, ∀ j ≤ last i, 3 ≤ gap i j ∧ 22+gap i j ≤ B
  regular : ∀ i < 81, ∀ j < last i,
    mass untied B (needGrid i) (some (heightGrid (j+1) / needGrid (i+1))) ≤
      C*output (B-22-gap i j) (gap i j) (needGrid (i+1)) (heightGrid j / needGrid (i+1))
  extreme : ∀ i < 81, mass untied B (needGrid i) none ≤
    C*output (B-22-gap i (last i)) (gap i (last i)) (needGrid (i+1)) (heightGrid (last i) / needGrid (i+1))

theorem pool {u : Bool} {B q C : ℕ} (large : 48 ≤ B)
    (hist : (paperRequests.tail.filterMap RegistryUntiedSignature.keep).Perm
      (RegistryUntiedSignature.refRuns.flatMap emit))
    (boxes : Boxes u B C) :
    (paperRequests.tail.map fun r => if u && RegistryTiedForwardKernel.check r then 0 else (params r (B+q)).card).sum ≤
      C*(rowZeroBand (B+q)).card := by
  apply sum_fibers large
  intro c hc
  let M := RegistryWordCoreBounds.need c
  let H := slope c
  have csize := mem_all.mp hc
  have one : 1 ≤ M := RegistryWordCoreBounds.one_le_need c
  rcases RegistryWordCoreBounds.geometric_cells (ratio:=(17:ℚ)/16) one 81 with ⟨i,hi,mlo,mhi⟩ | final
  · change needGrid i ≤ M at mlo
    change M ≤ needGrid (i+1) at mhi
    have pos : 0 < needGrid (i+1) := by unfold needGrid; positivity
    have hn : 0 ≤ H := (slope_pos c).le
    have MH : 1 ≤ needGrid (i+1)*H :=
      (RegistryWordCoreBounds.one_le_need_mul_slope c).trans (mul_le_mul_of_nonneg_right mhi hn)
    rcases RegistryWordCoreBounds.geometric_cells (ratio:=(9:ℚ)/8) MH (boxes.last i) with ⟨j,hj,hlo,hhi⟩ | extended
    · change heightGrid j ≤ needGrid (i+1)*H at hlo
      change needGrid (i+1)*H ≤ heightGrid (j+1) at hhi
      have ln : heightGrid j/needGrid (i+1) ≤ H := (div_le_iff₀ pos).mpr (by simpa [mul_comm] using hlo)
      have up : H ≤ heightGrid (j+1)/needGrid (i+1) := (le_div_iff₀ pos).mpr (by simpa [mul_comm] using hhi)
      have h := per_core (u:=u) (q:=q) large mlo (H:=some (heightGrid (j+1)/needGrid (i+1)))
        (fun x hx => by simp at hx; simpa [hx,H] using up)
      rw [mass_sum hist] at h
      obtain ⟨lo,fit⟩ := boxes.wide i hi j hj.le
      have cover := covers_core (B:=B) csize lo fit mhi ln (by unfold heightGrid; positivity)
      exact h.trans ((boxes.regular i hi j hj).trans (Nat.mul_le_mul_left _ cover))
    · change heightGrid (boxes.last i) ≤ needGrid (i+1)*H at extended
      have ln : heightGrid (boxes.last i)/needGrid (i+1) ≤ H := (div_le_iff₀ pos).mpr
        (by simpa [mul_comm] using extended)
      have h := per_core (u:=u) (q:=q) large mlo (H:=none) (by simp)
      rw [mass_sum hist] at h
      obtain ⟨lo,fit⟩ := boxes.wide i hi (boxes.last i) le_rfl
      have cover := covers_core (B:=B) csize lo fit mhi ln (by unfold heightGrid; positivity)
      exact h.trans ((boxes.extreme i hi).trans (Nat.mul_le_mul_left _ cover))
  · change needGrid 81 ≤ M at final
    have h := per_core (u:=u) (q:=q) large (M:=M) (core:=c) le_rfl (H:=none) (by simp)
    rw [mass_sum hist,empty_price u B M final] at h
    exact h.trans (Nat.zero_le _)

open private genuine from Collatz.Community.Ledger.RowZeroResidualShare
open TriplingFullHorizonResidual

theorem genuine_share {L : ℕ} (large : 3000 < L)
    (seven : (actual L).card ≤ 7*(rowZeroBand L).card) :
    (actual L).card ≤ 28*((actual L).filter Residual4).card := by
  have h := (RowZeroResidualShare.analytic large).2
  change (rowZeroBand L).card ≤ 4*((rowZeroBand L).filter Residual4).card at h
  have g := Finset.card_le_card (genuine L)
  omega

#print axioms pool
#print axioms genuine_share
end CollatzConjecture.RegistryPooledBoxBridge
