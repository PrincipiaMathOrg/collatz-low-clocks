import Collatz.Community.Ledger.RegistryPooledCoreShape
import Collatz.Community.Ledger.RegistryRowZeroPhysicalMultiplicity
import Collatz.Community.Ledger.RegistryUntiedSignature
import Collatz.Community.Ledger.RegistryTiedForwardCap

/-! All original physical row occurrences have a parity-word injection at
their own clock. Each tail charge is grouped by the same first core word. -/
namespace CollatzConjecture.RegistryPooledPhysicalInput

open Finset Classical TriplingMersenneSupport TriplingOneFamilySparseRequests
open RegistryParentCover RegistryRowZeroWordCount RegistrySignatureAPI
open RegistrySplicePrice RegistrySpliceFamilies RegistryTransferNumerics
open RegistryEndpointCounts RegistryHistogramFold RegistryWeightTable
open RegistryRowZeroCoreFiber RegistryTiedForwardCap
open private suffix_data from Collatz.Community.Ledger.RegistryRowPrice
open private all_card from Collatz.Community.Ledger.RegistrySpliceFamilies
open private eligible_cover eligible_zero sum_mask from Collatz.Community.Ledger.RegistryTiedForwardCap

attribute [local irreducible] paperRequests

private theorem data_for {r : RequestRay} {L : ℕ} (row : r ∈ paperRequests.tail) (large : 48 ≤ L) :
    ∃ S : Finset (List Bool), S.card=(params r L).card ∧
      (∀ w ∈ S, w.length=L-bandLog r) ∧ (∀ w ∈ S, Weak (sourceStart (dyadic r) (oddCount r)) w) := by
  obtain ⟨_,base,clock,stride,band,dyad,pre,rate⟩ := of_decide_eq_true (RegistryCanonicalHistogram.row_valid row)
  obtain ⟨u,fac,_,cop⟩ := RegistryCanonicalHistogram.odd_cofactor row
  have eq : bandLog r+(L-bandLog r)=L := by omega
  obtain ⟨S,card,len,pass⟩ := suffix_data (q:=L-bandLog r) fac cop stride base pre rate
  exact ⟨S,by rwa [eq] at card,len,pass⟩

noncomputable def words (L : ℕ) (r : RequestRay) : Finset (List Bool) :=
  if check : r ∈ paperRequests.tail ∧ 48 ≤ L then (data_for check.1 check.2).choose else ∅

private theorem words_spec {r : RequestRay} {L : ℕ} (row : r ∈ paperRequests.tail) (large : 48 ≤ L) :
    (words L r).card=(params r L).card ∧
      (∀ w ∈ words L r, w.length=L-bandLog r) ∧
      (∀ w ∈ words L r, Weak (sourceStart (dyadic r) (oddCount r)) w) := by
  unfold words
  rw [dif_pos ⟨row,large⟩]
  exact (data_for row large).choose_spec

def sig (untied : Bool) (r : RequestRay) : Option ℕ :=
  if untied then RegistryUntiedSignature.keep r else tag r

private theorem no_tag {r : RequestRay} {L : ℕ} (row : r ∈ paperRequests.tail)
    (bad : tag r=none) : params r L=∅ := by
  obtain ⟨_,base,clock,_,_,_,_,_⟩ := of_decide_eq_true (RegistryCanonicalHistogram.row_valid row)
  obtain ⟨u,fac,_,_⟩ := RegistryCanonicalHistogram.odd_cofactor row
  have f : accepts r=false := by
    cases h : accepts r <;> simp [tag,h] at bad ⊢
  exact RegistryRowPrice.reject_row fac clock base f L

noncomputable def selectedWords (untied : Bool) (L : ℕ) (r : RequestRay) : Finset (List Bool) :=
  if (sig untied r).isSome then words L r else ∅

private theorem incidence {r : RequestRay} {L : ℕ} (row : r ∈ paperRequests.tail) (large : 48 ≤ L) (u : Bool) :
    (selectedWords u L r).card =
      if u && RegistryTiedForwardKernel.check r then 0 else (params r L).card := by
  have cert := (words_spec row large).1
  have empty : tag r=none → (params r L).card=0 := fun h => by rw [no_tag row h]; simp
  cases u <;> cases check : RegistryTiedForwardKernel.check r <;>
    cases h : tag r <;> simp [selectedWords,sig,RegistryUntiedSignature.keep,check,h,cert] <;>
    exact (empty h).symm

private theorem selected_in {u : Bool} {L : ℕ} {r : RequestRay} :
    selectedWords u L r ⊆ words L r := by
  unfold selectedWords
  split <;> simp

def price (B : ℕ) (M : ℚ) (H : Option ℚ) (e : Entry) : ℕ :=
  let s := sourceStart e.a e.o
  if M ≤ s then
    match H with
    | some h => count (weakGate (s*h)) (B-e.b) (fun _ => true)
    | none => 2^(B-e.b)
  else 0

private theorem take_fiber {S : Finset (List Bool)} {q R : ℕ} {core : List Bool}
    (size : ∀ w ∈ S, w.length=q+R) :
    (S.filter fun w => w.take q=core).card ≤ 2^R := by
  rw [←all_card]
  apply RegistrySpliceCounting.upper_fiber
  intro w hw _
  apply mem_all.mpr
  rw [List.length_drop,size w hw]
  omega

private theorem fiber_price {u : Bool} {B q : ℕ} {M : ℚ} {H : Option ℚ}
    {r : RequestRay} {core : List Bool} (large : 48 ≤ B) (row : r ∈ paperRequests.tail)
    (low : M ≤ RegistryWordCoreBounds.need core)
    (upper : ∀ h ∈ H.toList, slope core ≤ h) :
    ((selectedWords u (B+q) r).filter fun w => w.take q=core).card ≤
      ((sig u r).map (fun k => price B M H (pick k))).getD 0 := by
  cases hs : sig u r with
  | none => simp [selectedWords,hs]
  | some k =>
    have tagEq : tag r=some k := by
      cases u
      · exact hs
      · by_cases test : RegistryTiedForwardKernel.check r=true
        · simp [sig,RegistryUntiedSignature.keep,test] at hs
        · simpa [sig,RegistryUntiedSignature.keep,test] using hs
    have yes : accepts r=true := by
      cases h : accepts r <;> simp [tag,h] at tagEq ⊢
    have keq : pack (dyadic r) (bandLog r) (oddCount r)=k := by simpa [tag,yes] using tagEq
    obtain ⟨_,_,_,_,bsmall,asmall,_,_⟩ := of_decide_eq_true (RegistryCanonicalHistogram.row_valid row)
    obtain ⟨e,mem,pickEq,a,b,o⟩ := picked RegistryCanonicalHistogram.registry_perm row asmall yes (by omega)
    have pickK : pick k=e := by rw [←keq,pickEq]
    have data := words_spec row (by omega : 48 ≤ B+q)
    have len (w : List Bool) (hw : w ∈ selectedWords u (B+q) r) : w.length=q+(B-e.b) := by
      have t := data.2.1 w (selected_in hw)
      omega
    have weak (w : List Bool) (hw : w ∈ selectedWords u (B+q) r) : Weak (sourceStart e.a e.o) w := by
      simpa only [a,o] using data.2.2 w (selected_in hw)
    simp only [Option.map_some,Option.getD_some,pickK,price]
    by_cases valid : M ≤ sourceStart e.a e.o
    · rw [if_pos valid]
      cases H with
      | none => exact take_fiber len
      | some h =>
        have nonneg : 0 ≤ sourceStart e.a e.o := by unfold sourceStart height; positivity
        have up := mul_le_mul_of_nonneg_left (upper h (by simp)) nonneg
        exact RegistryPooledInputOutput.input_bound weak len up
    · rw [if_neg valid]
      have fail := (lt_of_not_ge valid).trans_le low
      apply Nat.le_of_eq
      exact RegistryPooledInputOutput.no_input weak fail

private theorem option_sum {α β : Type*} (xs : List α) (f : α → Option β) (p : β → ℕ) :
    (xs.map fun x => ((f x).map p).getD 0).sum = ((xs.filterMap f).map p).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h,ih]

theorem per_core {u : Bool} {B q : ℕ} {M : ℚ} {H : Option ℚ} {core : List Bool}
    (large : 48 ≤ B) (low : M ≤ RegistryWordCoreBounds.need core)
    (upper : ∀ h ∈ H.toList, slope core ≤ h) :
    (paperRequests.tail.map fun r => ((selectedWords u (B+q) r).filter fun w => w.take q=core).card).sum ≤
      ((paperRequests.tail.filterMap (sig u)).map fun k => price B M H (pick k)).sum := by
  rw [←option_sum]
  exact RegistryHistogramFold.sum_le _ _ _ (fun r hr => fiber_price large hr low upper)

private theorem length_take_q {u : Bool} {B q : ℕ} {r : RequestRay} {w : List Bool}
    (large : 48 ≤ B) (row : r ∈ paperRequests.tail) (hw : w ∈ selectedWords u (B+q) r) :
    w.take q ∈ all q := by
  have vb := of_decide_eq_true (RegistryCanonicalHistogram.row_valid row)
  have len := (words_spec row (by omega : 48 ≤ B+q)).2.1 w (selected_in hw)
  exact mem_all.mpr (List.length_take.trans (Nat.min_eq_left (by omega)))

private theorem sum_swap (xs : List RequestRay) (f : RequestRay → List Bool → ℕ) (S : Finset (List Bool)) :
    (xs.map fun r => ∑ core ∈ S, f r core).sum = ∑ core ∈ S, (xs.map fun r => f r core).sum := by
  induction xs with
  | nil => simp
  | cons r xs ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

theorem sum_fibers {B q C : ℕ} {u : Bool} (large : 48 ≤ B)
    (bound : ∀ core ∈ all q,
      (paperRequests.tail.map fun r => ((selectedWords u (B+q) r).filter fun w => w.take q=core).card).sum ≤
        C*((rowZeroBand (B+q)).filter fun x => label 22 q x=core).card) :
    (paperRequests.tail.map fun r => if u && RegistryTiedForwardKernel.check r then 0 else (params r (B+q)).card).sum ≤
      C*(rowZeroBand (B+q)).card := by
  have fit : Set.MapsTo (label 22 q) ↑(rowZeroBand (B+q)) ↑(all q) := by
    intro x hx
    apply mem_all.mpr
    unfold label
    simp [RegistryPhysicalWords.bits_length]
  calc
    _ = (paperRequests.tail.map fun r => (selectedWords u (B+q) r).card).sum := by
      apply congrArg List.sum
      exact List.map_congr_left (fun r hr => (incidence hr (by omega) u).symm)
    _ = (paperRequests.tail.map fun r => ∑ c ∈ all q,
        ((selectedWords u (B+q) r).filter fun w => w.take q=c).card).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro r hr
      exact Finset.card_eq_sum_card_fiberwise (fun w hw => length_take_q large hr hw)
    _ = ∑ core ∈ all q,
        (paperRequests.tail.map fun r => ((selectedWords u (B+q) r).filter fun w => w.take q=core).card).sum :=
      sum_swap _ _ _
    _ ≤ ∑ core ∈ all q, C*((rowZeroBand (B+q)).filter fun x => label 22 q x=core).card :=
      Finset.sum_le_sum bound
    _ = _ := by rw [←Finset.mul_sum,←Finset.card_eq_sum_card_fiberwise fit]

theorem forward_of_pool {L : ℕ}
    (bound : (paperRequests.tail.map fun r => if true && RegistryTiedForwardKernel.check r then 0 else (params r L).card).sum ≤
      3*(rowZeroBand L).card) :
    4*((actual L).filter paid).card ≤ 3*(actual L).card := by
  have parents := (Finset.card_le_card (eligible_cover L)).trans (union_bound L uncertainRows)
  have upper : ((actual L).filter paid).card ≤ 3*(rowZeroBand L).card :=
    (parents.trans_eq (sum_mask L paperRequests.tail)).trans (by simpa only [Bool.true_and] using bound)
  have sep : rowZeroBand L ⊆ (actual L).filter (fun B => ¬paid B) :=
    fun _ mem => Finset.mem_filter.mpr (eligible_zero mem)
  have size := Finset.card_le_card sep
  have add := Finset.card_filter_add_card_filter_not (s:=actual L) paid
  omega

theorem sparse_of_pool {L : ℕ}
    (bound : (paperRequests.tail.map fun r => if false && RegistryTiedForwardKernel.check r then 0 else (params r L).card).sum ≤
      6*(rowZeroBand L).card) : (actual L).card ≤ 7*(rowZeroBand L).card := by
  have allParents := actual_count L
  simp only [Bool.false_and,Bool.false_eq_true,if_false] at bound
  omega

#print axioms per_core
#print axioms sum_fibers
#print axioms forward_of_pool
#print axioms sparse_of_pool
end CollatzConjecture.RegistryPooledPhysicalInput
