import Collatz.Community.Ledger.SourceWalletOrbit
import Collatz.Community.Ledger.SecondPaperSourceResidue
import Collatz.Community.Ledger.HardSquareOrbitReceipt

/-! The second original paper progression always lies outside the same-parent strip.
    Its lower physical arm reaches its own source in five shortcuts. -/
namespace CollatzConjecture.SecondSourceOrbitWitness
open Function TriplingOrbitComponentResidual TriplingMersenneSupport TriplingOneFamilySparseRequests
open MarkedBandSources (LiveAt)
open OneFamilyComponentMinimum (HasSmaller)
open TriplingForwardBandResidual (ResidualBand)
open SecondPaperSourceResidue (sourceAt parentAt second second_paper only_source)

/-- Five actual forward steps from the lower physical arm give the source itself. -/
theorem lower_clock (t : ℕ) : shortcutStep^[5] (parentAt t)=sourceAt t := by
  change shortcutStep^[5] (136522+73728*t)=12799+6912*t
  rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^5 ∣ 73728)]
  rfl

private theorem prior_price (t : ℕ) : OrientedUpperReceipt.Priced (sourceAt t) (parentAt t) :=
  Or.inl ⟨⟨0,5,(lower_clock t).symm⟩,by unfold sourceAt parentAt; omega⟩

/-- Every cofactor on this entire paper progression lies on the unforced side of the old strip. -/
theorem prior_iff (t : ℕ) : OrbitStripSources.PricedSource paperRequests (sourceAt t) ↔
    drops (sourceAt t) (sourceAt t).size (sourceAt t)=false ∧ ResidualBand (parentAt t) := by
  constructor
  · rintro ⟨_,C,⟨r,mem,j,src,par,live⟩,_,band,_,_,_⟩
    obtain ⟨row,offset⟩ := only_source mem src
    subst r
    subst j
    change parentAt t=C at par
    exact ⟨live,par.symm ▸ band⟩
  · rintro ⟨live,band⟩
    have occurs : LiveAt paperRequests (sourceAt t) (parentAt t) := ⟨second,second_paper,t,rfl,rfl,live⟩
    exact ⟨by unfold sourceAt; omega,parentAt t,occurs,(MarkedBandSources.sparse_iff_live_source _).mpr ⟨_,occurs⟩,
      band,prior_price t,by unfold sourceAt parentAt; omega,Or.inr (by unfold sourceAt parentAt; omega)⟩

/-- The new ordinary comparison always tests this same uniquely determined physical parent. -/
theorem source_iff (t : ℕ) : SourceWalletOrbit.SourceWith OrientedUpperReceipt.Priced paperRequests (sourceAt t) ↔
    drops (sourceAt t) (sourceAt t).size (sourceAt t)=false ∧ ResidualBand (parentAt t) ∧
      ¬SourceWalletOrbit.Accept (sourceAt t) (parentAt t) (parentAt t^2) := by
  constructor
  · rintro ⟨_,C,⟨r,mem,j,src,par,live⟩,_,band,_,_,miss⟩
    obtain ⟨row,offset⟩ := only_source mem src
    subst r
    subst j
    change parentAt t=C at par
    subst C
    exact ⟨live,band,miss⟩
  · rintro ⟨live,band,miss⟩
    have occurs : LiveAt paperRequests (sourceAt t) (parentAt t) := ⟨second,second_paper,t,rfl,rfl,live⟩
    exact ⟨by unfold sourceAt; omega,parentAt t,occurs,(MarkedBandSources.sparse_iff_live_source _).mpr ⟨_,occurs⟩,
      band,prior_price t,by unfold sourceAt parentAt; omega,miss⟩

private theorem capped_paid {n M : ℕ} (a : Fin M) (k : ℕ)
    (cap : ∀ i ≤ k, shortcutStep^[i] (value a)≤ M) (price : shortcutStep^[k] (value a)<n) :
    SourceWalletOrbit.Paid n a := by
  refine ⟨stopped^[k] a,?_,reaches_iterate_stopped a k⟩
  rwa [value_iterate_stopped a k cap]

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Both ordinary paths separately exhibit smaller positive vertices at the actual square cap. -/
theorem physical_payments :
    shortcutStep^[21] 136522=11533 ∧ shortcutStep^[13] 1228697=12149 ∧
    ∃ a b : Fin (136522^2), value a=136522 ∧ value b=upper 136522 ∧
      SourceWalletOrbit.Paid 12799 a ∧ SourceWalletOrbit.Paid 12799 b := by
  have low : shortcutStep^[21] 136522=11533 := by decide +kernel
  have high : shortcutStep^[13] 1228697=12149 := by decide +kernel
  let a := vertex (M:=136522^2) 136522 (by decide) (by decide)
  let b := vertex (M:=136522^2) 1228697 (by decide) (by decide)
  have lowCap : ∀ i : Fin 22, shortcutStep^[i.val] 136522≤492074 := by decide +kernel
  have hiCap : ∀ i : Fin 14, shortcutStep^[i.val] 1228697≤2073428 := by decide +kernel
  refine ⟨low,high,a,b,by simp [a],by simp [b,upper],capped_paid a 21 ?_ ?_,capped_paid b 13 ?_ ?_⟩
  · intro i hi
    simpa only [a,value_vertex] using (lowCap ⟨i,by omega⟩).trans (by decide : 492074≤136522^2)
  · simp only [a,value_vertex,low]; decide
  · intro i hi
    simpa only [b,value_vertex] using (hiCap ⟨i,by omega⟩).trans (by decide : 2073428≤136522^2)
  · simp only [b,value_vertex,high]; decide

/-- A strict loss from the prior square-strip source predicate, on the unforced branch.
    This live paper source has an explicit smaller ordinary mate at clock 16. -/
theorem strict_at_12799 : OrbitStripSources.PricedSource paperRequests 12799 ∧
    ¬SourceWalletOrbit.SourceWith OrientedUpperReceipt.Priced paperRequests 12799 ∧ HasSmaller 12799 := by
  have band : ResidualBand 136522 := by
    by_contra outside
    obtain ⟨⟨y,pos,paid,_⟩,_⟩ := SameSourceBandReduction.outside_wallet_labels
      (P:=fun _ => True) (fun _ => Iff.rfl) (B:=136522) (by decide) outside
    omega
  refine ⟨(prior_iff 0).mpr ⟨by decide +kernel,band⟩,?_,11533,by decide,by decide,16,0,by decide +kernel⟩
  intro new
  obtain ⟨_,_,a,b,lo,hi,arms⟩ := physical_payments
  exact ((source_iff 0).mp new).2.2 ⟨a,b,lo,hi,Or.inr arms⟩

#print axioms lower_clock
#print axioms prior_iff
#print axioms source_iff
#print axioms strict_at_12799
end CollatzConjecture.SecondSourceOrbitWitness

namespace CollatzConjecture.HardSquareSourceComparison
open HardSquareOrbitReceipt TriplingMersenneSupport
open TiedPaperSourceResidue (sourceAt only_source)
open OneFamilyComponentMinimum (HasSmaller)
open TriplingOneFamilySparseRequests
/-- Genuine strictness at an actual original *orbit-component* residual, not only a band parent. -/
theorem source_strict : OrbitStripSources.PricedSource paperRequests N ∧
    ¬SourceWalletOrbit.SourceWith OrientedUpperReceipt.Priced paperRequests N ∧ HasSmaller N := by
  refine ⟨(OrbitStripSources.first_row_iff 500).mpr ⟨live,physical_residual.2,by decide⟩,?_,
    270271,by decide,by decide,5,16,upper_mate.2.2.trans upper_mate.2.1.symm⟩
  rintro ⟨_,C,⟨r,mem,j,src,par,_⟩,_,_,_,_,miss⟩
  have target : source r j=sourceAt 500 := src
  obtain ⟨r0,t⟩ := only_source mem target
  subst r
  subst j
  change B=C at par
  subst C
  obtain ⟨a,b,lo,hi,receipt⟩ := both_arms_paid
  exact miss ⟨a,b,lo,hi,Or.inr receipt⟩


#print axioms source_strict
end CollatzConjecture.HardSquareSourceComparison
