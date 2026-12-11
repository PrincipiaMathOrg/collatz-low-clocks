import Collatz.Community.Ledger.OriginalDyadicPaidBlock
import Collatz.Community.Ledger.OriginalDyadicUpperExclusion
import Collatz.Community.Ledger.OriginalDyadicReferenceShort
import Collatz.Community.Ledger.OriginalSharedTowerResidualFamilies

/-! # Cofinal genuine fourth-residual parents with both original fees paid

At exact common-tower height 51 the ordinary partners pay the original
rank. Positive dyadic references exclude low-odd arrivals on the whole
block, and the short-word and long-word estimates handle the remaining
arrivals. Every parent retains the strict two-clock separation through
its entire bit horizon.
-/
namespace CollatzConjecture.OriginalDyadicPaidResidual

open Function Filter
open OriginalSinglePairReduction (upper Invariant Q)
open OriginalDyadicPaidBlock (origin spec)
open OriginalDyadicWordClearance (numerator positive64)
open OriginalFourthSharedTowerReduction (lowerStart upperStart)
open OriginalSharedTowerResidualFamilies (Site)
open OriginalUpperWindowDensity (Success sites)
open OriginalRowZeroTwelveShortPath (accepts)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open WidePaidDiophantine (CZRational23)
open OneFamilyChainEndToEnd (V)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 2200000

noncomputable def parent (m t : ℕ) := origin m+stride m*t

private theorem floor : ∀ᶠ m in atTop, 2^(1000*m) ≤ origin m :=
  (eventually_ge_atTop 200).mono fun _ hm=>(spec hm).1

private theorem short (K : ℕ) : ∀ᶠ m in atTop,K*(accepts m (origin m)).card ≤ count m := by
  filter_upwards [eventually_ge_atTop 200,OriginalDyadicReferenceShort.scaled 64 numerator K positive64] with m hm bound
  obtain ⟨large,phase,positions⟩:=spec hm
  apply bound _ large phase
  intro t ht y j yp paid _ hit
  obtain ⟨_,_,_,near,_⟩:=positions t ht
  have tall : OriginalDyadicUpperExclusion.center ≤ origin m+stride m*t := calc
    _ ≤ 2^105 := by decide +kernel
    _ ≤ 2^(1000*m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := large.trans (Nat.le_add_right ..)
  exact (OriginalDyadicUpperExclusion.more_odds tall (by omega : 66 ≤ 10*m)
    (near.of_dvd (pow_dvd_pow 3 (by omega : 10*m ≤ 10*m+1))) yp paid hit).le

/-- The original rank can pay both named representatives at this
actual fourth-residual parent. -/
def Paid (P : ℕ) : Prop := ∃ u,Site P 51 u ∧
  196609*lowerStart 51 u ≤ P ∧ 196609*upperStart 51 u ≤ P

private theorem transfer : ∀ᶠ m in atTop, ∀ t<count m,Success origin m t → Paid (parent m t) := by
  filter_upwards [eventually_ge_atTop 200] with m hm
  intro t ht no
  let P:=parent m t
  obtain ⟨cap,physical,_,_,div,exactHeight⟩:=(spec hm).2.2 t ht
  obtain ⟨u,mass⟩:=div
  change 8192*P+25=3^51*u at mass
  have res:=OriginalJointReturnResidual.scaled physical.large le_rfl physical.profile physical.live
    cap (D:=0) (by omega) rfl no
  have step:=OriginalFourthSharedTowerReduction.paired physical.binary (by decide : 8 ≤ 51) mass
  exact ⟨u,⟨physical,res,mass,exactHeight,step⟩,OriginalFourthSharedTowerReduction.prices
    physical.binary (by decide : 51 ≤ 51) mass⟩

/-- Relative to all consecutive indices in the constructed complete
blocks, the limiting fraction of paid genuine fourth-residual inputs is one. -/
theorem share (cz : CZRational23) :
    Tendsto (fun m=>((sites (fun m t=>Paid (parent m t)) m).card:ℝ)/(count m:ℝ)) atTop (nhds 1) :=
  OriginalUpperWindowDensity.share cz origin floor short _ transfer

theorem cofinal (cz : CZRational23) (L : ℕ) : ∃ P>L,Paid P := by
  obtain ⟨m,_,t,_,high,_,paid⟩:=OriginalUpperWindowDensity.cofinal cz origin floor short _ transfer L
  exact ⟨parent m t,high,paid⟩

theorem Paid.callback {P : ℕ} (h : Paid P) {I : ℕ→Prop} (inv : Invariant I)
    (below : TriplingAgreementBelowWith V I P) : (I P ↔ I 1) ∧ (I (upper P) ↔ I 1) ∧ Q I P := by
  obtain ⟨u,site,_⟩:=h
  exact OriginalFourthSharedTowerReduction.callback site.physical.binary (by decide : 51 ≤ 51)
    site.power site.sparse inv below

#print axioms share
#print axioms cofinal
#print axioms Paid.callback
end CollatzConjecture.OriginalDyadicPaidResidual
