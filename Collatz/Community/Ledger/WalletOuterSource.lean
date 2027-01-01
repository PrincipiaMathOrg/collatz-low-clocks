import Collatz.Community.Ledger.WalletOuterOnlySite
import Collatz.Community.Ledger.WalletOuterOwner
import Collatz.Community.Ledger.Row314NeighbourSources
import Collatz.Community.Ledger.Row314CompFiveLocate
namespace CollatzConjecture.WalletOuterSource
open Row314CommonRank (parent)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314ResidualBuyerRank (Source)
open Row314CompFiveData (header)
open ThreeHeightSixGateCertificates (value)
open RayFortyClass1841 (Mark)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

def B (u : ℕ) := 149085777682+260919263232*u

private theorem claim : (header 4244).map (fun z=>(z.form.constant,z.form.slope)) =
    some (8448562,8957952) := by decide +kernel

theorem unmarked (extra : ℕ→Prop) (u : ℕ) : ¬Mark extra (B u) :=by
  rintro ⟨_,h,_,res,five,⟨z,pick,used,_⟩,_⟩
  obtain ⟨idx,phase⟩:=WalletOuterOnlySite.site used (by unfold B;omega)
  obtain ⟨w,hw,head,physical,_⟩:=Row314CompFiveLocate.pick_spec (h/8)
  obtain rfl : z=w := Option.some.inj (pick.symm.trans hw)
  rw [idx] at head
  have pair := claim
  rw [head, Option.map_some] at pair
  have fields := Prod.mk.inj (Option.some.inj pair)
  have own : parent h=WalletOuterOwner.point (z.parameter/65536) :=by
    dsimp only [value] at physical
    rw [fields.1,fields.2] at physical
    unfold parent WalletOuterOwner.point WalletOuterOwner.base WalletOuterOwner.step
    omega
  have keep : Keep (parent h) :=by
    rcases res.1 with ⟨even,_⟩|⟨_,held⟩
    · omega
    · exact held
  rw [own] at keep
  exact WalletOuterOwner.no_keep _ keep

theorem shield_location (u : ℕ) (sh : Shield (B u)) : u%9=4 :=by
  have h : Row314NeighbourShield.large (B u) :=by unfold B Row314NeighbourShield.large;omega
  obtain ⟨v,eq,_⟩:=(Row314NeighbourShield.large_iff h).mp sh
  have small:=Row314NeighbourShield.gate_chart v
  rw [←eq] at small
  unfold B at small
  omega

theorem off_source {h u : ℕ} (eq : parent h=B u) (off : u%9≠4) : ¬Source h :=by
  intro src
  rcases src.stalled with ⟨_,sh⟩|⟨m,_⟩
  · exact off (shield_location u (eq ▸ sh))
  · exact unmarked Extra u (eq ▸ m)

theorem axis {h u : ℕ} (eq : parent h=B u) (src : Source h) :
    ∃ z,parent h=Row314NeighbourSources.axis z ∧ Row314NeighbourSources.Live z :=by
  have tight : u%9=4 := by_contra fun bad=>off_source eq bad src
  apply Row314NeighbourSources.source_axis src
  rw [eq]
  unfold Row314NeighbourSources.Slice B
  omega
theorem necessary {h u : ℕ} (eq : parent h=B u) (src : Source h) :
    u%27=22 ∧ 103≤u :=by
  obtain ⟨z,hz,live⟩:=axis eq src
  have low:=Row314NeighbourSources.live_lower live
  rw [eq] at hz
  unfold B Row314NeighbourSources.axis at hz
  omega

theorem outer_unmarked (extra : ℕ→Prop) (u : ℕ) :
    ¬Mark extra (410005040914+782757789696*u) :=by
  rw [show 410005040914+782757789696*u=B (1+3*u) by unfold B;ring]
  exact unmarked extra _
#print axioms necessary
#print axioms unmarked
#print axioms off_source
#print axioms axis
end CollatzConjecture.WalletOuterSource
