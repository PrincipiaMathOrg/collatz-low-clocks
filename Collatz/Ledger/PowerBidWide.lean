import Collatz.Ledger.PowerBidDepth12
import Collatz.Ledger.PowerBidLedger

/-!
# The two remaining unmarked depth-12 buyers

Eleven owner progressions shared by one rank. The heights of the
selected owners, the actual calls, and disjointness from all 68 flags
are checked on both affine parameters. No request may be displaced
to any address on the 4096 slice.
-/
namespace CollatzConjecture.PowerBidWide
open PowerOwnerBids (Request key weight)
open PowerBidPaths (Owners Checks)
open PowerBidDepth12 (Free Slice)
open PowerBidGuards (Safe)
open PowerDepth12Protocol (wide On)
open PowerOwnerRelease (price)
open Row314CommonRank (parent Below Guard)
open Row314CriticalTransfer (Active Inv Distinct)
open Row314TwoFamilyIndependentFootprints (Shield)
open PowerThreadPair (Marked)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Chain Hop)
set_option maxRecDepth 64000
set_option maxHeartbeats 160000000
set_option exponentiation.threshold 8192

def left : Chain :=
  ⟨⟨1354539073618,1320903770112⟩,26,[
    ⟨⟨1149175510590345398578,1120639702477855260672⟩,false,62,62⟩,
    ⟨⟨1292822449414135902514,1260719665287587168256⟩,false,59,59⟩,
    ⟨⟨1149175510590330261298,1120639702477855260672⟩,true,62,62⟩,
    ⟨⟨1227171309401358286642,1196698744784701882368⟩,false,51,51⟩,
    ⟨⟨1149175510587089717554,1120639702477855260672⟩,true,62,62⟩,
    ⟨⟨1149175510586660307250,1120639702477855260672⟩,true,62,62⟩,
    ⟨⟨1149175510586660325682,1120639702477855260672⟩,true,62,62⟩],26⟩

def right : Chain :=
  ⟨⟨2023144685650,1320903770112⟩,26,[
    ⟨⟨1716412890856876042546,1120639702477855260672⟩,false,62,62⟩,
    ⟨⟨1716412890856876411186,1120639702477855260672⟩,true,62,62⟩,
    ⟨⟨1716412890853030970674,1120639702477855260672⟩,true,62,62⟩,
    ⟨⟨1716412890853025431858,1120639702477855260672⟩,true,62,62⟩],26⟩

def menu := [left,right]
def chosen := Owners menu
noncomputable abbrev rank := weight chosen
abbrev floorRatio : ℕ := 848388601

theorem checked : Checks floorRatio menu := by unfold Checks;decide +kernel

private def rowsFree (e : Hop) : Bool := e.form |> fun f =>
  PowerBidDepth12.rows.all (fun t => decide (ThreeHeightSixGateCertificates.Avoids
    (value t.form t.residue) (t.form.slope*t.period) f.slope (f.constant%f.slope)))

theorem checked_free : menu.all (fun c => c.hops.all (fun e =>
    rowsFree e))=true := by decide +kernel

theorem safe : Safe chosen := PowerBidPaths.safe checked

theorem free : Free chosen := by
  rintro _ ⟨c,p,e,q,n,rfl⟩
  exact PowerBidDepth12.away (List.all_eq_true.mp (List.all_eq_true.mp checked_free c p) e q) n

variable {b h t : ℕ} {P : ℕ → Prop}

theorem distinct : Distinct rank := PowerOwnerBids.distinct chosen

theorem pay (hit : On wide b) (inv : Inv P) : Below rank P b → Q P b := by
  obtain ⟨r,mem,n,rfl⟩:=hit
  simp only [wide,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact PowerBidPaths.pay (c:=left) checked List.mem_cons_self n inv
  exact PowerBidPaths.pay (c:=right) checked (by simp [menu]) n inv

theorem no_wide (hit : On wide b) : ¬Active rank b := by
  rintro ⟨_,P,inv,low,bad⟩
  exact bad (pay hit inv low)

theorem inherited (act : Active rank b) (addr : Slice b) : Active price b :=
  PowerBidDepth12.old_active free addr act

theorem no_high (act : Active rank (parent h)) : ¬2^13 ∣ h :=
  fun dv => (PowerBidGuards.retain safe act).1 (PowerDepth13Money.at_parent.mpr dv)

theorem no_shield (act : Active rank (parent (2^12*(2*t+1)))) :
    ¬Shield (parent (2^12*(2*t+1))) := by
  have earlier := inherited act (PowerBidDepth12.at_parent.mpr (dvd_mul_right _ _))
  intro sh
  exact no_wide (PowerDepth12Cut.shield_at_price earlier sh) act

theorem split {h : ℕ} (dv : 2^12 ∣ h) (off : ¬2^13 ∣ h) : ∃ t, h=2^12*(2*t+1) := by
  obtain ⟨k,rfl⟩:=dv
  refine ⟨k/2,?_⟩
  omega

theorem retained (act : Active rank (parent h)) (dv : 2^12 ∣ h) :
    Active price (parent h) ∧ ¬2^13 ∣ h ∧ Marked (parent h) ∧ ¬Shield (parent h) := by
  have prev:=inherited act (PowerBidDepth12.at_parent.mpr dv)
  have high:=no_high act
  obtain ⟨t,rfl⟩:=split dv high
  exact ⟨prev,high,(PowerStockShield.branch prev).resolve_right (no_shield act),no_shield act⟩

theorem shield_paid (inv : Inv P) (dv : 2^12 ∣ h) (sh : Shield (parent h)) :
    Below rank P (parent h) → Q P (parent h) := by
  intro low
  by_contra bad
  have act : Active rank (parent h) := ⟨⟨by unfold parent;omega,by unfold parent;omega⟩,P,inv,low,bad⟩
  exact (retained act dv).2.2.2 sh

#print axioms checked
#print axioms checked_free
#print axioms safe
#print axioms free
#print axioms distinct
#print axioms pay
#print axioms no_wide
#print axioms inherited
#print axioms no_high
#print axioms no_shield
#print axioms split
#print axioms retained
#print axioms shield_paid
end CollatzConjecture.PowerBidWide
