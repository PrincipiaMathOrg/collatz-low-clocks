import Collatz.Community.Ledger.PowerThreadLine

/-!
# The full ternary chart via the height-one Shield condition

The chart meets just one Foot gate. Its entire intersection is the already
purchased power-window ray. Outside that ray the original price admits the
unshielded comparison, so no further ternary tree is needed.
-/
namespace CollatzConjecture.PowerThreadClass
open ThreeHeightSixGateCertificates (Gate Avoids)
open Row314FootRank (CompanionBook Foot)
open Row314CommonRank (Below parent)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314ResidualBuyerRank (rank Source)
open PowerThreadLine (Joined Separated)
open PowerThreadPair (ray Marked)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxHeartbeats 120000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 4096

def B (s : ℕ) := 8481923924050 + 9393093476352*s

def test (g : Gate) : Bool :=
  decide (Avoids 8481923924050 9393093476352 g.form.slope
      (g.form.constant%g.form.slope) ∨
    (g.form.slope=11019960576 ∧ g.form.constant%g.form.slope=7621830226))

theorem books {gs : List Gate} (h : CompanionBook gs) : gs.all test=true := by
  cases h <;> decide +kernel

theorem address {s : ℕ} (a : B s%11019960576=7621830226) :
    s%19683=13495 := by
  unfold B at a
  have eq : 15136142+16777216*s =
      19683*((8481923924050+9393093476352*s)/11019960576) := by omega
  have h : 15136142+16777216*s ≡ 15136142+16777216*13495 [MOD 19683] := by
    rw [eq]
    change (19683*_)%19683=0
    exact Nat.mul_mod_right _ _
  have v : s ≡ 13495 [MOD 19683] :=
    Nat.ModEq.cancel_left_of_coprime (show Nat.gcd 19683 16777216=1 by decide)
      (Nat.ModEq.add_left_cancel' 15136142 h)
  exact v

theorem narrow {s : ℕ} (h : Foot (B s)) : s%19683=13495 := by
  obtain ⟨gs,book,g,mem,met⟩:=h
  have testg : test g=true := List.all_eq_true.mp (books book) g mem
  unfold test at testg
  rcases of_decide_eq_true testg with off | ⟨eq,r⟩
  · exact (avoids_at off s met).elim
  apply address
  rw [← eq, met]
  exact r

theorem shield {s : ℕ} (h : Shield (B s)) : s%19683=13495 :=
  narrow (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset h))

theorem along {s : ℕ} (h : s%19683=13495) : B s=ray (s/19683) := by
  unfold B ray
  omega

theorem unmarked (s : ℕ) : ¬Marked (B s) :=
  PowerThreadMask.unmarked Extra (by unfold B;omega)

theorem source {h s : ℕ} (src : Source h) (e : parent h=B s) :
    s%19683=13495 := by
  have st:=src.stalled
  rw [e] at st
  rcases st with ⟨_,sh⟩|⟨mark,_⟩
  · exact shield sh
  exact (unmarked s mark).elim

theorem joined (s : ℕ) : Joined (B s) := by
  by_cases sh : Shield (B s)
  · rw [along (shield sh)]
    exact PowerThreadLine.connected _
  apply PowerThreadLine.by_old.mpr
  apply (Row314FundedBasin.supports_iff_path ..).mp
  intro P inv low
  have own : Row314OwnTwoLift.OwnOne (B s) := by
    unfold Row314OwnTwoLift.OwnOne B
    constructor <;> omega
  exact Row314OwnerFloorDiscount.unmarked_unshielded (extra:=Extra)
    inv own sh (unmarked s) low

theorem entire (s : ℕ) {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    Below rank P (B s) → Q P (B s) :=
  PowerThreadLine.by_rank.mp (joined s) P inv

theorem avoids {h : ℕ} (bad : Separated h) (s : ℕ) : parent h≠B s := by
  intro e
  apply bad.2
  rw [e]
  exact joined s

theorem outside {h : ℕ} (bad : Separated h) :
    parent h%9393093476352≠8481923924050 := by
  intro hit
  apply avoids bad (parent h/9393093476352)
  unfold B
  omega

open Row314FootRank (b729_504)
open Row314IndependentOwnOne (replace2187_1855)

def caller (n : ℕ) := 38642974664626+56358560858112*n

theorem cheap (n : ℕ) : Row314TwoFamilyIndependentFootprints.CheapSix (caller n) := by
  refine Or.inl ⟨by unfold caller;omega, replace2187_1855, .breplace2187_1855,
    replace2187_1855[6], List.getElem_mem .., 497+729*n, ?_⟩
  change caller n=220197234610+77309411328*(497+729*n)
  unfold caller
  omega

theorem demand (n : ℕ) : Row314CarrySix.Edge (caller n) (ray n) := by
  refine ⟨⟨5682610,3359232⟩,b729_504,.b729_504,
    b729_504[8],List.getElem_mem ..,11503513+16777216*n,?_,?_⟩
  · change caller n=5682610+3359232*(11503513+16777216*n)
    unfold caller
    omega
  change ray n=18641790802+11019960576*(11503513+16777216*n)
  unfold ray
  omega

theorem real (n : ℕ) : Shield (ray n) := by
  have leg : Row314RebookCompSix.LegacyH1 (ray n) := by
    refine ⟨by unfold ray;omega, b729_504,.of729_504,by decide +kernel,
      b729_504[8],List.getElem_mem ..,?_⟩
    change ray n%11019960576=7621830226
    unfold ray
    omega
  exact .seed (.seed (.inl leg)) (.inr ⟨caller n,cheap n,demand n⟩)

theorem shield_iff (s : ℕ) : Shield (B s) ↔ s%19683=13495 := by
  refine ⟨shield,fun h => ?_⟩
  rw [along h]
  exact real _

theorem foot_iff (s : ℕ) : Foot (B s) ↔ s%19683=13495 := by
  refine ⟨narrow,fun h => ?_⟩
  exact Row314RebookedFootprints.shield_foot
    (Row314CarrySixShield.subset ((shield_iff _).mpr h))

theorem stalled_iff (extra : ℕ → Prop) (s : ℕ) :
    Row314FloorSourceJointFrontier.Stalled extra (B s) ↔ s%19683=13495 := by
  have off : ¬Row314NestedSiblingRule.Mark extra (B s) :=
    PowerThreadMask.unmarked extra (by unfold B;omega)
  constructor
  · rintro (⟨_,sh⟩|⟨m,_⟩)
    · exact shield sh
    exact (off m).elim
  exact fun h => .inl ⟨off,(shield_iff s).mpr h⟩

#print axioms cheap
#print axioms demand
#print axioms real
#print axioms shield_iff
#print axioms foot_iff
#print axioms stalled_iff

#print axioms books
#print axioms address
#print axioms narrow
#print axioms shield
#print axioms along
#print axioms unmarked
#print axioms source
#print axioms joined
#print axioms entire
#print axioms avoids
#print axioms outside
end CollatzConjecture.PowerThreadClass
