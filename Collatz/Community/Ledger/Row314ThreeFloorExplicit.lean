import Collatz.Community.Ledger.Row314MiddleFootprints

namespace CollatzConjecture.Row314ThreeFloorExplicit
open Row314TariffBottom (parent)
open Row314LocalizedFootprints (LowDonors)
set_option maxRecDepth 30000

/-- At a companion-five height off the special class and off the 1007 mod 1728 ray,
neither the Middle image clause nor the Legacy clause can fire. -/
theorem not_image {h : ℕ} (leg : h%1728≠1007) :
    ¬Row314StratifiedPrice.Image Row314FootRank.Foot (parent h) := by
  rintro ⟨t,e,_⟩
  change 82+288*h=82+288*(1007+1728*t) at e
  omega

theorem not_legacy {h : ℕ} (leg : h%1728≠1007) : ¬Row314MiddleLegacy.Legacy (parent h) := by
  rintro ⟨t,e,_⟩
  change 82+288*h=82+288*(1007+1728*t) at e
  omega

/-- Kept at a companion-five parent outside Floor and the other three helper menus is exactly Foot and SixDonor. -/
theorem kept_iff {h : ℕ} (cls : h%8=7) (sp : h%32768≠20871) (leg : h%1728≠1007)
    (floor : ¬Row314StratifiedPrice.Floor LowDonors (parent h))
    (five : ¬Row314MiddleOwnOne.FiveDonor (parent h))
    (img : ¬Row314RaisedFiveLower.MiddleImages (parent h)) :
    Row314MiddleFootprints.Kept (parent h) ↔
      Row314FootRank.Foot (parent h) ∧ Row314MiddleFootprints.SixDonor (parent h) := by
  have nr : ¬Row314OwnThreeFourFive.Raised (parent h) := by
    unfold Row314OwnThreeFourFive.Raised parent
    omega
  have res : (parent h)%2304=2098 := by unfold parent; omega
  constructor
  · rintro ⟨keep,np⟩
    rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep with low|mid
    · exact absurd low floor
    refine ⟨mid.resolve_right (not_image leg),?_⟩
    by_contra s
    apply np
    refine ⟨res,nr,mid,floor,?_⟩
    rintro (a|a|a|a)
    · exact s a
    · exact five a
    · exact img a
    · exact not_legacy leg a
  · rintro ⟨foot,s⟩
    exact ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (Or.inr (Or.inl foot)),
      fun p => p.2.2.2.2 (Or.inl s)⟩

/-- The generic three-Floor bridge: Explicit iff Foot and SixDonor. -/
theorem explicit_iff {h : ℕ} (cls : h%8=7) (sp : h%32768≠20871) (six : ¬Row314CompSixCuts.Six h)
    (chk : ¬Row314TwoFamilyIndependentFootprints.Checked h) (leg : h%1728≠1007)
    (floor : ¬Row314StratifiedPrice.Floor LowDonors (parent h))
    (five : ¬Row314MiddleOwnOne.FiveDonor (parent h))
    (img : ¬Row314RaisedFiveLower.MiddleImages (parent h)) :
    Row314MiddleFootprints.Explicit h ↔
      Row314FootRank.Foot (parent h) ∧ Row314MiddleFootprints.SixDonor (parent h) := by
  constructor
  · rintro ⟨tight,_,_,_⟩
    rcases tight with ⟨e,_⟩|⟨_,k⟩
    · omega
    exact (kept_iff cls sp leg floor five img).mp k
  · intro hk
    exact ⟨Or.inr ⟨cls,(kept_iff cls sp leg floor five img).mpr hk⟩,sp,six,chk⟩

/-- Same statement phrased for a caller B=82+288h with B%2304=2098. -/
theorem explicit_iff_caller {B : ℕ} (row : B%2304=2098) (sp : ((B-82)/288)%32768≠20871)
    (six : ¬Row314CompSixCuts.Six ((B-82)/288))
    (chk : ¬Row314TwoFamilyIndependentFootprints.Checked ((B-82)/288)) (leg : ((B-82)/288)%1728≠1007)
    (floor : ¬Row314StratifiedPrice.Floor LowDonors B)
    (five : ¬Row314MiddleOwnOne.FiveDonor B)
    (img : ¬Row314RaisedFiveLower.MiddleImages B) :
    Row314MiddleFootprints.Explicit ((B-82)/288) ↔
      Row314FootRank.Foot B ∧ Row314MiddleFootprints.SixDonor B := by
  generalize hd : (B-82)/288 = h at *
  have cls : h%8=7 := by omega
  have e : B = parent h := by unfold parent; omega
  subst e
  exact explicit_iff cls sp six chk leg floor five img

#print axioms kept_iff
#print axioms explicit_iff
#print axioms explicit_iff_caller
end CollatzConjecture.Row314ThreeFloorExplicit
