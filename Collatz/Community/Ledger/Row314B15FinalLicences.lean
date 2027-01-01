import Collatz.Community.Ledger.Row314B15LicensedOriginal

namespace CollatzConjecture.Row314B15FinalLicences
open Row314B15LicensedParent (buyer source lower18 lower19)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old L)
open ThreeLowPairRank (Q)

/-- Gate 20, with ticket 0 in replace729_70 at index 95 + 729*v. -/
theorem shield1078 (v : ℕ) : Shield (buyer (1078 + 8192*v)) :=
  Row314B15LicensedParent.shield20_of_cheap _ (Row314B15LicensedParent.cheap v)

/-- Ticket 12 in replace2187_1004 is evaluated at its nonnegative source index. -/
theorem cheap14547 (v : ℕ) : CheapSix (source (14547 + 262144*v)) := by
  left
  refine ⟨by dsimp [source]; omega,
    Row314IndependentOwnOne.replace2187_1004, .breplace2187_1004,
    ⟨⟨⟨1762583986,1207959552⟩,27,false⟩,0,1⟩,
    List.mem_of_getElem? (i := 12) rfl, 39 + 729*v, ?_⟩
  change 6258610 + 3359232*(14547 + 262144*v) = 1762583986 + 1207959552*(39 + 729*v)
  omega

theorem shield14547 (v : ℕ) : Shield (buyer (14547 + 262144*v)) :=
  Row314B15LicensedParent.shield20_of_cheap _ (cheap14547 v)

theorem price14547 (v : ℕ) :
    old (buyer (14547 + 262144*v)) = L * buyer (14547 + 262144*v) :=
  Row314B15LicensedOriginal.original_stock _ (cheap14547 v)

theorem purchased14547 {P : ℕ → Prop} (v : ℕ)
    (below : Below old P (buyer (14547 + 262144*v))) :
    Q P (lower18 (14547 + 262144*v)) ∧ Q P (lower19 (14547 + 262144*v)) :=
  Row314B15LicensedOriginal.purchased _ (cheap14547 v) below

end CollatzConjecture.Row314B15FinalLicences
