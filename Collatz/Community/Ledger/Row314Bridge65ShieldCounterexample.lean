import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneBooks
import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314Bridge65ShieldTables

namespace CollatzConjecture.Row314Bridge65ShieldCounterexample
open ThreeHeightSixGateCertificates (Form value Gate)

/-- The fifth H65 helper form at parameter 4956 lies in the stock Shield,
contradicting the proposed exclusion `Row314Bridge65Shield.not_shield`.
The rebooked seed is `LegacyH1` through companion book `b2187_1274` gate 10;
the carry-six seed is the `CheapSix` donor `replace729_714` ticket 0 through
an `Edge` of the same book. -/
theorem shield_helper5_4956 : Row314TwoFamilyIndependentFootprints.Shield
    (value ⟨1199615579601535378, 1297036692682702848⟩ 4956) := by
  apply Row314CarrySixShield.Shield.seed (R := Row314TwoFamilyIndependentFootprints.CheapSix)
  · apply Row314RebookedFootprints.Shield.seed
    refine Or.inl ⟨by decide +kernel, Row314FootRank.b2187_1274,
      Row314FootRank.CompanionBook.of2187_1274, by decide +kernel,
      Row314FootRank.b2187_1274[10], List.getElem_mem _, by decide +kernel⟩
  · right
    refine ⟨1240222504728988594, ?_, ?_⟩
    · refine Or.inl ⟨by decide +kernel, Row314IndependentOwnOne.replace729_714,
        Row314TwoFamilyIndependentOne.Used.breplace729_714,
        Row314IndependentOwnOne.replace729_714[0], List.getElem_mem _, 8213669091,
        by decide +kernel⟩
    · refine ⟨⟨15949234, 10077696⟩, Row314FootRank.b2187_1274,
        Row314CarrySix.Book.b2187_1274, Row314FootRank.b2187_1274[10], List.getElem_mem _,
        123066076285, by decide +kernel, by decide +kernel⟩

#print axioms shield_helper5_4956

end CollatzConjecture.Row314Bridge65ShieldCounterexample
