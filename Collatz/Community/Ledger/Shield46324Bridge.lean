import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314TwoFamilyLower
import Collatz.Community.Ledger.Row314RebookCompSixCore
import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314OwnTwoLift

/- (46,324) Shield subcylinder receipts, n-57b6cb90c1.
LegacyH1/Rebooked Shield on all 8 Foot classes; current TwoFamily Shield
on SixImages subclasses (CheapSix caller edge). No callback discharged. -/
namespace CollatzConjecture.Shield46324
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 40000
def c (t : Nat) : Nat := 5332114 + 10616832*t
def B (t : Nat) : Nat := 9479314 + 18874368*t

theorem legacy_729_54 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (35204+32768*u)) := by
  refine ⟨by unfold c; omega, _, .of729_54, by decide +kernel,
    Row314FootRank.b729_54[1]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (35204+32768*u) % 347892350976 = 373760285842 % 347892350976
  unfold c; omega
theorem rebooked_shield_729_54 (u : Nat) :
    Row314RebookedFootprints.Shield (c (35204+32768*u)) :=
  .seed (.inl (legacy_729_54 u))
theorem foot_729_54 (u : Nat) : Row314FootRank.Foot (c (35204+32768*u)) :=
  Row314RebookCompSix.legacy_foot (legacy_729_54 u)
theorem shield_729_54 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (14879108+16777216*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (14879108+16777216*v)) := by
    have h := legacy_729_54 (453+512*v)
    rwa [show 35204+32768*(453+512*v) = 14879108+16777216*v by ring] at h
  have edge : Row314CarrySix.Edge (1525341106+1719926784*v) (c (14879108+16777216*v)) := by
    refine ⟨_, _, .b729_54, Row314FootRank.b729_54[1]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 453+512*v, ?_, ?_⟩
    · change 1525341106+1719926784*v = 3609010+3359232*(453+512*v); ring
    · change c (14879108+16777216*v) = 373760285842+347892350976*(453+512*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (1525341106+1719926784*v) := by
    apply Or.inr; apply Or.inr
    rw [show 1525341106+1719926784*v = 123919282+63700992*(22+27*v) by ring]
    exact .ray0 _ (by omega)
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_729_54 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (14879108+16777216*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_729_54 v)]
theorem legacy_6561_2191 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (65567+49152*u)) := by
  refine ⟨by unfold c; omega, _, .of6561_2191, by decide +kernel,
    Row314FootRank.b6561_2191[3]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (65567+49152*u) % 521838526464 = 696119155858 % 521838526464
  unfold c; omega
theorem rebooked_shield_6561_2191 (u : Nat) :
    Row314RebookedFootprints.Shield (c (65567+49152*u)) :=
  .seed (.inl (legacy_6561_2191 u))
theorem foot_6561_2191 (u : Nat) : Row314FootRank.Foot (c (65567+49152*u)) :=
  Row314RebookCompSix.legacy_foot (legacy_6561_2191 u)
theorem shield_6561_2191 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (40910879+402653184*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (40910879+402653184*v)) := by
    have h := legacy_6561_2191 (831+8192*v)
    rwa [show 65567+49152*(831+8192*v) = 40910879+402653184*v by ring] at h
  have edge : Row314CarrySix.Edge (25164026290+247669456896*v) (c (40910879+402653184*v)) := by
    refine ⟨_, _, .b6561_2191, Row314FootRank.b6561_2191[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 831+8192*v, ?_, ?_⟩
    · change 25164026290+247669456896*v = 40330162+30233088*(831+8192*v); ring
    · change c (40910879+402653184*v) = 696119155858+521838526464*(831+8192*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (25164026290+247669456896*v) := by
    apply Or.inr; apply Or.inr
    rw [show 25164026290+247669456896*v = 363106738+339738624*(73+729*v) by ring]
    exact .ray2 _ (by omega)
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_2191 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (40910879+402653184*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_2191 v)]
theorem legacy_6561_1462 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (304287+248832*u)) := by
  refine ⟨by unfold c; omega, _, .of6561_1462, by decide +kernel,
    Row314FootRank.b6561_1462[2]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (304287+248832*u) % 2641807540224 = 3230569290898 % 2641807540224
  unfold c; omega
theorem rebooked_shield_6561_1462 (u : Nat) :
    Row314RebookedFootprints.Shield (c (304287+248832*u)) :=
  .seed (.inl (legacy_6561_1462 u))
theorem foot_6561_1462 (u : Nat) : Row314FootRank.Foot (c (304287+248832*u)) :=
  Row314RebookCompSix.legacy_foot (legacy_6561_1462 u)
theorem shield_6561_1462 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (1113080991+2038431744*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (1113080991+2038431744*v)) := by
    have h := legacy_6561_1462 (4472+8192*v)
    rwa [show 304287+248832*(4472+8192*v) = 1113080991+2038431744*v by ring] at h
  have edge : Row314CarrySix.Edge (135239340466+247669456896*v) (c (1113080991+2038431744*v)) := by
    refine ⟨_, _, .b6561_1462, Row314FootRank.b6561_1462[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 4472+8192*v, ?_, ?_⟩
    · change 135239340466+247669456896*v = 36970930+30233088*(4472+8192*v); ring
    · change c (1113080991+2038431744*v) = 3230569290898+2641807540224*(4472+8192*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (135239340466+247669456896*v) := by
    apply Or.inr; apply Or.inr
    rw [show 135239340466+247669456896*v = 363106738+339738624*(397+729*v) by ring]
    exact .ray2 _ (by omega)
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_1462 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (1113080991+2038431744*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_1462 v)]
theorem legacy_6561_3721 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (17416+16384*u)) := by
  refine ⟨by unfold c; omega, _, .of6561_3721, by decide +kernel,
    Row314FootRank.b6561_3721[2]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (17416+16384*u) % 19327352832 = 30289255570 % 19327352832
  unfold c; omega
theorem rebooked_shield_6561_3721 (u : Nat) :
    Row314RebookedFootprints.Shield (c (17416+16384*u)) :=
  .seed (.inl (legacy_6561_3721 u))
theorem foot_6561_3721 (u : Nat) : Row314FootRank.Foot (c (17416+16384*u)) :=
  Row314RebookCompSix.legacy_foot (legacy_6561_3721 u)
theorem shield_6561_3721 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (87393288+134217728*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (87393288+134217728*v)) := by
    have h := legacy_6561_3721 (5333+8192*v)
    rwa [show 17416+16384*(5333+8192*v) = 87393288+134217728*v by ring] at h
  have edge : Row314CarrySix.Edge (1451386769842+2229025112064*v) (c (87393288+134217728*v)) := by
    refine ⟨_, _, .b6561_3721, Row314FootRank.b6561_3721[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 48005+73728*v, ?_, ?_⟩
    · change 1451386769842+2229025112064*v = 47380402+30233088*(48005+73728*v); ring
    · change c (87393288+134217728*v) = 30289255570+19327352832*(48005+73728*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (1451386769842+2229025112064*v) := by
    apply Or.inr; apply Or.inr
    rw [show 1451386769842+2229025112064*v = 363106738+339738624*(4271+6561*v) by ring]
    exact .ray2 _ (by omega)
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_3721 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (87393288+134217728*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_3721 v)]
theorem legacy_6561_2286 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (77892+131072*u)) := by
  refine ⟨by unfold c; omega, _, .of6561_2286, by decide +kernel,
    Row314FootRank.b6561_2286[8]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (77892+131072*u) % 154618822656 = 363115142290 % 154618822656
  unfold c; omega
theorem rebooked_shield_6561_2286 (u : Nat) :
    Row314RebookedFootprints.Shield (c (77892+131072*u)) :=
  .seed (.inl (legacy_6561_2286 u))
theorem foot_6561_2286 (u : Nat) : Row314FootRank.Foot (c (77892+131072*u)) :=
  Row314RebookCompSix.legacy_foot (legacy_6561_2286 u)
theorem shield_6561_2286 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (709570628+2147483648*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (709570628+2147483648*v)) := by
    have h := legacy_6561_2286 (5413+16384*v)
    rwa [show 77892+131072*(5413+16384*v) = 709570628+2147483648*v by ring] at h
  have edge : Row314CarrySix.Edge (1473027048370+4458050224128*v) (c (709570628+2147483648*v)) := by
    refine ⟨_, _, .b6561_2286, Row314FootRank.b6561_2286[8]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 48720+147456*v, ?_, ?_⟩
    · change 1473027048370+4458050224128*v = 71001010+30233088*(48720+147456*v); ring
    · change c (709570628+2147483648*v) = 363115142290+154618822656*(48720+147456*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (1473027048370+4458050224128*v) := by
    apply Or.inr; apply Or.inr
    rw [show 1473027048370+4458050224128*v = 146867122+75497472*(19509+59049*v) by ring]
    exact .ray1 _ (by omega)
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_2286 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (709570628+2147483648*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_2286 v)]
theorem legacy_59049_12651 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (18984+32768*u)) := by
  refine ⟨by unfold c; omega, _, .of59049_12651, by decide +kernel,
    Row314FootRank.b59049_12651[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (18984+32768*u) % 38654705664 = 46936448146 % 38654705664
  unfold c; omega
theorem rebooked_shield_59049_12651 (u : Nat) :
    Row314RebookedFootprints.Shield (c (18984+32768*u)) :=
  .seed (.inl (legacy_59049_12651 u))
theorem foot_59049_12651 (u : Nat) : Row314FootRank.Foot (c (18984+32768*u)) :=
  Row314RebookCompSix.legacy_foot (legacy_59049_12651 u)
theorem shield_59049_12651 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (119818792+536870912*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (119818792+536870912*v)) := by
    have h := legacy_59049_12651 (3656+16384*v)
    rwa [show 18984+32768*(3656+16384*v) = 119818792+536870912*v by ring] at h
  have edge : Row314CarrySix.Edge (8954524533682+40122452017152*v) (c (119818792+536870912*v)) := by
    refine ⟨_, _, .b59049_12651, Row314FootRank.b59049_12651[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 32908+147456*v, ?_, ?_⟩
    · change 8954524533682+40122452017152*v = 330394546+272097792*(32908+147456*v); ring
    · change c (119818792+536870912*v) = 46936448146+38654705664*(32908+147456*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (8954524533682+40122452017152*v) := by
    apply Or.inr; apply Or.inr
    rw [show 8954524533682+40122452017152*v = 146867122+75497472*(118605+531441*v) by ring]
    exact .ray1 _ (by omega)
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_59049_12651 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (119818792+536870912*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_59049_12651 v)]
theorem legacy_243_212 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (539+288*u)) := by
  refine ⟨by unfold c; omega, _, .of243_212, by decide +kernel,
    Row314FootRank.b243_212[23]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (539+288*u) % 3057647616 = 5727804562 % 3057647616
  unfold c; omega
theorem rebooked_shield_243_212 (u : Nat) :
    Row314RebookedFootprints.Shield (c (539+288*u)) :=
  .seed (.inl (legacy_243_212 u))
theorem foot_243_212 (u : Nat) : Row314FootRank.Foot (c (539+288*u)) :=
  Row314RebookCompSix.legacy_foot (legacy_243_212 u)
theorem shield_243_212 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (2406779+4718592*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (2406779+4718592*v)) := by
    have h := legacy_243_212 (8355+16384*v)
    rwa [show 539+288*(8355+16384*v) = 2406779+4718592*v by ring] at h
  have edge : Row314CarrySix.Edge (9357558706+18345885696*v) (c (2406779+4718592*v)) := by
    refine ⟨_, _, .b243_212, Row314FootRank.b243_212[23]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 8355+16384*v, ?_, ?_⟩
    · change 9357558706+18345885696*v = 2097586+1119744*(8355+16384*v); ring
    · change c (2406779+4718592*v) = 5727804562+3057647616*(8355+16384*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (9357558706+18345885696*v) := by
    apply Or.inr; apply Or.inr
    rw [show 9357558706+18345885696*v = 146867122+75497472*(122+243*v) by ring]
    exact .ray1 _ (by omega)
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_243_212 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (2406779+4718592*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_243_212 v)]
theorem legacy_2187_1950 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (353041+186624*u)) := by
  refine ⟨by unfold c; omega, _, .of2187_1950, by decide +kernel,
    Row314FootRank.b2187_1950[12]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (353041+186624*u) % 1981355655168 = 3748182318226 % 1981355655168
  unfold c; omega
theorem rebooked_shield_2187_1950 (u : Nat) :
    Row314RebookedFootprints.Shield (c (353041+186624*u)) :=
  .seed (.inl (legacy_2187_1950 u))
theorem foot_2187_1950 (u : Nat) : Row314FootRank.Foot (c (353041+186624*u)) :=
  Row314RebookCompSix.legacy_foot (legacy_2187_1950 u)
theorem shield_2187_1950 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (1189707793+3057647616*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (1189707793+3057647616*v)) := by
    have h := legacy_2187_1950 (6373+16384*v)
    rwa [show 353041+186624*(6373+16384*v) = 1189707793+3057647616*v by ring] at h
  have edge : Row314CarrySix.Edge (64244220850+165112971264*v) (c (1189707793+3057647616*v)) := by
    refine ⟨_, _, .b2187_1950, Row314FootRank.b2187_1950[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 6373+16384*v, ?_, ?_⟩
    · change 64244220850+165112971264*v = 19064242+10077696*(6373+16384*v); ring
    · change c (1189707793+3057647616*v) = 3748182318226+1981355655168*(6373+16384*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (64244220850+165112971264*v) := by
    apply Or.inr; apply Or.inr
    rw [show 64244220850+165112971264*v = 146867122+75497472*(849+2187*v) by ring]
    exact .ray1 _ (by omega)
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_2187_1950 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (1189707793+3057647616*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_2187_1950 v)]

theorem fee_ge_low {b : Nat} (one : b % 576 = 82) :
    Row314FootRank.low ≤ Row314TwoFamilyIndependentPointed.fee b := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by omega)]
  classical
  by_cases hit : Row314TwoFamilyIndependentFootprints.Shield b
  · rw [Row314FlexiblePrice.at_low grade one hit]
  · rw [Row314FlexiblePrice.at_grade grade one hit]
    exact (Nat.le_mul_of_pos_right _ (by decide : 0 < Row314CompSixRank.scale)).trans
      (Row314FootRank.factor_ge _)
#print axioms fee_ge_low
#print axioms legacy_729_54
#print axioms shield_729_54
#print axioms fee_729_54
#print axioms legacy_6561_2191
#print axioms shield_6561_2191
#print axioms fee_6561_2191
#print axioms legacy_6561_1462
#print axioms shield_6561_1462
#print axioms fee_6561_1462
#print axioms legacy_6561_3721
#print axioms shield_6561_3721
#print axioms fee_6561_3721
#print axioms legacy_6561_2286
#print axioms shield_6561_2286
#print axioms fee_6561_2286
#print axioms legacy_59049_12651
#print axioms shield_59049_12651
#print axioms fee_59049_12651
#print axioms legacy_243_212
#print axioms shield_243_212
#print axioms fee_243_212
#print axioms legacy_2187_1950
#print axioms shield_2187_1950
#print axioms fee_2187_1950
end CollatzConjecture.Shield46324
