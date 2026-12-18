import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314TwoFamilyLower
import Collatz.Community.Ledger.Row314RebookCompSixCore
import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneBooks

/- (46,324) current TwoFamily Shield subclasses, repair of n-6c008ae10e.
LegacyH1/Rebooked alone is not current Shield; DirectImages intersections
0/8 classes. Current seed via unique CarrySix Edge caller per class plus
CheapSix caller receipts: SixDonor (Used tickets, largest subclasses),
SixImages, one predecessor Edge. Greedy subclasses u-mod <= 1024.
No callback discharged. -/
namespace CollatzConjecture.Shield46324Current
open Row314OwnOneFullGradeTable (grade)
open Row314JointOwnOne Row314IndependentOwnOne
set_option maxRecDepth 40000
def c (t : Nat) : Nat := 5332114 + 10616832*t

theorem legacy_729_54 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (35204+32768*u)) := by
  refine ⟨by unfold c; omega, _, .of729_54, by decide +kernel,
    Row314FootRank.b729_54[1]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (35204+32768*u) % 347892350976 = 373760285842 % 347892350976
  unfold c; omega

theorem shield_729_54_0 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (1968516+4194304*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (1968516+4194304*v)) := by
    have h := legacy_729_54 (59+128*v)
    rwa [show 35204+32768*(59+128*v) = 1968516+4194304*v by ring] at h
  have edge : Row314CarrySix.Edge (201803698+429981696*v) (c (1968516+4194304*v)) := by
    refine ⟨_, _, .b729_54, Row314FootRank.b729_54[1]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 59+128*v, ?_, ?_⟩
    · change 201803698+429981696*v = 3609010+3359232*(59+128*v); ring
    · change c (1968516+4194304*v) = 373760285842+347892350976*(59+128*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (201803698+429981696*v) := by
    apply Or.inl
    refine ⟨by omega, replace243_99, Row314TwoFamilyIndependentOne.Used.breplace243_99,
      replace243_99[8]'(by decide +kernel), List.getElem_mem (by decide +kernel), 0+3*v, ?_⟩
    change 201803698+429981696*v = 201803698+143327232*(0+3*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_729_54_0 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (1968516+4194304*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_729_54_0 v)]
#print axioms shield_729_54_0
#print axioms fee_729_54_0

theorem shield_729_54_1 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (4000132+4194304*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (4000132+4194304*v)) := by
    have h := legacy_729_54 (121+128*v)
    rwa [show 35204+32768*(121+128*v) = 4000132+4194304*v by ring] at h
  have edge : Row314CarrySix.Edge (410076082+429981696*v) (c (4000132+4194304*v)) := by
    refine ⟨_, _, .b729_54, Row314FootRank.b729_54[1]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 121+128*v, ?_, ?_⟩
    · change 410076082+429981696*v = 3609010+3359232*(121+128*v); ring
    · change c (4000132+4194304*v) = 373760285842+347892350976*(121+128*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (410076082+429981696*v) := by
    apply Or.inl
    refine ⟨by omega, replace729_547, Row314TwoFamilyIndependentOne.Used.breplace729_547,
      replace729_547[30]'(by decide +kernel), List.getElem_mem (by decide +kernel), 231+243*v, ?_⟩
    change 410076082+429981696*v = 1328050+1769472*(231+243*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_729_54_1 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (4000132+4194304*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_729_54_1 v)]
#print axioms shield_729_54_1
#print axioms fee_729_54_1

theorem shield_729_54_2 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (2656644+4194304*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (2656644+4194304*v)) := by
    have h := legacy_729_54 (80+128*v)
    rwa [show 35204+32768*(80+128*v) = 2656644+4194304*v by ring] at h
  have edge : Row314CarrySix.Edge (272347570+429981696*v) (c (2656644+4194304*v)) := by
    refine ⟨_, _, .b729_54, Row314FootRank.b729_54[1]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 80+128*v, ?_, ?_⟩
    · change 272347570+429981696*v = 3609010+3359232*(80+128*v); ring
    · change c (2656644+4194304*v) = 373760285842+347892350976*(80+128*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (272347570+429981696*v) := by
    apply Or.inr; apply Or.inl
    refine ⟨by omega, 1551104434+2448880128*v, ?_⟩
    refine ⟨_, _, .b59049_41366, Row314FootRank.b59049_41366[14]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 3+9*v, ?_, ?_⟩
    · change 1551104434+2448880128*v = 734811058+272097792*(3+9*v); ring
    · change 272347570+429981696*v = 129020338+47775744*(3+9*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_729_54_2 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (2656644+4194304*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_729_54_2 v)]
#print axioms shield_729_54_2
#print axioms fee_729_54_2

theorem shield_729_54_3 (v : Nat) :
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
theorem fee_729_54_3 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (14879108+16777216*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_729_54_3 v)]
#print axioms shield_729_54_3
#print axioms fee_729_54_3

theorem shield_729_54_4 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (16353668+33554432*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (16353668+33554432*v)) := by
    have h := legacy_729_54 (498+1024*v)
    rwa [show 35204+32768*(498+1024*v) = 16353668+33554432*v by ring] at h
  have edge : Row314CarrySix.Edge (1676506546+3439853568*v) (c (16353668+33554432*v)) := by
    refine ⟨_, _, .b729_54, Row314FootRank.b729_54[1]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 498+1024*v, ?_, ?_⟩
    · change 1676506546+3439853568*v = 3609010+3359232*(498+1024*v); ring
    · change c (16353668+33554432*v) = 373760285842+347892350976*(498+1024*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (1676506546+3439853568*v) := by
    apply Or.inl
    refine ⟨by omega, tickets81_24, Row314TwoFamilyIndependentOne.Used.btickets81_24,
      tickets81_24[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 354+729*v, ?_⟩
    change 1676506546+3439853568*v = 6124978+4718592*(354+729*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_729_54_4 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (16353668+33554432*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_729_54_4 v)]
#print axioms shield_729_54_4
#print axioms fee_729_54_4

theorem shield_729_54_5 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (20253060+33554432*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (20253060+33554432*v)) := by
    have h := legacy_729_54 (617+1024*v)
    rwa [show 35204+32768*(617+1024*v) = 20253060+33554432*v by ring] at h
  have edge : Row314CarrySix.Edge (2076255154+3439853568*v) (c (20253060+33554432*v)) := by
    refine ⟨_, _, .b729_54, Row314FootRank.b729_54[1]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 617+1024*v, ?_, ?_⟩
    · change 2076255154+3439853568*v = 3609010+3359232*(617+1024*v); ring
    · change c (20253060+33554432*v) = 373760285842+347892350976*(617+1024*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (2076255154+3439853568*v) := by
    apply Or.inl
    refine ⟨by omega, replace729_315, Row314TwoFamilyIndependentOne.Used.breplace729_315,
      replace729_315[7]'(by decide +kernel), List.getElem_mem (by decide +kernel), 4+9*v, ?_⟩
    change 2076255154+3439853568*v = 547431346+382205952*(4+9*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_729_54_5 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (20253060+33554432*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_729_54_5 v)]
#print axioms shield_729_54_5
#print axioms fee_729_54_5

theorem legacy_6561_2191 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (65567+49152*u)) := by
  refine ⟨by unfold c; omega, _, .of6561_2191, by decide +kernel,
    Row314FootRank.b6561_2191[3]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (65567+49152*u) % 521838526464 = 696119155858 % 521838526464
  unfold c; omega

theorem shield_6561_2191_0 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (17416223+50331648*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (17416223+50331648*v)) := by
    have h := legacy_6561_2191 (353+1024*v)
    rwa [show 65567+49152*(353+1024*v) = 17416223+50331648*v by ring] at h
  have edge : Row314CarrySix.Edge (10712610226+30958682112*v) (c (17416223+50331648*v)) := by
    refine ⟨_, _, .b6561_2191, Row314FootRank.b6561_2191[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 353+1024*v, ?_, ?_⟩
    · change 10712610226+30958682112*v = 40330162+30233088*(353+1024*v); ring
    · change c (17416223+50331648*v) = 696119155858+521838526464*(353+1024*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (10712610226+30958682112*v) := by
    apply Or.inl
    refine ⟨by omega, tickets81_24, Row314TwoFamilyIndependentOne.Used.btickets81_24,
      tickets81_24[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 2269+6561*v, ?_⟩
    change 10712610226+30958682112*v = 6124978+4718592*(2269+6561*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_2191_0 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (17416223+50331648*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_2191_0 v)]
#print axioms shield_6561_2191_0
#print axioms fee_6561_2191_0

theorem shield_6561_2191_1 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (23658527+50331648*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (23658527+50331648*v)) := by
    have h := legacy_6561_2191 (480+1024*v)
    rwa [show 65567+49152*(480+1024*v) = 23658527+50331648*v by ring] at h
  have edge : Row314CarrySix.Edge (14552212402+30958682112*v) (c (23658527+50331648*v)) := by
    refine ⟨_, _, .b6561_2191, Row314FootRank.b6561_2191[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 480+1024*v, ?_, ?_⟩
    · change 14552212402+30958682112*v = 40330162+30233088*(480+1024*v); ring
    · change c (23658527+50331648*v) = 696119155858+521838526464*(480+1024*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (14552212402+30958682112*v) := by
    apply Or.inl
    refine ⟨by omega, replace243_54, Row314TwoFamilyIndependentOne.Used.breplace243_54,
      replace243_54[19]'(by decide +kernel), List.getElem_mem (by decide +kernel), 110+243*v, ?_⟩
    change 14552212402+30958682112*v = 537994162+127401984*(110+243*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_2191_1 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (23658527+50331648*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_2191_1 v)]
#print axioms shield_6561_2191_1
#print axioms fee_6561_2191_1

theorem shield_6561_2191_2 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (24444959+50331648*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (24444959+50331648*v)) := by
    have h := legacy_6561_2191 (496+1024*v)
    rwa [show 65567+49152*(496+1024*v) = 24444959+50331648*v by ring] at h
  have edge : Row314CarrySix.Edge (15035941810+30958682112*v) (c (24444959+50331648*v)) := by
    refine ⟨_, _, .b6561_2191, Row314FootRank.b6561_2191[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 496+1024*v, ?_, ?_⟩
    · change 15035941810+30958682112*v = 40330162+30233088*(496+1024*v); ring
    · change c (24444959+50331648*v) = 696119155858+521838526464*(496+1024*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (15035941810+30958682112*v) := by
    apply Or.inl
    refine ⟨by omega, replace243_129, Row314TwoFamilyIndependentOne.Used.breplace243_129,
      replace243_129[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 3185+6561*v, ?_⟩
    change 15035941810+30958682112*v = 7226290+4718592*(3185+6561*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_2191_2 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (24444959+50331648*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_2191_2 v)]
#print axioms shield_6561_2191_2
#print axioms fee_6561_2191_2

theorem legacy_6561_1462 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (304287+248832*u)) := by
  refine ⟨by unfold c; omega, _, .of6561_1462, by decide +kernel,
    Row314FootRank.b6561_1462[2]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (304287+248832*u) % 2641807540224 = 3230569290898 % 2641807540224
  unfold c; omega

theorem shield_6561_1462_0 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (229727391+254803968*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (229727391+254803968*v)) := by
    have h := legacy_6561_1462 (922+1024*v)
    rwa [show 304287+248832*(922+1024*v) = 229727391+254803968*v by ring] at h
  have edge : Row314CarrySix.Edge (27911878066+30958682112*v) (c (229727391+254803968*v)) := by
    refine ⟨_, _, .b6561_1462, Row314FootRank.b6561_1462[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 922+1024*v, ?_, ?_⟩
    · change 27911878066+30958682112*v = 36970930+30233088*(922+1024*v); ring
    · change c (229727391+254803968*v) = 3230569290898+2641807540224*(922+1024*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (27911878066+30958682112*v) := by
    apply Or.inl
    refine ⟨by omega, tickets81_24, Row314TwoFamilyIndependentOne.Used.btickets81_24,
      tickets81_24[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 5914+6561*v, ?_⟩
    change 27911878066+30958682112*v = 6124978+4718592*(5914+6561*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_1462_0 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (229727391+254803968*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_1462_0 v)]
#print axioms shield_6561_1462_0
#print axioms fee_6561_1462_0

theorem shield_6561_1462_1 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (6525087+254803968*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (6525087+254803968*v)) := by
    have h := legacy_6561_1462 (25+1024*v)
    rwa [show 304287+248832*(25+1024*v) = 6525087+254803968*v by ring] at h
  have edge : Row314CarrySix.Edge (792798130+30958682112*v) (c (6525087+254803968*v)) := by
    refine ⟨_, _, .b6561_1462, Row314FootRank.b6561_1462[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 25+1024*v, ?_, ?_⟩
    · change 792798130+30958682112*v = 36970930+30233088*(25+1024*v); ring
    · change c (6525087+254803968*v) = 3230569290898+2641807540224*(25+1024*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (792798130+30958682112*v) := by
    apply Or.inl
    refine ⟨by omega, replace243_54, Row314TwoFamilyIndependentOne.Used.breplace243_54,
      replace243_54[19]'(by decide +kernel), List.getElem_mem (by decide +kernel), 2+243*v, ?_⟩
    change 792798130+30958682112*v = 537994162+127401984*(2+243*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_1462_1 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (6525087+254803968*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_1462_1 v)]
#print axioms shield_6561_1462_1
#print axioms fee_6561_1462_1

theorem shield_6561_1462_2 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (10506399+254803968*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (10506399+254803968*v)) := by
    have h := legacy_6561_1462 (41+1024*v)
    rwa [show 304287+248832*(41+1024*v) = 10506399+254803968*v by ring] at h
  have edge : Row314CarrySix.Edge (1276527538+30958682112*v) (c (10506399+254803968*v)) := by
    refine ⟨_, _, .b6561_1462, Row314FootRank.b6561_1462[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 41+1024*v, ?_, ?_⟩
    · change 1276527538+30958682112*v = 36970930+30233088*(41+1024*v); ring
    · change c (10506399+254803968*v) = 3230569290898+2641807540224*(41+1024*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (1276527538+30958682112*v) := by
    apply Or.inl
    refine ⟨by omega, replace243_129, Row314TwoFamilyIndependentOne.Used.breplace243_129,
      replace243_129[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 269+6561*v, ?_⟩
    change 1276527538+30958682112*v = 7226290+4718592*(269+6561*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_1462_2 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (10506399+254803968*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_1462_2 v)]
#print axioms shield_6561_1462_2
#print axioms fee_6561_1462_2

theorem legacy_6561_3721 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (17416+16384*u)) := by
  refine ⟨by unfold c; omega, _, .of6561_3721, by decide +kernel,
    Row314FootRank.b6561_3721[2]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (17416+16384*u) % 19327352832 = 30289255570 % 19327352832
  unfold c; omega

theorem shield_6561_3721_0 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (10093576+16777216*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (10093576+16777216*v)) := by
    have h := legacy_6561_3721 (615+1024*v)
    rwa [show 17416+16384*(615+1024*v) = 10093576+16777216*v by ring] at h
  have edge : Row314CarrySix.Edge (167629387186+278628139008*v) (c (10093576+16777216*v)) := by
    refine ⟨_, _, .b6561_3721, Row314FootRank.b6561_3721[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 5543+9216*v, ?_, ?_⟩
    · change 167629387186+278628139008*v = 47380402+30233088*(5543+9216*v); ring
    · change c (10093576+16777216*v) = 30289255570+19327352832*(5543+9216*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (167629387186+278628139008*v) := by
    apply Or.inl
    refine ⟨by omega, tickets81_24, Row314TwoFamilyIndependentOne.Used.btickets81_24,
      tickets81_24[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 35524+59049*v, ?_⟩
    change 167629387186+278628139008*v = 6124978+4718592*(35524+59049*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_3721_0 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (10093576+16777216*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_3721_0 v)]
#print axioms shield_6561_3721_0
#print axioms fee_6561_3721_0

theorem shield_6561_3721_1 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (1033224+16777216*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (1033224+16777216*v)) := by
    have h := legacy_6561_3721 (62+1024*v)
    rwa [show 17416+16384*(62+1024*v) = 1033224+16777216*v by ring] at h
  have edge : Row314CarrySix.Edge (17159308210+278628139008*v) (c (1033224+16777216*v)) := by
    refine ⟨_, _, .b6561_3721, Row314FootRank.b6561_3721[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 566+9216*v, ?_, ?_⟩
    · change 17159308210+278628139008*v = 47380402+30233088*(566+9216*v); ring
    · change c (1033224+16777216*v) = 30289255570+19327352832*(566+9216*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (17159308210+278628139008*v) := by
    apply Or.inl
    refine ⟨by omega, replace243_129, Row314TwoFamilyIndependentOne.Used.breplace243_129,
      replace243_129[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 3635+59049*v, ?_⟩
    change 17159308210+278628139008*v = 7226290+4718592*(3635+59049*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_3721_1 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (1033224+16777216*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_3721_1 v)]
#print axioms shield_6561_3721_1
#print axioms fee_6561_3721_1

theorem legacy_6561_2286 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (77892+131072*u)) := by
  refine ⟨by unfold c; omega, _, .of6561_2286, by decide +kernel,
    Row314FootRank.b6561_2286[8]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (77892+131072*u) % 154618822656 = 363115142290 % 154618822656
  unfold c; omega

theorem shield_6561_2286_0 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (9121860+16777216*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (9121860+16777216*v)) := by
    have h := legacy_6561_2286 (69+128*v)
    rwa [show 77892+131072*(69+128*v) = 9121860+16777216*v by ring] at h
  have edge : Row314CarrySix.Edge (18936447922+34828517376*v) (c (9121860+16777216*v)) := by
    refine ⟨_, _, .b6561_2286, Row314FootRank.b6561_2286[8]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 624+1152*v, ?_, ?_⟩
    · change 18936447922+34828517376*v = 71001010+30233088*(624+1152*v); ring
    · change c (9121860+16777216*v) = 363115142290+154618822656*(624+1152*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (18936447922+34828517376*v) := by
    apply Or.inl
    refine ⟨by omega, replace729_547, Row314TwoFamilyIndependentOne.Used.breplace729_547,
      replace729_547[30]'(by decide +kernel), List.getElem_mem (by decide +kernel), 10701+19683*v, ?_⟩
    change 18936447922+34828517376*v = 1328050+1769472*(10701+19683*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_2286_0 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (9121860+16777216*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_2286_0 v)]
#print axioms shield_6561_2286_0
#print axioms fee_6561_2286_0

theorem shield_6561_2286_1 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (15544388+67108864*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (15544388+67108864*v)) := by
    have h := legacy_6561_2286 (118+512*v)
    rwa [show 77892+131072*(118+512*v) = 15544388+67108864*v by ring] at h
  have edge : Row314CarrySix.Edge (32269239730+139314069504*v) (c (15544388+67108864*v)) := by
    refine ⟨_, _, .b6561_2286, Row314FootRank.b6561_2286[8]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 1065+4608*v, ?_, ?_⟩
    · change 32269239730+139314069504*v = 71001010+30233088*(1065+4608*v); ring
    · change c (15544388+67108864*v) = 363115142290+154618822656*(1065+4608*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (32269239730+139314069504*v) := by
    apply Or.inl
    refine ⟨by omega, replace2187_1876, Row314TwoFamilyIndependentOne.Used.breplace2187_1876,
      replace2187_1876[10]'(by decide +kernel), List.getElem_mem (by decide +kernel), 167+729*v, ?_⟩
    change 32269239730+139314069504*v = 355042738+191102976*(167+729*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_2286_1 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (15544388+67108864*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_2286_1 v)]
#print axioms shield_6561_2286_1
#print axioms fee_6561_2286_1

theorem shield_6561_2286_2 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (131936324+134217728*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (131936324+134217728*v)) := by
    have h := legacy_6561_2286 (1006+1024*v)
    rwa [show 77892+131072*(1006+1024*v) = 131936324+134217728*v by ring] at h
  have edge : Row314CarrySix.Edge (273892079026+278628139008*v) (c (131936324+134217728*v)) := by
    refine ⟨_, _, .b6561_2286, Row314FootRank.b6561_2286[8]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 9057+9216*v, ?_, ?_⟩
    · change 273892079026+278628139008*v = 71001010+30233088*(9057+9216*v); ring
    · change c (131936324+134217728*v) = 363115142290+154618822656*(9057+9216*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (273892079026+278628139008*v) := by
    apply Or.inl
    refine ⟨by omega, tickets81_24, Row314TwoFamilyIndependentOne.Used.btickets81_24,
      tickets81_24[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 58044+59049*v, ?_⟩
    change 273892079026+278628139008*v = 6124978+4718592*(58044+59049*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_6561_2286_2 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (131936324+134217728*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_6561_2286_2 v)]
#print axioms shield_6561_2286_2
#print axioms fee_6561_2286_2

theorem legacy_59049_12651 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (18984+32768*u)) := by
  refine ⟨by unfold c; omega, _, .of59049_12651, by decide +kernel,
    Row314FootRank.b59049_12651[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (18984+32768*u) % 38654705664 = 46936448146 % 38654705664
  unfold c; omega

theorem shield_59049_12651_0 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (182824+1048576*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (182824+1048576*v)) := by
    have h := legacy_59049_12651 (5+32*v)
    rwa [show 18984+32768*(5+32*v) = 182824+1048576*v by ring] at h
  have edge : Row314CarrySix.Edge (13663186354+78364164096*v) (c (182824+1048576*v)) := by
    refine ⟨_, _, .b59049_12651, Row314FootRank.b59049_12651[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 49+288*v, ?_, ?_⟩
    · change 13663186354+78364164096*v = 330394546+272097792*(49+288*v); ring
    · change c (182824+1048576*v) = 46936448146+38654705664*(49+288*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (13663186354+78364164096*v) := by
    apply Or.inl
    refine ⟨by omega, replace243_119, Row314TwoFamilyIndependentOne.Used.breplace243_119,
      replace243_119[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 10294+59049*v, ?_⟩
    change 13663186354+78364164096*v = 1977778+1327104*(10294+59049*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_59049_12651_0 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (182824+1048576*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_59049_12651_0 v)]
#print axioms shield_59049_12651_0
#print axioms fee_59049_12651_0

theorem shield_59049_12651_1 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (3426856+4194304*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (3426856+4194304*v)) := by
    have h := legacy_59049_12651 (104+128*v)
    rwa [show 18984+32768*(104+128*v) = 3426856+4194304*v by ring] at h
  have edge : Row314CarrySix.Edge (256102319026+313456656384*v) (c (3426856+4194304*v)) := by
    refine ⟨_, _, .b59049_12651, Row314FootRank.b59049_12651[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 940+1152*v, ?_, ?_⟩
    · change 256102319026+313456656384*v = 330394546+272097792*(940+1152*v); ring
    · change c (3426856+4194304*v) = 46936448146+38654705664*(940+1152*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (256102319026+313456656384*v) := by
    apply Or.inl
    refine ⟨by omega, replace729_547, Row314TwoFamilyIndependentOne.Used.breplace729_547,
      replace729_547[30]'(by decide +kernel), List.getElem_mem (by decide +kernel), 144733+177147*v, ?_⟩
    change 256102319026+313456656384*v = 1328050+1769472*(144733+177147*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_59049_12651_1 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (3426856+4194304*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_59049_12651_1 v)]
#print axioms shield_59049_12651_1
#print axioms fee_59049_12651_1

theorem shield_59049_12651_2 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (25479720+33554432*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (25479720+33554432*v)) := by
    have h := legacy_59049_12651 (777+1024*v)
    rwa [show 18984+32768*(777+1024*v) = 25479720+33554432*v by ring] at h
  have edge : Row314CarrySix.Edge (1904198645170+2507653251072*v) (c (25479720+33554432*v)) := by
    refine ⟨_, _, .b59049_12651, Row314FootRank.b59049_12651[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 6997+9216*v, ?_, ?_⟩
    · change 1904198645170+2507653251072*v = 330394546+272097792*(6997+9216*v); ring
    · change c (25479720+33554432*v) = 46936448146+38654705664*(6997+9216*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (1904198645170+2507653251072*v) := by
    apply Or.inl
    refine ⟨by omega, tickets81_24, Row314TwoFamilyIndependentOne.Used.btickets81_24,
      tickets81_24[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 403551+531441*v, ?_⟩
    change 1904198645170+2507653251072*v = 6124978+4718592*(403551+531441*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_59049_12651_2 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (25479720+33554432*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_59049_12651_2 v)]
#print axioms shield_59049_12651_2
#print axioms fee_59049_12651_2

theorem shield_59049_12651_3 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (23874088+33554432*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (23874088+33554432*v)) := by
    have h := legacy_59049_12651 (728+1024*v)
    rwa [show 18984+32768*(728+1024*v) = 23874088+33554432*v by ring] at h
  have edge : Row314CarrySix.Edge (1784203518898+2507653251072*v) (c (23874088+33554432*v)) := by
    refine ⟨_, _, .b59049_12651, Row314FootRank.b59049_12651[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 6556+9216*v, ?_, ?_⟩
    · change 1784203518898+2507653251072*v = 330394546+272097792*(6556+9216*v); ring
    · change c (23874088+33554432*v) = 46936448146+38654705664*(6556+9216*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (1784203518898+2507653251072*v) := by
    apply Or.inl
    refine ⟨by omega, replace243_126, Row314TwoFamilyIndependentOne.Used.breplace243_126,
      replace243_126[12]'(by decide +kernel), List.getElem_mem (by decide +kernel), 14003+19683*v, ?_⟩
    change 1784203518898+2507653251072*v = 193536946+127401984*(14003+19683*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_59049_12651_3 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (23874088+33554432*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_59049_12651_3 v)]
#print axioms shield_59049_12651_3
#print axioms fee_59049_12651_3

theorem legacy_243_212 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (539+288*u)) := by
  refine ⟨by unfold c; omega, _, .of243_212, by decide +kernel,
    Row314FootRank.b243_212[23]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (539+288*u) % 3057647616 = 5727804562 % 3057647616
  unfold c; omega

theorem shield_243_212_0 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (1115+9216*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (1115+9216*v)) := by
    have h := legacy_243_212 (2+32*v)
    rwa [show 539+288*(2+32*v) = 1115+9216*v by ring] at h
  have edge : Row314CarrySix.Edge (4337074+35831808*v) (c (1115+9216*v)) := by
    refine ⟨_, _, .b243_212, Row314FootRank.b243_212[23]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 2+32*v, ?_, ?_⟩
    · change 4337074+35831808*v = 2097586+1119744*(2+32*v); ring
    · change c (1115+9216*v) = 5727804562+3057647616*(2+32*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (4337074+35831808*v) := by
    apply Or.inl
    refine ⟨by omega, replace729_65, Row314TwoFamilyIndependentOne.Used.breplace729_65,
      replace729_65[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 0+9*v, ?_⟩
    change 4337074+35831808*v = 4337074+3981312*(0+9*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_243_212_0 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (1115+9216*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_243_212_0 v)]
#print axioms shield_243_212_0
#print axioms fee_243_212_0

theorem shield_243_212_1 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (25307+147456*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (25307+147456*v)) := by
    have h := legacy_243_212 (86+512*v)
    rwa [show 539+288*(86+512*v) = 25307+147456*v by ring] at h
  have edge : Row314CarrySix.Edge (98395570+573308928*v) (c (25307+147456*v)) := by
    refine ⟨_, _, .b243_212, Row314FootRank.b243_212[23]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 86+512*v, ?_, ?_⟩
    · change 98395570+573308928*v = 2097586+1119744*(86+512*v); ring
    · change c (25307+147456*v) = 5727804562+3057647616*(86+512*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (98395570+573308928*v) := by
    apply Or.inl
    refine ⟨by omega, replace729_462, Row314TwoFamilyIndependentOne.Used.breplace729_462,
      replace729_462[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 3+27*v, ?_⟩
    change 98395570+573308928*v = 34694578+21233664*(3+27*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_243_212_1 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (25307+147456*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_243_212_1 v)]
#print axioms shield_243_212_1
#print axioms fee_243_212_1

theorem shield_243_212_2 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (136475+147456*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (136475+147456*v)) := by
    have h := legacy_243_212 (472+512*v)
    rwa [show 539+288*(472+512*v) = 136475+147456*v by ring] at h
  have edge : Row314CarrySix.Edge (530616754+573308928*v) (c (136475+147456*v)) := by
    refine ⟨_, _, .b243_212, Row314FootRank.b243_212[23]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 472+512*v, ?_, ?_⟩
    · change 530616754+573308928*v = 2097586+1119744*(472+512*v); ring
    · change c (136475+147456*v) = 5727804562+3057647616*(472+512*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (530616754+573308928*v) := by
    apply Or.inl
    refine ⟨by omega, replace729_566, Row314TwoFamilyIndependentOne.Used.breplace729_566,
      replace729_566[2]'(by decide +kernel), List.getElem_mem (by decide +kernel), 1+3*v, ?_⟩
    change 530616754+573308928*v = 339513778+191102976*(1+3*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_243_212_2 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (136475+147456*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_243_212_2 v)]
#print axioms shield_243_212_2
#print axioms fee_243_212_2

theorem shield_243_212_3 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (105947+294912*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (105947+294912*v)) := by
    have h := legacy_243_212 (366+1024*v)
    rwa [show 539+288*(366+1024*v) = 105947+294912*v by ring] at h
  have edge : Row314CarrySix.Edge (411923890+1146617856*v) (c (105947+294912*v)) := by
    refine ⟨_, _, .b243_212, Row314FootRank.b243_212[23]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 366+1024*v, ?_, ?_⟩
    · change 411923890+1146617856*v = 2097586+1119744*(366+1024*v); ring
    · change c (105947+294912*v) = 5727804562+3057647616*(366+1024*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (411923890+1146617856*v) := by
    apply Or.inl
    refine ⟨by omega, tickets81_24, Row314TwoFamilyIndependentOne.Used.btickets81_24,
      tickets81_24[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 86+243*v, ?_⟩
    change 411923890+1146617856*v = 6124978+4718592*(86+243*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_243_212_3 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (105947+294912*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_243_212_3 v)]
#print axioms shield_243_212_3
#print axioms fee_243_212_3

theorem shield_243_212_4 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (38267+294912*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (38267+294912*v)) := by
    have h := legacy_243_212 (131+1024*v)
    rwa [show 539+288*(131+1024*v) = 38267+294912*v by ring] at h
  have edge : Row314CarrySix.Edge (148784050+1146617856*v) (c (38267+294912*v)) := by
    refine ⟨_, _, .b243_212, Row314FootRank.b243_212[23]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 131+1024*v, ?_, ?_⟩
    · change 148784050+1146617856*v = 2097586+1119744*(131+1024*v); ring
    · change c (38267+294912*v) = 5727804562+3057647616*(131+1024*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (148784050+1146617856*v) := by
    apply Or.inl
    refine ⟨by omega, replace243_129, Row314TwoFamilyIndependentOne.Used.breplace243_129,
      replace243_129[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 30+243*v, ?_⟩
    change 148784050+1146617856*v = 7226290+4718592*(30+243*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_243_212_4 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (38267+294912*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_243_212_4 v)]
#print axioms shield_243_212_4
#print axioms fee_243_212_4

theorem shield_243_212_5 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (208763+294912*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (208763+294912*v)) := by
    have h := legacy_243_212 (723+1024*v)
    rwa [show 539+288*(723+1024*v) = 208763+294912*v by ring] at h
  have edge : Row314CarrySix.Edge (811672498+1146617856*v) (c (208763+294912*v)) := by
    refine ⟨_, _, .b243_212, Row314FootRank.b243_212[23]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 723+1024*v, ?_, ?_⟩
    · change 811672498+1146617856*v = 2097586+1119744*(723+1024*v); ring
    · change c (208763+294912*v) = 5727804562+3057647616*(723+1024*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (811672498+1146617856*v) := by
    apply Or.inl
    refine ⟨by omega, replace729_90, Row314TwoFamilyIndependentOne.Used.breplace729_90,
      replace729_90[17]'(by decide +kernel), List.getElem_mem (by decide +kernel), 1+3*v, ?_⟩
    change 811672498+1146617856*v = 429466546+382205952*(1+3*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_243_212_5 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (208763+294912*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_243_212_5 v)]
#print axioms shield_243_212_5
#print axioms fee_243_212_5

theorem legacy_2187_1950 (u : Nat) : Row314RebookCompSix.LegacyH1 (c (353041+186624*u)) := by
  refine ⟨by unfold c; omega, _, .of2187_1950, by decide +kernel,
    Row314FootRank.b2187_1950[12]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change c (353041+186624*u) % 1981355655168 = 3748182318226 % 1981355655168
  unfold c; omega

theorem shield_2187_1950_0 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (2592529+5971968*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (2592529+5971968*v)) := by
    have h := legacy_2187_1950 (12+32*v)
    rwa [show 353041+186624*(12+32*v) = 2592529+5971968*v by ring] at h
  have edge : Row314CarrySix.Edge (139996594+322486272*v) (c (2592529+5971968*v)) := by
    refine ⟨_, _, .b2187_1950, Row314FootRank.b2187_1950[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 12+32*v, ?_, ?_⟩
    · change 139996594+322486272*v = 19064242+10077696*(12+32*v); ring
    · change c (2592529+5971968*v) = 3748182318226+1981355655168*(12+32*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (139996594+322486272*v) := by
    apply Or.inl
    refine ⟨by omega, replace243_119, Row314TwoFamilyIndependentOne.Used.breplace243_119,
      replace243_119[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 104+243*v, ?_⟩
    change 139996594+322486272*v = 1977778+1327104*(104+243*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_2187_1950_0 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (2592529+5971968*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_2187_1950_0 v)]
#print axioms shield_2187_1950_0
#print axioms fee_2187_1950_0

theorem shield_2187_1950_1 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (13230097+23887872*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (13230097+23887872*v)) := by
    have h := legacy_2187_1950 (69+128*v)
    rwa [show 353041+186624*(69+128*v) = 13230097+23887872*v by ring] at h
  have edge : Row314CarrySix.Edge (714425266+1289945088*v) (c (13230097+23887872*v)) := by
    refine ⟨_, _, .b2187_1950, Row314FootRank.b2187_1950[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 69+128*v, ?_, ?_⟩
    · change 714425266+1289945088*v = 19064242+10077696*(69+128*v); ring
    · change c (13230097+23887872*v) = 3748182318226+1981355655168*(69+128*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (714425266+1289945088*v) := by
    apply Or.inl
    refine ⟨by omega, replace729_547, Row314TwoFamilyIndependentOne.Used.breplace729_547,
      replace729_547[30]'(by decide +kernel), List.getElem_mem (by decide +kernel), 403+729*v, ?_⟩
    change 714425266+1289945088*v = 1328050+1769472*(403+729*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_2187_1950_1 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (13230097+23887872*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_2187_1950_1 v)]
#print axioms shield_2187_1950_1
#print axioms fee_2187_1950_1

theorem shield_2187_1950_2 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (4832017+191102976*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (4832017+191102976*v)) := by
    have h := legacy_2187_1950 (24+1024*v)
    rwa [show 353041+186624*(24+1024*v) = 4832017+191102976*v by ring] at h
  have edge : Row314CarrySix.Edge (260928946+10319560704*v) (c (4832017+191102976*v)) := by
    refine ⟨_, _, .b2187_1950, Row314FootRank.b2187_1950[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 24+1024*v, ?_, ?_⟩
    · change 260928946+10319560704*v = 19064242+10077696*(24+1024*v); ring
    · change c (4832017+191102976*v) = 3748182318226+1981355655168*(24+1024*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (260928946+10319560704*v) := by
    apply Or.inl
    refine ⟨by omega, tickets81_24, Row314TwoFamilyIndependentOne.Used.btickets81_24,
      tickets81_24[0]'(by decide +kernel), List.getElem_mem (by decide +kernel), 54+2187*v, ?_⟩
    change 260928946+10319560704*v = 6124978+4718592*(54+2187*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_2187_1950_2 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (4832017+191102976*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_2187_1950_2 v)]
#print axioms shield_2187_1950_2
#print axioms fee_2187_1950_2

theorem shield_2187_1950_3 (v : Nat) :
    Row314TwoFamilyIndependentFootprints.Shield (c (146852881+191102976*v)) := by
  have legacy : Row314RebookCompSix.LegacyH1 (c (146852881+191102976*v)) := by
    have h := legacy_2187_1950 (785+1024*v)
    rwa [show 353041+186624*(785+1024*v) = 146852881+191102976*v by ring] at h
  have edge : Row314CarrySix.Edge (7930055602+10319560704*v) (c (146852881+191102976*v)) := by
    refine ⟨_, _, .b2187_1950, Row314FootRank.b2187_1950[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), 785+1024*v, ?_, ?_⟩
    · change 7930055602+10319560704*v = 19064242+10077696*(785+1024*v); ring
    · change c (146852881+191102976*v) = 3748182318226+1981355655168*(785+1024*v); unfold c; ring
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (7930055602+10319560704*v) := by
    apply Or.inl
    refine ⟨by omega, replace729_178, Row314TwoFamilyIndependentOne.Used.breplace729_178,
      replace729_178[13]'(by decide +kernel), List.getElem_mem (by decide +kernel), 61+81*v, ?_⟩
    change 7930055602+10319560704*v = 158534578+127401984*(61+81*v); ring
  exact .seed (.seed (.inl legacy)) (.inr ⟨_, cheap, edge⟩)
theorem fee_2187_1950_3 (v : Nat) :
    Row314TwoFamilyIndependentPointed.fee (c (146852881+191102976*v)) = Row314FootRank.low := by
  unfold Row314TwoFamilyIndependentPointed.fee
  rw [Row314TwoFamilyPrice.off_six grade (by unfold c; omega),
    Row314FlexiblePrice.at_low grade (by unfold c; omega) (shield_2187_1950_3 v)]
#print axioms shield_2187_1950_3
#print axioms fee_2187_1950_3

end CollatzConjecture.Shield46324Current
