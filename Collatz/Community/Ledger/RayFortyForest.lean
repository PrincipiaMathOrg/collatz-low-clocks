import Collatz.Community.Ledger.Row314BinaryJoin

/-! Affine comparison graph for the variable-clock cover of n-e5775c149f.
Each edge is paid at the same buyer. No intermediate buyer supplies Below. -/
namespace CollatzConjecture.RayFortyLabelGraph
open Row314BinaryJoin (Port Good matchLabels)
open Original54HeightOneBook (pair)
set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

abbrev B (z : ℕ) := 38935565222309650+346266997912240128*z
abbrev U (x : ℕ) := 9*x-1
def arm (u : Bool) (x : ℕ) := if u then U x else x
def times (u : Bool) (s : ℕ) := if u then 9*s else s
def X (P : ℕ → Prop) (side : Bool) (z : ℕ) := P (arm side (B z))
def Need (P H : ℕ → Prop) (a s : ℕ) : Prop :=
  ∀ z, H z → (P (a+s*z) ↔ P (U (a+s*z)))
def Reach (P H : ℕ → Prop) (side : Bool) (e : Port) : Prop :=
  ∀ z, H z → (X P side z ↔ P (e.a+e.s*z))

theorem port {P H : ℕ → Prop} {side : Bool} {a s : ℕ}
    (h:Reach P H side ⟨0,1,a,s⟩) : Good P H (X P side) ⟨0,1,a,s⟩ := by
  intro m
  simpa only [Nat.one_mul,Nat.zero_add] using h m

private theorem expand (u : Bool) {a : ℕ} (pos : 0<a) (s z : ℕ) :
    arm u (a+s*z)=arm u a+times u s*z := by
  cases u
  · rfl
  simp only [arm,times,U,ite_true]
  rw [Nat.mul_add,←Nat.mul_assoc];omega

theorem root {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (side : Bool) (e : Port)
    (ok : pair 44 0 (arm side 38935565222309650) e.a (times side 346266997912240128) e.s) :
    Reach P H side e := by
  intro z _
  have h:=matchLabels inv ok z
  rw [←expand side (by decide)] at h
  exact h

def joins (a s : ℕ) (u : Bool) (j : ℕ) (e f : Port) : Prop :=
  0<a ∧ pair j 0 (arm u a) e.a (times u s) e.s ∧
        pair j 0 (arm (!u) a) f.a (times (!u) s) f.s
instance (a s : ℕ) (u : Bool) (j : ℕ) (e f : Port) : Decidable (joins a s u j e f) := by
  unfold joins;infer_instance

theorem hop {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {side : Bool} {e : Port} {a s : ℕ} (u : Bool) (j : ℕ) (f : Port)
    (prior:Reach P H side e) (paid : Need P H a s) (ok : joins a s u j e f) :
    Reach P H side f := by
  intro z hz
  obtain ⟨pos,le,ri⟩:=ok
  have l:=matchLabels inv le z
  have r:=matchLabels inv ri z
  rw [←expand u pos] at l
  rw [←expand (!u) pos] at r
  have bridge : P (arm u (a+s*z)) ↔ P (arm (!u) (a+s*z)) := by
    cases u
    · exact paid z hz
    · exact (paid z hz).symm
  exact (prior z hz).trans (l.symm.trans (bridge.trans r))

#print axioms port
#print axioms root
#print axioms hop
end CollatzConjecture.RayFortyLabelGraph

namespace CollatzConjecture.RayFortyGraphBook
open Row314BinaryJoin (Port Good Tree Ready Result)
open RayFortyLabelGraph (Reach Need X hop port)
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 2048
def e0:Port:=⟨0,1,69453522721232,617673396283947⟩
def e1:Port:=⟨0,1,50631618063752795,450283905890997363⟩
def e2:Port:=⟨0,1,4101161063163975263,36472996377170786403⟩
def e3:Port:=⟨0,1,208360568163593,1853020188851841⟩
def e4:Port:=⟨0,1,16877206021250972,150094635296999121⟩
def e5:Port:=⟨0,1,625081704490778,5559060566555523⟩
def e6:Port:=⟨0,1,69453522721198,617673396283947⟩
def e7:Port:=⟨0,1,16877206021252724,150094635296999121⟩
def e8:Port:=⟨0,1,208360568163614,1853020188851841⟩
def e9:Port:=⟨0,1,625081704490777,5559060566555523⟩
def e10:Port:=⟨0,1,16877206021258370,150094635296999121⟩
def e11:Port:=⟨0,1,625081704491053,5559060566555523⟩
def e12:Port:=⟨0,1,50631618063752876,450283905890997363⟩
def e13:Port:=⟨0,1,1875245113472329,16677181699666569⟩
def e14:Port:=⟨0,1,1875245113472333,16677181699666569⟩
def e15:Port:=⟨0,1,5625735340416979,50031545098999707⟩
def e16:Port:=⟨0,1,5625735340416986,50031545098999707⟩
def e17:Port:=⟨0,1,5625735340416997,50031545098999707⟩
def e18:Port:=⟨0,1,5625735340417006,50031545098999707⟩
def e19:Port:=⟨0,1,5625735340417030,50031545098999707⟩
def e20:Port:=⟨0,1,5625735340417574,50031545098999707⟩
def e21:Port:=⟨0,1,5625735340417618,50031545098999707⟩
def e22:Port:=⟨0,1,5625735340419458,50031545098999707⟩
def e23:Port:=⟨0,1,5625735340419746,50031545098999707⟩
def e24:Port:=⟨0,1,16877206021250899,150094635296999121⟩
def e25:Port:=⟨0,1,16877206021250929,150094635296999121⟩
def e26:Port:=⟨0,1,16877206021250938,150094635296999121⟩
def e27:Port:=⟨0,1,16877206021250954,150094635296999121⟩
def e28:Port:=⟨0,1,16877206021250960,150094635296999121⟩
def e29:Port:=⟨0,1,16877206021250995,150094635296999121⟩
def e30:Port:=⟨0,1,16877206021251016,150094635296999121⟩
def e31:Port:=⟨0,1,16877206021251017,150094635296999121⟩
def e32:Port:=⟨0,1,16877206021251028,150094635296999121⟩
def e33:Port:=⟨0,1,16877206021251032,150094635296999121⟩
def e34:Port:=⟨0,1,16877206021251046,150094635296999121⟩
def e35:Port:=⟨0,1,16877206021251076,150094635296999121⟩
def e36:Port:=⟨0,1,16877206021251098,150094635296999121⟩
def e37:Port:=⟨0,1,16877206021251836,150094635296999121⟩
def e38:Port:=⟨0,1,16877206021252720,150094635296999121⟩
def e39:Port:=⟨0,1,16877206021252729,150094635296999121⟩
def e40:Port:=⟨0,1,16877206021258363,150094635296999121⟩
def e41:Port:=⟨0,1,16877206021258367,150094635296999121⟩
def e42:Port:=⟨0,1,16877206021258432,150094635296999121⟩
def e43:Port:=⟨0,1,50631618063752716,450283905890997363⟩
def e44:Port:=⟨0,1,50631618063752819,450283905890997363⟩
def e45:Port:=⟨0,1,50631618063752861,450283905890997363⟩
def e46:Port:=⟨0,1,50631618063752921,450283905890997363⟩
def e47:Port:=⟨0,1,50631618063752935,450283905890997363⟩
def e48:Port:=⟨0,1,50631618063752950,450283905890997363⟩
def e49:Port:=⟨0,1,50631618063752959,450283905890997363⟩
def e50:Port:=⟨0,1,50631618063753065,450283905890997363⟩
def e51:Port:=⟨0,1,50631618063753143,450283905890997363⟩
def e52:Port:=⟨0,1,50631618063753269,450283905890997363⟩
def e53:Port:=⟨0,1,50631618063770216,450283905890997363⟩
def e54:Port:=⟨0,1,50631618063775228,450283905890997363⟩
def e55:Port:=⟨0,1,16877206021259236,150094635296999121⟩
def e56:Port:=⟨0,1,50631618063777707,450283905890997363⟩
def e57:Port:=⟨0,1,50631618063777713,450283905890997363⟩
def e58:Port:=⟨0,1,151894854191258345,1350851717672992089⟩
def e59:Port:=⟨0,1,151894854191258356,1350851717672992089⟩
def e60:Port:=⟨0,1,151894854191258362,1350851717672992089⟩
def e61:Port:=⟨0,1,151894854191258363,1350851717672992089⟩
def e62:Port:=⟨0,1,151894854191258366,1350851717672992089⟩
def e63:Port:=⟨0,1,151894854191258401,1350851717672992089⟩
def e64:Port:=⟨0,1,151894854191258423,1350851717672992089⟩
def e65:Port:=⟨0,1,151894854191258729,1350851717672992089⟩
def e66:Port:=⟨0,1,151894854191258756,1350851717672992089⟩
def e67:Port:=⟨0,1,151894854191258887,1350851717672992089⟩
def e68:Port:=⟨0,1,151894854191258965,1350851717672992089⟩
def e69:Port:=⟨0,1,151894854191258972,1350851717672992089⟩
def e70:Port:=⟨0,1,151894854191259001,1350851717672992089⟩
def e71:Port:=⟨0,1,151894854191259017,1350851717672992089⟩
def e72:Port:=⟨0,1,151894854191259022,1350851717672992089⟩
def e73:Port:=⟨0,1,151894854191259140,1350851717672992089⟩
def e74:Port:=⟨0,1,151894854191259329,1350851717672992089⟩
def e75:Port:=⟨0,1,151894854191259539,1350851717672992089⟩
def e76:Port:=⟨0,1,151894854191259566,1350851717672992089⟩
def e77:Port:=⟨0,1,4101161063164188662,36472996377170786403⟩
def e78:Port:=⟨0,1,151894854191266253,1350851717672992089⟩
def e79:Port:=⟨0,1,151894854191274520,1350851717672992089⟩
def e80:Port:=⟨0,1,151894854191274539,1350851717672992089⟩
def e81:Port:=⟨0,1,151894854191275526,1350851717672992089⟩
def e82:Port:=⟨0,1,151894854191275547,1350851717672992089⟩
def e83:Port:=⟨0,1,151894854191275685,1350851717672992089⟩
def e84:Port:=⟨0,1,455684562573774359,4052555153018976267⟩
def e85:Port:=⟨0,1,455684562573775096,4052555153018976267⟩
def e86:Port:=⟨0,1,455684562573775120,4052555153018976267⟩
def e87:Port:=⟨0,1,455684562573775220,4052555153018976267⟩
def e88:Port:=⟨0,1,455684562573775780,4052555153018976267⟩
def e89:Port:=⟨0,1,455684562573775787,4052555153018976267⟩
def e90:Port:=⟨0,1,455684562573775817,4052555153018976267⟩
def e91:Port:=⟨0,1,455684562573776876,4052555153018976267⟩
def e92:Port:=⟨0,1,455684562573777065,4052555153018976267⟩
def e93:Port:=⟨0,1,455684562573777830,4052555153018976267⟩
def e94:Port:=⟨0,1,455684562573799406,4052555153018976267⟩
def e95:Port:=⟨0,1,455684562573823408,4052555153018976267⟩
def e96:Port:=⟨0,1,455684562573823592,4052555153018976267⟩
def e97:Port:=⟨0,1,455684562573823748,4052555153018976267⟩
def e98:Port:=⟨0,1,455684562573826486,4052555153018976267⟩
def e99:Port:=⟨0,1,455684562573826843,4052555153018976267⟩
def e100:Port:=⟨0,1,455684562573826961,4052555153018976267⟩
def e101:Port:=⟨0,1,455684562573829886,4052555153018976267⟩
def e102:Port:=⟨0,1,455684562573930551,4052555153018976267⟩
def e103:Port:=⟨0,1,455684562573934945,4052555153018976267⟩
def e104:Port:=⟨0,1,455684562573987052,4052555153018976267⟩
def e105:Port:=⟨0,1,1367053687721321713,12157665459056928801⟩
def e106:Port:=⟨0,1,1367053687721321759,12157665459056928801⟩
def e107:Port:=⟨0,1,1367053687721322575,12157665459056928801⟩
def e108:Port:=⟨0,1,1367053687721328701,12157665459056928801⟩
def e109:Port:=⟨0,1,1367053687721329913,12157665459056928801⟩
def e110:Port:=⟨0,1,1367053687721330195,12157665459056928801⟩
def e111:Port:=⟨0,1,1367053687721330216,12157665459056928801⟩
def e112:Port:=⟨0,1,1367053687721330383,12157665459056928801⟩
def e113:Port:=⟨0,1,1367053687721330669,12157665459056928801⟩
def e114:Port:=⟨0,1,1367053687721330882,12157665459056928801⟩
def e115:Port:=⟨0,1,1367053687721331418,12157665459056928801⟩
def e116:Port:=⟨0,1,1367053687721399864,12157665459056928801⟩
def e117:Port:=⟨0,1,1367053687721470445,12157665459056928801⟩
def e118:Port:=⟨0,1,1367053687721470465,12157665459056928801⟩
def e119:Port:=⟨0,1,1367053687721470504,12157665459056928801⟩
def e120:Port:=⟨0,1,1367053687721479922,12157665459056928801⟩
def e121:Port:=⟨0,1,1367053687721802035,12157665459056928801⟩
def e122:Port:=⟨0,1,1367053687721962708,12157665459056928801⟩
def e123:Port:=⟨0,1,4101161063163969695,36472996377170786403⟩
def e124:Port:=⟨0,1,4101161063163991109,36472996377170786403⟩
def e125:Port:=⟨0,1,4101161063163991174,36472996377170786403⟩
def e126:Port:=⟨0,1,4101161063163991321,36472996377170786403⟩
def e127:Port:=⟨0,1,4101161063163992714,36472996377170786403⟩
def e128:Port:=⟨0,1,4101161063163994217,36472996377170786403⟩
def e129:Port:=⟨0,1,4101161063163994792,36472996377170786403⟩
def e130:Port:=⟨0,1,4101161063163994964,36472996377170786403⟩
def e131:Port:=⟨0,1,4101161063163996245,36472996377170786403⟩
def e132:Port:=⟨0,1,4101161063163997049,36472996377170786403⟩
def e133:Port:=⟨0,1,4101161063164007129,36472996377170786403⟩
def e134:Port:=⟨0,1,4101161063164145698,36472996377170786403⟩
def e135:Port:=⟨0,1,4101161063164188659,36472996377170786403⟩
def e136:Port:=⟨0,1,4101161063164194653,36472996377170786403⟩
def e137:Port:=⟨0,1,4101161063164195756,36472996377170786403⟩
def e138:Port:=⟨0,1,4101161063164195787,36472996377170786403⟩
def e139:Port:=⟨0,1,4101161063164410916,36472996377170786403⟩
def e140:Port:=⟨0,1,4101161063164414303,36472996377170786403⟩
def e141:Port:=⟨0,1,4101161063164441447,36472996377170786403⟩
def e142:Port:=⟨0,1,12303483189491973446,109418989131512359209⟩
def e143:Port:=⟨0,1,12303483189491975959,109418989131512359209⟩
def e144:Port:=⟨0,1,12303483189491977630,109418989131512359209⟩
def e145:Port:=⟨0,1,12303483189491978945,109418989131512359209⟩
def e146:Port:=⟨0,1,12303483189491980421,109418989131512359209⟩
def e147:Port:=⟨0,1,12303483189491980823,109418989131512359209⟩
def e148:Port:=⟨0,1,12303483189491983367,109418989131512359209⟩
def e149:Port:=⟨0,1,12303483189492584189,109418989131512359209⟩
def e150:Port:=⟨0,1,36910449568475729635,328256967394537077627⟩
def e151:Port:=⟨0,1,36910449568475914072,328256967394537077627⟩
def e152:Port:=⟨0,1,36910449568475923400,328256967394537077627⟩
def e153:Port:=⟨0,1,36910449568475936939,328256967394537077627⟩
def e154:Port:=⟨0,1,36910449568475936995,328256967394537077627⟩
def e155:Port:=⟨0,1,36910449568477697474,328256967394537077627⟩
def e156:Port:=⟨0,1,110731348705427802251,984770902183611232881⟩
def e157:Port:=⟨0,1,110731348705427802257,984770902183611232881⟩
def e158:Port:=⟨0,1,110731348705427805254,984770902183611232881⟩
def e159:Port:=⟨0,1,110731348705427824067,984770902183611232881⟩
def e160:Port:=⟨0,1,110731348705427850230,984770902183611232881⟩
def e161:Port:=⟨0,1,332194046116283415317,2954312706550833698643⟩
def e162:Port:=⟨0,1,996582138348850443281,8862938119652501095929⟩
def e163:Port:=⟨0,1,8969239245139653975076,79766443076872509863361⟩

def Need0 (P H : ℕ → Prop) :=
  (((((((Need P H 112007954015219556658 996124179980315787264 ∧
  Need P H 36290577100931136350002 322744234313622315073536) ∧
  (Need P H 637920300602305131058 5673238493794142257152 ∧
  (Need P H 917569159292681005731634 8160249282398746929266688 ∧
  Need P H 3670276637170724194538290 32640997129594987717066752))) ∧
  ((Need P H 305856386430894192346930 2720083094132915643088896 ∧
  Need P H 14337018113949625650994 127503895037480420769792) ∧
  (Need P H 13935581606759038748234290 123933785976430968988237824 ∧
  (Need P H 611712772861787595067186 5440166188265831286177792 ∧
  Need P H 17223848116269833341234 153177439332441840943104)))) ∧
  (((Need P H 76464096607756935700786 680020773533228910772224 ∧
  Need P H 172044217367377554327346 1530046740449765049237504) ∧
  (Need P H 4129061216817061479895858 36721121770794361181700096 ∧
  (Need P H 1835138318585364159959602 16320498564797493858533376 ∧
  Need P H 3670276637170716106871602 32640997129594987717066752))) ∧
  ((Need P H 217743462605587217195314 1936465405881733890441216 ∧
  Need P H 4893702182894303806526002 43521329506126650289422336) ∧
  (Need P H 3919382326900583866114354 34856377305871210027941888 ∧
  (Need P H 458784579646343734923826 4080124641199373464633344 ∧
  Need P H 40826899238551869493810 363087263602825104457728))))) ∧
  ((((Need P H 168011931022848331570 1494186269970473680896 ∧
  Need P H 152928193215513883707442 1360041547066457821544448) ∧
  (Need P H 516132652102385879107378 4590140221349295147712512 ∧
  (Need P H 2446851091447138842404146 21760664753063325144711168 ∧
  Need P H 152928193215446448378418 1360041547066457821544448))) ∧
  ((Need P H 1548397956306396001517362 13770420664047885443137536 ∧
  Need P H 32258290756383283963186 286883763834330946732032) ∧
  (Need P H 9787404365788590329598514 87042659012253300578844672 ∧
  (Need P H 29362213097365833058652722 261127977036759901736534016 ∧
  Need P H 4893702182894311530176818 43521329506126650289422336)))) ∧
  (((Need P H 7340553274341467765207602 65281994259189975434133504 ∧
  Need P H 10451686205068229437329970 92950339482323226741178368) ∧
  (Need P H 4129061216817077916327730 36721121770794361181700096 ∧
  (Need P H 1959691163450295182413618 17428188652935605013970944 ∧
  Need P H 290324616807451649151538 2581953874508978520588288))) ∧
  ((Need P H 22021659823024509369504562 195845982777569926302400512 ∧
  Need P H 189013422400693113394 1680959553716782891008) ∧
  (Need P H 29362213097368834878825778 261127977036759901736534016 ∧
  (Need P H 1032265304204373652181554 9180280442698590295425024 ∧
  Need P H 3670276637172331541640754 32640997129594987717066752)))))) ∧
  (((((Need P H 57348072455817678066226 510015580149921683079168 ∧
  Need P H 11010829911517038915357490 97922991388784963151200256) ∧
  (Need P H 2064530608408524155390002 18360560885397180590850048 ∧
  (Need P H 39149617463154314461704754 348170636049013202315378688 ∧
  Need P H 9787404365788587206468914 87042659012253300578844672))) ∧
  ((Need P H 2752707477878043418446130 24480747847196240787800064 ∧
  Need P H 16516244867268265193375794 146884487083177444726800384) ∧
  (Need P H 4893702182894302086170674 43521329506126650289422336 ∧
  (Need P H 14681106548682909323249458 130563988518379950868267008 ∧
  Need P H 33032489734536615227867698 293768974166354889453600768)))) ∧
  (((Need P H 611712772861790113272370 5440166188265831286177792 ∧
  Need P H 774198978153205026350386 6885210332023942721568768) ∧
  (Need P H 152928193215499086202930 1360041547066457821544448 ∧
  (Need P H 1008071586137422923058 8965117619822842085376 ∧
  Need P H 7340553274345042218895666 65281994259189975434133504))) ∧
  ((Need P H 14681106548690085021694258 130563988518379950868267008 ∧
  Need P H 7340553274345043325481522 65281994259189975434133504) ∧
  (Need P H 16516244867268215087354674 146884487083177444726800384 ∧
  (Need P H 39149617463154290534254642 348170636049013202315378688 ∧
  Need P H 1376353738939018079146546 12240373923598120393900032))))) ∧
  ((((Need P H 1161298467229796512434226 10327815498035914082353152 ∧
  Need P H 2752707477878036245923634 24480747847196240787800064) ∧
  (Need P H 1376353738939018421523250 12240373923598120393900032 ∧
  (Need P H 2322596934459593945699122 20655630996071828164706304 ∧
  Need P H 3670276637170723153070386 32640997129594987717066752))) ∧
  ((Need P H 33032489734536518887068466 293768974166354889453600768 ∧
  Need P H 22021659823024365121031986 195845982777569926302400512) ∧
  (Need P H 5505414955756094188767538 48961495694392481575600128 ∧
  (Need P H 24774367300902424165556530 220326730624766167090200576 ∧
  Need P H 387099489076600462188850 3442605166011971360784384)))) ∧
  (((Need P H 516132652102134002426674 4590140221349295147712512 ∧
  Need P H 6193591825225608281949490 55081682656191541772550144) ∧
  (Need P H 19574808731577246264053554 174085318024506601157689344 ∧
  (Need P H 3670276637170738256241970 32640997129594987717066752 ∧
  Need P H 4779006037982738532658 42501298345826806923264))) ∧
  ((Need P H 3483895401689417147105074 30983446494107742247059456 ∧
  (Need P H 32258290756384910886706 286883763834330946732032 ∧
  Need P H 40826899238549652840754 363087263602825104457728)) ∧
  (Need P H 16516244867269973897023282 146884487083177444726800384 ∧
  (Need P H 258066326051093375520562 2295070110674647573856256 ∧
  Need P H 5505414955756694421647410 48961495694392481575600128))))))) ∧
  ((((((Need P H 22021659823026780840432178 195845982777569926302400512 ∧
  Need P H 45930261643371211465522 408473171553178242514944) ∧
  (Need P H 193549744538299109511730 1721302583005985680392192 ∧
  (Need P H 86022108683688631062322 765023370224882524618752 ∧
  Need P H 4893702182894286895092274 43521329506126650289422336))) ∧
  ((Need P H 9290387737838374802461234 82622523984287312658825216 ∧
  Need P H 580649233614899136859954 5163907749017957041176576) ∧
  (Need P H 5505414955756080800781106 48961495694392481575600128 ∧
  (Need P H 1835138318585360391751474 16320498564797493858533376 ∧
  Need P H 9787404365788611496326706 87042659012253300578844672)))) ∧
  (((Need P H 33032489734536577489416754 293768974166354889453600768 ∧
  Need P H 1102326279440790030780466 9803356117276277820358656) ∧
  (Need P H 86022108683693221390642 765023370224882524618752 ∧
  (Need P H 1376353738939164038958898 12240373923598120393900032 ∧
  Need P H 4893702182894807439650866 43521329506126650289422336))) ∧
  ((Need P H 3483895401689761567606834 30983446494107742247059456 ∧
  Need P H 1223425545723709629539122 10880332376531662572355584) ∧
  (Need P H 305856386430927647148082 2720083094132915643088896 ∧
  (Need P H 16516244867270097217892914 146884487083177444726800384 ∧
  Need P H 4645193868919744624544050 41311261992143656329412608))))) ∧
  ((((Need P H 24774367300910777658843442 220326730624766167090200576 ∧
  Need P H 14681106548688009788918578 130563988518379950868267008) ∧
  (Need P H 611712772862070359888434 5440166188265831286177792 ∧
  (Need P H 16516244867268174206305330 146884487083177444726800384 ∧
  Need P H 11010829911512116509298738 97922991388784963151200256))) ∧
  ((Need P H 917569159292676921755698 8160249282398746929266688 ∧
  Need P H 29362213097365793030442802 261127977036759901736534016) ∧
  (Need P H 8064572689095836553010 71720940958582736683008 ∧
  (Need P H 13935581606757608455555378 123933785976430968988237824 ∧
  Need P H 3096795912612801915163186 27540841328095770886275072)))) ∧
  (((Need P H 37161550951353627647447602 330490095937149250635300864 ∧
  Need P H 22021659823024376533389106 195845982777569926302400512) ∧
  (Need P H 4645193868919205150538034 41311261992143656329412608 ∧
  (Need P H 48387436134575072479282 430325645751496420098048 ∧
  Need P H 917569159292728799868466 8160249282398746929266688))) ∧
  ((Need P H 22021659823026628169994034 195845982777569926302400512 ∧
  (Need P H 29362213097368837994483506 261127977036759901736534016 ∧
  Need P H 6193591825226239440815410 55081682656191541772550144)) ∧
  (Need P H 19574808731579360710365490 174085318024506601157689344 ∧
  (Need P H 33032489734547954562419506 293768974166354889453600768 ∧
  Need P H 8258122433637959236226866 73442243541588722363400192)))))) ∧
  (((((Need P H 13935581606757537472094002 123933785976430968988237824 ∧
  Need P H 39149617463154438633697330 348170636049013202315378688) ∧
  (Need P H 41806744820272831369826098 371801357929292906964713472 ∧
  (Need P H 688176869469511652181298 6120186961799060196950016 ∧
  Need P H 9787404365788613487328306 87042659012253300578844672))) ∧
  ((Need P H 16516244867268291310374706 146884487083177444726800384 ∧
  Need P H 7340553274341463835166514 65281994259189975434133504) ∧
  (Need P H 39149617463154475411884850 348170636049013202315378688 ∧
  (Need P H 11010829911512199653721394 97922991388784963151200256 ∧
  Need P H 7340553274341467871433522 65281994259189975434133504)))) ∧
  (((Need P H 6048429516821903067442 53790705718937052512256 ∧
  Need P H 152928193215452790166066 1360041547066457821544448) ∧
  (Need P H 61240348857824479261234 544630895404237656686592 ∧
  (Need P H 9072644275233269443378 80686058578405578768384 ∧
  Need P H 244961395431298340898610 2178523581616950626746368))) ∧
  ((Need P H 14681106548683647174890290 130563988518379950868267008 ∧
  Need P H 6193591825226238543041074 55081682656191541772550144) ∧
  (Need P H 96774872269160057130802 860651291502992840196096 ∧
  (Need P H 21505527170924599480114 191255842556220631154688 ∧
  Need P H 33032489734536557916623410 293768974166354889453600768))))) ∧
  ((((Need P H 39149617463154446993722162 348170636049013202315378688 ∧
  Need P H 29362213097365839244305202 261127977036759901736534016) ∧
  (Need P H 37161550951353644256891442 330490095937149250635300864 ∧
  (Need P H 6613957676644728983442226 58820136703657666922151936 ∧
  Need P H 3483895401689404681635634 30983446494107742247059456))) ∧
  ((Need P H 344088434734756088923954 3060093480899530098475008 ∧
  Need P H 3483895401689575532677426 30983446494107742247059456) ∧
  (Need P H 3483895401689384592642610 30983446494107742247059456 ∧
  (Need P H 18580775475676810673295154 165245047968574625317650432 ∧
  Need P H 22021659823024373770618930 195845982777569926302400512)))) ∧
  (((Need P H 2446851091447153538776882 21760664753063325144711168 ∧
  Need P H 326615193908381640427570 2904698108822600835661824) ∧
  (Need P H 11010829911512716111811122 97922991388784963151200256 ∧
  (Need P H 19574808731577226793620018 174085318024506601157689344 ∧
  Need P H 39149617463154453594285874 348170636049013202315378688))) ∧
  ((Need P H 33032489734536571114131250 293768974166354889453600768 ∧
  (Need P H 18580775475676824408390706 165245047968574625317650432 ∧
  Need P H 22021659823024389684498994 195845982777569926302400512)) ∧
  (Need P H 16516244867268285534818098 146884487083177444726800384 ∧
  (Need P H 14681106548682923382312754 130563988518379950868267008 ∧
  Need P H 3670276637170730839712050 32640997129594987717066752))))))))
def Got0 (P H : ℕ → Prop) :=
  (((((((Good P H (X P false) e0 ∧
  Good P H (X P false) e1) ∧
  (Good P H (X P false) e3 ∧
  (Good P H (X P false) e4 ∧
  Good P H (X P false) e5))) ∧
  ((Good P H (X P false) e6 ∧
  Good P H (X P false) e7) ∧
  (Good P H (X P false) e8 ∧
  (Good P H (X P false) e9 ∧
  Good P H (X P false) e10)))) ∧
  (((Good P H (X P false) e11 ∧
  Good P H (X P false) e12) ∧
  (Good P H (X P false) e13 ∧
  (Good P H (X P false) e14 ∧
  Good P H (X P false) e15))) ∧
  ((Good P H (X P false) e16 ∧
  Good P H (X P false) e17) ∧
  (Good P H (X P false) e18 ∧
  (Good P H (X P false) e19 ∧
  Good P H (X P false) e20))))) ∧
  ((((Good P H (X P false) e21 ∧
  Good P H (X P false) e22) ∧
  (Good P H (X P false) e23 ∧
  (Good P H (X P false) e24 ∧
  Good P H (X P false) e25))) ∧
  ((Good P H (X P false) e26 ∧
  Good P H (X P false) e27) ∧
  (Good P H (X P false) e28 ∧
  (Good P H (X P false) e29 ∧
  Good P H (X P false) e30)))) ∧
  (((Good P H (X P false) e31 ∧
  Good P H (X P false) e32) ∧
  (Good P H (X P false) e33 ∧
  (Good P H (X P false) e34 ∧
  Good P H (X P false) e35))) ∧
  ((Good P H (X P false) e36 ∧
  Good P H (X P false) e37) ∧
  (Good P H (X P false) e38 ∧
  (Good P H (X P false) e39 ∧
  Good P H (X P false) e40)))))) ∧
  (((((Good P H (X P false) e41 ∧
  Good P H (X P false) e42) ∧
  (Good P H (X P false) e43 ∧
  (Good P H (X P false) e44 ∧
  Good P H (X P false) e45))) ∧
  ((Good P H (X P false) e46 ∧
  Good P H (X P false) e47) ∧
  (Good P H (X P false) e48 ∧
  (Good P H (X P false) e49 ∧
  Good P H (X P false) e50)))) ∧
  (((Good P H (X P false) e51 ∧
  Good P H (X P false) e52) ∧
  (Good P H (X P false) e53 ∧
  (Good P H (X P false) e54 ∧
  Good P H (X P false) e56))) ∧
  ((Good P H (X P false) e57 ∧
  Good P H (X P false) e58) ∧
  (Good P H (X P false) e59 ∧
  (Good P H (X P false) e60 ∧
  Good P H (X P false) e61))))) ∧
  ((((Good P H (X P false) e62 ∧
  Good P H (X P false) e63) ∧
  (Good P H (X P false) e64 ∧
  (Good P H (X P false) e65 ∧
  Good P H (X P false) e66))) ∧
  ((Good P H (X P false) e67 ∧
  Good P H (X P false) e68) ∧
  (Good P H (X P false) e69 ∧
  (Good P H (X P false) e70 ∧
  Good P H (X P false) e71)))) ∧
  (((Good P H (X P false) e72 ∧
  Good P H (X P false) e73) ∧
  (Good P H (X P false) e74 ∧
  (Good P H (X P false) e75 ∧
  Good P H (X P false) e76))) ∧
  ((Good P H (X P false) e77 ∧
  (Good P H (X P false) e78 ∧
  Good P H (X P false) e79)) ∧
  (Good P H (X P false) e80 ∧
  (Good P H (X P false) e81 ∧
  Good P H (X P false) e82))))))) ∧
  ((((((Good P H (X P false) e83 ∧
  Good P H (X P false) e84) ∧
  (Good P H (X P false) e85 ∧
  (Good P H (X P false) e86 ∧
  Good P H (X P false) e87))) ∧
  ((Good P H (X P false) e88 ∧
  Good P H (X P false) e89) ∧
  (Good P H (X P false) e90 ∧
  (Good P H (X P false) e91 ∧
  Good P H (X P false) e92)))) ∧
  (((Good P H (X P false) e93 ∧
  Good P H (X P false) e94) ∧
  (Good P H (X P false) e95 ∧
  (Good P H (X P false) e96 ∧
  Good P H (X P false) e97))) ∧
  ((Good P H (X P false) e98 ∧
  Good P H (X P false) e99) ∧
  (Good P H (X P false) e100 ∧
  (Good P H (X P false) e101 ∧
  Good P H (X P false) e102))))) ∧
  ((((Good P H (X P false) e103 ∧
  Good P H (X P false) e104) ∧
  (Good P H (X P false) e105 ∧
  (Good P H (X P false) e106 ∧
  Good P H (X P false) e107))) ∧
  ((Good P H (X P false) e108 ∧
  Good P H (X P false) e109) ∧
  (Good P H (X P false) e110 ∧
  (Good P H (X P false) e111 ∧
  Good P H (X P false) e112)))) ∧
  (((Good P H (X P false) e113 ∧
  Good P H (X P false) e114) ∧
  (Good P H (X P false) e115 ∧
  (Good P H (X P false) e116 ∧
  Good P H (X P false) e117))) ∧
  ((Good P H (X P false) e118 ∧
  Good P H (X P false) e119) ∧
  (Good P H (X P false) e120 ∧
  (Good P H (X P false) e121 ∧
  Good P H (X P false) e122)))))) ∧
  (((((Good P H (X P false) e123 ∧
  Good P H (X P false) e124) ∧
  (Good P H (X P false) e125 ∧
  (Good P H (X P false) e126 ∧
  Good P H (X P false) e127))) ∧
  ((Good P H (X P false) e128 ∧
  Good P H (X P false) e129) ∧
  (Good P H (X P false) e130 ∧
  (Good P H (X P false) e131 ∧
  Good P H (X P false) e132)))) ∧
  (((Good P H (X P false) e133 ∧
  Good P H (X P false) e134) ∧
  (Good P H (X P false) e135 ∧
  (Good P H (X P false) e136 ∧
  Good P H (X P false) e137))) ∧
  ((Good P H (X P false) e138 ∧
  Good P H (X P false) e139) ∧
  (Good P H (X P false) e140 ∧
  (Good P H (X P false) e141 ∧
  Good P H (X P false) e142))))) ∧
  ((((Good P H (X P false) e143 ∧
  Good P H (X P false) e144) ∧
  (Good P H (X P false) e145 ∧
  (Good P H (X P false) e146 ∧
  Good P H (X P false) e147))) ∧
  ((Good P H (X P false) e148 ∧
  Good P H (X P false) e149) ∧
  (Good P H (X P false) e150 ∧
  (Good P H (X P false) e151 ∧
  Good P H (X P false) e152)))) ∧
  (((Good P H (X P false) e153 ∧
  Good P H (X P false) e154) ∧
  (Good P H (X P false) e155 ∧
  (Good P H (X P false) e156 ∧
  Good P H (X P false) e157))) ∧
  ((Good P H (X P false) e158 ∧
  (Good P H (X P false) e159 ∧
  Good P H (X P false) e160)) ∧
  (Good P H (X P false) e161 ∧
  (Good P H (X P false) e162 ∧
  Good P H (X P false) e163))))))))
theorem build0 {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h : Need0 P H) : Got0 P H := by
  have v0:Reach P H false e0:=RayFortyLabelGraph.root inv false e0 (by decide +kernel)
  have v1:=hop inv false 65 e1 v0 h.1.1.1.1.1.1.1 (by decide +kernel)
  have v2:=hop inv false 67 e2 v1 h.1.1.1.1.1.1.2 (by decide +kernel)
  have v3:=hop inv false 58 e3 v2 h.1.1.1.1.1.2.1 (by decide +kernel)
  have v4:=hop inv true 78 e4 v3 h.1.1.1.1.1.2.2.1 (by decide +kernel)
  have v5:=hop inv true 80 e5 v4 h.1.1.1.1.1.2.2.2 (by decide +kernel)
  have v6:=hop inv true 78 e6 v5 h.1.1.1.1.2.1.1 (by decide +kernel)
  have v7:=hop inv false 72 e7 v0 h.1.1.1.1.2.1.2 (by decide +kernel)
  have v8:=hop inv true 74 e8 v7 h.1.1.1.1.2.2.1 (by decide +kernel)
  have v9:=hop inv true 79 e9 v5 h.1.1.1.1.2.2.2.1 (by decide +kernel)
  have v10:=hop inv true 58 e10 v0 h.1.1.1.1.2.2.2.2 (by decide +kernel)
  have v11:=hop inv true 76 e11 v10 h.1.1.1.2.1.1.1 (by decide +kernel)
  have v12:=hop inv false 74 e12 v5 h.1.1.1.2.1.1.2 (by decide +kernel)
  have v13:=hop inv false 77 e13 v12 h.1.1.1.2.1.2.1 (by decide +kernel)
  have v14:=hop inv false 79 e14 v6 h.1.1.1.2.1.2.2.1 (by decide +kernel)
  have v15:=hop inv true 80 e15 v3 h.1.1.1.2.1.2.2.2 (by decide +kernel)
  have v16:=hop inv false 68 e16 v12 h.1.1.1.2.2.1.1 (by decide +kernel)
  have v17:=hop inv false 82 e17 v6 h.1.1.1.2.2.1.2 (by decide +kernel)
  have v18:=hop inv true 69 e18 v3 h.1.1.1.2.2.2.1 (by decide +kernel)
  have v19:=hop inv false 77 e19 v6 h.1.1.1.2.2.2.2.1 (by decide +kernel)
  have v20:=hop inv false 64 e20 v8 h.1.1.1.2.2.2.2.2 (by decide +kernel)
  have v21:=hop inv false 64 e21 v0 h.1.1.2.1.1.1.1 (by decide +kernel)
  have v22:=hop inv true 77 e22 v0 h.1.1.2.1.1.1.2 (by decide +kernel)
  have v23:=hop inv false 74 e23 v0 h.1.1.2.1.1.2.1 (by decide +kernel)
  have v24:=hop inv true 81 e24 v3 h.1.1.2.1.1.2.2.1 (by decide +kernel)
  have v25:=hop inv false 77 e25 v1 h.1.1.2.1.1.2.2.2 (by decide +kernel)
  have v26:=hop inv true 74 e26 v15 h.1.1.2.1.2.1.1 (by decide +kernel)
  have v27:=hop inv false 70 e27 v16 h.1.1.2.1.2.1.2 (by decide +kernel)
  have v28:=hop inv false 83 e28 v3 h.1.1.2.1.2.2.1 (by decide +kernel)
  have v29:=hop inv false 83 e29 v5 h.1.1.2.1.2.2.2.1 (by decide +kernel)
  have v30:=hop inv false 82 e30 v18 h.1.1.2.1.2.2.2.2 (by decide +kernel)
  have v31:=hop inv false 81 e31 v18 h.1.1.2.2.1.1.1 (by decide +kernel)
  have v32:=hop inv false 72 e32 v6 h.1.1.2.2.1.1.2 (by decide +kernel)
  have v33:=hop inv false 77 e33 v6 h.1.1.2.2.1.2.1 (by decide +kernel)
  have v34:=hop inv true 68 e34 v6 h.1.1.2.2.1.2.2.1 (by decide +kernel)
  have v35:=hop inv false 70 e35 v6 h.1.1.2.2.1.2.2.2 (by decide +kernel)
  have v36:=hop inv false 81 e36 v6 h.1.1.2.2.2.1.1 (by decide +kernel)
  have v37:=hop inv false 61 e37 v0 h.1.1.2.2.2.1.2 (by decide +kernel)
  have v38:=hop inv false 83 e38 v8 h.1.1.2.2.2.2.1 (by decide +kernel)
  have v39:=hop inv false 75 e39 v8 h.1.1.2.2.2.2.2.1 (by decide +kernel)
  have v40:=hop inv true 80 e40 v0 h.1.1.2.2.2.2.2.2 (by decide +kernel)
  have v41:=hop inv true 74 e41 v40 h.1.2.1.1.1.1.1 (by decide +kernel)
  have v42:=hop inv true 80 e42 v11 h.1.2.1.1.1.1.2 (by decide +kernel)
  have v43:=hop inv false 76 e43 v3 h.1.2.1.1.1.2.1 (by decide +kernel)
  have v44:=hop inv false 85 e44 v3 h.1.2.1.1.1.2.2.1 (by decide +kernel)
  have v45:=hop inv false 83 e45 v16 h.1.2.1.1.1.2.2.2 (by decide +kernel)
  have v46:=hop inv false 78 e46 v5 h.1.2.1.1.2.1.1 (by decide +kernel)
  have v47:=hop inv true 79 e47 v9 h.1.2.1.1.2.1.2 (by decide +kernel)
  have v48:=hop inv false 82 e48 v6 h.1.2.1.1.2.2.1 (by decide +kernel)
  have v49:=hop inv false 82 e49 v5 h.1.2.1.1.2.2.2.1 (by decide +kernel)
  have v50:=hop inv false 80 e50 v3 h.1.2.1.1.2.2.2.2 (by decide +kernel)
  have v51:=hop inv false 79 e51 v6 h.1.2.1.2.1.1.1 (by decide +kernel)
  have v52:=hop inv false 73 e52 v19 h.1.2.1.2.1.1.2 (by decide +kernel)
  have v53:=hop inv true 77 e53 v0 h.1.2.1.2.1.2.1 (by decide +kernel)
  have v54:=hop inv true 65 e54 v11 h.1.2.1.2.1.2.2.1 (by decide +kernel)
  have v55:=hop inv false 81 e55 v0 h.1.2.1.2.1.2.2.2 (by decide +kernel)
  have v56:=hop inv false 82 e56 v55 h.1.2.1.2.2.1.1 (by decide +kernel)
  have v57:=hop inv false 81 e57 v23 h.1.2.1.2.2.1.2 (by decide +kernel)
  have v58:=hop inv false 79 e58 v1 h.1.2.1.2.2.2.1 (by decide +kernel)
  have v59:=hop inv true 85 e59 v1 h.1.2.1.2.2.2.2.1 (by decide +kernel)
  have v60:=hop inv false 77 e60 v3 h.1.2.1.2.2.2.2.2 (by decide +kernel)
  have v61:=hop inv true 72 e61 v3 h.1.2.2.1.1.1.1 (by decide +kernel)
  have v62:=hop inv false 78 e62 v1 h.1.2.2.1.1.1.2 (by decide +kernel)
  have v63:=hop inv false 77 e63 v15 h.1.2.2.1.1.2.1 (by decide +kernel)
  have v64:=hop inv true 73 e64 v15 h.1.2.2.1.1.2.2.1 (by decide +kernel)
  have v65:=hop inv false 80 e65 v9 h.1.2.2.1.1.2.2.2 (by decide +kernel)
  have v66:=hop inv true 80 e66 v3 h.1.2.2.1.2.1.1 (by decide +kernel)
  have v67:=hop inv false 81 e67 v5 h.1.2.2.1.2.1.2 (by decide +kernel)
  have v68:=hop inv true 79 e68 v0 h.1.2.2.1.2.2.1 (by decide +kernel)
  have v69:=hop inv false 78 e69 v5 h.1.2.2.1.2.2.2.1 (by decide +kernel)
  have v70:=hop inv false 72 e70 v5 h.1.2.2.1.2.2.2.2 (by decide +kernel)
  have v71:=hop inv true 74 e71 v5 h.1.2.2.2.1.1.1 (by decide +kernel)
  have v72:=hop inv false 76 e72 v5 h.1.2.2.2.1.1.2 (by decide +kernel)
  have v73:=hop inv true 84 e73 v30 h.1.2.2.2.1.2.1 (by decide +kernel)
  have v74:=hop inv true 80 e74 v6 h.1.2.2.2.1.2.2.1 (by decide +kernel)
  have v75:=hop inv false 72 e75 v6 h.1.2.2.2.1.2.2.2 (by decide +kernel)
  have v76:=hop inv false 72 e76 v6 h.1.2.2.2.2.1.1 (by decide +kernel)
  have v77:=hop inv false 70 e77 v0 h.1.2.2.2.2.1.2.1 (by decide +kernel)
  have v78:=hop inv false 64 e78 v77 h.1.2.2.2.2.1.2.2 (by decide +kernel)
  have v79:=hop inv false 79 e79 v8 h.1.2.2.2.2.2.1 (by decide +kernel)
  have v80:=hop inv false 73 e80 v8 h.1.2.2.2.2.2.2.1 (by decide +kernel)
  have v81:=hop inv false 79 e81 v21 h.1.2.2.2.2.2.2.2 (by decide +kernel)
  have v82:=hop inv false 81 e82 v21 h.2.1.1.1.1.1.1 (by decide +kernel)
  have v83:=hop inv true 61 e83 v21 h.2.1.1.1.1.1.2 (by decide +kernel)
  have v84:=hop inv false 71 e84 v43 h.2.1.1.1.1.2.1 (by decide +kernel)
  have v85:=hop inv true 73 e85 v3 h.2.1.1.1.1.2.2.1 (by decide +kernel)
  have v86:=hop inv false 82 e86 v3 h.2.1.1.1.1.2.2.2 (by decide +kernel)
  have v87:=hop inv false 75 e87 v15 h.2.1.1.1.2.1.1 (by decide +kernel)
  have v88:=hop inv false 71 e88 v9 h.2.1.1.1.2.1.2 (by decide +kernel)
  have v89:=hop inv false 79 e89 v16 h.2.1.1.1.2.2.1 (by decide +kernel)
  have v90:=hop inv false 79 e90 v3 h.2.1.1.1.2.2.2.1 (by decide +kernel)
  have v91:=hop inv true 83 e91 v5 h.2.1.1.1.2.2.2.2 (by decide +kernel)
  have v92:=hop inv false 80 e92 v5 h.2.1.1.2.1.1.1 (by decide +kernel)
  have v93:=hop inv true 64 e93 v33 h.2.1.1.2.1.1.2 (by decide +kernel)
  have v94:=hop inv false 73 e94 v0 h.2.1.1.2.1.2.1 (by decide +kernel)
  have v95:=hop inv false 77 e95 v7 h.2.1.1.2.1.2.2.1 (by decide +kernel)
  have v96:=hop inv false 82 e96 v8 h.2.1.1.2.1.2.2.2 (by decide +kernel)
  have v97:=hop inv true 72 e97 v8 h.2.1.1.2.2.1.1 (by decide +kernel)
  have v98:=hop inv true 80 e98 v21 h.2.1.1.2.2.1.2 (by decide +kernel)
  have v99:=hop inv true 78 e99 v21 h.2.1.1.2.2.2.1 (by decide +kernel)
  have v100:=hop inv true 79 e100 v21 h.2.1.1.2.2.2.2.1 (by decide +kernel)
  have v101:=hop inv false 74 e101 v0 h.2.1.1.2.2.2.2.2 (by decide +kernel)
  have v102:=hop inv true 78 e102 v0 h.2.1.2.1.1.1.1 (by decide +kernel)
  have v103:=hop inv true 82 e103 v0 h.2.1.2.1.1.1.2 (by decide +kernel)
  have v104:=hop inv false 79 e104 v0 h.2.1.2.1.1.2.1 (by decide +kernel)
  have v105:=hop inv false 79 e105 v3 h.2.1.2.1.1.2.2.1 (by decide +kernel)
  have v106:=hop inv false 80 e106 v3 h.2.1.2.1.1.2.2.2 (by decide +kernel)
  have v107:=hop inv true 78 e107 v3 h.2.1.2.1.2.1.1 (by decide +kernel)
  have v108:=hop inv true 83 e108 v9 h.2.1.2.1.2.1.2 (by decide +kernel)
  have v109:=hop inv true 68 e109 v6 h.2.1.2.1.2.2.1 (by decide +kernel)
  have v110:=hop inv false 74 e110 v5 h.2.1.2.1.2.2.2.1 (by decide +kernel)
  have v111:=hop inv true 75 e111 v5 h.2.1.2.1.2.2.2.2 (by decide +kernel)
  have v112:=hop inv false 77 e112 v3 h.2.1.2.2.1.1.1 (by decide +kernel)
  have v113:=hop inv true 81 e113 v5 h.2.1.2.2.1.1.2 (by decide +kernel)
  have v114:=hop inv false 74 e114 v5 h.2.1.2.2.1.2.1 (by decide +kernel)
  have v115:=hop inv true 69 e115 v5 h.2.1.2.2.1.2.2.1 (by decide +kernel)
  have v116:=hop inv true 78 e116 v0 h.2.1.2.2.1.2.2.2 (by decide +kernel)
  have v117:=hop inv false 81 e117 v8 h.2.1.2.2.2.1.1 (by decide +kernel)
  have v118:=hop inv true 83 e118 v8 h.2.1.2.2.2.1.2.1 (by decide +kernel)
  have v119:=hop inv false 76 e119 v8 h.2.1.2.2.2.1.2.2 (by decide +kernel)
  have v120:=hop inv false 84 e120 v21 h.2.1.2.2.2.2.1 (by decide +kernel)
  have v121:=hop inv false 80 e121 v0 h.2.1.2.2.2.2.2.1 (by decide +kernel)
  have v122:=hop inv false 78 e122 v0 h.2.1.2.2.2.2.2.2 (by decide +kernel)
  have v123:=hop inv false 74 e123 v43 h.2.2.1.1.1.1.1 (by decide +kernel)
  have v124:=hop inv false 85 e124 v5 h.2.2.1.1.1.1.2 (by decide +kernel)
  have v125:=hop inv true 74 e125 v3 h.2.2.1.1.1.2.1 (by decide +kernel)
  have v126:=hop inv false 76 e126 v5 h.2.2.1.1.1.2.2.1 (by decide +kernel)
  have v127:=hop inv false 83 e127 v5 h.2.2.1.1.1.2.2.2 (by decide +kernel)
  have v128:=hop inv true 79 e128 v5 h.2.2.1.1.2.1.1 (by decide +kernel)
  have v129:=hop inv false 81 e129 v6 h.2.2.1.1.2.1.2 (by decide +kernel)
  have v130:=hop inv false 85 e130 v6 h.2.2.1.1.2.2.1 (by decide +kernel)
  have v131:=hop inv false 80 e131 v3 h.2.2.1.1.2.2.2.1 (by decide +kernel)
  have v132:=hop inv false 81 e132 v31 h.2.2.1.1.2.2.2.2 (by decide +kernel)
  have v133:=hop inv false 66 e133 v6 h.2.2.1.2.1.1.1 (by decide +kernel)
  have v134:=hop inv false 77 e134 v0 h.2.2.1.2.1.1.2 (by decide +kernel)
  have v135:=hop inv false 63 e135 v77 h.2.2.1.2.1.2.1 (by decide +kernel)
  have v136:=hop inv true 65 e136 v37 h.2.2.1.2.1.2.2.1 (by decide +kernel)
  have v137:=hop inv false 65 e137 v37 h.2.2.1.2.1.2.2.2 (by decide +kernel)
  have v138:=hop inv true 82 e138 v37 h.2.2.1.2.2.1.1 (by decide +kernel)
  have v139:=hop inv true 76 e139 v7 h.2.2.1.2.2.1.2 (by decide +kernel)
  have v140:=hop inv true 70 e140 v8 h.2.2.1.2.2.2.1 (by decide +kernel)
  have v141:=hop inv false 71 e141 v21 h.2.2.1.2.2.2.2.1 (by decide +kernel)
  have v142:=hop inv false 80 e142 v3 h.2.2.1.2.2.2.2.2 (by decide +kernel)
  have v143:=hop inv true 85 e143 v5 h.2.2.2.1.1.1.1 (by decide +kernel)
  have v144:=hop inv false 83 e144 v5 h.2.2.2.1.1.1.2 (by decide +kernel)
  have v145:=hop inv false 77 e145 v5 h.2.2.2.1.1.2.1 (by decide +kernel)
  have v146:=hop inv false 65 e146 v5 h.2.2.2.1.1.2.2.1 (by decide +kernel)
  have v147:=hop inv false 72 e147 v5 h.2.2.2.1.1.2.2.2 (by decide +kernel)
  have v148:=hop inv false 75 e148 v6 h.2.2.2.1.2.1.1 (by decide +kernel)
  have v149:=hop inv false 72 e149 v37 h.2.2.2.1.2.1.2 (by decide +kernel)
  have v150:=hop inv true 72 e150 v43 h.2.2.2.1.2.2.1 (by decide +kernel)
  have v151:=hop inv false 76 e151 v5 h.2.2.2.1.2.2.2.1 (by decide +kernel)
  have v152:=hop inv true 81 e152 v6 h.2.2.2.1.2.2.2.2 (by decide +kernel)
  have v153:=hop inv false 81 e153 v6 h.2.2.2.2.1.1.1 (by decide +kernel)
  have v154:=hop inv true 67 e154 v5 h.2.2.2.2.1.1.2 (by decide +kernel)
  have v155:=hop inv false 80 e155 v78 h.2.2.2.2.1.2.1 (by decide +kernel)
  have v156:=hop inv false 84 e156 v5 h.2.2.2.2.1.2.2.1 (by decide +kernel)
  have v157:=hop inv false 85 e157 v5 h.2.2.2.2.1.2.2.2 (by decide +kernel)
  have v158:=hop inv false 80 e158 v5 h.2.2.2.2.2.1.1 (by decide +kernel)
  have v159:=hop inv true 76 e159 v5 h.2.2.2.2.2.1.2.1 (by decide +kernel)
  have v160:=hop inv false 81 e160 v5 h.2.2.2.2.2.1.2.2 (by decide +kernel)
  have v161:=hop inv false 79 e161 v5 h.2.2.2.2.2.2.1 (by decide +kernel)
  have v162:=hop inv false 82 e162 v5 h.2.2.2.2.2.2.2.1 (by decide +kernel)
  have v163:=hop inv false 80 e163 v5 h.2.2.2.2.2.2.2.2 (by decide +kernel)
  exact ⟨⟨⟨⟨⟨⟨⟨port v0,port v1⟩,⟨port v3,⟨port v4,port v5⟩⟩⟩,⟨⟨port v6,port v7⟩,⟨port v8,⟨port v9,port v10⟩⟩⟩⟩,⟨⟨⟨port v11,port v12⟩,⟨port v13,⟨port v14,port v15⟩⟩⟩,⟨⟨port v16,port v17⟩,⟨port v18,⟨port v19,port v20⟩⟩⟩⟩⟩,⟨⟨⟨⟨port v21,port v22⟩,⟨port v23,⟨port v24,port v25⟩⟩⟩,⟨⟨port v26,port v27⟩,⟨port v28,⟨port v29,port v30⟩⟩⟩⟩,⟨⟨⟨port v31,port v32⟩,⟨port v33,⟨port v34,port v35⟩⟩⟩,⟨⟨port v36,port v37⟩,⟨port v38,⟨port v39,port v40⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨port v41,port v42⟩,⟨port v43,⟨port v44,port v45⟩⟩⟩,⟨⟨port v46,port v47⟩,⟨port v48,⟨port v49,port v50⟩⟩⟩⟩,⟨⟨⟨port v51,port v52⟩,⟨port v53,⟨port v54,port v56⟩⟩⟩,⟨⟨port v57,port v58⟩,⟨port v59,⟨port v60,port v61⟩⟩⟩⟩⟩,⟨⟨⟨⟨port v62,port v63⟩,⟨port v64,⟨port v65,port v66⟩⟩⟩,⟨⟨port v67,port v68⟩,⟨port v69,⟨port v70,port v71⟩⟩⟩⟩,⟨⟨⟨port v72,port v73⟩,⟨port v74,⟨port v75,port v76⟩⟩⟩,⟨⟨port v77,⟨port v78,port v79⟩⟩,⟨port v80,⟨port v81,port v82⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨port v83,port v84⟩,⟨port v85,⟨port v86,port v87⟩⟩⟩,⟨⟨port v88,port v89⟩,⟨port v90,⟨port v91,port v92⟩⟩⟩⟩,⟨⟨⟨port v93,port v94⟩,⟨port v95,⟨port v96,port v97⟩⟩⟩,⟨⟨port v98,port v99⟩,⟨port v100,⟨port v101,port v102⟩⟩⟩⟩⟩,⟨⟨⟨⟨port v103,port v104⟩,⟨port v105,⟨port v106,port v107⟩⟩⟩,⟨⟨port v108,port v109⟩,⟨port v110,⟨port v111,port v112⟩⟩⟩⟩,⟨⟨⟨port v113,port v114⟩,⟨port v115,⟨port v116,port v117⟩⟩⟩,⟨⟨port v118,port v119⟩,⟨port v120,⟨port v121,port v122⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨port v123,port v124⟩,⟨port v125,⟨port v126,port v127⟩⟩⟩,⟨⟨port v128,port v129⟩,⟨port v130,⟨port v131,port v132⟩⟩⟩⟩,⟨⟨⟨port v133,port v134⟩,⟨port v135,⟨port v136,port v137⟩⟩⟩,⟨⟨port v138,port v139⟩,⟨port v140,⟨port v141,port v142⟩⟩⟩⟩⟩,⟨⟨⟨⟨port v143,port v144⟩,⟨port v145,⟨port v146,port v147⟩⟩⟩,⟨⟨port v148,port v149⟩,⟨port v150,⟨port v151,port v152⟩⟩⟩⟩,⟨⟨⟨port v153,port v154⟩,⟨port v155,⟨port v156,port v157⟩⟩⟩,⟨⟨port v158,⟨port v159,port v160⟩⟩,⟨port v161,⟨port v162,port v163⟩⟩⟩⟩⟩⟩⟩⟩
#print axioms build0
end CollatzConjecture.RayFortyGraphBook

namespace CollatzConjecture.RayFortyGraphBook
open Row314BinaryJoin (Port Good Tree Ready Result)
open RayFortyLabelGraph (Reach Need X hop port)
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 2048
def e164:Port:=⟨0,1,208360568163608,1853020188851841⟩
def e165:Port:=⟨0,1,23151174240401,205891132094649⟩
def e166:Port:=⟨0,1,285816965933,2541865828329⟩
def e167:Port:=⟨0,1,5625735340441754,50031545098999707⟩
def e168:Port:=⟨0,1,208360568164510,1853020188851841⟩
def e169:Port:=⟨0,1,23151174240502,205891132094649⟩
def e170:Port:=⟨0,1,69453522721259,617673396283947⟩
def e171:Port:=⟨0,1,69453522721502,617673396283947⟩
def e172:Port:=⟨0,1,625081704490694,5559060566555523⟩
def e173:Port:=⟨0,1,208360568163565,1853020188851841⟩
def e174:Port:=⟨0,1,16877206021250465,150094635296999121⟩
def e175:Port:=⟨0,1,208360568163586,1853020188851841⟩
def e176:Port:=⟨0,1,208360568163772,1853020188851841⟩
def e177:Port:=⟨0,1,208360568164390,1853020188851841⟩
def e178:Port:=⟨0,1,208360568164430,1853020188851841⟩
def e179:Port:=⟨0,1,208360568164499,1853020188851841⟩
def e180:Port:=⟨0,1,5625735340416731,50031545098999707⟩
def e181:Port:=⟨0,1,50631618063750578,450283905890997363⟩
def e182:Port:=⟨0,1,625081704490748,5559060566555523⟩
def e183:Port:=⟨0,1,5625735340417166,50031545098999707⟩
def e184:Port:=⟨0,1,625081704490799,5559060566555523⟩
def e185:Port:=⟨0,1,4101161063164187588,36472996377170786403⟩
def e186:Port:=⟨0,1,455684562573798622,4052555153018976267⟩
def e187:Port:=⟨0,1,625081704490808,5559060566555523⟩
def e188:Port:=⟨0,1,625081704490825,5559060566555523⟩
def e189:Port:=⟨0,1,16877206021252312,150094635296999121⟩
def e190:Port:=⟨0,1,5625735340417438,50031545098999707⟩
def e191:Port:=⟨0,1,625081704490829,5559060566555523⟩
def e192:Port:=⟨0,1,625081704491312,5559060566555523⟩
def e193:Port:=⟨0,1,625081704493307,5559060566555523⟩
def e194:Port:=⟨0,1,625081704493547,5559060566555523⟩
def e195:Port:=⟨0,1,1875245113472081,16677181699666569⟩
def e196:Port:=⟨0,1,1875245113472389,16677181699666569⟩
def e197:Port:=⟨0,1,1875245113472419,16677181699666569⟩
def e198:Port:=⟨0,1,1875245113473902,16677181699666569⟩
def e199:Port:=⟨0,1,5625735340416218,50031545098999707⟩
def e200:Port:=⟨0,1,50631618063746141,450283905890997363⟩
def e201:Port:=⟨0,1,5625735340416238,50031545098999707⟩
def e202:Port:=⟨0,1,5625735340416248,50031545098999707⟩
def e203:Port:=⟨0,1,5625735340416734,50031545098999707⟩
def e204:Port:=⟨0,1,5625735340416754,50031545098999707⟩
def e205:Port:=⟨0,1,5625735340417129,50031545098999707⟩
def e206:Port:=⟨0,1,5625735340417132,50031545098999707⟩
def e207:Port:=⟨0,1,5625735340417165,50031545098999707⟩
def e208:Port:=⟨0,1,5625735340417168,50031545098999707⟩
def e209:Port:=⟨0,1,5625735340417169,50031545098999707⟩
def e210:Port:=⟨0,1,5625735340417172,50031545098999707⟩
def e211:Port:=⟨0,1,5625735340417193,50031545098999707⟩
def e212:Port:=⟨0,1,5625735340417352,50031545098999707⟩
def e213:Port:=⟨0,1,16877206021265407,150094635296999121⟩
def e214:Port:=⟨0,1,5625735340421803,50031545098999707⟩
def e215:Port:=⟨0,1,5625735340438520,50031545098999707⟩
def e216:Port:=⟨0,1,16877206021249925,150094635296999121⟩
def e217:Port:=⟨0,1,16877206021250135,150094635296999121⟩
def e218:Port:=⟨0,1,16877206021250132,150094635296999121⟩
def e219:Port:=⟨0,1,16877206021250129,150094635296999121⟩
def e220:Port:=⟨0,1,50631618063751397,450283905890997363⟩
def e221:Port:=⟨0,1,16877206021250464,150094635296999121⟩
def e222:Port:=⟨0,1,16877206021251385,150094635296999121⟩
def e223:Port:=⟨0,1,16877206021251386,150094635296999121⟩
def e224:Port:=⟨0,1,50631618063754211,450283905890997363⟩
def e225:Port:=⟨0,1,16877206021251404,150094635296999121⟩
def e226:Port:=⟨0,1,16877206021251403,150094635296999121⟩
def e227:Port:=⟨0,1,50631618063754228,450283905890997363⟩
def e228:Port:=⟨0,1,50631618063754223,450283905890997363⟩
def e229:Port:=⟨0,1,50631618063754232,450283905890997363⟩
def e230:Port:=⟨0,1,16877206021251410,150094635296999121⟩
def e231:Port:=⟨0,1,50631618063754253,450283905890997363⟩
def e232:Port:=⟨0,1,16877206021251412,150094635296999121⟩
def e233:Port:=⟨0,1,16877206021251502,150094635296999121⟩
def e234:Port:=⟨0,1,16877206021251511,150094635296999121⟩
def e235:Port:=⟨0,1,50631618063754721,450283905890997363⟩
def e236:Port:=⟨0,1,16877206021251575,150094635296999121⟩
def e237:Port:=⟨0,1,16877206021251743,150094635296999121⟩
def e238:Port:=⟨0,1,16877206021252133,150094635296999121⟩
def e239:Port:=⟨0,1,16877206021265374,150094635296999121⟩
def e240:Port:=⟨0,1,16877206021265375,150094635296999121⟩
def e241:Port:=⟨0,1,50631618063746143,450283905890997363⟩
def e242:Port:=⟨0,1,50631618063749785,450283905890997363⟩
def e243:Port:=⟨0,1,50631618063750905,450283905890997363⟩
def e244:Port:=⟨0,1,50631618063751235,450283905890997363⟩
def e245:Port:=⟨0,1,50631618063751337,450283905890997363⟩
def e246:Port:=⟨0,1,50631618063751391,450283905890997363⟩
def e247:Port:=⟨0,1,50631618063752488,450283905890997363⟩
def e248:Port:=⟨0,1,50631618063754150,450283905890997363⟩
def e249:Port:=⟨0,1,50631618063754154,450283905890997363⟩
def e250:Port:=⟨0,1,50631618063754157,450283905890997363⟩
def e251:Port:=⟨0,1,50631618063754181,450283905890997363⟩
def e252:Port:=⟨0,1,50631618063754222,450283905890997363⟩
def e253:Port:=⟨0,1,50631618063754445,450283905890997363⟩
def e254:Port:=⟨0,1,50631618063754468,450283905890997363⟩
def e255:Port:=⟨0,1,50631618063754484,450283905890997363⟩
def e256:Port:=⟨0,1,50631618063754502,450283905890997363⟩
def e257:Port:=⟨0,1,50631618063754520,450283905890997363⟩
def e258:Port:=⟨0,1,50631618063754541,450283905890997363⟩
def e259:Port:=⟨0,1,50631618063754718,450283905890997363⟩
def e260:Port:=⟨0,1,50631618063755110,450283905890997363⟩
def e261:Port:=⟨0,1,50631618063755146,450283905890997363⟩
def e262:Port:=⟨0,1,50631618063755227,450283905890997363⟩
def e263:Port:=⟨0,1,50631618063755431,450283905890997363⟩
def e264:Port:=⟨0,1,50631618063755444,450283905890997363⟩
def e265:Port:=⟨0,1,50631618063755632,450283905890997363⟩
def e266:Port:=⟨0,1,50631618063755735,450283905890997363⟩
def e267:Port:=⟨0,1,50631618063755765,450283905890997363⟩
def e268:Port:=⟨0,1,50631618063755870,450283905890997363⟩
def e269:Port:=⟨0,1,50631618063756124,450283905890997363⟩
def e270:Port:=⟨0,1,50631618063756133,450283905890997363⟩
def e271:Port:=⟨0,1,50631618063756385,450283905890997363⟩
def e272:Port:=⟨0,1,50631618063756743,450283905890997363⟩
def e273:Port:=⟨0,1,50631618063756827,450283905890997363⟩
def e274:Port:=⟨0,1,50631618063756905,450283905890997363⟩
def e275:Port:=⟨0,1,50631618063757100,450283905890997363⟩
def e276:Port:=⟨0,1,50631618063757127,450283905890997363⟩
def e277:Port:=⟨0,1,50631618063795587,450283905890997363⟩
def e278:Port:=⟨0,1,50631618063797783,450283905890997363⟩
def e279:Port:=⟨0,1,151894854191251543,1350851717672992089⟩
def e280:Port:=⟨0,1,151894854191253649,1350851717672992089⟩
def e281:Port:=⟨0,1,151894854191254970,1350851717672992089⟩
def e282:Port:=⟨0,1,151894854191261468,1350851717672992089⟩
def e283:Port:=⟨0,1,242169459618774556138571,2153693963075557766310747⟩
def e284:Port:=⟨0,1,455684562573784402,4052555153018976267⟩
def e285:Port:=⟨0,1,151894854191261483,1350851717672992089⟩
def e286:Port:=⟨0,1,151894854191262122,1350851717672992089⟩
def e287:Port:=⟨0,1,151894854191262491,1350851717672992089⟩
def e288:Port:=⟨0,1,151894854191262563,1350851717672992089⟩
def e289:Port:=⟨0,1,151894854191262683,1350851717672992089⟩
def e290:Port:=⟨0,1,151894854191262715,1350851717672992089⟩
def e291:Port:=⟨0,1,151894854191263148,1350851717672992089⟩
def e292:Port:=⟨0,1,151894854191263261,1350851717672992089⟩
def e293:Port:=⟨0,1,151894854191263445,1350851717672992089⟩
def e294:Port:=⟨0,1,151894854191263670,1350851717672992089⟩
def e295:Port:=⟨0,1,151894854191263769,1350851717672992089⟩
def e296:Port:=⟨0,1,151894854191264159,1350851717672992089⟩
def e297:Port:=⟨0,1,151894854191264744,1350851717672992089⟩
def e298:Port:=⟨0,1,151894854191265917,1350851717672992089⟩
def e299:Port:=⟨0,1,151894854191266067,1350851717672992089⟩
def e300:Port:=⟨0,1,151894854191266183,1350851717672992089⟩
def e301:Port:=⟨0,1,151894854191266375,1350851717672992089⟩
def e302:Port:=⟨0,1,151894854191267311,1350851717672992089⟩
def e303:Port:=⟨0,1,151894854191267350,1350851717672992089⟩
def e304:Port:=⟨0,1,151894854191267351,1350851717672992089⟩
def e305:Port:=⟨0,1,151894854191268416,1350851717672992089⟩
def e306:Port:=⟨0,1,151894854191268424,1350851717672992089⟩
def e307:Port:=⟨0,1,151894854191268502,1350851717672992089⟩
def e308:Port:=⟨0,1,151894854191268911,1350851717672992089⟩
def e309:Port:=⟨0,1,151894854191269166,1350851717672992089⟩
def e310:Port:=⟨0,1,151894854191269193,1350851717672992089⟩
def e311:Port:=⟨0,1,151894854191269510,1350851717672992089⟩
def e312:Port:=⟨0,1,151894854191388239,1350851717672992089⟩
def e313:Port:=⟨0,1,151894854191393291,1350851717672992089⟩
def e314:Port:=⟨0,1,455684562573758144,4052555153018976267⟩
def e315:Port:=⟨0,1,455684562573772378,4052555153018976267⟩
def e316:Port:=⟨0,1,455684562573773048,4052555153018976267⟩
def e317:Port:=⟨0,1,455684562573787385,4052555153018976267⟩
def e318:Port:=⟨0,1,455684562573787873,4052555153018976267⟩
def e319:Port:=⟨0,1,455684562573787882,4052555153018976267⟩
def e320:Port:=⟨0,1,455684562573788023,4052555153018976267⟩
def e321:Port:=⟨0,1,455684562573788063,4052555153018976267⟩
def e322:Port:=⟨0,1,455684562573788279,4052555153018976267⟩
def e323:Port:=⟨0,1,455684562573789889,4052555153018976267⟩
def e324:Port:=⟨0,1,455684562573790493,4052555153018976267⟩
def e325:Port:=⟨0,1,455684562573791555,4052555153018976267⟩
def e326:Port:=⟨0,1,455684562573794779,4052555153018976267⟩
def e327:Port:=⟨0,1,455684562573797741,4052555153018976267⟩
def e328:Port:=⟨0,1,455684562573798200,4052555153018976267⟩
def e329:Port:=⟨0,1,455684562573798491,4052555153018976267⟩
def e330:Port:=⟨0,1,455684562573798563,4052555153018976267⟩
def e331:Port:=⟨0,1,455684562573798665,4052555153018976267⟩
def e332:Port:=⟨0,1,455684562573802811,4052555153018976267⟩
def e333:Port:=⟨0,1,455684562573804715,4052555153018976267⟩
def e334:Port:=⟨0,1,455684562573813685,4052555153018976267⟩
def e335:Port:=⟨0,1,1367053687721330099,12157665459056928801⟩
def e336:Port:=⟨0,1,1367053687721330851,12157665459056928801⟩
def e337:Port:=⟨0,1,1367053687721360035,12157665459056928801⟩
def e338:Port:=⟨0,1,1367053687721362265,12157665459056928801⟩
def e339:Port:=⟨0,1,1367053687721363627,12157665459056928801⟩
def e340:Port:=⟨0,1,1367053687721365967,12157665459056928801⟩
def e341:Port:=⟨0,1,1367053687721369915,12157665459056928801⟩
def e342:Port:=⟨0,1,1367053687721373947,12157665459056928801⟩
def e343:Port:=⟨0,1,1367053687721396866,12157665459056928801⟩
def e344:Port:=⟨0,1,1367053687721396881,12157665459056928801⟩
def e345:Port:=⟨0,1,1367053687721396924,12157665459056928801⟩
def e346:Port:=⟨0,1,1367053687721396960,12157665459056928801⟩
def e347:Port:=⟨0,1,1367053687721397026,12157665459056928801⟩
def e348:Port:=⟨0,1,1367053687721400881,12157665459056928801⟩
def e349:Port:=⟨0,1,1367053687721402923,12157665459056928801⟩
def e350:Port:=⟨0,1,1367053687721408260,12157665459056928801⟩
def e351:Port:=⟨0,1,4101161063163994280,36472996377170786403⟩
def e352:Port:=⟨0,1,4101161063164086449,36472996377170786403⟩
def e353:Port:=⟨0,1,4101161063164113091,36472996377170786403⟩
def e354:Port:=⟨0,1,4101161063164186631,36472996377170786403⟩
def e355:Port:=⟨0,1,4101161063164188709,36472996377170786403⟩
def e356:Port:=⟨0,1,4101161063164192139,36472996377170786403⟩
def e357:Port:=⟨0,1,12303483189491977504,109418989131512359209⟩
def e358:Port:=⟨0,1,12303483189491978210,109418989131512359209⟩
def e359:Port:=⟨0,1,12303483189491984228,109418989131512359209⟩
def e360:Port:=⟨0,1,12303483189492569606,109418989131512359209⟩
def e361:Port:=⟨0,1,36910449568475930314,328256967394537077627⟩
def e362:Port:=⟨0,1,36910449568477699204,328256967394537077627⟩
def e363:Port:=⟨0,1,36910449568477716841,328256967394537077627⟩
def e364:Port:=⟨0,1,110731348705427790955,984770902183611232881⟩
def e365:Port:=⟨0,1,110731348705427861438,984770902183611232881⟩
def e366:Port:=⟨0,1,110731348705433105963,984770902183611232881⟩
def e367:Port:=⟨0,1,332194046116283301353,2954312706550833698643⟩
def e368:Port:=⟨0,1,332194046116283351264,2954312706550833698643⟩
def e369:Port:=⟨0,1,332194046116283382947,2954312706550833698643⟩
def e370:Port:=⟨0,1,996582138348850441636,8862938119652501095929⟩
def e371:Port:=⟨0,1,996582138348850444745,8862938119652501095929⟩
def e372:Port:=⟨0,1,996582138348897854711,8862938119652501095929⟩
def e373:Port:=⟨0,1,26907717735420241477040,239299329230617529590083⟩

def Need1 (P H : ℕ → Prop) :=
  (((((((Need P H 8652347827179922 76948221758275584 ∧
  (Need P H 2563658615460754 22799473113563136 ∧
  Need P H 42002982755892326962 373546567492618420224)) ∧
  (Need P H 43011054342033749348914 382511685112441262309376 ∧
  (Need P H 3937779633364892722 35019990702432976896 ∧
  Need P H 3845487923194258 34199209670344704))) ∧
  ((Need P H 119610056363457023794 1063732217586401673216 ∧
  (Need P H 2923464699823762 25999348907114496 ∧
  Need P H 18145288550463199741234 161372117156811157536768)) ∧
  ((Need P H 57348072455790833712946 510015580149921683079168 ∧
  Need P H 1376353738938980119237426 12240373923598120393900032) ∧
  (Need P H 917569159293472638787378 8160249282398746929266688 ∧
  Need P H 149343938687531312434 1328165573307087716352)))) ∧
  (((Need P H 9558012076003794603826 85002596691653613846528 ∧
  (Need P H 18667992335951056690 166020696663385964544 ∧
  Need P H 24193718067286365774130 215162822875748210049024)) ∧
  (Need P H 305856386430879539171890 2720083094132915643088896 ∧
  (Need P H 172044217367369744633650 1530046740449765049237504 ∧
  Need P H 114696144911588684168242 1020031160299843366158336))) ∧
  ((Need P H 11010829911512514080576050 97922991388784963151200256 ∧
  (Need P H 1223425545723634816684594 10880332376531662572355584 ∧
  Need P H 3096795912612950630633266 27540841328095770886275072)) ∧
  ((Need P H 5103362404818705224242 45385907950353138057216 ∧
  Need P H 229392289823187956649778 2040062320599686732316672) ∧
  (Need P H 387099489076630553495602 3442605166011971360784384 ∧
  Need P H 2064530608408696198042162 18360560885397180590850048))))) ∧
  ((((Need P H 14337018113949278799922 127503895037480420769792 ∧
  (Need P H 30763903385554066 273593677362757632 ∧
  Need P H 14681106548742322995153202 130563988518379950868267008)) ∧
  (Need P H 28674036228023117809714 255007790074960841539584 ∧
  (Need P H 258066326051032237118002 2295070110674647573856256 ∧
  Need P H 516132652102149266834482 4590140221349295147712512))) ∧
  ((Need P H 38232048303863517242674 340010386766614455386112 ∧
  (Need P H 76464096607787450701618 680020773533228910772224 ∧
  Need P H 19574808731574497412482098 174085318024506601157689344)) ∧
  ((Need P H 1835138318585116528251442 16320498564797493858533376 ∧
  Need P H 33032489734532097079658290 293768974166354889453600768) ∧
  (Need P H 2446851091446826463535922 21760664753063325144711168 ∧
  Need P H 6804483206424292981810 60514543933804184076288)))) ∧
  (((Need P H 9787404365788186164842290 87042659012253300578844672 ∧
  (Need P H 74671969343481727282 664082786653543858176 ∧
  Need P H 1548397956306437216833330 13770420664047885443137536)) ∧
  (Need P H 2688190896365359632946 23906980319527578894336 ∧
  (Need P H 6193591825225791202013746 55081682656191541772550144 ∧
  Need P H 611712772861806736837426 5440166188265831286177792))) ∧
  ((Need P H 145162308403729556443954 1290976937254489260294144 ∧
  (Need P H 1376353738939070533653298 12240373923598120393900032 ∧
  Need P H 305856386430913151633458 2720083094132915643088896)) ∧
  ((Need P H 1223425545724621115658802 10880332376531662572355584 ∧
  Need P H 489922790862990668013874 4357047163233901253492736) ∧
  (Need P H 1344095448187781799730 11953490159763789447168 ∧
  Need P H 9787404365787990014387506 87042659012253300578844672)))))) ∧
  (((((Need P H 43011054341842287759922 382511685112441262309376 ∧
  (Need P H 1741947700844612440461106 15491723247053871123529728 ∧
  Need P H 2064530608408429238981170 18360560885397180590850048)) ∧
  (Need P H 21505527170921563310386 191255842556220631154688 ∧
  (Need P H 37161550951352464109962546 330490095937149250635300864 ∧
  Need P H 1032265304204291397992242 9180280442698590295425024))) ∧
  ((Need P H 3096795912612874392736306 27540841328095770886275072 ∧
  (Need P H 39149617463155392863422258 348170636049013202315378688 ∧
  Need P H 3483895401689487468470578 30983446494107742247059456)) ∧
  ((Need P H 287388273851521131826 2555839994964983414784 ∧
  Need P H 145162308403728689711410 1290976937254489260294144) ∧
  (Need P H 1376353738939057037682994 12240373923598120393900032 ∧
  Need P H 32258290756384149246514 286883763834330946732032)))) ∧
  (((Need P H 2064530608408585876241458 18360560885397180590850048 ∧
  (Need P H 1223425545723607025419570 10880332376531662572355584 ∧
  Need P H 8258122433634344751568690 73442243541588722363400192)) ∧
  (Need P H 4893702182894452620706354 43521329506126650289422336 ∧
  (Need P H 310029266092731017430322 2757193907983953136975872 ∧
  Need P H 9558012075965768300338 85002596691653613846528))) ∧
  ((Need P H 896063632121790763570 7968993439842526298112 ∧
  (Need P H 29362213097367133886760754 261127977036759901736534016 ∧
  Need P H 611712772861829412644146 5440166188265831286177792)) ∧
  ((Need P H 1223425545724618699739698 10880332376531662572355584 ∧
  Need P H 305856386431154692646194 2720083094132915643088896) ∧
  (Need P H 2322596934459288104559922 20655630996071828164706304 ∧
  Need P H 29362213097363977989993010 261127977036759901736534016))))) ∧
  ((((Need P H 4536322137616223747890 40343029289202789384192 ∧
  (Need P H 9787404365788272871391794 87042659012253300578844672 ∧
  Need P H 611712772861768267714354 5440166188265831286177792)) ∧
  (Need P H 1376353738938980125430578 12240373923598120393900032 ∧
  (Need P H 14337018113948019643186 127503895037480420769792 ∧
  Need P H 611712772861802279325490 5440166188265831286177792))) ∧
  ((Need P H 172044217367381899662130 1530046740449765049237504 ∧
  (Need P H 6048429516822020345650 53790705718937052512256 ∧
  Need P H 4645193868919313819013682 41311261992143656329412608)) ∧
  ((Need P H 6193591825225756872639538 55081682656191541772550144 ∧
  Need P H 2752707477878126280953650 24480747847196240787800064) ∧
  (Need P H 435486925211188144803634 3872930811763467780882432 ∧
  Need P H 11010829911512513513923378 97922991388784963151200256)))) ∧
  (((Need P H 2064530608408596979814194 18360560885397180590850048 ∧
  (Need P H 6193591825225792942411570 55081682656191541772550144 ∧
  Need P H 229392289823177625734962 2040062320599686732316672)) ∧
  (Need P H 193549744538306794017586 1721302583005985680392192 ∧
  (Need P H 611712772861813868187442 5440166188265831286177792 ∧
  Need P H 688176869469541085516338 6120186961799060196950016))) ∧
  ((Need P H 37161550951355278825431346 330490095937149250635300864 ∧
  (Need P H 9787404365789083984281394 87042659012253300578844672 ∧
  Need P H 229392289823181717148210 2040062320599686732316672)) ∧
  ((Need P H 1161298467229861742250034 10327815498035914082353152 ∧
  Need P H 7168509056974469432626 63751947518740210384896) ∧
  (Need P H 8064572689096283146546 71720940958582736683008 ∧
  Need P H 3670276637170938294694450 32640997129594987717066752))))))) ∧
  ((((((Need P H 435486925211202388302130 3872930811763467780882432 ∧
  (Need P H 1194751509495754297906 10625324586456701730816 ∧
  Need P H 119610056362940725042 1063732217586401673216)) ∧
  (Need P H 29362213097368010273396530 261127977036759901736534016 ∧
  (Need P H 387099489076629713602354 3442605166011971360784384 ∧
  Need P H 2752707477878259884282674 24480747847196240787800064))) ∧
  ((Need P H 5505414955756541266968370 48961495694392481575600128 ∧
  (Need P H 12387183650452224460772146 110163365312383083545100288 ∧
  Need P H 114696144911681792545330 1020031160299843366158336)) ∧
  ((Need P H 16516244867282894599003954 146884487083177444726800384 ∧
  Need P H 33032489734534950918095410 293768974166354889453600768) ∧
  (Need P H 27871163213514251351002930 247867571952861937976475648 ∧
  Need P H 2064530608408481015697202 18360560885397180590850048)))) ∧
  (((Need P H 38232048303862395097906 340010386766614455386112 ∧
  (Need P H 2939536745175482510595634 26142282979403407520956416 ∧
  Need P H 516132652102142333822002 4590140221349295147712512)) ∧
  (Need P H 1032265304204284667644210 9180280442698590295425024 ∧
  (Need P H 21505527170922688844338 191255842556220631154688 ∧
  Need P H 14681106548683258604898610 130563988518379950868267008))) ∧
  ((Need P H 611712772861802710793266 5440166188265831286177792 ∧
  (Need P H 387099489076609845961522 3442605166011971360784384 ∧
  Need P H 1548397956306439720433458 13770420664047885443137536)) ∧
  ((Need P H 39149617463155525797294130 348170636049013202315378688 ∧
  Need P H 2446851091447222150926898 21760664753063325144711168) ∧
  (Need P H 57348072455794338836530 510015580149921683079168 ∧
  Need P H 4893702182894457217389106 43521329506126650289422336))))) ∧
  ((((Need P H 5505414955756268304432178 48961495694392481575600128 ∧
  (Need P H 38232048303863072280370 340010386766614455386112 ∧
  Need P H 3670276637170869068113714 32640997129594987717066752)) ∧
  (Need P H 1032265304204314905031474 9180280442698590295425024 ∧
  (Need P H 217743462605597889565234 1936465405881733890441216 ∧
  Need P H 19574808731578153902576178 174085318024506601157689344))) ∧
  ((Need P H 57348072455795445422386 510015580149921683079168 ∧
  (Need P H 9787404365789149655557426 87042659012253300578844672 ∧
  Need P H 4893702182894576099118898 43521329506126650289422336)) ∧
  ((Need P H 8258122433634597182803762 73442243541588722363400192 ∧
  Need P H 7340553274341915633595186 65281994259189975434133504) ∧
  (Need P H 19574808731578442763378226 174085318024506601157689344 ∧
  Need P H 37161550951355969111494450 330490095937149250635300864)))) ∧
  (((Need P H 4129061216817340987773490 36721121770794361181700096 ∧
  (Need P H 9787404365789269202866738 87042659012253300578844672 ∧
  Need P H 305856386430914717517106 2720083094132915643088896)) ∧
  (Need P H 29362213097367874139736370 261127977036759901736534016 ∧
  (Need P H 2446851091449235083171634 21760664753063325144711168 ∧
  Need P H 1741947700846242143441458 15491723247053871123529728))) ∧
  ((Need P H 8258122433633801460664114 73442243541588722363400192 ∧
  (Need P H 1548397956306386135681074 13770420664047885443137536 ∧
  Need P H 172044217367376490697266 1530046740449765049237504)) ∧
  ((Need P H 31355058615205351975257394 278851018446969680223535104 ∧
  Need P H 1306460775633557734909234 11618792435290403342647296) ∧
  (Need P H 2446851091447211969728306 21760664753063325144711168 ∧
  Need P H 172044217367382145093426 1530046740449765049237504)))))) ∧
  (((((Need P H 11010829911512458235889970 97922991388784963151200256 ∧
  (Need P H 516132652102146681900850 4590140221349295147712512 ∧
  Need P H 32258290756384284005170 286883763834330946732032)) ∧
  (Need P H 122480697715646741664562 1089261790808475313373184 ∧
  (Need P H 6967790803379030838202162 61966892988215484494118912 ∧
  Need P H 19574808731577991874884402 174085318024506601157689344))) ∧
  ((Need P H 3670276637170897368523570 32640997129594987717066752 ∧
  (Need P H 22021659823025406382165810 195845982777569926302400512 ∧
  Need P H 39149617463156302807792690 348170636049013202315378688)) ∧
  ((Need P H 14681106548683615912743730 130563988518379950868267008 ∧
  Need P H 22021659823025428853216050 195845982777569926302400512) ∧
  (Need P H 1376353738939101821929522 12240373923598120393900032 ∧
  Need P H 258066326051082669429298 2295070110674647573856256)))) ∧
  (((Need P H 4645193868919579513565746 41311261992143656329412608 ∧
  (Need P H 4893702182894303843535154 43521329506126650289422336 ∧
  Need P H 19574808731577226189640242 174085318024506601157689344)) ∧
  (Need P H 22021659823024849602053170 195845982777569926302400512 ∧
  (Need P H 3024214758411010276402 26895352859468526256128 ∧
  Need P H 76464096607725373133362 680020773533228910772224))) ∧
  ((Need P H 4129061216817177213762610 36721121770794361181700096 ∧
  (Need P H 19574808731577785557338418 174085318024506601157689344 ∧
  Need P H 29362213097366764897161010 261127977036759901736534016)) ∧
  ((Need P H 20903372410137432118039090 185900678964646453482356736 ∧
  Need P H 12387183650451811773015346 110163365312383083545100288) ∧
  (Need P H 33032489734538165710787122 293768974166354889453600768 ∧
  Need P H 7340553274341814789459762 65281994259189975434133504))))) ∧
  ((((Need P H 4960468257483785746122802 44115102527743250191613952 ∧
  (Need P H 580649233614930375680818 5163907749017957041176576 ∧
  Need P H 5505414955756385104465714 48961495694392481575600128)) ∧
  (Need P H 4893702182894583655561522 43521329506126650289422336 ∧
  (Need P H 6193591825225609336660786 55081682656191541772550144 ∧
  Need P H 9787404365788837167696178 87042659012253300578844672))) ∧
  ((Need P H 516132652102149063854386 4590140221349295147712512 ∧
  (Need P H 15677529307603058937710386 139425509223484840111767552 ∧
  Need P H 33032489734538149142029618 293768974166354889453600768)) ∧
  ((Need P H 30620174428912265611570 272315447702118828343296 ∧
  Need P H 4893702182894306490503986 43521329506126650289422336) ∧
  (Need P H 2322596934459602627002930 20655630996071828164706304 ∧
  Need P H 3670276637170731873767986 32640997129594987717066752)))) ∧
  (((Need P H 5505414955756359748388146 48961495694392481575600128 ∧
  (Need P H 16516244867268283420888882 146884487083177444726800384 ∧
  Need P H 76464096607727198806834 680020773533228910772224)) ∧
  ((Need P H 5505414955756360945274674 48961495694392481575600128 ∧
  Need P H 37161550951353637704697906 330490095937149250635300864) ∧
  (Need P H 14681106548682927944184370 130563988518379950868267008 ∧
  Need P H 12387183650451807142035250 110163365312383083545100288))) ∧
  ((Need P H 11010829911512186579207986 97922991388784963151200256 ∧
  (Need P H 39149617463154447052663090 348170636049013202315378688 ∧
  Need P H 1032265304204267745314866 9180280442698590295425024)) ∧
  ((Need P H 2446851091447153893016882 21760664753063325144711168 ∧
  Need P H 24774367300902433244284210 220326730624766167090200576) ∧
  (Need P H 4893702182894540607284530 43521329506126650289422336 ∧
  Need P H 29362213097367242988994354 261127977036759901736534016))))))))
def Got1 (P H : ℕ → Prop) :=
  (((((((Good P H (X P true) e164 ∧
  (Good P H (X P true) e165 ∧
  Good P H (X P true) e168)) ∧
  (Good P H (X P true) e169 ∧
  (Good P H (X P true) e170 ∧
  Good P H (X P true) e171))) ∧
  ((Good P H (X P true) e172 ∧
  (Good P H (X P true) e173 ∧
  Good P H (X P true) e174)) ∧
  (Good P H (X P true) e175 ∧
  (Good P H (X P true) e176 ∧
  Good P H (X P true) e177)))) ∧
  (((Good P H (X P true) e178 ∧
  (Good P H (X P true) e179 ∧
  Good P H (X P true) e180)) ∧
  (Good P H (X P true) e182 ∧
  (Good P H (X P true) e183 ∧
  Good P H (X P true) e184))) ∧
  ((Good P H (X P true) e185 ∧
  (Good P H (X P true) e186 ∧
  Good P H (X P true) e187)) ∧
  ((Good P H (X P true) e188 ∧
  Good P H (X P true) e189) ∧
  (Good P H (X P true) e190 ∧
  Good P H (X P true) e191))))) ∧
  ((((Good P H (X P true) e192 ∧
  (Good P H (X P true) e193 ∧
  Good P H (X P true) e194)) ∧
  (Good P H (X P true) e195 ∧
  (Good P H (X P true) e196 ∧
  Good P H (X P true) e197))) ∧
  ((Good P H (X P true) e198 ∧
  (Good P H (X P true) e199 ∧
  Good P H (X P true) e201)) ∧
  (Good P H (X P true) e202 ∧
  (Good P H (X P true) e203 ∧
  Good P H (X P true) e204)))) ∧
  (((Good P H (X P true) e205 ∧
  (Good P H (X P true) e206 ∧
  Good P H (X P true) e207)) ∧
  (Good P H (X P true) e208 ∧
  (Good P H (X P true) e209 ∧
  Good P H (X P true) e210))) ∧
  ((Good P H (X P true) e211 ∧
  (Good P H (X P true) e212 ∧
  Good P H (X P true) e213)) ∧
  ((Good P H (X P true) e214 ∧
  Good P H (X P true) e215) ∧
  (Good P H (X P true) e216 ∧
  Good P H (X P true) e217)))))) ∧
  (((((Good P H (X P true) e218 ∧
  (Good P H (X P true) e219 ∧
  Good P H (X P true) e221)) ∧
  (Good P H (X P true) e222 ∧
  (Good P H (X P true) e223 ∧
  Good P H (X P true) e224))) ∧
  ((Good P H (X P true) e225 ∧
  (Good P H (X P true) e226 ∧
  Good P H (X P true) e227)) ∧
  (Good P H (X P true) e228 ∧
  (Good P H (X P true) e229 ∧
  Good P H (X P true) e230)))) ∧
  (((Good P H (X P true) e231 ∧
  (Good P H (X P true) e232 ∧
  Good P H (X P true) e233)) ∧
  (Good P H (X P true) e234 ∧
  (Good P H (X P true) e235 ∧
  Good P H (X P true) e236))) ∧
  ((Good P H (X P true) e237 ∧
  (Good P H (X P true) e238 ∧
  Good P H (X P true) e239)) ∧
  ((Good P H (X P true) e240 ∧
  Good P H (X P true) e241) ∧
  (Good P H (X P true) e242 ∧
  Good P H (X P true) e243))))) ∧
  ((((Good P H (X P true) e244 ∧
  (Good P H (X P true) e245 ∧
  Good P H (X P true) e246)) ∧
  (Good P H (X P true) e247 ∧
  (Good P H (X P true) e248 ∧
  Good P H (X P true) e249))) ∧
  ((Good P H (X P true) e250 ∧
  (Good P H (X P true) e251 ∧
  Good P H (X P true) e252)) ∧
  ((Good P H (X P true) e253 ∧
  Good P H (X P true) e254) ∧
  (Good P H (X P true) e255 ∧
  Good P H (X P true) e256)))) ∧
  (((Good P H (X P true) e257 ∧
  (Good P H (X P true) e258 ∧
  Good P H (X P true) e259)) ∧
  (Good P H (X P true) e260 ∧
  (Good P H (X P true) e261 ∧
  Good P H (X P true) e262))) ∧
  ((Good P H (X P true) e263 ∧
  (Good P H (X P true) e264 ∧
  Good P H (X P true) e265)) ∧
  ((Good P H (X P true) e266 ∧
  Good P H (X P true) e267) ∧
  (Good P H (X P true) e268 ∧
  Good P H (X P true) e269))))))) ∧
  ((((((Good P H (X P true) e270 ∧
  (Good P H (X P true) e271 ∧
  Good P H (X P true) e272)) ∧
  (Good P H (X P true) e273 ∧
  (Good P H (X P true) e274 ∧
  Good P H (X P true) e275))) ∧
  ((Good P H (X P true) e276 ∧
  (Good P H (X P true) e277 ∧
  Good P H (X P true) e278)) ∧
  (Good P H (X P true) e279 ∧
  (Good P H (X P true) e280 ∧
  Good P H (X P true) e281)))) ∧
  (((Good P H (X P true) e282 ∧
  (Good P H (X P true) e285 ∧
  Good P H (X P true) e286)) ∧
  (Good P H (X P true) e287 ∧
  (Good P H (X P true) e288 ∧
  Good P H (X P true) e289))) ∧
  ((Good P H (X P true) e290 ∧
  (Good P H (X P true) e291 ∧
  Good P H (X P true) e292)) ∧
  ((Good P H (X P true) e293 ∧
  Good P H (X P true) e294) ∧
  (Good P H (X P true) e295 ∧
  Good P H (X P true) e296))))) ∧
  ((((Good P H (X P true) e297 ∧
  (Good P H (X P true) e298 ∧
  Good P H (X P true) e299)) ∧
  (Good P H (X P true) e300 ∧
  (Good P H (X P true) e301 ∧
  Good P H (X P true) e302))) ∧
  ((Good P H (X P true) e303 ∧
  (Good P H (X P true) e304 ∧
  Good P H (X P true) e305)) ∧
  ((Good P H (X P true) e306 ∧
  Good P H (X P true) e307) ∧
  (Good P H (X P true) e308 ∧
  Good P H (X P true) e309)))) ∧
  (((Good P H (X P true) e310 ∧
  (Good P H (X P true) e311 ∧
  Good P H (X P true) e312)) ∧
  (Good P H (X P true) e313 ∧
  (Good P H (X P true) e314 ∧
  Good P H (X P true) e315))) ∧
  ((Good P H (X P true) e316 ∧
  (Good P H (X P true) e317 ∧
  Good P H (X P true) e318)) ∧
  ((Good P H (X P true) e319 ∧
  Good P H (X P true) e320) ∧
  (Good P H (X P true) e321 ∧
  Good P H (X P true) e322)))))) ∧
  (((((Good P H (X P true) e323 ∧
  (Good P H (X P true) e324 ∧
  Good P H (X P true) e325)) ∧
  (Good P H (X P true) e326 ∧
  (Good P H (X P true) e327 ∧
  Good P H (X P true) e328))) ∧
  ((Good P H (X P true) e329 ∧
  (Good P H (X P true) e330 ∧
  Good P H (X P true) e331)) ∧
  (Good P H (X P true) e332 ∧
  (Good P H (X P true) e333 ∧
  Good P H (X P true) e334)))) ∧
  (((Good P H (X P true) e335 ∧
  (Good P H (X P true) e336 ∧
  Good P H (X P true) e337)) ∧
  (Good P H (X P true) e338 ∧
  (Good P H (X P true) e339 ∧
  Good P H (X P true) e340))) ∧
  ((Good P H (X P true) e341 ∧
  (Good P H (X P true) e342 ∧
  Good P H (X P true) e343)) ∧
  ((Good P H (X P true) e344 ∧
  Good P H (X P true) e345) ∧
  (Good P H (X P true) e346 ∧
  Good P H (X P true) e347))))) ∧
  ((((Good P H (X P true) e348 ∧
  (Good P H (X P true) e349 ∧
  Good P H (X P true) e350)) ∧
  (Good P H (X P true) e351 ∧
  (Good P H (X P true) e352 ∧
  Good P H (X P true) e353))) ∧
  ((Good P H (X P true) e354 ∧
  (Good P H (X P true) e355 ∧
  Good P H (X P true) e356)) ∧
  ((Good P H (X P true) e357 ∧
  Good P H (X P true) e358) ∧
  (Good P H (X P true) e359 ∧
  Good P H (X P true) e360)))) ∧
  (((Good P H (X P true) e361 ∧
  (Good P H (X P true) e362 ∧
  Good P H (X P true) e363)) ∧
  (Good P H (X P true) e364 ∧
  (Good P H (X P true) e365 ∧
  Good P H (X P true) e366))) ∧
  ((Good P H (X P true) e367 ∧
  (Good P H (X P true) e368 ∧
  Good P H (X P true) e369)) ∧
  ((Good P H (X P true) e370 ∧
  Good P H (X P true) e371) ∧
  (Good P H (X P true) e372 ∧
  Good P H (X P true) e373))))))))
theorem build1 {P H : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h : Need1 P H) : Got1 P H := by
  have v164:Reach P H true e164:=RayFortyLabelGraph.root inv true e164 (by decide +kernel)
  have v165:=hop inv true 45 e165 v164 h.1.1.1.1.1.1.1 (by decide +kernel)
  have v166:=hop inv true 48 e166 v165 h.1.1.1.1.1.1.2.1 (by decide +kernel)
  have v167:=hop inv false 62 e167 v166 h.1.1.1.1.1.1.2.2 (by decide +kernel)
  have v168:=hop inv true 72 e168 v167 h.1.1.1.1.1.2.1 (by decide +kernel)
  have v169:=hop inv false 57 e169 v168 h.1.1.1.1.1.2.2.1 (by decide +kernel)
  have v170:=hop inv false 47 e170 v166 h.1.1.1.1.1.2.2.2 (by decide +kernel)
  have v171:=hop inv false 54 e171 v166 h.1.1.1.1.2.1.1 (by decide +kernel)
  have v172:=hop inv false 26 e172 v165 h.1.1.1.1.2.1.2.1 (by decide +kernel)
  have v173:=hop inv true 66 e173 v172 h.1.1.1.1.2.1.2.2 (by decide +kernel)
  have v174:=hop inv false 74 e174 v165 h.1.1.1.1.2.2.1.1 (by decide +kernel)
  have v175:=hop inv true 77 e175 v174 h.1.1.1.1.2.2.1.2 (by decide +kernel)
  have v176:=hop inv false 78 e176 v170 h.1.1.1.1.2.2.2.1 (by decide +kernel)
  have v177:=hop inv false 67 e177 v166 h.1.1.1.1.2.2.2.2 (by decide +kernel)
  have v178:=hop inv false 73 e178 v166 h.1.1.1.2.1.1.1 (by decide +kernel)
  have v179:=hop inv true 64 e179 v171 h.1.1.1.2.1.1.2.1 (by decide +kernel)
  have v180:=hop inv true 68 e180 v165 h.1.1.1.2.1.1.2.2 (by decide +kernel)
  have v181:=hop inv true 78 e181 v180 h.1.1.1.2.1.2.1 (by decide +kernel)
  have v182:=hop inv false 74 e182 v181 h.1.1.1.2.1.2.2.1 (by decide +kernel)
  have v183:=hop inv false 75 e183 v165 h.1.1.1.2.1.2.2.2 (by decide +kernel)
  have v184:=hop inv true 80 e184 v183 h.1.1.1.2.2.1.1 (by decide +kernel)
  have v185:=hop inv false 80 e185 v165 h.1.1.1.2.2.1.2.1 (by decide +kernel)
  have v186:=hop inv false 75 e186 v185 h.1.1.1.2.2.1.2.2 (by decide +kernel)
  have v187:=hop inv true 61 e187 v186 h.1.1.1.2.2.2.1.1 (by decide +kernel)
  have v188:=hop inv true 76 e188 v165 h.1.1.1.2.2.2.1.2 (by decide +kernel)
  have v189:=hop inv true 72 e189 v165 h.1.1.1.2.2.2.2.1 (by decide +kernel)
  have v190:=hop inv false 76 e190 v189 h.1.1.1.2.2.2.2.2 (by decide +kernel)
  have v191:=hop inv false 72 e191 v190 h.1.1.2.1.1.1.1 (by decide +kernel)
  have v192:=hop inv true 50 e192 v170 h.1.1.2.1.1.1.2.1 (by decide +kernel)
  have v193:=hop inv true 82 e193 v166 h.1.1.2.1.1.1.2.2 (by decide +kernel)
  have v194:=hop inv false 73 e194 v169 h.1.1.2.1.1.2.1 (by decide +kernel)
  have v195:=hop inv false 73 e195 v173 h.1.1.2.1.1.2.2.1 (by decide +kernel)
  have v196:=hop inv false 74 e196 v184 h.1.1.2.1.1.2.2.2 (by decide +kernel)
  have v197:=hop inv false 75 e197 v165 h.1.1.2.1.2.1.1 (by decide +kernel)
  have v198:=hop inv false 76 e198 v170 h.1.1.2.1.2.1.2.1 (by decide +kernel)
  have v199:=hop inv false 84 e199 v173 h.1.1.2.1.2.1.2.2 (by decide +kernel)
  have v200:=hop inv false 79 e200 v173 h.1.1.2.1.2.2.1.1 (by decide +kernel)
  have v201:=hop inv false 80 e201 v200 h.1.1.2.1.2.2.1.2 (by decide +kernel)
  have v202:=hop inv true 81 e202 v173 h.1.1.2.1.2.2.2.1 (by decide +kernel)
  have v203:=hop inv true 63 e203 v182 h.1.1.2.1.2.2.2.2 (by decide +kernel)
  have v204:=hop inv true 83 e204 v165 h.1.1.2.2.1.1.1 (by decide +kernel)
  have v205:=hop inv false 66 e205 v164 h.1.1.2.2.1.1.2.1 (by decide +kernel)
  have v206:=hop inv true 74 e206 v205 h.1.1.2.2.1.1.2.2 (by decide +kernel)
  have v207:=hop inv false 68 e207 v183 h.1.1.2.2.1.2.1 (by decide +kernel)
  have v208:=hop inv true 76 e208 v196 h.1.1.2.2.1.2.2.1 (by decide +kernel)
  have v209:=hop inv true 79 e209 v165 h.1.1.2.2.1.2.2.2 (by decide +kernel)
  have v210:=hop inv false 69 e210 v165 h.1.1.2.2.2.1.1 (by decide +kernel)
  have v211:=hop inv true 77 e211 v184 h.1.1.2.2.2.1.2.1 (by decide +kernel)
  have v212:=hop inv false 78 e212 v164 h.1.1.2.2.2.1.2.2 (by decide +kernel)
  have v213:=hop inv false 80 e213 v192 h.1.1.2.2.2.2.1.1 (by decide +kernel)
  have v214:=hop inv true 66 e214 v213 h.1.1.2.2.2.2.1.2 (by decide +kernel)
  have v215:=hop inv false 67 e215 v177 h.1.1.2.2.2.2.2.1 (by decide +kernel)
  have v216:=hop inv false 83 e216 v165 h.1.1.2.2.2.2.2.2 (by decide +kernel)
  have v217:=hop inv true 72 e217 v182 h.1.2.1.1.1.1.1 (by decide +kernel)
  have v218:=hop inv false 71 e218 v217 h.1.2.1.1.1.1.2.1 (by decide +kernel)
  have v219:=hop inv false 76 e219 v218 h.1.2.1.1.1.1.2.2 (by decide +kernel)
  have v220:=hop inv false 71 e220 v165 h.1.2.1.1.1.2.1 (by decide +kernel)
  have v221:=hop inv false 77 e221 v220 h.1.2.1.1.1.2.2.1 (by decide +kernel)
  have v222:=hop inv false 75 e222 v205 h.1.2.1.1.1.2.2.2 (by decide +kernel)
  have v223:=hop inv false 75 e223 v205 h.1.2.1.1.2.1.1 (by decide +kernel)
  have v224:=hop inv false 85 e224 v165 h.1.2.1.1.2.1.2.1 (by decide +kernel)
  have v225:=hop inv false 72 e225 v224 h.1.2.1.1.2.1.2.2 (by decide +kernel)
  have v226:=hop inv false 41 e226 v225 h.1.2.1.1.2.2.1.1 (by decide +kernel)
  have v227:=hop inv true 69 e227 v165 h.1.2.1.1.2.2.1.2 (by decide +kernel)
  have v228:=hop inv false 77 e228 v227 h.1.2.1.1.2.2.2.1 (by decide +kernel)
  have v229:=hop inv true 70 e229 v228 h.1.2.1.1.2.2.2.2 (by decide +kernel)
  have v230:=hop inv true 76 e230 v229 h.1.2.1.2.1.1.1 (by decide +kernel)
  have v231:=hop inv false 80 e231 v165 h.1.2.1.2.1.1.2.1 (by decide +kernel)
  have v232:=hop inv false 78 e232 v231 h.1.2.1.2.1.1.2.2 (by decide +kernel)
  have v233:=hop inv true 82 e233 v208 h.1.2.1.2.1.2.1 (by decide +kernel)
  have v234:=hop inv false 59 e234 v210 h.1.2.1.2.1.2.2.1 (by decide +kernel)
  have v235:=hop inv false 73 e235 v211 h.1.2.1.2.1.2.2.2 (by decide +kernel)
  have v236:=hop inv true 68 e236 v235 h.1.2.1.2.2.1.1 (by decide +kernel)
  have v237:=hop inv false 83 e237 v165 h.1.2.1.2.2.1.2.1 (by decide +kernel)
  have v238:=hop inv false 79 e238 v164 h.1.2.1.2.2.1.2.2 (by decide +kernel)
  have v239:=hop inv false 80 e239 v192 h.1.2.1.2.2.2.1.1 (by decide +kernel)
  have v240:=hop inv false 78 e240 v192 h.1.2.1.2.2.2.1.2 (by decide +kernel)
  have v241:=hop inv true 73 e241 v200 h.1.2.1.2.2.2.2.1 (by decide +kernel)
  have v242:=hop inv false 83 e242 v165 h.1.2.1.2.2.2.2.2 (by decide +kernel)
  have v243:=hop inv false 64 e243 v165 h.1.2.2.1.1.1.1 (by decide +kernel)
  have v244:=hop inv true 83 e244 v175 h.1.2.2.1.1.1.2.1 (by decide +kernel)
  have v245:=hop inv false 79 e245 v175 h.1.2.2.1.1.1.2.2 (by decide +kernel)
  have v246:=hop inv true 77 e246 v175 h.1.2.2.1.1.2.1 (by decide +kernel)
  have v247:=hop inv false 72 e247 v165 h.1.2.2.1.1.2.2.1 (by decide +kernel)
  have v248:=hop inv true 79 e248 v165 h.1.2.2.1.1.2.2.2 (by decide +kernel)
  have v249:=hop inv false 74 e249 v164 h.1.2.2.1.2.1.1 (by decide +kernel)
  have v250:=hop inv true 66 e250 v165 h.1.2.2.1.2.1.2.1 (by decide +kernel)
  have v251:=hop inv false 74 e251 v206 h.1.2.2.1.2.1.2.2 (by decide +kernel)
  have v252:=hop inv false 76 e252 v228 h.1.2.2.1.2.2.1.1 (by decide +kernel)
  have v253:=hop inv true 78 e253 v184 h.1.2.2.1.2.2.1.2 (by decide +kernel)
  have v254:=hop inv false 69 e254 v184 h.1.2.2.1.2.2.2.1 (by decide +kernel)
  have v255:=hop inv true 80 e255 v184 h.1.2.2.1.2.2.2.2 (by decide +kernel)
  have v256:=hop inv false 76 e256 v184 h.1.2.2.2.1.1.1 (by decide +kernel)
  have v257:=hop inv false 76 e257 v210 h.1.2.2.2.1.1.2.1 (by decide +kernel)
  have v258:=hop inv false 76 e258 v165 h.1.2.2.2.1.1.2.2 (by decide +kernel)
  have v259:=hop inv true 71 e259 v211 h.1.2.2.2.1.2.1 (by decide +kernel)
  have v260:=hop inv true 79 e260 v164 h.1.2.2.2.1.2.2.1 (by decide +kernel)
  have v261:=hop inv false 76 e261 v165 h.1.2.2.2.1.2.2.2 (by decide +kernel)
  have v262:=hop inv false 77 e262 v237 h.1.2.2.2.2.1.1 (by decide +kernel)
  have v263:=hop inv false 83 e263 v187 h.1.2.2.2.2.1.2.1 (by decide +kernel)
  have v264:=hop inv true 76 e264 v165 h.1.2.2.2.2.1.2.2 (by decide +kernel)
  have v265:=hop inv true 72 e265 v164 h.1.2.2.2.2.2.1.1 (by decide +kernel)
  have v266:=hop inv false 71 e266 v164 h.1.2.2.2.2.2.1.2 (by decide +kernel)
  have v267:=hop inv false 68 e267 v164 h.1.2.2.2.2.2.2.1 (by decide +kernel)
  have v268:=hop inv true 80 e268 v165 h.1.2.2.2.2.2.2.2 (by decide +kernel)
  have v269:=hop inv true 69 e269 v212 h.2.1.1.1.1.1.1 (by decide +kernel)
  have v270:=hop inv true 70 e270 v212 h.2.1.1.1.1.1.2.1 (by decide +kernel)
  have v271:=hop inv false 54 e271 v164 h.2.1.1.1.1.1.2.2 (by decide +kernel)
  have v272:=hop inv false 83 e272 v164 h.2.1.1.1.1.2.1 (by decide +kernel)
  have v273:=hop inv false 72 e273 v165 h.2.1.1.1.1.2.2.1 (by decide +kernel)
  have v274:=hop inv false 78 e274 v165 h.2.1.1.1.1.2.2.2 (by decide +kernel)
  have v275:=hop inv false 79 e275 v191 h.2.1.1.1.2.1.1 (by decide +kernel)
  have v276:=hop inv false 77 e276 v191 h.2.1.1.1.2.1.2.1 (by decide +kernel)
  have v277:=hop inv false 75 e277 v170 h.2.1.1.1.2.1.2.2 (by decide +kernel)
  have v278:=hop inv false 79 e278 v170 h.2.1.1.1.2.2.1.1 (by decide +kernel)
  have v279:=hop inv true 80 e279 v182 h.2.1.1.1.2.2.1.2 (by decide +kernel)
  have v280:=hop inv false 75 e280 v175 h.2.1.1.1.2.2.2.1 (by decide +kernel)
  have v281:=hop inv false 76 e281 v165 h.2.1.1.1.2.2.2.2 (by decide +kernel)
  have v282:=hop inv false 75 e282 v164 h.2.1.1.2.1.1.1 (by decide +kernel)
  have v283:=hop inv false 67 e283 v282 h.2.1.1.2.1.1.2.1 (by decide +kernel)
  have v284:=hop inv true 74 e284 v283 h.2.1.1.2.1.1.2.2 (by decide +kernel)
  have v285:=hop inv true 75 e285 v284 h.2.1.1.2.1.2.1 (by decide +kernel)
  have v286:=hop inv false 71 e286 v164 h.2.1.1.2.1.2.2.1 (by decide +kernel)
  have v287:=hop inv true 82 e287 v206 h.2.1.1.2.1.2.2.2 (by decide +kernel)
  have v288:=hop inv false 79 e288 v206 h.2.1.1.2.2.1.1 (by decide +kernel)
  have v289:=hop inv false 72 e289 v227 h.2.1.1.2.2.1.2.1 (by decide +kernel)
  have v290:=hop inv false 74 e290 v231 h.2.1.1.2.2.1.2.2 (by decide +kernel)
  have v291:=hop inv false 85 e291 v184 h.2.1.1.2.2.2.1.1 (by decide +kernel)
  have v292:=hop inv false 81 e292 v184 h.2.1.1.2.2.2.1.2 (by decide +kernel)
  have v293:=hop inv false 74 e293 v183 h.2.1.1.2.2.2.2.1 (by decide +kernel)
  have v294:=hop inv false 82 e294 v165 h.2.1.1.2.2.2.2.2 (by decide +kernel)
  have v295:=hop inv false 79 e295 v184 h.2.1.2.1.1.1.1 (by decide +kernel)
  have v296:=hop inv true 75 e296 v211 h.2.1.2.1.1.1.2.1 (by decide +kernel)
  have v297:=hop inv false 80 e297 v164 h.2.1.2.1.1.1.2.2 (by decide +kernel)
  have v298:=hop inv false 75 e298 v197 h.2.1.2.1.1.2.1 (by decide +kernel)
  have v299:=hop inv false 68 e299 v165 h.2.1.2.1.1.2.2.1 (by decide +kernel)
  have v300:=hop inv false 84 e300 v187 h.2.1.2.1.1.2.2.2 (by decide +kernel)
  have v301:=hop inv true 74 e301 v165 h.2.1.2.1.2.1.1 (by decide +kernel)
  have v302:=hop inv false 83 e302 v164 h.2.1.2.1.2.1.2.1 (by decide +kernel)
  have v303:=hop inv true 82 e303 v164 h.2.1.2.1.2.1.2.2 (by decide +kernel)
  have v304:=hop inv true 78 e304 v164 h.2.1.2.1.2.2.1.1 (by decide +kernel)
  have v305:=hop inv false 81 e305 v212 h.2.1.2.1.2.2.1.2 (by decide +kernel)
  have v306:=hop inv false 84 e306 v164 h.2.1.2.1.2.2.2.1 (by decide +kernel)
  have v307:=hop inv false 77 e307 v212 h.2.1.2.1.2.2.2.2 (by decide +kernel)
  have v308:=hop inv false 77 e308 v164 h.2.1.2.2.1.1.1 (by decide +kernel)
  have v309:=hop inv false 83 e309 v164 h.2.1.2.2.1.1.2.1 (by decide +kernel)
  have v310:=hop inv true 78 e310 v238 h.2.1.2.2.1.1.2.2 (by decide +kernel)
  have v311:=hop inv false 83 e311 v164 h.2.1.2.2.1.2.1 (by decide +kernel)
  have v312:=hop inv false 81 e312 v170 h.2.1.2.2.1.2.2.1 (by decide +kernel)
  have v313:=hop inv false 71 e313 v170 h.2.1.2.2.1.2.2.2 (by decide +kernel)
  have v314:=hop inv false 78 e314 v165 h.2.1.2.2.2.1.1 (by decide +kernel)
  have v315:=hop inv true 74 e315 v247 h.2.1.2.2.2.1.2.1 (by decide +kernel)
  have v316:=hop inv false 74 e316 v165 h.2.1.2.2.2.1.2.2 (by decide +kernel)
  have v317:=hop inv false 72 e317 v249 h.2.1.2.2.2.2.1.1 (by decide +kernel)
  have v318:=hop inv true 69 e318 v226 h.2.1.2.2.2.2.1.2 (by decide +kernel)
  have v319:=hop inv false 81 e319 v225 h.2.1.2.2.2.2.2.1 (by decide +kernel)
  have v320:=hop inv false 74 e320 v229 h.2.1.2.2.2.2.2.2 (by decide +kernel)
  have v321:=hop inv true 80 e321 v229 h.2.2.1.1.1.1.1 (by decide +kernel)
  have v322:=hop inv true 74 e322 v231 h.2.2.1.1.1.1.2.1 (by decide +kernel)
  have v323:=hop inv true 70 e323 v184 h.2.2.1.1.1.1.2.2 (by decide +kernel)
  have v324:=hop inv true 64 e324 v196 h.2.2.1.1.1.2.1 (by decide +kernel)
  have v325:=hop inv false 73 e325 v184 h.2.2.1.1.1.2.2.1 (by decide +kernel)
  have v326:=hop inv false 84 e326 v164 h.2.2.1.1.1.2.2.2 (by decide +kernel)
  have v327:=hop inv true 80 e327 v197 h.2.2.1.1.2.1.1 (by decide +kernel)
  have v328:=hop inv true 81 e328 v165 h.2.2.1.1.2.1.2.1 (by decide +kernel)
  have v329:=hop inv false 85 e329 v187 h.2.2.1.1.2.1.2.2 (by decide +kernel)
  have v330:=hop inv false 82 e330 v187 h.2.2.1.1.2.2.1.1 (by decide +kernel)
  have v331:=hop inv false 81 e331 v187 h.2.2.1.1.2.2.1.2 (by decide +kernel)
  have v332:=hop inv true 77 e332 v165 h.2.2.1.1.2.2.2.1 (by decide +kernel)
  have v333:=hop inv false 73 e333 v164 h.2.2.1.1.2.2.2.2 (by decide +kernel)
  have v334:=hop inv true 74 e334 v191 h.2.2.1.2.1.1.1 (by decide +kernel)
  have v335:=hop inv true 82 e335 v165 h.2.2.1.2.1.1.2.1 (by decide +kernel)
  have v336:=hop inv false 84 e336 v165 h.2.2.1.2.1.1.2.2 (by decide +kernel)
  have v337:=hop inv false 81 e337 v165 h.2.2.1.2.1.2.1 (by decide +kernel)
  have v338:=hop inv true 65 e338 v223 h.2.2.1.2.1.2.2.1 (by decide +kernel)
  have v339:=hop inv false 76 e339 v225 h.2.2.1.2.1.2.2.2 (by decide +kernel)
  have v340:=hop inv false 77 e340 v164 h.2.2.1.2.2.1.1 (by decide +kernel)
  have v341:=hop inv false 84 e341 v165 h.2.2.1.2.2.1.2.1 (by decide +kernel)
  have v342:=hop inv true 83 e342 v184 h.2.2.1.2.2.1.2.2 (by decide +kernel)
  have v343:=hop inv false 73 e343 v187 h.2.2.1.2.2.2.1.1 (by decide +kernel)
  have v344:=hop inv true 77 e344 v187 h.2.2.1.2.2.2.1.2 (by decide +kernel)
  have v345:=hop inv false 80 e345 v187 h.2.2.1.2.2.2.2.1 (by decide +kernel)
  have v346:=hop inv true 81 e346 v165 h.2.2.1.2.2.2.2.2 (by decide +kernel)
  have v347:=hop inv true 63 e347 v187 h.2.2.2.1.1.1.1 (by decide +kernel)
  have v348:=hop inv false 71 e348 v164 h.2.2.2.1.1.1.2.1 (by decide +kernel)
  have v349:=hop inv false 79 e349 v164 h.2.2.2.1.1.1.2.2 (by decide +kernel)
  have v350:=hop inv true 82 e350 v165 h.2.2.2.1.1.2.1 (by decide +kernel)
  have v351:=hop inv true 76 e351 v165 h.2.2.2.1.1.2.2.1 (by decide +kernel)
  have v352:=hop inv true 83 e352 v222 h.2.2.2.1.1.2.2.2 (by decide +kernel)
  have v353:=hop inv false 74 e353 v207 h.2.2.2.1.2.1.1 (by decide +kernel)
  have v354:=hop inv false 71 e354 v187 h.2.2.2.1.2.1.2.1 (by decide +kernel)
  have v355:=hop inv false 80 e355 v165 h.2.2.2.1.2.1.2.2 (by decide +kernel)
  have v356:=hop inv false 62 e356 v165 h.2.2.2.1.2.2.1.1 (by decide +kernel)
  have v357:=hop inv false 82 e357 v165 h.2.2.2.1.2.2.1.2 (by decide +kernel)
  have v358:=hop inv true 73 e358 v165 h.2.2.2.1.2.2.2.1 (by decide +kernel)
  have v359:=hop inv false 80 e359 v165 h.2.2.2.1.2.2.2.2 (by decide +kernel)
  have v360:=hop inv true 79 e360 v187 h.2.2.2.2.1.1.1 (by decide +kernel)
  have v361:=hop inv true 79 e361 v165 h.2.2.2.2.1.1.2.1 (by decide +kernel)
  have v362:=hop inv false 76 e362 v187 h.2.2.2.2.1.1.2.2 (by decide +kernel)
  have v363:=hop inv false 79 e363 v187 h.2.2.2.2.1.2.1.1 (by decide +kernel)
  have v364:=hop inv true 77 e364 v165 h.2.2.2.2.1.2.1.2 (by decide +kernel)
  have v365:=hop inv false 82 e365 v165 h.2.2.2.2.1.2.2.1 (by decide +kernel)
  have v366:=hop inv false 77 e366 v187 h.2.2.2.2.1.2.2.2 (by decide +kernel)
  have v367:=hop inv false 80 e367 v165 h.2.2.2.2.2.1.1 (by decide +kernel)
  have v368:=hop inv true 85 e368 v165 h.2.2.2.2.2.1.2.1 (by decide +kernel)
  have v369:=hop inv false 75 e369 v165 h.2.2.2.2.2.1.2.2 (by decide +kernel)
  have v370:=hop inv true 81 e370 v165 h.2.2.2.2.2.2.1.1 (by decide +kernel)
  have v371:=hop inv false 78 e371 v165 h.2.2.2.2.2.2.1.2 (by decide +kernel)
  have v372:=hop inv true 82 e372 v165 h.2.2.2.2.2.2.2.1 (by decide +kernel)
  have v373:=hop inv false 83 e373 v187 h.2.2.2.2.2.2.2.2 (by decide +kernel)
  exact ⟨⟨⟨⟨⟨⟨⟨port v164,⟨port v165,port v168⟩⟩,⟨port v169,⟨port v170,port v171⟩⟩⟩,⟨⟨port v172,⟨port v173,port v174⟩⟩,⟨port v175,⟨port v176,port v177⟩⟩⟩⟩,⟨⟨⟨port v178,⟨port v179,port v180⟩⟩,⟨port v182,⟨port v183,port v184⟩⟩⟩,⟨⟨port v185,⟨port v186,port v187⟩⟩,⟨⟨port v188,port v189⟩,⟨port v190,port v191⟩⟩⟩⟩⟩,⟨⟨⟨⟨port v192,⟨port v193,port v194⟩⟩,⟨port v195,⟨port v196,port v197⟩⟩⟩,⟨⟨port v198,⟨port v199,port v201⟩⟩,⟨port v202,⟨port v203,port v204⟩⟩⟩⟩,⟨⟨⟨port v205,⟨port v206,port v207⟩⟩,⟨port v208,⟨port v209,port v210⟩⟩⟩,⟨⟨port v211,⟨port v212,port v213⟩⟩,⟨⟨port v214,port v215⟩,⟨port v216,port v217⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨port v218,⟨port v219,port v221⟩⟩,⟨port v222,⟨port v223,port v224⟩⟩⟩,⟨⟨port v225,⟨port v226,port v227⟩⟩,⟨port v228,⟨port v229,port v230⟩⟩⟩⟩,⟨⟨⟨port v231,⟨port v232,port v233⟩⟩,⟨port v234,⟨port v235,port v236⟩⟩⟩,⟨⟨port v237,⟨port v238,port v239⟩⟩,⟨⟨port v240,port v241⟩,⟨port v242,port v243⟩⟩⟩⟩⟩,⟨⟨⟨⟨port v244,⟨port v245,port v246⟩⟩,⟨port v247,⟨port v248,port v249⟩⟩⟩,⟨⟨port v250,⟨port v251,port v252⟩⟩,⟨⟨port v253,port v254⟩,⟨port v255,port v256⟩⟩⟩⟩,⟨⟨⟨port v257,⟨port v258,port v259⟩⟩,⟨port v260,⟨port v261,port v262⟩⟩⟩,⟨⟨port v263,⟨port v264,port v265⟩⟩,⟨⟨port v266,port v267⟩,⟨port v268,port v269⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨port v270,⟨port v271,port v272⟩⟩,⟨port v273,⟨port v274,port v275⟩⟩⟩,⟨⟨port v276,⟨port v277,port v278⟩⟩,⟨port v279,⟨port v280,port v281⟩⟩⟩⟩,⟨⟨⟨port v282,⟨port v285,port v286⟩⟩,⟨port v287,⟨port v288,port v289⟩⟩⟩,⟨⟨port v290,⟨port v291,port v292⟩⟩,⟨⟨port v293,port v294⟩,⟨port v295,port v296⟩⟩⟩⟩⟩,⟨⟨⟨⟨port v297,⟨port v298,port v299⟩⟩,⟨port v300,⟨port v301,port v302⟩⟩⟩,⟨⟨port v303,⟨port v304,port v305⟩⟩,⟨⟨port v306,port v307⟩,⟨port v308,port v309⟩⟩⟩⟩,⟨⟨⟨port v310,⟨port v311,port v312⟩⟩,⟨port v313,⟨port v314,port v315⟩⟩⟩,⟨⟨port v316,⟨port v317,port v318⟩⟩,⟨⟨port v319,port v320⟩,⟨port v321,port v322⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨port v323,⟨port v324,port v325⟩⟩,⟨port v326,⟨port v327,port v328⟩⟩⟩,⟨⟨port v329,⟨port v330,port v331⟩⟩,⟨port v332,⟨port v333,port v334⟩⟩⟩⟩,⟨⟨⟨port v335,⟨port v336,port v337⟩⟩,⟨port v338,⟨port v339,port v340⟩⟩⟩,⟨⟨port v341,⟨port v342,port v343⟩⟩,⟨⟨port v344,port v345⟩,⟨port v346,port v347⟩⟩⟩⟩⟩,⟨⟨⟨⟨port v348,⟨port v349,port v350⟩⟩,⟨port v351,⟨port v352,port v353⟩⟩⟩,⟨⟨port v354,⟨port v355,port v356⟩⟩,⟨⟨port v357,port v358⟩,⟨port v359,port v360⟩⟩⟩⟩,⟨⟨⟨port v361,⟨port v362,port v363⟩⟩,⟨port v364,⟨port v365,port v366⟩⟩⟩,⟨⟨port v367,⟨port v368,port v369⟩⟩,⟨⟨port v370,port v371⟩,⟨port v372,port v373⟩⟩⟩⟩⟩⟩⟩⟩
#print axioms build1
end CollatzConjecture.RayFortyGraphBook
