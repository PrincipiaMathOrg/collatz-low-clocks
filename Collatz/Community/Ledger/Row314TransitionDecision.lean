import Collatz.Community.Ledger.Row314InteriorNoTwo

namespace CollatzConjecture.Row314TransitionDecision
open ThreeHeightSixGateCertificates (Form value)
open Row314FootInterior (Receipt)
open Row314ConditionalInterior (Registered Transition)
set_option maxRecDepth 30000

private structure Chart where
  f : Form
  rs : List Receipt
  reg : Registered f rs
  positive : 0 < f.slope

private def charts : List Chart := [
  ⟨⟨3000466,1327104⟩, Row314JointInterior.b4608_1202, .p4608_1202, by decide⟩,
  ⟨⟨3442834,1327104⟩, Row314JointInterior.b4608_2738, .p4608_2738, by decide⟩,
  ⟨⟨4032658,3981312⟩, Row314JointInterior.b13824_178, .p13824_178, by decide⟩,
  ⟨⟨11110546,3981312⟩, Row314JointInterior.b13824_10930, .p13824_10930, by decide⟩,
  ⟨⟨11552914,3981312⟩, Row314JointInterior.b13824_12466, .p13824_12466, by decide⟩,
  ⟨⟨11258002,3981312⟩, Row314JointInterior.b13824_11442, .p13824_11442, by decide⟩,
  ⟨⟨11700370,3981312⟩, Row314JointInterior.b13824_12978, .p13824_12978, by decide⟩,
  ⟨⟨9193618,3981312⟩, Row314JointInterior.b13824_4274, .p13824_4274, by decide⟩,
  ⟨⟨10520722,3981312⟩, Row314JointInterior.b13824_8882, .p13824_8882, by decide⟩,
  ⟨⟨29247634,11943936⟩, Row314JointInterior.b41472_18610, .p41472_18610, by decide⟩,
  ⟨⟨14649490,11943936⟩, Row314JointInterior.b41472_9394, .p41472_9394, by decide⟩,
  ⟨⟨18630802,11943936⟩, Row314JointInterior.b41472_23218, .p41472_23218, by decide⟩,
  ⟨⟨22612114,11943936⟩, Row314JointInterior.b41472_37042, .p41472_37042, by decide⟩,
  ⟨⟨24381586,11943936⟩, Row314JointInterior.b41472_1714, .p41472_1714, by decide⟩,
  ⟨⟨28362898,11943936⟩, Row314JointInterior.b41472_15538, .p41472_15538, by decide⟩,
  ⟨⟨28805266,11943936⟩, Row314JointInterior.b41472_17074, .p41472_17074, by decide⟩,
  ⟨⟨14207122,11943936⟩, Row314JointInterior.b41472_7858, .p41472_7858, by decide⟩,
  ⟨⟨30132370,11943936⟩, Row314JointInterior.b41472_21682, .p41472_21682, by decide⟩,
  ⟨⟨34113682,11943936⟩, Row314JointInterior.b41472_35506, .p41472_35506, by decide⟩,
  ⟨⟨32049298,11943936⟩, Row314JointInterior.b41472_28338, .p41472_28338, by decide⟩,
  ⟨⟨28510354,11943936⟩, Row314JointInterior.b41472_16050, .p41472_16050, by decide⟩,
  ⟨⟨32491666,11943936⟩, Row314JointInterior.b41472_29874, .p41472_29874, by decide⟩,
  ⟨⟨25856146,11943936⟩, Row314JointInterior.b41472_6834, .p41472_6834, by decide⟩,
  ⟨⟨24971410,11943936⟩, Row314JointInterior.b41472_3762, .p41472_3762, by decide⟩,
  ⟨⟨28952722,11943936⟩, Row314JointInterior.b41472_17586, .p41472_17586, by decide⟩,
  ⟨⟨18335890,11943936⟩, Row314JointInterior.b41472_22194, .p41472_22194, by decide⟩,
  ⟨⟨27773074,11943936⟩, Row314JointInterior.b41472_13490, .p41472_13490, by decide⟩,
  ⟨⟨23791762,11943936⟩, Row314JointInterior.b41472_41138, .p41472_41138, by decide⟩,
  ⟨⟨84986002,35831808⟩, Row314JointInterior.b124416_46258, .p124416_46258, by decide⟩,
  ⟨⟨92948626,35831808⟩, Row314JointInterior.b124416_73906, .p124416_73906, by decide⟩,
  ⟨⟨104892562,35831808⟩, Row314JointInterior.b124416_115378, .p124416_115378, by decide⟩,
  ⟨⟨73484434,35831808⟩, Row314JointInterior.b124416_6322, .p124416_6322, by decide⟩,
  ⟨⟨97372306,35831808⟩, Row314JointInterior.b124416_89266, .p124416_89266, by decide⟩,
  ⟨⟨41633938,35831808⟩, Row314JointInterior.b124416_20146, .p124416_20146, by decide⟩,
  ⟨⟨101353618,35831808⟩, Row314JointInterior.b124416_103090, .p124416_103090, by decide⟩,
  ⟨⟨45615250,35831808⟩, Row314JointInterior.b124416_33970, .p124416_33970, by decide⟩,
  ⟨⟨84543634,35831808⟩, Row314JointInterior.b124416_44722, .p124416_44722, by decide⟩,
  ⟨⟨96487570,35831808⟩, Row314JointInterior.b124416_86194, .p124416_86194, by decide⟩,
  ⟨⟨104450194,35831808⟩, Row314JointInterior.b124416_113842, .p124416_113842, by decide⟩,
  ⟨⟨83806354,35831808⟩, Row314JointInterior.b124416_42162, .p124416_42162, by decide⟩,
  ⟨⟨89114770,35831808⟩, Row314JointInterior.b124416_60594, .p124416_60594, by decide⟩,
  ⟨⟨81152146,35831808⟩, Row314JointInterior.b124416_32946, .p124416_32946, by decide⟩,
  ⟨⟨74516626,35831808⟩, Row314JointInterior.b124416_9906, .p124416_9906, by decide⟩,
  ⟨⟨86460562,35831808⟩, Row314JointInterior.b124416_51378, .p124416_51378, by decide⟩,
  ⟨⟨42666130,35831808⟩, Row314JointInterior.b124416_23730, .p124416_23730, by decide⟩,
  ⟨⟨90441874,35831808⟩, Row314JointInterior.b124416_65202, .p124416_65202, by decide⟩,
  ⟨⟨102385810,35831808⟩, Row314JointInterior.b124416_106674, .p124416_106674, by decide⟩,
  ⟨⟨82479250,35831808⟩, Row314JointInterior.b124416_37554, .p124416_37554, by decide⟩,
  ⟨⟨94423186,35831808⟩, Row314JointInterior.b124416_79026, .p124416_79026, by decide⟩,
  ⟨⟨77613202,35831808⟩, Row314JointInterior.b124416_20658, .p124416_20658, by decide⟩,
  ⟨⟨101501074,35831808⟩, Row314JointInterior.b124416_103602, .p124416_103602, by decide⟩,
  ⟨⟨57706642,35831808⟩, Row314JointInterior.b124416_75954, .p124416_75954, by decide⟩,
  ⟨⟨80709778,35831808⟩, Row314JointInterior.b124416_31410, .p124416_31410, by decide⟩,
  ⟨⟨104597650,35831808⟩, Row314JointInterior.b124416_114354, .p124416_114354, by decide⟩,
  ⟨⟨38242450,35831808⟩, Row314JointInterior.b124416_8370, .p124416_8370, by decide⟩,
  ⟨⟨86018194,35831808⟩, Row314JointInterior.b124416_49842, .p124416_49842, by decide⟩,
  ⟨⟨93980818,35831808⟩, Row314JointInterior.b124416_77490, .p124416_77490, by decide⟩,
  ⟨⟨79530130,35831808⟩, Row314JointInterior.b124416_27314, .p124416_27314, by decide⟩,
  ⟨⟨23916754,11943936⟩, Row314JointInterior.b41472_100, .p41472_100, by decide⟩,
  ⟨⟨26570962,11943936⟩, Row314JointInterior.b41472_9316, .p41472_9316, by decide⟩,
  ⟨⟨18608338,11943936⟩, Row314JointInterior.b41472_23140, .p41472_23140, by decide⟩,
  ⟨⟨12636370,11943936⟩, Row314JointInterior.b41472_2404, .p41472_2404, by decide⟩,
  ⟨⟨20598994,11943936⟩, Row314JointInterior.b41472_30052, .p41472_30052, by decide⟩,
  ⟨⟨33870034,11943936⟩, Row314JointInterior.b41472_34660, .p41472_34660, by decide⟩,
  ⟨⟨17613010,11943936⟩, Row314JointInterior.b41472_19684, .p41472_19684, by decide⟩,
  ⟨⟨21594322,11943936⟩, Row314JointInterior.b41472_33508, .p41472_33508, by decide⟩,
  ⟨⟨26902738,11943936⟩, Row314JointInterior.b41472_10468, .p41472_10468, by decide⟩,
  ⟨⟨32874706,11943936⟩, Row314JointInterior.b41472_31204, .p41472_31204, by decide⟩,
  ⟨⟨15622354,11943936⟩, Row314JointInterior.b41472_12772, .p41472_12772, by decide⟩,
  ⟨⟨31547602,11943936⟩, Row314JointInterior.b41472_26596, .p41472_26596, by decide⟩,
  ⟨⟨23584978,11943936⟩, Row314JointInterior.b41472_40420, .p41472_40420, by decide⟩]

private theorem listed {f : Form} {rs : List Receipt} (reg : Registered f rs) :
    ∃ chart ∈ charts, chart.f=f ∧ chart.rs=rs := by
  cases reg
  case p4608_1202 => exact ⟨charts[0], List.getElem_mem (by decide), rfl, rfl⟩
  case p4608_2738 => exact ⟨charts[1], List.getElem_mem (by decide), rfl, rfl⟩
  case p13824_178 => exact ⟨charts[2], List.getElem_mem (by decide), rfl, rfl⟩
  case p13824_10930 => exact ⟨charts[3], List.getElem_mem (by decide), rfl, rfl⟩
  case p13824_12466 => exact ⟨charts[4], List.getElem_mem (by decide), rfl, rfl⟩
  case p13824_11442 => exact ⟨charts[5], List.getElem_mem (by decide), rfl, rfl⟩
  case p13824_12978 => exact ⟨charts[6], List.getElem_mem (by decide), rfl, rfl⟩
  case p13824_4274 => exact ⟨charts[7], List.getElem_mem (by decide), rfl, rfl⟩
  case p13824_8882 => exact ⟨charts[8], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_18610 => exact ⟨charts[9], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_9394 => exact ⟨charts[10], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_23218 => exact ⟨charts[11], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_37042 => exact ⟨charts[12], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_1714 => exact ⟨charts[13], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_15538 => exact ⟨charts[14], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_17074 => exact ⟨charts[15], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_7858 => exact ⟨charts[16], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_21682 => exact ⟨charts[17], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_35506 => exact ⟨charts[18], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_28338 => exact ⟨charts[19], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_16050 => exact ⟨charts[20], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_29874 => exact ⟨charts[21], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_6834 => exact ⟨charts[22], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_3762 => exact ⟨charts[23], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_17586 => exact ⟨charts[24], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_22194 => exact ⟨charts[25], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_13490 => exact ⟨charts[26], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_41138 => exact ⟨charts[27], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_46258 => exact ⟨charts[28], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_73906 => exact ⟨charts[29], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_115378 => exact ⟨charts[30], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_6322 => exact ⟨charts[31], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_89266 => exact ⟨charts[32], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_20146 => exact ⟨charts[33], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_103090 => exact ⟨charts[34], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_33970 => exact ⟨charts[35], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_44722 => exact ⟨charts[36], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_86194 => exact ⟨charts[37], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_113842 => exact ⟨charts[38], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_42162 => exact ⟨charts[39], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_60594 => exact ⟨charts[40], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_32946 => exact ⟨charts[41], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_9906 => exact ⟨charts[42], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_51378 => exact ⟨charts[43], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_23730 => exact ⟨charts[44], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_65202 => exact ⟨charts[45], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_106674 => exact ⟨charts[46], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_37554 => exact ⟨charts[47], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_79026 => exact ⟨charts[48], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_20658 => exact ⟨charts[49], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_103602 => exact ⟨charts[50], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_75954 => exact ⟨charts[51], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_31410 => exact ⟨charts[52], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_114354 => exact ⟨charts[53], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_8370 => exact ⟨charts[54], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_49842 => exact ⟨charts[55], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_77490 => exact ⟨charts[56], List.getElem_mem (by decide), rfl, rfl⟩
  case p124416_27314 => exact ⟨charts[57], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_100 => exact ⟨charts[58], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_9316 => exact ⟨charts[59], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_23140 => exact ⟨charts[60], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_2404 => exact ⟨charts[61], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_30052 => exact ⟨charts[62], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_34660 => exact ⟨charts[63], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_19684 => exact ⟨charts[64], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_33508 => exact ⟨charts[65], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_10468 => exact ⟨charts[66], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_31204 => exact ⟨charts[67], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_12772 => exact ⟨charts[68], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_26596 => exact ⟨charts[69], List.getElem_mem (by decide), rfl, rfl⟩
  case p41472_40420 => exact ⟨charts[70], List.getElem_mem (by decide), rfl, rfl⟩

private def test (b c : ℕ) (chart : Chart) : Bool :=
  let t := (b-chart.f.constant)/chart.f.slope
  decide (b=value chart.f t) && chart.rs.any (fun r => decide (c=value r.gate.form t))

def check (b c : ℕ) : Bool := decide (c%576=82) && charts.any (test b c)

theorem check_iff (b c : ℕ) : check b c = true ↔ Transition b c := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨phase,chart,inside,ok⟩
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
    obtain ⟨first,r,mem,last⟩ := ok
    exact ⟨phase,chart.f,chart.rs,chart.reg,r,mem,_,first,last⟩
  · rintro ⟨phase,f,rs,reg,r,mem,t,rfl,rfl⟩
    obtain ⟨chart,inside,rfl,rfl⟩ := listed reg
    have recover : (value chart.f t-chart.f.constant)/chart.f.slope=t := by
      simp [value,Nat.mul_div_cancel_left _ chart.positive]
    refine ⟨phase,chart,inside,?_⟩
    simp only [test,recover,decide_true,Bool.true_and,List.any_eq_true,decide_eq_true_eq]
    exact ⟨r,mem,rfl⟩

#print axioms check_iff
end CollatzConjecture.Row314TransitionDecision
