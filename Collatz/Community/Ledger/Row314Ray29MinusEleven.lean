import Collatz.Community.Ledger.Row314UnitContacts
import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Ray29ReturnChecker

private abbrev buyer (t : ℕ) := 5004055690642 + 2972033482752*t
private def Earlier (t : ℕ) : Prop :=
  ∃ s i j : ℕ, s < t ∧ i ≤ 209 ∧ j ≤ 209 ∧
    shortcutStep^[i] (buyer t) = shortcutStep^[j] (buyer s)
private def OnRay (a d : ℕ) : Prop := ∀ z : ℕ, Earlier (a+d*z)

private def run : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, d => (a,d)
  | h+1, a, d =>
    if a%2=0 then run h (a/2) (d/2)
    else run h ((3*a+1)/2) ((3*d)/2)

private theorem step (a w : ℕ) :
    shortcutStep (a+2*w) = if a%2=0 then a/2+w else (3*a+1)/2+3*w := by
  have h : Even (a+2*w) ↔ a%2=0 := by rw [Nat.even_iff]; omega
  simp only [shortcutStep,h]
  split <;> omega

private theorem run_sound (h a d z : ℕ) (div : 2^h ∣ d) :
    shortcutStep^[h] (a+d*z)=(run h a d).1+(run h a d).2*z := by
  induction h generalizing a d with
  | zero => rfl
  | succ h ih =>
    obtain ⟨u,hu⟩ := div
    let w := 2^h*u
    have shape : d=2*w := by rw [hu,pow_succ]; dsimp [w]; ring
    have half : d/2=w := by omega
    have triple : 3*d/2=3*w := by omega
    rw [Function.iterate_succ_apply,show a+d*z=a+2*(w*z) by rw [shape]; ring,step]
    by_cases even : a%2=0
    · simp only [run,if_pos even,half]
      exact ih _ _ ⟨u,rfl⟩
    · simp only [run,if_neg even,triple]
      rw [show 3*(w*z)=(3*w)*z by ring]
      exact ih _ _ ⟨3*u,by dsimp [w]; ring⟩

private def valid (a d s e i j : ℕ) : Bool := decide (
  s < a ∧ e ≤ d ∧ i ≤ 209 ∧ j ≤ 209 ∧
  (2972033482752*d)%2^i=0 ∧ (2972033482752*e)%2^j=0 ∧
  run i (buyer a) (2972033482752*d) = run j (buyer s) (2972033482752*e))

private theorem leaf {a d : ℕ} (s e i j : ℕ) (ok : valid a d s e i j=true) : OnRay a d := by
  obtain ⟨lt,le,hi,hj,hdiv,kdiv,matchRun⟩ := of_decide_eq_true ok
  intro z
  refine ⟨s+e*z,i,j,Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right z le),hi,hj,?_⟩
  have changeBuyer (a d : ℕ) : buyer (a+d*z)=buyer a+(2972033482752*d)*z := by
    unfold buyer; ring
  rw [changeBuyer,changeBuyer,run_sound _ _ _ _ (Nat.dvd_of_mod_eq_zero hdiv),
    run_sound _ _ _ _ (Nat.dvd_of_mod_eq_zero kdiv),matchRun]

private theorem fork {a d : ℕ}
    (zero : OnRay a (3*d)) (one : OnRay (a+d) (3*d))
    (two : OnRay (a+2*d) (3*d)) : OnRay a d := by
  intro z
  let k := z/3
  have rem : z=3*k+z%3 := by dsimp [k]; omega
  have pick : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases pick with p|p|p
  · have x : z=3*k := by omega
    have id : a+d*z=a+(3*d)*k := by rw [x]; ring
    rw [id]; exact zero k
  · have x : z=3*k+1 := by omega
    have id : a+d*z=(a+d)+(3*d)*k := by rw [x]; ring
    rw [id]; exact one k
  · have x : z=3*k+2 := by omega
    have id : a+d*z=(a+2*d)+(3*d)*k := by rw [x]; ring
    rw [id]; exact two k

end CollatzConjecture.Ray29ReturnChecker

namespace CollatzConjecture.Ray29MinusEleven
open Ray29ReturnChecker
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private abbrev first (k : ℕ) := 93536104789177786765035829293842113257979682750453+93536104789177786765035829293842113257979682750464*k
private abbrev stride (m : ℕ) := 93536104789177786765035829293842113257979682750464*m

private theorem branch_3_0 : OnRay (first 0) (stride 3) :=
  leaf ((2^167*1-11)/3) (2^167) 178 179 (by decide +kernel)

private theorem branch_9_1 : OnRay (first 1) (stride 9) :=
  leaf ((2^169*2-103)/9) (2^169) 148 151 (by decide +kernel)

private theorem branch_27_4 : OnRay (first 4) (stride 27) :=
  leaf ((2^169*5-397)/27) (2^169) 148 151 (by decide +kernel)

private theorem branch_81_13 : OnRay (first 13) (stride 81) :=
  leaf ((2^168*14-329)/81) (2^168) 148 150 (by decide +kernel)

private theorem branch_81_40 : OnRay (first 40) (stride 81) :=
  leaf ((2^172*41-755)/81) (2^172) 145 151 (by decide +kernel)

private theorem branch_81_67 : OnRay (first 67) (stride 81) :=
  leaf ((2^172*68-296)/81) (2^172) 181 187 (by decide +kernel)

private theorem branch_27_13 : OnRay (first 13) (stride 27) :=
  fork branch_81_13 branch_81_40 branch_81_67

private theorem branch_243_22 : OnRay (first 22) (stride 243) :=
  leaf ((2^170*23-542)/243) (2^170) 151 155 (by decide +kernel)

private theorem branch_243_103 : OnRay (first 103) (stride 243) :=
  leaf ((2^171*104-760)/243) (2^171) 148 153 (by decide +kernel)

private theorem branch_729_184 : OnRay (first 184) (stride 729) :=
  leaf ((2^175*185-3817)/729) (2^175) 163 172 (by decide +kernel)

private theorem branch_729_427 : OnRay (first 427) (stride 729) :=
  leaf ((2^175*428-10135)/729) (2^175) 148 157 (by decide +kernel)

private theorem branch_2187_670 : OnRay (first 670) (stride 2187) :=
  leaf ((2^177*671-25717)/2187) (2^177) 148 159 (by decide +kernel)

private theorem branch_2187_1399 : OnRay (first 1399) (stride 2187) :=
  leaf ((2^177*1400-9679)/2187) (2^177) 178 189 (by decide +kernel)

private theorem branch_2187_2128 : OnRay (first 2128) (stride 2187) :=
  leaf ((2^174*2129-9320)/2187) (2^174) 148 156 (by decide +kernel)

private theorem branch_729_670 : OnRay (first 670) (stride 729) :=
  fork branch_2187_670 branch_2187_1399 branch_2187_2128

private theorem branch_243_184 : OnRay (first 184) (stride 243) :=
  fork branch_729_184 branch_729_427 branch_729_670

private theorem branch_81_22 : OnRay (first 22) (stride 81) :=
  fork branch_243_22 branch_243_103 branch_243_184

private theorem branch_729_49 : OnRay (first 49) (stride 729) :=
  leaf ((2^174*50-11372)/729) (2^174) 148 156 (by decide +kernel)

private theorem branch_19683_292 : OnRay (first 292) (stride 19683) :=
  leaf ((2^179*293-421252)/19683) (2^179) 148 161 (by decide +kernel)

private theorem branch_59049_6853 : OnRay (first 6853) (stride 59049) :=
  leaf ((2^171*6854-99958)/59049) (2^171) 148 153 (by decide +kernel)

private theorem branch_59049_26536 : OnRay (first 26536) (stride 59049) :=
  leaf ((2^181*26537-182539)/59049) (2^181) 181 196 (by decide +kernel)

private theorem branch_59049_46219 : OnRay (first 46219) (stride 59049) :=
  leaf ((2^181*46220-635248)/59049) (2^181) 148 163 (by decide +kernel)

private theorem branch_19683_6853 : OnRay (first 6853) (stride 19683) :=
  fork branch_59049_6853 branch_59049_26536 branch_59049_46219

private theorem branch_19683_13414 : OnRay (first 13414) (stride 19683) :=
  leaf ((2^180*13415-245453)/19683) (2^180) 148 162 (by decide +kernel)

private theorem branch_6561_292 : OnRay (first 292) (stride 6561) :=
  fork branch_19683_292 branch_19683_6853 branch_19683_13414

private theorem branch_19683_2479 : OnRay (first 2479) (stride 19683) :=
  leaf ((2^180*2480-77054)/19683) (2^180) 181 195 (by decide +kernel)

private theorem branch_19683_9040 : OnRay (first 9040) (stride 19683) :=
  leaf ((2^180*9041-63932)/19683) (2^180) 190 204 (by decide +kernel)

private theorem branch_19683_15601 : OnRay (first 15601) (stride 19683) :=
  leaf ((2^180*15602-168908)/19683) (2^180) 151 165 (by decide +kernel)

private theorem branch_6561_2479 : OnRay (first 2479) (stride 6561) :=
  fork branch_19683_2479 branch_19683_9040 branch_19683_15601

private theorem branch_177147_4666 : OnRay (first 4666) (stride 177147) :=
  leaf ((2^183*4667-791392)/177147) (2^183) 172 189 (by decide +kernel)

private theorem branch_177147_63715 : OnRay (first 63715) (stride 177147) :=
  leaf ((2^183*63716-2858107)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_177147_122764 : OnRay (first 122764) (stride 177147) :=
  leaf ((2^182*122765-868088)/177147) (2^182) 149 165 (by decide +kernel)

private theorem branch_59049_4666 : OnRay (first 4666) (stride 59049) :=
  fork branch_177147_4666 branch_177147_63715 branch_177147_122764

private theorem branch_177147_24349 : OnRay (first 24349) (stride 177147) :=
  leaf ((2^183*24350-3960355)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_177147_83398 : OnRay (first 83398) (stride 177147) :=
  leaf ((2^179*83399-620269)/177147) (2^179) 148 161 (by decide +kernel)

private theorem branch_531441_142447 : OnRay (first 142447) (stride 531441) :=
  leaf ((2^185*142448-3677326)/531441) (2^185) 163 182 (by decide +kernel)

private theorem branch_531441_319594 : OnRay (first 319594) (stride 531441) :=
  leaf ((2^184*319595-4141574)/531441) (2^184) 148 166 (by decide +kernel)

private theorem branch_1594323_496741 : OnRay (first 496741) (stride 1594323) :=
  leaf ((2^185*496742-9168883)/1594323) (2^185) 148 167 (by decide +kernel)

private theorem branch_4782969_1028182 : OnRay (first 1028182) (stride 4782969) :=
  leaf ((2^188*1028183-41996045)/4782969) (2^188) 151 173 (by decide +kernel)

private theorem branch_4782969_2622505 : OnRay (first 2622505) (stride 4782969) :=
  leaf ((2^188*2622506-29241461)/4782969) (2^188) 163 185 (by decide +kernel)

private theorem branch_4782969_4216828 : OnRay (first 4216828) (stride 4782969) :=
  leaf ((2^188*4216829-26052815)/4782969) (2^188) 169 191 (by decide +kernel)

private theorem branch_1594323_1028182 : OnRay (first 1028182) (stride 1594323) :=
  fork branch_4782969_1028182 branch_4782969_2622505 branch_4782969_4216828

private theorem branch_1594323_1559623 : OnRay (first 1559623) (stride 1594323) :=
  leaf ((2^186*1559624-5051741)/1594323) (2^186) 184 204 (by decide +kernel)

private theorem branch_531441_496741 : OnRay (first 496741) (stride 531441) :=
  fork branch_1594323_496741 branch_1594323_1028182 branch_1594323_1559623

private theorem branch_177147_142447 : OnRay (first 142447) (stride 177147) :=
  fork branch_531441_142447 branch_531441_319594 branch_531441_496741

private theorem branch_59049_24349 : OnRay (first 24349) (stride 59049) :=
  fork branch_177147_24349 branch_177147_83398 branch_177147_142447

private theorem branch_177147_44032 : OnRay (first 44032) (stride 177147) :=
  leaf ((2^183*44033-574879)/177147) (2^183) 187 204 (by decide +kernel)

private theorem branch_177147_103081 : OnRay (first 103081) (stride 177147) :=
  leaf ((2^183*103082-4413064)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_177147_162130 : OnRay (first 162130) (stride 177147) :=
  leaf ((2^183*162131-2582545)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_59049_44032 : OnRay (first 44032) (stride 59049) :=
  fork branch_177147_44032 branch_177147_103081 branch_177147_162130

private theorem branch_19683_4666 : OnRay (first 4666) (stride 19683) :=
  fork branch_59049_4666 branch_59049_24349 branch_59049_44032

private theorem branch_177147_11227 : OnRay (first 11227) (stride 177147) :=
  leaf ((2^183*11228-8284054)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_531441_70276 : OnRay (first 70276) (stride 531441) :=
  leaf ((2^183*70277-8402152)/531441) (2^183) 148 165 (by decide +kernel)

private theorem branch_531441_247423 : OnRay (first 247423) (stride 531441) :=
  leaf ((2^185*247424-4733647)/531441) (2^185) 154 173 (by decide +kernel)

private theorem branch_531441_424570 : OnRay (first 424570) (stride 531441) :=
  leaf ((2^185*424571-4025059)/531441) (2^185) 160 179 (by decide +kernel)

private theorem branch_177147_70276 : OnRay (first 70276) (stride 177147) :=
  fork branch_531441_70276 branch_531441_247423 branch_531441_424570

private theorem branch_177147_129325 : OnRay (first 129325) (stride 177147) :=
  leaf ((2^183*129326-1434370)/177147) (2^183) 149 166 (by decide +kernel)

private theorem branch_59049_11227 : OnRay (first 11227) (stride 59049) :=
  fork branch_177147_11227 branch_177147_70276 branch_177147_129325

private theorem branch_59049_30910 : OnRay (first 30910) (stride 59049) :=
  leaf ((2^181*30911-309385)/59049) (2^181) 157 172 (by decide +kernel)

private theorem branch_59049_50593 : OnRay (first 50593) (stride 59049) :=
  leaf ((2^181*50594-1411633)/59049) (2^181) 148 163 (by decide +kernel)

private theorem branch_19683_11227 : OnRay (first 11227) (stride 19683) :=
  fork branch_59049_11227 branch_59049_30910 branch_59049_50593

private theorem branch_177147_17788 : OnRay (first 17788) (stride 177147) :=
  leaf ((2^183*17789-3553573)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_177147_76837 : OnRay (first 76837) (stride 177147) :=
  leaf ((2^183*76838-2608789)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_177147_135886 : OnRay (first 135886) (stride 177147) :=
  leaf ((2^182*135887-566282)/177147) (2^182) 169 185 (by decide +kernel)

private theorem branch_59049_17788 : OnRay (first 17788) (stride 59049) :=
  fork branch_177147_17788 branch_177147_76837 branch_177147_135886

private theorem branch_531441_37471 : OnRay (first 37471) (stride 531441) :=
  leaf ((2^183*37472-7431124)/531441) (2^183) 148 165 (by decide +kernel)

private theorem branch_531441_214618 : OnRay (first 214618) (stride 531441) :=
  leaf ((2^181*214619-2212075)/531441) (2^181) 148 163 (by decide +kernel)

private theorem branch_531441_391765 : OnRay (first 391765) (stride 531441) :=
  leaf ((2^185*391766-5455357)/531441) (2^185) 151 170 (by decide +kernel)

private theorem branch_177147_37471 : OnRay (first 37471) (stride 177147) :=
  fork branch_531441_37471 branch_531441_214618 branch_531441_391765

private theorem branch_531441_96520 : OnRay (first 96520) (stride 531441) :=
  leaf ((2^183*96521-5246311)/531441) (2^183) 148 165 (by decide +kernel)

private theorem branch_531441_273667 : OnRay (first 273667) (stride 531441) :=
  leaf ((2^183*273668-4537723)/531441) (2^183) 148 165 (by decide +kernel)

private theorem branch_531441_450814 : OnRay (first 450814) (stride 531441) :=
  leaf ((2^184*450815-11378357)/531441) (2^184) 148 166 (by decide +kernel)

private theorem branch_177147_96520 : OnRay (first 96520) (stride 177147) :=
  fork branch_531441_96520 branch_531441_273667 branch_531441_450814

private theorem branch_531441_155569 : OnRay (first 155569) (stride 531441) :=
  leaf ((2^184*155570-3465791)/531441) (2^184) 145 163 (by decide +kernel)

private theorem branch_531441_332716 : OnRay (first 332716) (stride 531441) :=
  leaf ((2^183*332717-1290028)/531441) (2^183) 178 195 (by decide +kernel)

private theorem branch_531441_509863 : OnRay (first 509863) (stride 531441) :=
  leaf ((2^185*509864-2857201)/531441) (2^185) 172 191 (by decide +kernel)

private theorem branch_177147_155569 : OnRay (first 155569) (stride 177147) :=
  fork branch_531441_155569 branch_531441_332716 branch_531441_509863

private theorem branch_59049_37471 : OnRay (first 37471) (stride 59049) :=
  fork branch_177147_37471 branch_177147_96520 branch_177147_155569

private theorem branch_177147_57154 : OnRay (first 57154) (stride 177147) :=
  leaf ((2^183*57155-857002)/177147) (2^183) 167 184 (by decide +kernel)

private theorem branch_177147_116203 : OnRay (first 116203) (stride 177147) :=
  leaf ((2^183*116204-797953)/177147) (2^183) 172 189 (by decide +kernel)

private theorem branch_177147_175252 : OnRay (first 175252) (stride 177147) :=
  leaf ((2^182*175253-1255187)/177147) (2^182) 148 164 (by decide +kernel)

private theorem branch_59049_57154 : OnRay (first 57154) (stride 59049) :=
  fork branch_177147_57154 branch_177147_116203 branch_177147_175252

private theorem branch_19683_17788 : OnRay (first 17788) (stride 19683) :=
  fork branch_59049_17788 branch_59049_37471 branch_59049_57154

private theorem branch_6561_4666 : OnRay (first 4666) (stride 6561) :=
  fork branch_19683_4666 branch_19683_11227 branch_19683_17788

private theorem branch_2187_292 : OnRay (first 292) (stride 2187) :=
  fork branch_6561_292 branch_6561_2479 branch_6561_4666

private theorem branch_2187_1021 : OnRay (first 1021) (stride 2187) :=
  leaf ((2^177*1022-10543)/2187) (2^177) 175 186 (by decide +kernel)

private theorem branch_2187_1750 : OnRay (first 1750) (stride 2187) :=
  leaf ((2^177*1751-9814)/2187) (2^177) 176 187 (by decide +kernel)

private theorem branch_729_292 : OnRay (first 292) (stride 729) :=
  fork branch_2187_292 branch_2187_1021 branch_2187_1750

private theorem branch_2187_535 : OnRay (first 535) (stride 2187) :=
  leaf ((2^175*536-16426)/2187) (2^175) 148 157 (by decide +kernel)

private theorem branch_2187_1264 : OnRay (first 1264) (stride 2187) :=
  leaf ((2^177*1265-14674)/2187) (2^177) 163 174 (by decide +kernel)

private theorem branch_2187_1993 : OnRay (first 1993) (stride 2187) :=
  leaf ((2^177*1994-42376)/2187) (2^177) 148 159 (by decide +kernel)

private theorem branch_729_535 : OnRay (first 535) (stride 729) :=
  fork branch_2187_535 branch_2187_1264 branch_2187_1993

private theorem branch_243_49 : OnRay (first 49) (stride 243) :=
  fork branch_729_49 branch_729_292 branch_729_535

private theorem branch_2187_130 : OnRay (first 130) (stride 2187) :=
  leaf ((2^177*131-34762)/2187) (2^177) 148 159 (by decide +kernel)

private theorem branch_6561_859 : OnRay (first 859) (stride 6561) :=
  leaf ((2^175*860-17803)/6561) (2^175) 148 157 (by decide +kernel)

private theorem branch_6561_3046 : OnRay (first 3046) (stride 6561) :=
  leaf ((2^177*3047-29659)/6561) (2^177) 146 157 (by decide +kernel)

private theorem branch_6561_5233 : OnRay (first 5233) (stride 6561) :=
  leaf ((2^177*5234-47155)/6561) (2^177) 148 159 (by decide +kernel)

private theorem branch_2187_859 : OnRay (first 859) (stride 2187) :=
  fork branch_6561_859 branch_6561_3046 branch_6561_5233

private theorem branch_2187_1588 : OnRay (first 1588) (stride 2187) :=
  leaf ((2^177*1589-83605)/2187) (2^177) 148 159 (by decide +kernel)

private theorem branch_729_130 : OnRay (first 130) (stride 729) :=
  fork branch_2187_130 branch_2187_859 branch_2187_1588

private theorem branch_2187_373 : OnRay (first 373) (stride 2187) :=
  leaf ((2^177*374-30145)/2187) (2^177) 148 159 (by decide +kernel)

private theorem branch_2187_1102 : OnRay (first 1102) (stride 2187) :=
  leaf ((2^174*1103-8051)/2187) (2^174) 148 156 (by decide +kernel)

private theorem branch_2187_1831 : OnRay (first 1831) (stride 2187) :=
  leaf ((2^176*1832-17624)/2187) (2^176) 148 158 (by decide +kernel)

private theorem branch_729_373 : OnRay (first 373) (stride 729) :=
  fork branch_2187_373 branch_2187_1102 branch_2187_1831

private theorem branch_2187_616 : OnRay (first 616) (stride 2187) :=
  leaf ((2^176*617-14951)/2187) (2^176) 148 158 (by decide +kernel)

private theorem branch_2187_1345 : OnRay (first 1345) (stride 2187) :=
  leaf ((2^175*1346-12214)/2187) (2^175) 148 157 (by decide +kernel)

private theorem branch_2187_2074 : OnRay (first 2074) (stride 2187) :=
  leaf ((2^175*2075-13672)/2187) (2^175) 148 157 (by decide +kernel)

private theorem branch_729_616 : OnRay (first 616) (stride 729) :=
  fork branch_2187_616 branch_2187_1345 branch_2187_2074

private theorem branch_243_130 : OnRay (first 130) (stride 243) :=
  fork branch_729_130 branch_729_373 branch_729_616

private theorem branch_729_211 : OnRay (first 211) (stride 729) :=
  leaf ((2^174*212-5702)/729) (2^174) 148 156 (by decide +kernel)

private theorem branch_729_454 : OnRay (first 454) (stride 729) :=
  leaf ((2^175*455-3871)/729) (2^175) 163 172 (by decide +kernel)

private theorem branch_729_697 : OnRay (first 697) (stride 729) :=
  leaf ((2^174*698-7646)/729) (2^174) 148 156 (by decide +kernel)

private theorem branch_243_211 : OnRay (first 211) (stride 243) :=
  fork branch_729_211 branch_729_454 branch_729_697

private theorem branch_81_49 : OnRay (first 49) (stride 81) :=
  fork branch_243_49 branch_243_130 branch_243_211

private theorem branch_81_76 : OnRay (first 76) (stride 81) :=
  leaf ((2^172*77-521)/81) (2^172) 160 166 (by decide +kernel)

private theorem branch_27_22 : OnRay (first 22) (stride 27) :=
  fork branch_81_22 branch_81_49 branch_81_76

private theorem branch_9_4 : OnRay (first 4) (stride 9) :=
  fork branch_27_4 branch_27_13 branch_27_22

private theorem branch_9_7 : OnRay (first 7) (stride 9) :=
  leaf ((2^168*8-44)/9) (2^168) 154 156 (by decide +kernel)

private theorem branch_3_1 : OnRay (first 1) (stride 3) :=
  fork branch_9_1 branch_9_4 branch_9_7

private theorem branch_27_2 : OnRay (first 2) (stride 27) :=
  leaf ((2^170*3-93)/27) (2^170) 178 182 (by decide +kernel)

private theorem branch_81_11 : OnRay (first 11) (stride 81) :=
  leaf ((2^172*12-624)/81) (2^172) 154 160 (by decide +kernel)

private theorem branch_243_38 : OnRay (first 38) (stride 243) :=
  leaf ((2^173*39-3570)/243) (2^173) 148 155 (by decide +kernel)

private theorem branch_729_119 : OnRay (first 119) (stride 729) :=
  leaf ((2^175*120-8367)/729) (2^175) 148 157 (by decide +kernel)

private theorem branch_729_362 : OnRay (first 362) (stride 729) :=
  leaf ((2^172*363-1380)/729) (2^172) 184 190 (by decide +kernel)

private theorem branch_729_605 : OnRay (first 605) (stride 729) :=
  leaf ((2^175*606-13713)/729) (2^175) 148 157 (by decide +kernel)

private theorem branch_243_119 : OnRay (first 119) (stride 243) :=
  fork branch_729_119 branch_729_362 branch_729_605

private theorem branch_243_200 : OnRay (first 200) (stride 243) :=
  leaf ((2^172*201-3648)/243) (2^172) 148 154 (by decide +kernel)

private theorem branch_81_38 : OnRay (first 38) (stride 81) :=
  fork branch_243_38 branch_243_119 branch_243_200

private theorem branch_729_65 : OnRay (first 65) (stride 729) :=
  leaf ((2^174*66-4251)/729) (2^174) 148 156 (by decide +kernel)

private theorem branch_729_308 : OnRay (first 308) (stride 729) :=
  leaf ((2^175*309-3156)/729) (2^175) 172 181 (by decide +kernel)

private theorem branch_729_551 : OnRay (first 551) (stride 729) :=
  leaf ((2^174*552-2550)/729) (2^174) 163 171 (by decide +kernel)

private theorem branch_243_65 : OnRay (first 65) (stride 243) :=
  fork branch_729_65 branch_729_308 branch_729_551

private theorem branch_729_146 : OnRay (first 146) (stride 729) :=
  leaf ((2^175*147-10851)/729) (2^175) 148 157 (by decide +kernel)

private theorem branch_729_389 : OnRay (first 389) (stride 729) :=
  leaf ((2^170*390-1425)/729) (2^170) 148 152 (by decide +kernel)

private theorem branch_729_632 : OnRay (first 632) (stride 729) :=
  leaf ((2^175*633-5991)/729) (2^175) 134 143 (by decide +kernel)

private theorem branch_243_146 : OnRay (first 146) (stride 243) :=
  fork branch_729_146 branch_729_389 branch_729_632

private theorem branch_729_227 : OnRay (first 227) (stride 729) :=
  leaf ((2^175*228-12471)/729) (2^175) 148 157 (by decide +kernel)

private theorem branch_177147_470 : OnRay (first 470) (stride 177147) :=
  leaf ((2^180*471-1022610)/177147) (2^180) 148 162 (by decide +kernel)

private theorem branch_177147_59519 : OnRay (first 59519) (stride 177147) :=
  leaf ((2^183*59520-2453127)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_531441_118568 : OnRay (first 118568) (stride 531441) :=
  leaf ((2^183*118569-2925519)/531441) (2^183) 148 165 (by decide +kernel)

private theorem branch_531441_295715 : OnRay (first 295715) (stride 531441) :=
  leaf ((2^182*295716-1905627)/531441) (2^182) 148 164 (by decide +kernel)

private theorem branch_1594323_472862 : OnRay (first 472862) (stride 1594323) :=
  leaf ((2^186*472863-40233117)/1594323) (2^186) 148 168 (by decide +kernel)

private theorem branch_4782969_1004303 : OnRay (first 1004303) (stride 4782969) :=
  leaf ((2^188*1004304-81747759)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_4782969_2598626 : OnRay (first 2598626) (stride 4782969) :=
  leaf ((2^188*2598627-30729423)/4782969) (2^188) 163 185 (by decide +kernel)

private theorem branch_4782969_4192949 : OnRay (first 4192949) (stride 4782969) :=
  leaf ((2^188*4192950-17974839)/4782969) (2^188) 182 204 (by decide +kernel)

private theorem branch_1594323_1004303 : OnRay (first 1004303) (stride 1594323) :=
  fork branch_4782969_1004303 branch_4782969_2598626 branch_4782969_4192949

private theorem branch_1594323_1535744 : OnRay (first 1535744) (stride 1594323) :=
  leaf ((2^185*1535745-3907608)/1594323) (2^185) 184 203 (by decide +kernel)

private theorem branch_531441_472862 : OnRay (first 472862) (stride 531441) :=
  fork branch_1594323_472862 branch_1594323_1004303 branch_1594323_1535744

private theorem branch_177147_118568 : OnRay (first 118568) (stride 177147) :=
  fork branch_531441_118568 branch_531441_295715 branch_531441_472862

private theorem branch_59049_470 : OnRay (first 470) (stride 59049) :=
  fork branch_177147_470 branch_177147_59519 branch_177147_118568

private theorem branch_177147_20153 : OnRay (first 20153) (stride 177147) :=
  leaf ((2^183*20154-721023)/177147) (2^183) 175 192 (by decide +kernel)

private theorem branch_531441_79202 : OnRay (first 79202) (stride 531441) :=
  leaf ((2^185*79203-2470749)/531441) (2^185) 178 197 (by decide +kernel)

private theorem branch_4782969_256349 : OnRay (first 256349) (stride 4782969) :=
  leaf ((2^187*256350-143097540)/4782969) (2^187) 148 169 (by decide +kernel)

private theorem branch_4782969_1850672 : OnRay (first 1850672) (stride 4782969) :=
  leaf ((2^188*1850673-86904705)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_4782969_3444995 : OnRay (first 3444995) (stride 4782969) :=
  leaf ((2^188*3444996-265468881)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_1594323_256349 : OnRay (first 256349) (stride 1594323) :=
  fork branch_4782969_256349 branch_4782969_1850672 branch_4782969_3444995

private theorem branch_1594323_787790 : OnRay (first 787790) (stride 1594323) :=
  leaf ((2^186*787791-8307291)/1594323) (2^186) 163 183 (by decide +kernel)

private theorem branch_4782969_1319231 : OnRay (first 1319231) (stride 4782969) :=
  leaf ((2^185*1319232-12390981)/4782969) (2^185) 151 170 (by decide +kernel)

private theorem branch_4782969_2913554 : OnRay (first 2913554) (stride 4782969) :=
  leaf ((2^188*2913555-91156233)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_4782969_4507877 : OnRay (first 4507877) (stride 4782969) :=
  leaf ((2^187*4507878-22460433)/4782969) (2^187) 155 176 (by decide +kernel)

private theorem branch_1594323_1319231 : OnRay (first 1319231) (stride 1594323) :=
  fork branch_4782969_1319231 branch_4782969_2913554 branch_4782969_4507877

private theorem branch_531441_256349 : OnRay (first 256349) (stride 531441) :=
  fork branch_1594323_256349 branch_1594323_787790 branch_1594323_1319231

private theorem branch_531441_433496 : OnRay (first 433496) (stride 531441) :=
  leaf ((2^185*433497-6367983)/531441) (2^185) 148 167 (by decide +kernel)

private theorem branch_177147_79202 : OnRay (first 79202) (stride 177147) :=
  fork branch_531441_79202 branch_531441_256349 branch_531441_433496

private theorem branch_177147_138251 : OnRay (first 138251) (stride 177147) :=
  leaf ((2^183*138252-1842954)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_59049_20153 : OnRay (first 20153) (stride 59049) :=
  fork branch_177147_20153 branch_177147_79202 branch_177147_138251

private theorem branch_531441_39836 : OnRay (first 39836) (stride 531441) :=
  leaf ((2^183*39837-6547191)/531441) (2^183) 148 165 (by decide +kernel)

private theorem branch_531441_216983 : OnRay (first 216983) (stride 531441) :=
  leaf ((2^184*216984-20711703)/531441) (2^184) 148 166 (by decide +kernel)

private theorem branch_531441_394130 : OnRay (first 394130) (stride 531441) :=
  leaf ((2^185*394131-4045389)/531441) (2^185) 160 179 (by decide +kernel)

private theorem branch_177147_39836 : OnRay (first 39836) (stride 177147) :=
  fork branch_531441_39836 branch_531441_216983 branch_531441_394130

private theorem branch_177147_98885 : OnRay (first 98885) (stride 177147) :=
  leaf ((2^179*98886-471939)/177147) (2^179) 148 161 (by decide +kernel)

private theorem branch_531441_157934 : OnRay (first 157934) (stride 531441) :=
  leaf ((2^185*157935-4458732)/531441) (2^185) 157 176 (by decide +kernel)

private theorem branch_531441_335081 : OnRay (first 335081) (stride 531441) :=
  leaf ((2^182*335082-4188855)/531441) (2^182) 148 164 (by decide +kernel)

private theorem branch_1594323_512228 : OnRay (first 512228) (stride 1594323) :=
  leaf ((2^183*512229-9263445)/1594323) (2^183) 148 165 (by decide +kernel)

private theorem branch_4782969_1043669 : OnRay (first 1043669) (stride 4782969) :=
  leaf ((2^188*1043670-40275678)/4782969) (2^188) 152 174 (by decide +kernel)

private theorem branch_14348907_2637992 : OnRay (first 2637992) (stride 14348907) :=
  leaf ((2^189*2637993-155484537)/14348907) (2^189) 148 171 (by decide +kernel)

private theorem branch_129140163_7420961 : OnRay (first 7420961) (stride 129140163) :=
  leaf ((2^192*7420962-3860160339)/129140163) (2^192) 148 174 (by decide +kernel)

private theorem branch_129140163_50467682 : OnRay (first 50467682) (stride 129140163) :=
  leaf ((2^191*50467683-1047622389)/129140163) (2^191) 148 173 (by decide +kernel)

private theorem branch_129140163_93514403 : OnRay (first 93514403) (stride 129140163) :=
  leaf ((2^191*93514404-488015016)/129140163) (2^191) 151 176 (by decide +kernel)

private theorem branch_43046721_7420961 : OnRay (first 7420961) (stride 43046721) :=
  fork branch_129140163_7420961 branch_129140163_50467682 branch_129140163_93514403

private theorem branch_43046721_21769868 : OnRay (first 21769868) (stride 43046721) :=
  leaf ((2^191*21769869-172339062)/43046721) (2^191) 178 203 (by decide +kernel)

private theorem branch_43046721_36118775 : OnRay (first 36118775) (stride 43046721) :=
  leaf ((2^191*36118776-1018924575)/43046721) (2^191) 148 173 (by decide +kernel)

private theorem branch_14348907_7420961 : OnRay (first 7420961) (stride 14348907) :=
  fork branch_43046721_7420961 branch_43046721_21769868 branch_43046721_36118775

private theorem branch_43046721_12203930 : OnRay (first 12203930) (stride 43046721) :=
  leaf ((2^191*12203931-468883140)/43046721) (2^191) 148 173 (by decide +kernel)

private theorem branch_43046721_26552837 : OnRay (first 26552837) (stride 43046721) :=
  leaf ((2^191*26552838-540627675)/43046721) (2^191) 148 173 (by decide +kernel)

private theorem branch_43046721_40901744 : OnRay (first 40901744) (stride 43046721) :=
  leaf ((2^191*40901745-397138605)/43046721) (2^191) 145 170 (by decide +kernel)

private theorem branch_14348907_12203930 : OnRay (first 12203930) (stride 14348907) :=
  fork branch_43046721_12203930 branch_43046721_26552837 branch_43046721_40901744

private theorem branch_4782969_2637992 : OnRay (first 2637992) (stride 4782969) :=
  fork branch_14348907_2637992 branch_14348907_7420961 branch_14348907_12203930

private theorem branch_14348907_4232315 : OnRay (first 4232315) (stride 14348907) :=
  leaf ((2^189*4232316-139541307)/14348907) (2^189) 148 171 (by decide +kernel)

private theorem branch_129140163_9015284 : OnRay (first 9015284) (stride 129140163) :=
  leaf ((2^192*9015285-3589125429)/129140163) (2^192) 148 174 (by decide +kernel)

private theorem branch_129140163_52062005 : OnRay (first 52062005) (stride 129140163) :=
  leaf ((2^192*52062006-920228727)/129140163) (2^192) 148 174 (by decide +kernel)

private theorem branch_129140163_95108726 : OnRay (first 95108726) (stride 129140163) :=
  leaf ((2^191*95108727-869058213)/129140163) (2^191) 148 173 (by decide +kernel)

private theorem branch_43046721_9015284 : OnRay (first 9015284) (stride 43046721) :=
  fork branch_129140163_9015284 branch_129140163_52062005 branch_129140163_95108726

private theorem branch_43046721_23364191 : OnRay (first 23364191) (stride 43046721) :=
  leaf ((2^191*23364192-209008491)/43046721) (2^191) 169 194 (by decide +kernel)

private theorem branch_43046721_37713098 : OnRay (first 37713098) (stride 43046721) :=
  leaf ((2^191*37713099-1184734167)/43046721) (2^191) 148 173 (by decide +kernel)

private theorem branch_14348907_9015284 : OnRay (first 9015284) (stride 14348907) :=
  fork branch_43046721_9015284 branch_43046721_23364191 branch_43046721_37713098

private theorem branch_14348907_13798253 : OnRay (first 13798253) (stride 14348907) :=
  leaf ((2^189*13798254-43881927)/14348907) (2^189) 184 207 (by decide +kernel)

private theorem branch_4782969_4232315 : OnRay (first 4232315) (stride 4782969) :=
  fork branch_14348907_4232315 branch_14348907_9015284 branch_14348907_13798253

private theorem branch_1594323_1043669 : OnRay (first 1043669) (stride 1594323) :=
  fork branch_4782969_1043669 branch_4782969_2637992 branch_4782969_4232315

private theorem branch_1594323_1575110 : OnRay (first 1575110) (stride 1594323) :=
  leaf ((2^186*1575111-6614553)/1594323) (2^186) 172 192 (by decide +kernel)

private theorem branch_531441_512228 : OnRay (first 512228) (stride 531441) :=
  fork branch_1594323_512228 branch_1594323_1043669 branch_1594323_1575110

private theorem branch_177147_157934 : OnRay (first 157934) (stride 177147) :=
  fork branch_531441_157934 branch_531441_335081 branch_531441_512228

private theorem branch_59049_39836 : OnRay (first 39836) (stride 59049) :=
  fork branch_177147_39836 branch_177147_98885 branch_177147_157934

private theorem branch_19683_470 : OnRay (first 470) (stride 19683) :=
  fork branch_59049_470 branch_59049_20153 branch_59049_39836

private theorem branch_19683_7031 : OnRay (first 7031) (stride 19683) :=
  leaf ((2^179*7032-170133)/19683) (2^179) 148 161 (by decide +kernel)

private theorem branch_19683_13592 : OnRay (first 13592) (stride 19683) :=
  leaf ((2^178*13593-42420)/19683) (2^178) 184 196 (by decide +kernel)

private theorem branch_6561_470 : OnRay (first 470) (stride 6561) :=
  fork branch_19683_470 branch_19683_7031 branch_19683_13592

private theorem branch_19683_2657 : OnRay (first 2657) (stride 19683) :=
  leaf ((2^179*2658-305727)/19683) (2^179) 148 161 (by decide +kernel)

private theorem branch_19683_9218 : OnRay (first 9218) (stride 19683) :=
  leaf ((2^180*9219-184989)/19683) (2^180) 141 155 (by decide +kernel)

private theorem branch_531441_15779 : OnRay (first 15779) (stride 531441) :=
  leaf ((2^184*15780-5859786)/531441) (2^184) 148 166 (by decide +kernel)

private theorem branch_531441_192926 : OnRay (first 192926) (stride 531441) :=
  leaf ((2^184*192927-4442610)/531441) (2^184) 148 166 (by decide +kernel)

private theorem branch_531441_370073 : OnRay (first 370073) (stride 531441) :=
  leaf ((2^185*370074-2862222)/531441) (2^185) 172 191 (by decide +kernel)

private theorem branch_177147_15779 : OnRay (first 15779) (stride 177147) :=
  fork branch_531441_15779 branch_531441_192926 branch_531441_370073

private theorem branch_531441_74828 : OnRay (first 74828) (stride 531441) :=
  leaf ((2^185*74829-2980320)/531441) (2^185) 169 188 (by decide +kernel)

private theorem branch_531441_251975 : OnRay (first 251975) (stride 531441) :=
  leaf ((2^185*251976-4928937)/531441) (2^185) 152 171 (by decide +kernel)

private theorem branch_531441_429122 : OnRay (first 429122) (stride 531441) :=
  leaf ((2^185*429123-4751790)/531441) (2^185) 154 173 (by decide +kernel)

private theorem branch_177147_74828 : OnRay (first 74828) (stride 177147) :=
  fork branch_531441_74828 branch_531441_251975 branch_531441_429122

private theorem branch_177147_133877 : OnRay (first 133877) (stride 177147) :=
  leaf ((2^183*133878-8126205)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_59049_15779 : OnRay (first 15779) (stride 59049) :=
  fork branch_177147_15779 branch_177147_74828 branch_177147_133877

private theorem branch_59049_35462 : OnRay (first 35462) (stride 59049) :=
  leaf ((2^181*35463-402783)/59049) (2^181) 141 156 (by decide +kernel)

private theorem branch_177147_55145 : OnRay (first 55145) (stride 177147) :=
  leaf ((2^183*55146-3067674)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_177147_114194 : OnRay (first 114194) (stride 177147) :=
  leaf ((2^183*114195-1414302)/177147) (2^183) 151 168 (by decide +kernel)

private theorem branch_531441_173243 : OnRay (first 173243) (stride 531441) :=
  leaf ((2^185*173244-1878072)/531441) (2^185) 190 209 (by decide +kernel)

private theorem branch_531441_350390 : OnRay (first 350390) (stride 531441) :=
  leaf ((2^185*350391-23490006)/531441) (2^185) 148 167 (by decide +kernel)

private theorem branch_1594323_527537 : OnRay (first 527537) (stride 1594323) :=
  leaf ((2^186*527538-6236202)/1594323) (2^186) 175 195 (by decide +kernel)

private theorem branch_1594323_1058978 : OnRay (first 1058978) (stride 1594323) :=
  leaf ((2^186*1058979-32276811)/1594323) (2^186) 148 168 (by decide +kernel)

private theorem branch_4782969_1590419 : OnRay (first 1590419) (stride 4782969) :=
  leaf ((2^188*1590420-86591964)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_4782969_3184742 : OnRay (first 3184742) (stride 4782969) :=
  leaf ((2^188*3184743-30790659)/4782969) (2^188) 161 183 (by decide +kernel)

private theorem branch_4782969_4779065 : OnRay (first 4779065) (stride 4782969) :=
  leaf ((2^188*4779066-32384982)/4782969) (2^188) 160 182 (by decide +kernel)

private theorem branch_1594323_1590419 : OnRay (first 1590419) (stride 1594323) :=
  fork branch_4782969_1590419 branch_4782969_3184742 branch_4782969_4779065

private theorem branch_531441_527537 : OnRay (first 527537) (stride 531441) :=
  fork branch_1594323_527537 branch_1594323_1058978 branch_1594323_1590419

private theorem branch_177147_173243 : OnRay (first 173243) (stride 177147) :=
  fork branch_531441_173243 branch_531441_350390 branch_531441_527537

private theorem branch_59049_55145 : OnRay (first 55145) (stride 59049) :=
  fork branch_177147_55145 branch_177147_114194 branch_177147_173243

private theorem branch_19683_15779 : OnRay (first 15779) (stride 19683) :=
  fork branch_59049_15779 branch_59049_35462 branch_59049_55145

private theorem branch_6561_2657 : OnRay (first 2657) (stride 6561) :=
  fork branch_19683_2657 branch_19683_9218 branch_19683_15779

private theorem branch_177147_4844 : OnRay (first 4844) (stride 177147) :=
  leaf ((2^183*4845-834747)/177147) (2^183) 169 186 (by decide +kernel)

private theorem branch_531441_63893 : OnRay (first 63893) (stride 531441) :=
  leaf ((2^184*63894-16608891)/531441) (2^184) 148 166 (by decide +kernel)

private theorem branch_531441_241040 : OnRay (first 241040) (stride 531441) :=
  leaf ((2^185*241041-23474697)/531441) (2^185) 148 167 (by decide +kernel)

private theorem branch_1594323_418187 : OnRay (first 418187) (stride 1594323) :=
  leaf ((2^184*418188-10585893)/1594323) (2^184) 148 166 (by decide +kernel)

private theorem branch_1594323_949628 : OnRay (first 949628) (stride 1594323) :=
  leaf ((2^185*949629-9480084)/1594323) (2^185) 148 167 (by decide +kernel)

private theorem branch_4782969_1481069 : OnRay (first 1481069) (stride 4782969) :=
  leaf ((2^186*1481070-13114317)/4782969) (2^186) 166 186 (by decide +kernel)

private theorem branch_4782969_3075392 : OnRay (first 3075392) (stride 4782969) :=
  leaf ((2^188*3075393-54051591)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_4782969_4669715 : OnRay (first 4669715) (stride 4782969) :=
  leaf ((2^185*4669716-10542966)/4782969) (2^185) 166 185 (by decide +kernel)

private theorem branch_1594323_1481069 : OnRay (first 1481069) (stride 1594323) :=
  fork branch_4782969_1481069 branch_4782969_3075392 branch_4782969_4669715

private theorem branch_531441_418187 : OnRay (first 418187) (stride 531441) :=
  fork branch_1594323_418187 branch_1594323_949628 branch_1594323_1481069

private theorem branch_177147_63893 : OnRay (first 63893) (stride 177147) :=
  fork branch_531441_63893 branch_531441_241040 branch_531441_418187

private theorem branch_177147_122942 : OnRay (first 122942) (stride 177147) :=
  leaf ((2^183*122943-4436736)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_59049_4844 : OnRay (first 4844) (stride 59049) :=
  fork branch_177147_4844 branch_177147_63893 branch_177147_122942

private theorem branch_177147_24527 : OnRay (first 24527) (stride 177147) :=
  leaf ((2^182*24528-938973)/177147) (2^182) 145 161 (by decide +kernel)

private theorem branch_4782969_83576 : OnRay (first 83576) (stride 4782969) :=
  leaf ((2^185*83577-25876023)/4782969) (2^185) 148 167 (by decide +kernel)

private theorem branch_4782969_1677899 : OnRay (first 1677899) (stride 4782969) :=
  leaf ((2^186*1677900-67695276)/4782969) (2^186) 148 168 (by decide +kernel)

private theorem branch_4782969_3272222 : OnRay (first 3272222) (stride 4782969) :=
  leaf ((2^187*3272223-119447322)/4782969) (2^187) 148 169 (by decide +kernel)

private theorem branch_1594323_83576 : OnRay (first 83576) (stride 1594323) :=
  fork branch_4782969_83576 branch_4782969_1677899 branch_4782969_3272222

private theorem branch_1594323_615017 : OnRay (first 615017) (stride 1594323) :=
  leaf ((2^185*615018-18967290)/1594323) (2^185) 148 167 (by decide +kernel)

private theorem branch_1594323_1146458 : OnRay (first 1146458) (stride 1594323) :=
  leaf ((2^186*1146459-20928468)/1594323) (2^186) 148 168 (by decide +kernel)

private theorem branch_531441_83576 : OnRay (first 83576) (stride 531441) :=
  fork branch_1594323_83576 branch_1594323_615017 branch_1594323_1146458

private theorem branch_4782969_260723 : OnRay (first 260723) (stride 4782969) :=
  leaf ((2^187*260724-178791567)/4782969) (2^187) 148 169 (by decide +kernel)

private theorem branch_4782969_1855046 : OnRay (first 1855046) (stride 4782969) :=
  leaf ((2^187*1855047-43274112)/4782969) (2^187) 148 169 (by decide +kernel)

private theorem branch_4782969_3449369 : OnRay (first 3449369) (stride 4782969) :=
  leaf ((2^188*3449370-30746919)/4782969) (2^188) 161 183 (by decide +kernel)

private theorem branch_1594323_260723 : OnRay (first 260723) (stride 1594323) :=
  fork branch_4782969_260723 branch_4782969_1855046 branch_4782969_3449369

private theorem branch_1594323_792164 : OnRay (first 792164) (stride 1594323) :=
  leaf ((2^186*792165-14196882)/1594323) (2^186) 148 168 (by decide +kernel)

private theorem branch_4782969_1323605 : OnRay (first 1323605) (stride 4782969) :=
  leaf ((2^188*1323606-46158708)/4782969) (2^188) 146 168 (by decide +kernel)

private theorem branch_4782969_2917928 : OnRay (first 2917928) (stride 4782969) :=
  leaf ((2^188*2917929-23838186)/4782969) (2^188) 172 194 (by decide +kernel)

private theorem branch_4782969_4512251 : OnRay (first 4512251) (stride 4782969) :=
  leaf ((2^184*4512252-14443761)/4782969) (2^184) 148 166 (by decide +kernel)

private theorem branch_1594323_1323605 : OnRay (first 1323605) (stride 1594323) :=
  fork branch_4782969_1323605 branch_4782969_2917928 branch_4782969_4512251

private theorem branch_531441_260723 : OnRay (first 260723) (stride 531441) :=
  fork branch_1594323_260723 branch_1594323_792164 branch_1594323_1323605

private theorem branch_531441_437870 : OnRay (first 437870) (stride 531441) :=
  leaf ((2^185*437871-10109940)/531441) (2^185) 148 167 (by decide +kernel)

private theorem branch_177147_83576 : OnRay (first 83576) (stride 177147) :=
  fork branch_531441_83576 branch_531441_260723 branch_531441_437870

private theorem branch_1594323_142625 : OnRay (first 142625) (stride 1594323) :=
  leaf ((2^186*142626-15673107)/1594323) (2^186) 148 168 (by decide +kernel)

private theorem branch_4782969_674066 : OnRay (first 674066) (stride 4782969) :=
  leaf ((2^187*674067-34003419)/4782969) (2^187) 148 169 (by decide +kernel)

private theorem branch_4782969_2268389 : OnRay (first 2268389) (stride 4782969) :=
  leaf ((2^188*2268390-64818192)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_4782969_3862712 : OnRay (first 3862712) (stride 4782969) :=
  leaf ((2^188*3862713-28148763)/4782969) (2^188) 166 188 (by decide +kernel)

private theorem branch_1594323_674066 : OnRay (first 674066) (stride 1594323) :=
  fork branch_4782969_674066 branch_4782969_2268389 branch_4782969_3862712

private theorem branch_1594323_1205507 : OnRay (first 1205507) (stride 1594323) :=
  leaf ((2^186*1205508-23113281)/1594323) (2^186) 148 168 (by decide +kernel)

private theorem branch_531441_142625 : OnRay (first 142625) (stride 531441) :=
  fork branch_1594323_142625 branch_1594323_674066 branch_1594323_1205507

private theorem branch_4782969_319772 : OnRay (first 319772) (stride 4782969) :=
  leaf ((2^188*319773-63401016)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_14348907_1914095 : OnRay (first 1914095) (stride 14348907) :=
  leaf ((2^183*1914096-25497546)/14348907) (2^183) 148 165 (by decide +kernel)

private theorem branch_14348907_6697064 : OnRay (first 6697064) (stride 14348907) :=
  leaf ((2^189*6697065-249564903)/14348907) (2^189) 148 171 (by decide +kernel)

private theorem branch_43046721_11480033 : OnRay (first 11480033) (stride 43046721) :=
  leaf ((2^191*11480034-1208710248)/43046721) (2^191) 148 173 (by decide +kernel)

private theorem branch_129140163_25828940 : OnRay (first 25828940) (stride 129140163) :=
  leaf ((2^192*25828941-1269507936)/129140163) (2^192) 148 174 (by decide +kernel)

private theorem branch_387420489_68875661 : OnRay (first 68875661) (stride 387420489) :=
  leaf ((2^194*68875662-10028404659)/387420489) (2^194) 148 176 (by decide +kernel)

private theorem branch_387420489_198015824 : OnRay (first 198015824) (stride 387420489) :=
  leaf ((2^194*198015825-26816625849)/387420489) (2^194) 148 176 (by decide +kernel)

private theorem branch_387420489_327155987 : OnRay (first 327155987) (stride 387420489) :=
  leaf ((2^193*327155988-3012529803)/387420489) (2^193) 148 175 (by decide +kernel)

private theorem branch_129140163_68875661 : OnRay (first 68875661) (stride 129140163) :=
  fork branch_387420489_68875661 branch_387420489_198015824 branch_387420489_327155987

private theorem branch_129140163_111922382 : OnRay (first 111922382) (stride 129140163) :=
  leaf ((2^192*111922383-2776143171)/129140163) (2^192) 148 174 (by decide +kernel)

private theorem branch_43046721_25828940 : OnRay (first 25828940) (stride 43046721) :=
  fork branch_129140163_25828940 branch_129140163_68875661 branch_129140163_111922382

private theorem branch_129140163_40177847 : OnRay (first 40177847) (stride 129140163) :=
  leaf ((2^191*40177848-835638666)/129140163) (2^191) 148 173 (by decide +kernel)

private theorem branch_387420489_83224568 : OnRay (first 83224568) (stride 387420489) :=
  leaf ((2^193*83224569-2266386639)/387420489) (2^193) 148 175 (by decide +kernel)

private theorem branch_387420489_212364731 : OnRay (first 212364731) (stride 387420489) :=
  leaf ((2^194*212364732-12797743710)/387420489) (2^194) 148 176 (by decide +kernel)

private theorem branch_387420489_341504894 : OnRay (first 341504894) (stride 387420489) :=
  leaf ((2^194*341504895-2466530670)/387420489) (2^194) 157 185 (by decide +kernel)

private theorem branch_129140163_83224568 : OnRay (first 83224568) (stride 129140163) :=
  fork branch_387420489_83224568 branch_387420489_212364731 branch_387420489_341504894

private theorem branch_1162261467_126271289 : OnRay (first 126271289) (stride 1162261467) :=
  leaf ((2^196*126271290-6034964511)/1162261467) (2^196) 170 200 (by decide +kernel)

private theorem branch_1162261467_513691778 : OnRay (first 513691778) (stride 1162261467) :=
  leaf ((2^196*513691779-16882738203)/1162261467) (2^196) 148 178 (by decide +kernel)

private theorem branch_1162261467_901112267 : OnRay (first 901112267) (stride 1162261467) :=
  leaf ((2^195*901112268-9797340813)/1162261467) (2^195) 148 177 (by decide +kernel)

private theorem branch_387420489_126271289 : OnRay (first 126271289) (stride 387420489) :=
  fork branch_1162261467_126271289 branch_1162261467_513691778 branch_1162261467_901112267

private theorem branch_387420489_255411452 : OnRay (first 255411452) (stride 387420489) :=
  leaf ((2^192*255411453-1886510937)/387420489) (2^192) 148 174 (by decide +kernel)

private theorem branch_387420489_384551615 : OnRay (first 384551615) (stride 387420489) :=
  leaf ((2^191*384551616-4494609951)/387420489) (2^191) 148 173 (by decide +kernel)

private theorem branch_129140163_126271289 : OnRay (first 126271289) (stride 129140163) :=
  fork branch_387420489_126271289 branch_387420489_255411452 branch_387420489_384551615

private theorem branch_43046721_40177847 : OnRay (first 40177847) (stride 43046721) :=
  fork branch_129140163_40177847 branch_129140163_83224568 branch_129140163_126271289

private theorem branch_14348907_11480033 : OnRay (first 11480033) (stride 14348907) :=
  fork branch_43046721_11480033 branch_43046721_25828940 branch_43046721_40177847

private theorem branch_4782969_1914095 : OnRay (first 1914095) (stride 4782969) :=
  fork branch_14348907_1914095 branch_14348907_6697064 branch_14348907_11480033

private theorem branch_4782969_3508418 : OnRay (first 3508418) (stride 4782969) :=
  leaf ((2^187*3508419-47643738)/4782969) (2^187) 148 169 (by decide +kernel)

private theorem branch_1594323_319772 : OnRay (first 319772) (stride 1594323) :=
  fork branch_4782969_319772 branch_4782969_1914095 branch_4782969_3508418

private theorem branch_1594323_851213 : OnRay (first 851213) (stride 1594323) :=
  leaf ((2^186*851214-25947633)/1594323) (2^186) 148 168 (by decide +kernel)

private theorem branch_4782969_1382654 : OnRay (first 1382654) (stride 4782969) :=
  leaf ((2^188*1382655-105916296)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_4782969_2976977 : OnRay (first 2976977) (stride 4782969) :=
  leaf ((2^188*2976978-174472185)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_4782969_4571300 : OnRay (first 4571300) (stride 4782969) :=
  leaf ((2^188*4571301-85190097)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_1594323_1382654 : OnRay (first 1382654) (stride 1594323) :=
  fork branch_4782969_1382654 branch_4782969_2976977 branch_4782969_4571300

private theorem branch_531441_319772 : OnRay (first 319772) (stride 531441) :=
  fork branch_1594323_319772 branch_1594323_851213 branch_1594323_1382654

private theorem branch_531441_496919 : OnRay (first 496919) (stride 531441) :=
  leaf ((2^184*496920-9188400)/531441) (2^184) 148 166 (by decide +kernel)

private theorem branch_177147_142625 : OnRay (first 142625) (stride 177147) :=
  fork branch_531441_142625 branch_531441_319772 branch_531441_496919

private theorem branch_59049_24527 : OnRay (first 24527) (stride 59049) :=
  fork branch_177147_24527 branch_177147_83576 branch_177147_142625

private theorem branch_59049_44210 : OnRay (first 44210) (stride 59049) :=
  leaf ((2^179*44211-178881)/59049) (2^179) 145 158 (by decide +kernel)

private theorem branch_19683_4844 : OnRay (first 4844) (stride 19683) :=
  fork branch_59049_4844 branch_59049_24527 branch_59049_44210

private theorem branch_19683_11405 : OnRay (first 11405) (stride 19683) :=
  leaf ((2^180*11406-88761)/19683) (2^180) 173 187 (by decide +kernel)

private theorem branch_19683_17966 : OnRay (first 17966) (stride 19683) :=
  leaf ((2^180*17967-272469)/19683) (2^180) 148 162 (by decide +kernel)

private theorem branch_6561_4844 : OnRay (first 4844) (stride 6561) :=
  fork branch_19683_4844 branch_19683_11405 branch_19683_17966

private theorem branch_2187_470 : OnRay (first 470) (stride 2187) :=
  fork branch_6561_470 branch_6561_2657 branch_6561_4844

private theorem branch_2187_1199 : OnRay (first 1199) (stride 2187) :=
  leaf ((2^177*1200-107961)/2187) (2^177) 148 159 (by decide +kernel)

private theorem branch_2187_1928 : OnRay (first 1928) (stride 2187) :=
  leaf ((2^174*1929-4656)/2187) (2^174) 170 178 (by decide +kernel)

private theorem branch_729_470 : OnRay (first 470) (stride 729) :=
  fork branch_2187_470 branch_2187_1199 branch_2187_1928

private theorem branch_729_713 : OnRay (first 713) (stride 729) :=
  leaf ((2^173*714-4272)/729) (2^173) 148 155 (by decide +kernel)

private theorem branch_243_227 : OnRay (first 227) (stride 243) :=
  fork branch_729_227 branch_729_470 branch_729_713

private theorem branch_81_65 : OnRay (first 65) (stride 81) :=
  fork branch_243_65 branch_243_146 branch_243_227

private theorem branch_27_11 : OnRay (first 11) (stride 27) :=
  fork branch_81_11 branch_81_38 branch_81_65

private theorem branch_27_20 : OnRay (first 20) (stride 27) :=
  leaf ((2^170*21-111)/27) (2^170) 169 173 (by decide +kernel)

private theorem branch_9_2 : OnRay (first 2) (stride 9) :=
  fork branch_27_2 branch_27_11 branch_27_20

private theorem branch_81_5 : OnRay (first 5) (stride 81) :=
  leaf ((2^171*6-318)/81) (2^171) 160 165 (by decide +kernel)

private theorem branch_2187_32 : OnRay (first 32) (stride 2187) :=
  leaf ((2^177*33-25752)/2187) (2^177) 148 159 (by decide +kernel)

private theorem branch_2187_761 : OnRay (first 761) (stride 2187) :=
  leaf ((2^177*762-9714)/2187) (2^177) 178 189 (by decide +kernel)

private theorem branch_6561_1490 : OnRay (first 1490) (stride 6561) :=
  leaf ((2^178*1491-46401)/6561) (2^178) 151 163 (by decide +kernel)

private theorem branch_6561_3677 : OnRay (first 3677) (stride 6561) :=
  leaf ((2^170*3678-11364)/6561) (2^170) 148 152 (by decide +kernel)

private theorem branch_19683_5864 : OnRay (first 5864) (stride 19683) :=
  leaf ((2^180*5865-340881)/19683) (2^180) 148 162 (by decide +kernel)

private theorem branch_59049_12425 : OnRay (first 12425) (stride 59049) :=
  leaf ((2^181*12426-202809)/59049) (2^181) 175 190 (by decide +kernel)

private theorem branch_531441_32108 : OnRay (first 32108) (stride 531441) :=
  leaf ((2^184*32109-12566220)/531441) (2^184) 148 166 (by decide +kernel)

private theorem branch_531441_209255 : OnRay (first 209255) (stride 531441) :=
  leaf ((2^183*209256-2917317)/531441) (2^183) 148 165 (by decide +kernel)

private theorem branch_531441_386402 : OnRay (first 386402) (stride 531441) :=
  leaf ((2^185*386403-14680767)/531441) (2^185) 148 167 (by decide +kernel)

private theorem branch_177147_32108 : OnRay (first 32108) (stride 177147) :=
  fork branch_531441_32108 branch_531441_209255 branch_531441_386402

private theorem branch_177147_91157 : OnRay (first 91157) (stride 177147) :=
  leaf ((2^183*91158-1263945)/177147) (2^183) 154 171 (by decide +kernel)

private theorem branch_177147_150206 : OnRay (first 150206) (stride 177147) :=
  leaf ((2^183*150207-1736337)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_59049_32108 : OnRay (first 32108) (stride 59049) :=
  fork branch_177147_32108 branch_177147_91157 branch_177147_150206

private theorem branch_177147_51791 : OnRay (first 51791) (stride 177147) :=
  leaf ((2^183*51792-3429075)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_177147_110840 : OnRay (first 110840) (stride 177147) :=
  leaf ((2^182*110841-1862160)/177147) (2^182) 148 164 (by decide +kernel)

private theorem branch_177147_169889 : OnRay (first 169889) (stride 177147) :=
  leaf ((2^183*169890-1185213)/177147) (2^183) 157 174 (by decide +kernel)

private theorem branch_59049_51791 : OnRay (first 51791) (stride 59049) :=
  fork branch_177147_51791 branch_177147_110840 branch_177147_169889

private theorem branch_19683_12425 : OnRay (first 12425) (stride 19683) :=
  fork branch_59049_12425 branch_59049_32108 branch_59049_51791

private theorem branch_19683_18986 : OnRay (first 18986) (stride 19683) :=
  leaf ((2^179*18987-127794)/19683) (2^179) 148 161 (by decide +kernel)

private theorem branch_6561_5864 : OnRay (first 5864) (stride 6561) :=
  fork branch_19683_5864 branch_19683_12425 branch_19683_18986

private theorem branch_2187_1490 : OnRay (first 1490) (stride 2187) :=
  fork branch_6561_1490 branch_6561_3677 branch_6561_5864

private theorem branch_729_32 : OnRay (first 32) (stride 729) :=
  fork branch_2187_32 branch_2187_761 branch_2187_1490

private theorem branch_2187_275 : OnRay (first 275) (stride 2187) :=
  leaf ((2^177*276-27696)/2187) (2^177) 148 159 (by decide +kernel)

private theorem branch_2187_1004 : OnRay (first 1004) (stride 2187) :=
  leaf ((2^177*1005-16032)/2187) (2^177) 160 171 (by decide +kernel)

private theorem branch_19683_1733 : OnRay (first 1733) (stride 19683) :=
  leaf ((2^180*1734-343311)/19683) (2^180) 148 162 (by decide +kernel)

private theorem branch_19683_8294 : OnRay (first 8294) (stride 19683) :=
  leaf ((2^180*8295-763215)/19683) (2^180) 148 162 (by decide +kernel)

private theorem branch_19683_14855 : OnRay (first 14855) (stride 19683) :=
  leaf ((2^179*14856-109326)/19683) (2^179) 134 147 (by decide +kernel)

private theorem branch_6561_1733 : OnRay (first 1733) (stride 6561) :=
  fork branch_19683_1733 branch_19683_8294 branch_19683_14855

private theorem branch_177147_3920 : OnRay (first 3920) (stride 177147) :=
  leaf ((2^181*3921-395751)/177147) (2^181) 178 193 (by decide +kernel)

private theorem branch_531441_62969 : OnRay (first 62969) (stride 531441) :=
  leaf ((2^184*62970-1630734)/531441) (2^184) 178 196 (by decide +kernel)

private theorem branch_531441_240116 : OnRay (first 240116) (stride 531441) :=
  leaf ((2^182*240117-2976315)/531441) (2^182) 148 164 (by decide +kernel)

private theorem branch_531441_417263 : OnRay (first 417263) (stride 531441) :=
  leaf ((2^181*417264-1576731)/531441) (2^181) 148 163 (by decide +kernel)

private theorem branch_177147_62969 : OnRay (first 62969) (stride 177147) :=
  fork branch_531441_62969 branch_531441_240116 branch_531441_417263

private theorem branch_531441_122018 : OnRay (first 122018) (stride 531441) :=
  leaf ((2^185*122019-10996887)/531441) (2^185) 148 167 (by decide +kernel)

private theorem branch_531441_299165 : OnRay (first 299165) (stride 531441) :=
  leaf ((2^184*299166-5941311)/531441) (2^184) 148 166 (by decide +kernel)

private theorem branch_4782969_476312 : OnRay (first 476312) (stride 4782969) :=
  leaf ((2^188*476313-40499700)/4782969) (2^188) 152 174 (by decide +kernel)

private theorem branch_4782969_2070635 : OnRay (first 2070635) (stride 4782969) :=
  leaf ((2^188*2070636-89923713)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_4782969_3664958 : OnRay (first 3664958) (stride 4782969) :=
  leaf ((2^188*3664959-124998819)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_1594323_476312 : OnRay (first 476312) (stride 1594323) :=
  fork branch_4782969_476312 branch_4782969_2070635 branch_4782969_3664958

private theorem branch_4782969_1007753 : OnRay (first 1007753) (stride 4782969) :=
  leaf ((2^187*1007754-73925391)/4782969) (2^187) 148 169 (by decide +kernel)

private theorem branch_4782969_2602076 : OnRay (first 2602076) (stride 4782969) :=
  leaf ((2^188*2602077-96832446)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_14348907_4196399 : OnRay (first 4196399) (stride 14348907) :=
  leaf ((2^189*4196400-244683228)/14348907) (2^189) 148 171 (by decide +kernel)

private theorem branch_43046721_8979368 : OnRay (first 8979368) (stride 43046721) :=
  leaf ((2^189*8979369-282946980)/43046721) (2^189) 148 171 (by decide +kernel)

private theorem branch_43046721_23328275 : OnRay (first 23328275) (stride 43046721) :=
  leaf ((2^191*23328276-902205408)/43046721) (2^191) 148 173 (by decide +kernel)

private theorem branch_43046721_37677182 : OnRay (first 37677182) (stride 43046721) :=
  leaf ((2^191*37677183-586529454)/43046721) (2^191) 148 173 (by decide +kernel)

private theorem branch_14348907_8979368 : OnRay (first 8979368) (stride 14348907) :=
  fork branch_43046721_8979368 branch_43046721_23328275 branch_43046721_37677182

private theorem branch_14348907_13762337 : OnRay (first 13762337) (stride 14348907) :=
  leaf ((2^186*13762338-61674702)/14348907) (2^186) 148 168 (by decide +kernel)

private theorem branch_4782969_4196399 : OnRay (first 4196399) (stride 4782969) :=
  fork branch_14348907_4196399 branch_14348907_8979368 branch_14348907_13762337

private theorem branch_1594323_1007753 : OnRay (first 1007753) (stride 1594323) :=
  fork branch_4782969_1007753 branch_4782969_2602076 branch_4782969_4196399

private theorem branch_1594323_1539194 : OnRay (first 1539194) (stride 1594323) :=
  leaf ((2^186*1539195-6404838)/1594323) (2^186) 172 192 (by decide +kernel)

private theorem branch_531441_476312 : OnRay (first 476312) (stride 531441) :=
  fork branch_1594323_476312 branch_1594323_1007753 branch_1594323_1539194

private theorem branch_177147_122018 : OnRay (first 122018) (stride 177147) :=
  fork branch_531441_122018 branch_531441_299165 branch_531441_476312

private theorem branch_59049_3920 : OnRay (first 3920) (stride 59049) :=
  fork branch_177147_3920 branch_177147_62969 branch_177147_122018

private theorem branch_59049_23603 : OnRay (first 23603) (stride 59049) :=
  leaf ((2^179*23604-330213)/59049) (2^179) 148 161 (by decide +kernel)

private theorem branch_59049_43286 : OnRay (first 43286) (stride 59049) :=
  leaf ((2^180*43287-266766)/59049) (2^180) 148 162 (by decide +kernel)

private theorem branch_19683_3920 : OnRay (first 3920) (stride 19683) :=
  fork branch_59049_3920 branch_59049_23603 branch_59049_43286

private theorem branch_19683_10481 : OnRay (first 10481) (stride 19683) :=
  leaf ((2^180*10482-391425)/19683) (2^180) 148 162 (by decide +kernel)

private theorem branch_19683_17042 : OnRay (first 17042) (stride 19683) :=
  leaf ((2^180*17043-752280)/19683) (2^180) 148 162 (by decide +kernel)

private theorem branch_6561_3920 : OnRay (first 3920) (stride 6561) :=
  fork branch_19683_3920 branch_19683_10481 branch_19683_17042

private theorem branch_6561_6107 : OnRay (first 6107) (stride 6561) :=
  leaf ((2^177*6108-19677)/6561) (2^177) 169 180 (by decide +kernel)

private theorem branch_2187_1733 : OnRay (first 1733) (stride 2187) :=
  fork branch_6561_1733 branch_6561_3920 branch_6561_6107

private theorem branch_729_275 : OnRay (first 275) (stride 729) :=
  fork branch_2187_275 branch_2187_1004 branch_2187_1733

private theorem branch_729_518 : OnRay (first 518) (stride 729) :=
  leaf ((2^173*519-2217)/729) (2^173) 154 161 (by decide +kernel)

private theorem branch_243_32 : OnRay (first 32) (stride 243) :=
  fork branch_729_32 branch_729_275 branch_729_518

private theorem branch_243_113 : OnRay (first 113) (stride 243) :=
  leaf ((2^173*114-678)/243) (2^173) 187 194 (by decide +kernel)

private theorem branch_6561_194 : OnRay (first 194) (stride 6561) :=
  leaf ((2^178*195-286647)/6561) (2^178) 148 160 (by decide +kernel)

private theorem branch_19683_2381 : OnRay (first 2381) (stride 19683) :=
  leaf ((2^179*2382-85593)/19683) (2^179) 157 170 (by decide +kernel)

private theorem branch_19683_8942 : OnRay (first 8942) (stride 19683) :=
  leaf ((2^180*8943-925701)/19683) (2^180) 148 162 (by decide +kernel)

private theorem branch_59049_15503 : OnRay (first 15503) (stride 59049) :=
  leaf ((2^181*15504-171786)/59049) (2^181) 184 199 (by decide +kernel)

private theorem branch_59049_35186 : OnRay (first 35186) (stride 59049) :=
  leaf ((2^180*35187-400821)/59049) (2^180) 148 162 (by decide +kernel)

private theorem branch_177147_54869 : OnRay (first 54869) (stride 177147) :=
  leaf ((2^182*54870-1209624)/177147) (2^182) 148 164 (by decide +kernel)

private theorem branch_177147_113918 : OnRay (first 113918) (stride 177147) :=
  leaf ((2^183*113919-5548845)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_177147_172967 : OnRay (first 172967) (stride 177147) :=
  leaf ((2^181*172968-1018155)/177147) (2^181) 148 163 (by decide +kernel)

private theorem branch_59049_54869 : OnRay (first 54869) (stride 59049) :=
  fork branch_177147_54869 branch_177147_113918 branch_177147_172967

private theorem branch_19683_15503 : OnRay (first 15503) (stride 19683) :=
  fork branch_59049_15503 branch_59049_35186 branch_59049_54869

private theorem branch_6561_2381 : OnRay (first 2381) (stride 6561) :=
  fork branch_19683_2381 branch_19683_8942 branch_19683_15503

private theorem branch_6561_4568 : OnRay (first 4568) (stride 6561) :=
  leaf ((2^178*4569-74508)/6561) (2^178) 148 160 (by decide +kernel)

private theorem branch_2187_194 : OnRay (first 194) (stride 2187) :=
  fork branch_6561_194 branch_6561_2381 branch_6561_4568

private theorem branch_2187_923 : OnRay (first 923) (stride 2187) :=
  leaf ((2^177*924-27777)/2187) (2^177) 148 159 (by decide +kernel)

private theorem branch_2187_1652 : OnRay (first 1652) (stride 2187) :=
  leaf ((2^176*1653-13524)/2187) (2^176) 145 155 (by decide +kernel)

private theorem branch_729_194 : OnRay (first 194) (stride 729) :=
  fork branch_2187_194 branch_2187_923 branch_2187_1652

private theorem branch_729_437 : OnRay (first 437) (stride 729) :=
  leaf ((2^175*438-2874)/729) (2^175) 175 184 (by decide +kernel)

private theorem branch_729_680 : OnRay (first 680) (stride 729) :=
  leaf ((2^175*681-15024)/729) (2^175) 148 157 (by decide +kernel)

private theorem branch_243_194 : OnRay (first 194) (stride 243) :=
  fork branch_729_194 branch_729_437 branch_729_680

private theorem branch_81_32 : OnRay (first 32) (stride 81) :=
  fork branch_243_32 branch_243_113 branch_243_194

private theorem branch_243_59 : OnRay (first 59) (stride 243) :=
  leaf ((2^173*60-5268)/243) (2^173) 148 155 (by decide +kernel)

private theorem branch_243_140 : OnRay (first 140) (stride 243) :=
  leaf ((2^172*141-1257)/243) (2^172) 148 154 (by decide +kernel)

private theorem branch_729_221 : OnRay (first 221) (stride 729) :=
  leaf ((2^174*222-3165)/729) (2^174) 154 162 (by decide +kernel)

private theorem branch_729_464 : OnRay (first 464) (stride 729) :=
  leaf ((2^175*465-12648)/729) (2^175) 148 157 (by decide +kernel)

private theorem branch_729_707 : OnRay (first 707) (stride 729) :=
  leaf ((2^175*708-18237)/729) (2^175) 148 157 (by decide +kernel)

private theorem branch_243_221 : OnRay (first 221) (stride 243) :=
  fork branch_729_221 branch_729_464 branch_729_707

private theorem branch_81_59 : OnRay (first 59) (stride 81) :=
  fork branch_243_59 branch_243_140 branch_243_221

private theorem branch_27_5 : OnRay (first 5) (stride 27) :=
  fork branch_81_5 branch_81_32 branch_81_59

private theorem branch_27_14 : OnRay (first 14) (stride 27) :=
  leaf ((2^170*15-114)/27) (2^170) 167 171 (by decide +kernel)

private theorem branch_729_23 : OnRay (first 23) (stride 729) :=
  leaf ((2^172*24-5622)/729) (2^172) 148 154 (by decide +kernel)

private theorem branch_729_266 : OnRay (first 266) (stride 729) :=
  leaf ((2^175*267-3180)/729) (2^175) 172 181 (by decide +kernel)

private theorem branch_729_509 : OnRay (first 509) (stride 729) :=
  leaf ((2^173*510-6384)/729) (2^173) 148 155 (by decide +kernel)

private theorem branch_243_23 : OnRay (first 23) (stride 243) :=
  fork branch_729_23 branch_729_266 branch_729_509

private theorem branch_729_104 : OnRay (first 104) (stride 729) :=
  leaf ((2^175*105-2127)/729) (2^175) 190 199 (by decide +kernel)

private theorem branch_6561_347 : OnRay (first 347) (stride 6561) :=
  leaf ((2^178*348-155040)/6561) (2^178) 148 160 (by decide +kernel)

private theorem branch_19683_2534 : OnRay (first 2534) (stride 19683) :=
  leaf ((2^178*2535-71934)/19683) (2^178) 145 157 (by decide +kernel)

private theorem branch_177147_9095 : OnRay (first 9095) (stride 177147) :=
  leaf ((2^183*9096-4263627)/177147) (2^183) 148 165 (by decide +kernel)

private theorem branch_531441_68144 : OnRay (first 68144) (stride 531441) :=
  leaf ((2^183*68145-3673137)/531441) (2^183) 148 165 (by decide +kernel)

private theorem branch_4782969_245291 : OnRay (first 245291) (stride 4782969) :=
  leaf ((2^188*245292-347831484)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_4782969_1839614 : OnRay (first 1839614) (stride 4782969) :=
  leaf ((2^187*1839615-24049380)/4782969) (2^187) 154 175 (by decide +kernel)

private theorem branch_4782969_3433937 : OnRay (first 3433937) (stride 4782969) :=
  leaf ((2^188*3433938-30561207)/4782969) (2^188) 163 185 (by decide +kernel)

private theorem branch_1594323_245291 : OnRay (first 245291) (stride 1594323) :=
  fork branch_4782969_245291 branch_4782969_1839614 branch_4782969_3433937

private theorem branch_1594323_776732 : OnRay (first 776732) (stride 1594323) :=
  leaf ((2^184*776733-7523421)/1594323) (2^184) 148 166 (by decide +kernel)

private theorem branch_14348907_1308173 : OnRay (first 1308173) (stride 14348907) :=
  leaf ((2^189*1308174-211520217)/14348907) (2^189) 148 171 (by decide +kernel)

private theorem branch_43046721_6091142 : OnRay (first 6091142) (stride 43046721) :=
  leaf ((2^191*6091143-468226317)/43046721) (2^191) 148 173 (by decide +kernel)

private theorem branch_43046721_20440049 : OnRay (first 20440049) (stride 43046721) :=
  leaf ((2^190*20440050-442172310)/43046721) (2^190) 148 172 (by decide +kernel)

private theorem branch_43046721_34788956 : OnRay (first 34788956) (stride 43046721) :=
  leaf ((2^191*34788957-396481782)/43046721) (2^191) 145 170 (by decide +kernel)

private theorem branch_14348907_6091142 : OnRay (first 6091142) (stride 14348907) :=
  fork branch_43046721_6091142 branch_43046721_20440049 branch_43046721_34788956

private theorem branch_43046721_10874111 : OnRay (first 10874111) (stride 43046721) :=
  leaf ((2^191*10874112-1137841977)/43046721) (2^191) 148 173 (by decide +kernel)

private theorem branch_1162261467_25223018 : OnRay (first 25223018) (stride 1162261467) :=
  leaf ((2^193*25223019-3331710813)/1162261467) (2^193) 148 175 (by decide +kernel)

private theorem branch_1162261467_412643507 : OnRay (first 412643507) (stride 1162261467) :=
  leaf ((2^196*412643508-8444923521)/1162261467) (2^196) 160 190 (by decide +kernel)

private theorem branch_1162261467_800063996 : OnRay (first 800063996) (stride 1162261467) :=
  leaf ((2^195*800063997-16038786675)/1162261467) (2^195) 148 177 (by decide +kernel)

private theorem branch_387420489_25223018 : OnRay (first 25223018) (stride 387420489) :=
  fork branch_1162261467_25223018 branch_1162261467_412643507 branch_1162261467_800063996

private theorem branch_387420489_154363181 : OnRay (first 154363181) (stride 387420489) :=
  leaf ((2^191*154363182-2544034863)/387420489) (2^191) 148 173 (by decide +kernel)

private theorem branch_387420489_283503344 : OnRay (first 283503344) (stride 387420489) :=
  leaf ((2^193*283503345-9272158311)/387420489) (2^193) 148 175 (by decide +kernel)

private theorem branch_129140163_25223018 : OnRay (first 25223018) (stride 129140163) :=
  fork branch_387420489_25223018 branch_387420489_154363181 branch_387420489_283503344

private theorem branch_129140163_68269739 : OnRay (first 68269739) (stride 129140163) :=
  leaf ((2^192*68269740-1386051720)/129140163) (2^192) 148 174 (by decide +kernel)

private theorem branch_129140163_111316460 : OnRay (first 111316460) (stride 129140163) :=
  leaf ((2^190*111316461-389559651)/129140163) (2^190) 148 172 (by decide +kernel)

private theorem branch_43046721_25223018 : OnRay (first 25223018) (stride 43046721) :=
  fork branch_129140163_25223018 branch_129140163_68269739 branch_129140163_111316460

private theorem branch_43046721_39571925 : OnRay (first 39571925) (stride 43046721) :=
  leaf ((2^191*39571926-2787966282)/43046721) (2^191) 148 173 (by decide +kernel)

private theorem branch_14348907_10874111 : OnRay (first 10874111) (stride 14348907) :=
  fork branch_43046721_10874111 branch_43046721_25223018 branch_43046721_39571925

private theorem branch_4782969_1308173 : OnRay (first 1308173) (stride 4782969) :=
  fork branch_14348907_1308173 branch_14348907_6091142 branch_14348907_10874111

private theorem branch_4782969_2902496 : OnRay (first 2902496) (stride 4782969) :=
  leaf ((2^188*2902497-171924513)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_14348907_4496819 : OnRay (first 4496819) (stride 14348907) :=
  leaf ((2^189*4496820-208331571)/14348907) (2^189) 148 171 (by decide +kernel)

private theorem branch_43046721_9279788 : OnRay (first 9279788) (stride 43046721) :=
  leaf ((2^189*9279789-189199695)/43046721) (2^189) 148 171 (by decide +kernel)

private theorem branch_129140163_23628695 : OnRay (first 23628695) (stride 129140163) :=
  leaf ((2^192*23628696-3034581702)/129140163) (2^192) 148 174 (by decide +kernel)

private theorem branch_129140163_66675416 : OnRay (first 66675416) (stride 129140163) :=
  leaf ((2^191*66675417-957683478)/129140163) (2^191) 148 173 (by decide +kernel)

private theorem branch_129140163_109722137 : OnRay (first 109722137) (stride 129140163) :=
  leaf ((2^192*109722138-2604114492)/129140163) (2^192) 148 174 (by decide +kernel)

private theorem branch_43046721_23628695 : OnRay (first 23628695) (stride 43046721) :=
  fork branch_129140163_23628695 branch_129140163_66675416 branch_129140163_109722137

private theorem branch_43046721_37977602 : OnRay (first 37977602) (stride 43046721) :=
  leaf ((2^189*37977603-160501881)/43046721) (2^189) 148 171 (by decide +kernel)

private theorem branch_14348907_9279788 : OnRay (first 9279788) (stride 14348907) :=
  fork branch_43046721_9279788 branch_43046721_23628695 branch_43046721_37977602

private theorem branch_43046721_14062757 : OnRay (first 14062757) (stride 43046721) :=
  leaf ((2^191*14062758-737666904)/43046721) (2^191) 148 173 (by decide +kernel)

private theorem branch_43046721_28411664 : OnRay (first 28411664) (stride 43046721) :=
  leaf ((2^190*28411665-512322522)/43046721) (2^190) 148 172 (by decide +kernel)

private theorem branch_43046721_42760571 : OnRay (first 42760571) (stride 43046721) :=
  leaf ((2^189*42760572-112672191)/43046721) (2^189) 164 187 (by decide +kernel)

private theorem branch_14348907_14062757 : OnRay (first 14062757) (stride 14348907) :=
  fork branch_43046721_14062757 branch_43046721_28411664 branch_43046721_42760571

private theorem branch_4782969_4496819 : OnRay (first 4496819) (stride 4782969) :=
  fork branch_14348907_4496819 branch_14348907_9279788 branch_14348907_14062757

private theorem branch_1594323_1308173 : OnRay (first 1308173) (stride 1594323) :=
  fork branch_4782969_1308173 branch_4782969_2902496 branch_4782969_4496819

private theorem branch_531441_245291 : OnRay (first 245291) (stride 531441) :=
  fork branch_1594323_245291 branch_1594323_776732 branch_1594323_1308173

private theorem branch_531441_422438 : OnRay (first 422438) (stride 531441) :=
  leaf ((2^185*422439-4240875)/531441) (2^185) 157 176 (by decide +kernel)

private theorem branch_177147_68144 : OnRay (first 68144) (stride 177147) :=
  fork branch_531441_68144 branch_531441_245291 branch_531441_422438

private theorem branch_177147_127193 : OnRay (first 127193) (stride 177147) :=
  leaf ((2^183*127194-1311177)/177147) (2^183) 154 171 (by decide +kernel)

private theorem branch_59049_9095 : OnRay (first 9095) (stride 59049) :=
  fork branch_177147_9095 branch_177147_68144 branch_177147_127193

private theorem branch_59049_28778 : OnRay (first 28778) (stride 59049) :=
  leaf ((2^181*28779-175251)/59049) (2^181) 184 199 (by decide +kernel)

private theorem branch_177147_48461 : OnRay (first 48461) (stride 177147) :=
  leaf ((2^181*48462-1454646)/177147) (2^181) 148 163 (by decide +kernel)

private theorem branch_177147_107510 : OnRay (first 107510) (stride 177147) :=
  leaf ((2^182*107511-1019724)/177147) (2^182) 148 164 (by decide +kernel)

private theorem branch_531441_166559 : OnRay (first 166559) (stride 531441) :=
  leaf ((2^181*166560-1513695)/531441) (2^181) 148 163 (by decide +kernel)

private theorem branch_4782969_343706 : OnRay (first 343706) (stride 4782969) :=
  leaf ((2^187*343707-51526848)/4782969) (2^187) 148 169 (by decide +kernel)

private theorem branch_4782969_1938029 : OnRay (first 1938029) (stride 4782969) :=
  leaf ((2^188*1938030-90299112)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_4782969_3532352 : OnRay (first 3532352) (stride 4782969) :=
  leaf ((2^188*3532353-72761559)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_1594323_343706 : OnRay (first 343706) (stride 1594323) :=
  fork branch_4782969_343706 branch_4782969_1938029 branch_4782969_3532352

private theorem branch_1594323_875147 : OnRay (first 875147) (stride 1594323) :=
  leaf ((2^186*875148-10351635)/1594323) (2^186) 154 174 (by decide +kernel)

private theorem branch_1594323_1406588 : OnRay (first 1406588) (stride 1594323) :=
  leaf ((2^186*1406589-22043337)/1594323) (2^186) 148 168 (by decide +kernel)

private theorem branch_531441_343706 : OnRay (first 343706) (stride 531441) :=
  fork branch_1594323_343706 branch_1594323_875147 branch_1594323_1406588

private theorem branch_531441_520853 : OnRay (first 520853) (stride 531441) :=
  leaf ((2^185*520854-7390155)/531441) (2^185) 148 167 (by decide +kernel)

private theorem branch_177147_166559 : OnRay (first 166559) (stride 177147) :=
  fork branch_531441_166559 branch_531441_343706 branch_531441_520853

private theorem branch_59049_48461 : OnRay (first 48461) (stride 59049) :=
  fork branch_177147_48461 branch_177147_107510 branch_177147_166559

private theorem branch_19683_9095 : OnRay (first 9095) (stride 19683) :=
  fork branch_59049_9095 branch_59049_28778 branch_59049_48461

private theorem branch_19683_15656 : OnRay (first 15656) (stride 19683) :=
  leaf ((2^180*15657-261492)/19683) (2^180) 148 162 (by decide +kernel)

private theorem branch_6561_2534 : OnRay (first 2534) (stride 6561) :=
  fork branch_19683_2534 branch_19683_9095 branch_19683_15656

private theorem branch_6561_4721 : OnRay (first 4721) (stride 6561) :=
  leaf ((2^175*4722-15006)/6561) (2^175) 152 161 (by decide +kernel)

private theorem branch_2187_347 : OnRay (first 347) (stride 2187) :=
  fork branch_6561_347 branch_6561_2534 branch_6561_4721

private theorem branch_2187_1076 : OnRay (first 1076) (stride 2187) :=
  leaf ((2^177*1077-61482)/2187) (2^177) 148 159 (by decide +kernel)

private theorem branch_2187_1805 : OnRay (first 1805) (stride 2187) :=
  leaf ((2^177*1806-14826)/2187) (2^177) 163 174 (by decide +kernel)

private theorem branch_729_347 : OnRay (first 347) (stride 729) :=
  fork branch_2187_347 branch_2187_1076 branch_2187_1805

private theorem branch_729_590 : OnRay (first 590) (stride 729) :=
  leaf ((2^173*591-2415)/729) (2^173) 137 144 (by decide +kernel)

private theorem branch_243_104 : OnRay (first 104) (stride 243) :=
  fork branch_729_104 branch_729_347 branch_729_590

private theorem branch_243_185 : OnRay (first 185) (stride 243) :=
  leaf ((2^172*186-1410)/243) (2^172) 148 154 (by decide +kernel)

private theorem branch_81_23 : OnRay (first 23) (stride 81) :=
  fork branch_243_23 branch_243_104 branch_243_185

private theorem branch_243_50 : OnRay (first 50) (stride 243) :=
  leaf ((2^173*51-2388)/243) (2^173) 148 155 (by decide +kernel)

private theorem branch_243_131 : OnRay (first 131) (stride 243) :=
  leaf ((2^172*132-1275)/243) (2^172) 148 154 (by decide +kernel)

private theorem branch_19683_212 : OnRay (first 212) (stride 19683) :=
  leaf ((2^179*213-264450)/19683) (2^179) 148 161 (by decide +kernel)

private theorem branch_19683_6773 : OnRay (first 6773) (stride 19683) :=
  leaf ((2^180*6774-200850)/19683) (2^180) 148 162 (by decide +kernel)

private theorem branch_19683_13334 : OnRay (first 13334) (stride 19683) :=
  leaf ((2^180*13335-128679)/19683) (2^180) 160 174 (by decide +kernel)

private theorem branch_6561_212 : OnRay (first 212) (stride 6561) :=
  fork branch_19683_212 branch_19683_6773 branch_19683_13334

private theorem branch_6561_2399 : OnRay (first 2399) (stride 6561) :=
  leaf ((2^176*2400-13920)/6561) (2^176) 178 188 (by decide +kernel)

private theorem branch_6561_4586 : OnRay (first 4586) (stride 6561) :=
  leaf ((2^177*4587-71580)/6561) (2^177) 148 159 (by decide +kernel)

private theorem branch_2187_212 : OnRay (first 212) (stride 2187) :=
  fork branch_6561_212 branch_6561_2399 branch_6561_4586

private theorem branch_19683_941 : OnRay (first 941) (stride 19683) :=
  leaf ((2^177*942-48981)/19683) (2^177) 152 163 (by decide +kernel)

private theorem branch_19683_7502 : OnRay (first 7502) (stride 19683) :=
  leaf ((2^178*7503-124206)/19683) (2^178) 148 160 (by decide +kernel)

private theorem branch_19683_14063 : OnRay (first 14063) (stride 19683) :=
  leaf ((2^179*14064-261534)/19683) (2^179) 148 161 (by decide +kernel)

private theorem branch_6561_941 : OnRay (first 941) (stride 6561) :=
  fork branch_19683_941 branch_19683_7502 branch_19683_14063

private theorem branch_19683_3128 : OnRay (first 3128) (stride 19683) :=
  leaf ((2^180*3129-492450)/19683) (2^180) 148 162 (by decide +kernel)

private theorem branch_177147_9689 : OnRay (first 9689) (stride 177147) :=
  leaf ((2^183*9690-1492347)/177147) (2^183) 146 163 (by decide +kernel)

private theorem branch_177147_68738 : OnRay (first 68738) (stride 177147) :=
  leaf ((2^183*68739-901857)/177147) (2^183) 166 183 (by decide +kernel)

private theorem branch_177147_127787 : OnRay (first 127787) (stride 177147) :=
  leaf ((2^183*127788-1197102)/177147) (2^183) 155 172 (by decide +kernel)

private theorem branch_59049_9689 : OnRay (first 9689) (stride 59049) :=
  fork branch_177147_9689 branch_177147_68738 branch_177147_127787

private theorem branch_59049_29372 : OnRay (first 29372) (stride 59049) :=
  leaf ((2^181*29373-191019)/59049) (2^181) 178 193 (by decide +kernel)

private theorem branch_59049_49055 : OnRay (first 49055) (stride 59049) :=
  leaf ((2^181*49056-1352316)/59049) (2^181) 148 163 (by decide +kernel)

private theorem branch_19683_9689 : OnRay (first 9689) (stride 19683) :=
  fork branch_59049_9689 branch_59049_29372 branch_59049_49055

private theorem branch_59049_16250 : OnRay (first 16250) (stride 59049) :=
  leaf ((2^180*16251-643353)/59049) (2^180) 148 162 (by decide +kernel)

private theorem branch_531441_35933 : OnRay (first 35933) (stride 531441) :=
  leaf ((2^185*35934-13895076)/531441) (2^185) 148 167 (by decide +kernel)

private theorem branch_531441_213080 : OnRay (first 213080) (stride 531441) :=
  leaf ((2^182*213081-1116870)/531441) (2^182) 173 189 (by decide +kernel)

private theorem branch_531441_390227 : OnRay (first 390227) (stride 531441) :=
  leaf ((2^183*390228-2588034)/531441) (2^183) 148 165 (by decide +kernel)

private theorem branch_177147_35933 : OnRay (first 35933) (stride 177147) :=
  fork branch_531441_35933 branch_531441_213080 branch_531441_390227

private theorem branch_531441_94982 : OnRay (first 94982) (stride 531441) :=
  leaf ((2^182*94983-1707360)/531441) (2^182) 148 164 (by decide +kernel)

private theorem branch_531441_272129 : OnRay (first 272129) (stride 531441) :=
  leaf ((2^185*272130-8698764)/531441) (2^185) 148 167 (by decide +kernel)

private theorem branch_531441_449276 : OnRay (first 449276) (stride 531441) :=
  leaf ((2^185*449277-2144325)/531441) (2^185) 182 201 (by decide +kernel)

private theorem branch_177147_94982 : OnRay (first 94982) (stride 177147) :=
  fork branch_531441_94982 branch_531441_272129 branch_531441_449276

private theorem branch_1594323_154031 : OnRay (first 154031) (stride 1594323) :=
  leaf ((2^184*154032-5117019)/1594323) (2^184) 137 155 (by decide +kernel)

private theorem branch_1594323_685472 : OnRay (first 685472) (stride 1594323) :=
  leaf ((2^184*685473-18403044)/1594323) (2^184) 148 166 (by decide +kernel)

private theorem branch_4782969_1216913 : OnRay (first 1216913) (stride 4782969) :=
  leaf ((2^188*1216914-247150455)/4782969) (2^188) 148 170 (by decide +kernel)

private theorem branch_4782969_2811236 : OnRay (first 2811236) (stride 4782969) :=
  leaf ((2^188*2811237-38294142)/4782969) (2^188) 154 176 (by decide +kernel)

private theorem branch_4782969_4405559 : OnRay (first 4405559) (stride 4782969) :=
  leaf ((2^186*4405560-27908250)/4782969) (2^186) 148 168 (by decide +kernel)

private theorem branch_1594323_1216913 : OnRay (first 1216913) (stride 1594323) :=
  fork branch_4782969_1216913 branch_4782969_2811236 branch_4782969_4405559

private theorem branch_531441_154031 : OnRay (first 154031) (stride 531441) :=
  fork branch_1594323_154031 branch_1594323_685472 branch_1594323_1216913

private theorem branch_531441_331178 : OnRay (first 331178) (stride 531441) :=
  leaf ((2^184*331179-5294166)/531441) (2^184) 148 166 (by decide +kernel)

private theorem branch_1594323_508325 : OnRay (first 508325) (stride 1594323) :=
  leaf ((2^185*508326-55052229)/1594323) (2^185) 148 167 (by decide +kernel)

private theorem branch_1594323_1039766 : OnRay (first 1039766) (stride 1594323) :=
  leaf ((2^183*1039767-12035874)/1594323) (2^183) 148 165 (by decide +kernel)

private theorem branch_1594323_1571207 : OnRay (first 1571207) (stride 1594323) :=
  leaf ((2^186*1571208-23479575)/1594323) (2^186) 148 168 (by decide +kernel)

private theorem branch_531441_508325 : OnRay (first 508325) (stride 531441) :=
  fork branch_1594323_508325 branch_1594323_1039766 branch_1594323_1571207

private theorem branch_177147_154031 : OnRay (first 154031) (stride 177147) :=
  fork branch_531441_154031 branch_531441_331178 branch_531441_508325

private theorem branch_59049_35933 : OnRay (first 35933) (stride 59049) :=
  fork branch_177147_35933 branch_177147_94982 branch_177147_154031

private theorem branch_59049_55616 : OnRay (first 55616) (stride 59049) :=
  leaf ((2^181*55617-420654)/59049) (2^181) 145 160 (by decide +kernel)

private theorem branch_19683_16250 : OnRay (first 16250) (stride 19683) :=
  fork branch_59049_16250 branch_59049_35933 branch_59049_55616

private theorem branch_6561_3128 : OnRay (first 3128) (stride 6561) :=
  fork branch_19683_3128 branch_19683_9689 branch_19683_16250

private theorem branch_19683_5315 : OnRay (first 5315) (stride 19683) :=
  leaf ((2^180*5316-140343)/19683) (2^180) 157 171 (by decide +kernel)

private theorem branch_19683_11876 : OnRay (first 11876) (stride 19683) :=
  leaf ((2^180*11877-225636)/19683) (2^180) 148 162 (by decide +kernel)

private theorem branch_19683_18437 : OnRay (first 18437) (stride 19683) :=
  leaf ((2^179*18438-480234)/19683) (2^179) 148 161 (by decide +kernel)

private theorem branch_6561_5315 : OnRay (first 5315) (stride 6561) :=
  fork branch_19683_5315 branch_19683_11876 branch_19683_18437

private theorem branch_2187_941 : OnRay (first 941) (stride 2187) :=
  fork branch_6561_941 branch_6561_3128 branch_6561_5315

private theorem branch_19683_1670 : OnRay (first 1670) (stride 19683) :=
  leaf ((2^178*1671-103065)/19683) (2^178) 148 160 (by decide +kernel)

private theorem branch_19683_8231 : OnRay (first 8231) (stride 19683) :=
  leaf ((2^178*8232-148992)/19683) (2^178) 148 160 (by decide +kernel)

private theorem branch_19683_14792 : OnRay (first 14792) (stride 19683) :=
  leaf ((2^179*14793-193008)/19683) (2^179) 148 161 (by decide +kernel)

private theorem branch_6561_1670 : OnRay (first 1670) (stride 6561) :=
  fork branch_19683_1670 branch_19683_8231 branch_19683_14792

private theorem branch_6561_3857 : OnRay (first 3857) (stride 6561) :=
  leaf ((2^178*3858-59325)/6561) (2^178) 148 160 (by decide +kernel)

private theorem branch_6561_6044 : OnRay (first 6044) (stride 6561) :=
  leaf ((2^178*6045-81195)/6561) (2^178) 148 160 (by decide +kernel)

private theorem branch_2187_1670 : OnRay (first 1670) (stride 2187) :=
  fork branch_6561_1670 branch_6561_3857 branch_6561_6044

private theorem branch_729_212 : OnRay (first 212) (stride 729) :=
  fork branch_2187_212 branch_2187_941 branch_2187_1670

private theorem branch_729_455 : OnRay (first 455) (stride 729) :=
  leaf ((2^175*456-11820)/729) (2^175) 148 157 (by decide +kernel)

private theorem branch_729_698 : OnRay (first 698) (stride 729) :=
  leaf ((2^174*699-3966)/729) (2^174) 148 156 (by decide +kernel)

private theorem branch_243_212 : OnRay (first 212) (stride 243) :=
  fork branch_729_212 branch_729_455 branch_729_698

private theorem branch_81_50 : OnRay (first 50) (stride 81) :=
  fork branch_243_50 branch_243_131 branch_243_212

private theorem branch_81_77 : OnRay (first 77) (stride 81) :=
  leaf ((2^164*78-150)/81) (2^164) 148 146 (by decide +kernel)

private theorem branch_27_23 : OnRay (first 23) (stride 27) :=
  fork branch_81_23 branch_81_50 branch_81_77

private theorem branch_9_5 : OnRay (first 5) (stride 9) :=
  fork branch_27_5 branch_27_14 branch_27_23

private theorem branch_9_8 : OnRay (first 8) (stride 9) :=
  leaf ((2^169*9-99)/9) (2^169) 148 151 (by decide +kernel)

private theorem branch_3_2 : OnRay (first 2) (stride 3) :=
  fork branch_9_2 branch_9_5 branch_9_8

private theorem branch_1_0 : OnRay (first 0) (stride 1) :=
  fork branch_3_0 branch_3_1 branch_3_2

theorem earlier {t : ℕ} (addr : 2^166 ∣ t+11) : (∃ s i j : ℕ, s < t ∧ i ≤ 209 ∧ j ≤ 209 ∧
      shortcutStep^[i] (Row314Ray29Transfer.B t) = shortcutStep^[j] (Row314Ray29Transfer.B s)) := by
  change 93536104789177786765035829293842113257979682750464 ∣ t+11 at addr
  obtain ⟨k,hk⟩ := addr
  cases k with
  | zero => simp at hk
  | succ j =>
    rw [Nat.mul_succ] at hk
    have eqn : t=93536104789177786765035829293842113257979682750453+93536104789177786765035829293842113257979682750464*j := by omega
    rw [eqn]
    exact branch_1_0 j

private theorem label (P : ℕ → Prop) (inv : ∀ x, P x ↔ P (shortcutStep x)) (x i : ℕ) :
    P x ↔ P (shortcutStep^[i] x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact (inv x).trans (ih (shortcutStep x))

theorem propagate (P : ℕ → Prop) (inv : ∀ x, P x ↔ P (shortcutStep x)) {t : ℕ}
    (addr : 2^166 ∣ t+11) (prior : ∀ s < t, P (Row314Ray29Transfer.B s)) : P (Row314Ray29Transfer.B t) := by
  obtain ⟨s,i,j,lt,_,_,eqn⟩ := earlier addr
  apply (label P inv (buyer t) i).mpr
  rw [eqn]
  exact (label P inv (buyer s) j).mp (prior s lt)

#print axioms earlier
#print axioms propagate
end CollatzConjecture.Ray29MinusEleven

namespace CollatzConjecture.Ray29MinusElevenPrice
open Row314CriticalOriginal (old L lp)
open Row314Ray29Transfer (B)

theorem priced {t : ℕ} (addr : 2^166 ∣ t+11) :
    ∃ s i j : ℕ, s<t ∧ old (B s) < old (B t) ∧ i≤209 ∧ j≤209 ∧
      shortcutStep^[i] (B t) = shortcutStep^[j] (B s) := by
  obtain ⟨s,i,j,lt,hi,hj,eqn⟩ := Ray29MinusEleven.earlier addr
  have phys : B s < B t := by unfold B; omega
  refine ⟨s,i,j,lt,?_,hi,hj,eqn⟩
  rw [Row314UnitContacts.price29,Row314UnitContacts.price29]
  exact Nat.mul_lt_mul_of_pos_left phys lp

theorem upper_iff {P : ℕ → Prop} (inv : Row314CriticalTransfer.Inv P) {t : ℕ}
    (addr : 2^166 ∣ t+11) (below : Row314CommonRank.Below old P (B t)) :
    ∃ s < t, old (B s) < old (B t) ∧ (ThreeLowPairRank.Q P (B t) ↔
      (P (9*B s-1) ↔ P (9*B t-1))) := by
  obtain ⟨s,i,j,lt,cost,_,_,eqn⟩ := priced addr
  have lower : P (B t) ↔ P (B s) := by
    calc
      P (B t) ↔ P (shortcutStep^[i] (B t)) := OneFamilyChainEndToEnd.label_iterate inv i _
      _ ↔ P (shortcutStep^[j] (B s)) := by rw [eqn]
      _ ↔ P (B s) := (OneFamilyChainEndToEnd.label_iterate inv j _).symm
  have q := below (B s) (by unfold B; omega) (by unfold B; omega) cost
  have bridge : P (B t) ↔ P (9*B s-1) := lower.trans q
  exact ⟨s,lt,cost,fun q => bridge.symm.trans q,fun q => bridge.trans q⟩

#print axioms priced
#print axioms upper_iff
end CollatzConjecture.Ray29MinusElevenPrice
