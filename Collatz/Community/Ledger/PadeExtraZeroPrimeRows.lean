import Collatz.Community.Ledger.PadeNumericRates

/-!
The remaining 46 EXTRA ZERO-PRIME source277 rows used by the reduced-input
conditional177 argument. This is an existing Cycle Arithmetic component,
not a new route, Growth theorem, minima record, or central-obligation proof.

Source certificate SHA256:
d68b99f9314368dcb436b3e4ccea97efa836996bc0ce5e51c578923d5938117f.
Source: rStation Collatz paper277, ALL/kind0/tier3/uncapped, H=50000000.
All source d/p/q entries and degree fractions are retained exactly. The
entropy tangents are proof witnesses, not external analytic hypotheses.

The original Padé, switch, entropy and numeric framework authors retain
their credit. New finite row instantiation/contact client: GPT-6.1-Sol.
No common-prime-divisor or Chebyshev premise is used: saving=0, D=1.
-/
namespace CollatzConjecture.PadeExtraZeroPrimeRows
open PadeDyadicLog PadeRateCertificates PadeSourceRates PadeRateSizes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Row where
  three : Bool
  a25 : ℕ
  b25 : ℕ
  tP64 : ℕ
  tQ64 : ℕ
  d40 : ℕ
  p40 : ℕ
  q40 : ℕ
  deriving DecidableEq, Repr

def Row.a (r : Row) : ℚ := r.a25/25
def Row.b (r : Row) : ℚ := r.b25/25
def Row.d (r : Row) : ℚ := r.d40/(2:ℚ)^40

def makeRate (r : Row) (num : Bool) : SourceRate :=
  ⟨if num then (if r.three then .numeratorThree else .numeratorTwo)
    else (if r.three then .denominatorThree else .denominatorTwo),
   r.a,r.b,(if num then r.tP64 else r.tQ64)/(2:ℚ)^64,
   625000,(if num then r.p40 else r.q40)/(2:ℚ)^40,0⟩

def checkContact (r : Row) : Bool :=
  if r.three then
    checkLinear [⟨r.d,2⟩,⟨-2*(r.a+r.b-1/625000),3⟩] 0
  else decide (r.d ≤ 3*(r.a+r.b-1/625000))

-- Source place2, row0.
def row0 : Row := ⟨false,13,13,8990867528762011981,8949188253631517632,3430471001005,3316948550019,2868031094438⟩
-- Source place2, row1.
def row1 : Row := ⟨false,13,14,8972201332313117855,9660892566287658638,3562412396338,3344841366213,3042409912865⟩
-- Source place2, row2.
def row2 : Row := ⟨false,12,13,8320331056008510092,9021287757639188286,3298529605672,3133844147105,2907160110281⟩
-- Source place2, row3.
def row3 : Row := ⟨false,12,12,8339351422468810624,8309062511398139194,3166588210339,3107604930755,2727916797154⟩
-- Source place2, row4.
def row4 : Row := ⟨false,11,12,7662573048272556794,8373302335833743151,3034646815005,2919780456739,2762804289582⟩
-- Source place2, row5.
def row5 : Row := ⟨false,10,11,6998769158197776941,7717151312286245963,2770764024339,2702220161202,2609275092469⟩
-- Source place2, row6.
def row6 : Row := ⟨false,9,10,6328768095181659040,7053023823163592217,2506881233673,2480638271615,2446384928788⟩
-- Source place2, row7.
def row7 : Row := ⟨false,12,14,8302827882656203459,9735222689722026689,3430471001005,3159176306624,3083814275198⟩
-- Source place2, row8.
def row8 : Row := ⟨false,11,13,7644994310238719999,9087968583339393933,3166588210339,2943435512577,2944302316197⟩
-- Source place2, row9.
def row9 : Row := ⟨false,10,12,6981363966352441244,8432797290838652167,2902705419672,2724130800747,2796002810848⟩
-- Source place2, row10.
def row10 : Row := ⟨false,13,15,8955010065339110280,10374356283906754017,3694353791671,3371786193189,3214547059610⟩
-- Source place2, row11.
def row11 : Row := ⟨false,12,15,8286663750280153098,10450706887141471457,3562412396338,3183664324099,3258152987935⟩
-- Source place2, row12.
def row12 : Row := ⟨false,11,14,7628771510522708523,9804125952318122178,3298529605672,2966289287533,3123138603173⟩
-- Source place2, row13.
def row13 : Row := ⟨false,10,13,6965311294026378948,9149862712722185893,3034646815005,2745287043230,2979665461549⟩
-- Source place2, row14.
def row14 : Row := ⟨false,13,16,8939122162446760207,11089413050821016293,3826295187004,3397847801606,3384669774643⟩
-- Source place2, row15.
def row15 : Row := ⟨false,11,15,7613750699510382575,10521639028729924309,3430471001005,2988396047720,3299591084367⟩
-- Source place2, row16.
def row16 : Row := ⟨false,12,16,8271687835525311064,11167598794155238206,3694353791671,3207364557598,3430407817461⟩
-- Source place2, row17.
def row17 : Row := ⟨false,11,16,7599800765402230901,11240387872994164623,3562412396338,3009804554654,3473895232741⟩
-- Source place2, row18.
def row18 : Row := ⟨false,12,17,8257771517079876704,11885773112135118035,3826295187004,3230327718418,3600776609719⟩
-- Source place2, row19.
def row19 : Row := ⟨false,12,18,8244804376518108019,12605118598192210880,3958236582337,3252599623957,3769429855931⟩
-- Source place2, row20.
def row20 : Row := ⟨false,12,19,8232691044344218639,13325536200945818480,4090177977670,3274221825768,3936515599106⟩
-- Source place2, row21.
def row21 : Row := ⟨false,12,20,8221348687668693801,14046937476804228008,4222119373004,3295232137401,4102163269914⟩
-- Source place3, row0.
def row22 : Row := ⟨true,13,11,8987670118356899925,7597745427609657135,3345949045742,3262228311954,2588044812517⟩
-- Source place3, row1.
def row23 : Row := ⟨true,12,11,8278954337295936181,7657180918354859283,3206534269811,3087836600475,2623021544917⟩
-- Source place3, row2.
def row24 : Row := ⟨true,12,12,8300389865772120147,8370935711767534385,3345949045742,3111180942163,2812393360814⟩
-- Source place3, row3.
def row25 : Row := ⟨true,12,13,8320331056008510092,9086371635699977761,3485363821672,3133844877247,2998866976266⟩
-- Source place3, row4.
def row26 : Row := ⟨true,12,14,8338924626777642038,9803323631533086387,3624778597603,3155865940739,3182767760089⟩
-- Source place3, row5.
def row27 : Row := ⟨true,12,15,8356299225182472632,10521646971276034034,3764193373533,3177278746362,3364367863963⟩
-- Source place3, row6.
def row28 : Row := ⟨true,12,16,8372568046928736588,11241214309759869147,3903608149464,3198115268999,3543897496063⟩
-- Source place3, row7.
def row29 : Row := ⟨true,12,18,8402176680860454798,12683644122483450291,4182437701325,3238175649976,3897504698474⟩
-- Source place3, row8.
def row30 : Row := ⟨true,12,19,8415683649139012522,13406318546118454916,4321852477255,3257452389553,4071898787531⟩
-- Source place3, row9.
def row31 : Row := ⟨true,11,18,7686542651436048093,12750862642637525769,4043022925394,3040449898139,3945636158652⟩
-- Source place3, row10.
def row32 : Row := ⟨true,11,13,7611885859909901958,9145502718362529848,3345949045742,2946472019387,3036645542467⟩
-- Source place3, row11.
def row33 : Row := ⟨true,11,15,7644589355062273943,10584450812212875494,3624778597603,2985569950516,3406482368150⟩
-- Source place3, row12.
def row34 : Row := ⟨true,11,16,7659435364357837691,11305618814703748342,3764193373533,3004339681352,3588078792051⟩
-- Source place3, row13.
def row35 : Row := ⟨true,11,17,7673394592410426283,12027784446092968240,3903608149464,3022625016817,3767739086770⟩
-- Source place3, row14.
def row36 : Row := ⟨true,11,14,7628771510522708523,9864376124371504527,3485363821672,2966290017674,3222749391495⟩
-- Source place3, row15.
def row37 : Row := ⟨true,11,12,7593823765382331280,8427952811757664795,3206534269811,2926085820239,2847894191079⟩
-- Source place3, row16.
def row38 : Row := ⟨true,11,11,7574461837744278382,7711865217402092241,3067119493880,2905098770593,2656165083139⟩
-- Source place3, row17.
def row39 : Row := ⟨true,10,14,6922406601707084383,9921166883840699619,3345949045742,2768311721008,3260821152646⟩
-- Source place3, row18.
def row40 : Row := ⟨true,11,10,7553659444897841948,6997398146405951165,2927704717950,2883475433530,2461058785779⟩
-- Source place3, row19.
def row41 : Row := ⟨true,10,12,6891007818609915468,8480750988928250519,3067119493880,2732412769916,2881660705887⟩
-- Source place3, row20.
def row42 : Row := ⟨true,10,13,6907216918664088483,9200385514315687942,3206534269811,2750611680056,3072599346283⟩
-- Source place3, row21.
def row43 : Row := ⟨true,10,11,6873676084398448232,7762379426967769095,2927704717950,2713686750972,2687670567245⟩
-- Source place3, row22.
def row44 : Row := ⟨true,10,10,6855104532264719442,7045402660169831919,2788289942019,2694402997469,2490224686325⟩
-- Source place3, row23.
def row45 : Row := ⟨true,9,10,6159756098711224354,7089799884969131829,2648875166089,2496122084122,2518010215632⟩

def rows₂ : List Row := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21]
def rows₃ : List Row := [row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45]
def rows : List Row := rows₂ ++ rows₃
def rates : List SourceRate := rows.flatMap (fun r => [makeRate r true,makeRate r false])

private theorem checked_0P : checkRate (makeRate row0 true).code = true := by decide +kernel
private theorem checked_0Q : checkRate (makeRate row0 false).code = true := by decide +kernel
private theorem checked_1P : checkRate (makeRate row1 true).code = true := by decide +kernel
private theorem checked_1Q : checkRate (makeRate row1 false).code = true := by decide +kernel
private theorem checked_2P : checkRate (makeRate row2 true).code = true := by decide +kernel
private theorem checked_2Q : checkRate (makeRate row2 false).code = true := by decide +kernel
private theorem checked_3P : checkRate (makeRate row3 true).code = true := by decide +kernel
private theorem checked_3Q : checkRate (makeRate row3 false).code = true := by decide +kernel
private theorem checked_4P : checkRate (makeRate row4 true).code = true := by decide +kernel
private theorem checked_4Q : checkRate (makeRate row4 false).code = true := by decide +kernel
private theorem checked_5P : checkRate (makeRate row5 true).code = true := by decide +kernel
private theorem checked_5Q : checkRate (makeRate row5 false).code = true := by decide +kernel
private theorem checked_6P : checkRate (makeRate row6 true).code = true := by decide +kernel
private theorem checked_6Q : checkRate (makeRate row6 false).code = true := by decide +kernel
private theorem checked_7P : checkRate (makeRate row7 true).code = true := by decide +kernel
private theorem checked_7Q : checkRate (makeRate row7 false).code = true := by decide +kernel
private theorem checked_8P : checkRate (makeRate row8 true).code = true := by decide +kernel
private theorem checked_8Q : checkRate (makeRate row8 false).code = true := by decide +kernel
private theorem checked_9P : checkRate (makeRate row9 true).code = true := by decide +kernel
private theorem checked_9Q : checkRate (makeRate row9 false).code = true := by decide +kernel
private theorem checked_10P : checkRate (makeRate row10 true).code = true := by decide +kernel
private theorem checked_10Q : checkRate (makeRate row10 false).code = true := by decide +kernel
private theorem checked_11P : checkRate (makeRate row11 true).code = true := by decide +kernel
private theorem checked_11Q : checkRate (makeRate row11 false).code = true := by decide +kernel
private theorem checked_12P : checkRate (makeRate row12 true).code = true := by decide +kernel
private theorem checked_12Q : checkRate (makeRate row12 false).code = true := by decide +kernel
private theorem checked_13P : checkRate (makeRate row13 true).code = true := by decide +kernel
private theorem checked_13Q : checkRate (makeRate row13 false).code = true := by decide +kernel
private theorem checked_14P : checkRate (makeRate row14 true).code = true := by decide +kernel
private theorem checked_14Q : checkRate (makeRate row14 false).code = true := by decide +kernel
private theorem checked_15P : checkRate (makeRate row15 true).code = true := by decide +kernel
private theorem checked_15Q : checkRate (makeRate row15 false).code = true := by decide +kernel
private theorem checked_16P : checkRate (makeRate row16 true).code = true := by decide +kernel
private theorem checked_16Q : checkRate (makeRate row16 false).code = true := by decide +kernel
private theorem checked_17P : checkRate (makeRate row17 true).code = true := by decide +kernel
private theorem checked_17Q : checkRate (makeRate row17 false).code = true := by decide +kernel
private theorem checked_18P : checkRate (makeRate row18 true).code = true := by decide +kernel
private theorem checked_18Q : checkRate (makeRate row18 false).code = true := by decide +kernel
private theorem checked_19P : checkRate (makeRate row19 true).code = true := by decide +kernel
private theorem checked_19Q : checkRate (makeRate row19 false).code = true := by decide +kernel
private theorem checked_20P : checkRate (makeRate row20 true).code = true := by decide +kernel
private theorem checked_20Q : checkRate (makeRate row20 false).code = true := by decide +kernel
private theorem checked_21P : checkRate (makeRate row21 true).code = true := by decide +kernel
private theorem checked_21Q : checkRate (makeRate row21 false).code = true := by decide +kernel
private theorem checked_22P : checkRate (makeRate row22 true).code = true := by decide +kernel
private theorem checked_22Q : checkRate (makeRate row22 false).code = true := by decide +kernel
private theorem checked_23P : checkRate (makeRate row23 true).code = true := by decide +kernel
private theorem checked_23Q : checkRate (makeRate row23 false).code = true := by decide +kernel
private theorem checked_24P : checkRate (makeRate row24 true).code = true := by decide +kernel
private theorem checked_24Q : checkRate (makeRate row24 false).code = true := by decide +kernel
private theorem checked_25P : checkRate (makeRate row25 true).code = true := by decide +kernel
private theorem checked_25Q : checkRate (makeRate row25 false).code = true := by decide +kernel
private theorem checked_26P : checkRate (makeRate row26 true).code = true := by decide +kernel
private theorem checked_26Q : checkRate (makeRate row26 false).code = true := by decide +kernel
private theorem checked_27P : checkRate (makeRate row27 true).code = true := by decide +kernel
private theorem checked_27Q : checkRate (makeRate row27 false).code = true := by decide +kernel
private theorem checked_28P : checkRate (makeRate row28 true).code = true := by decide +kernel
private theorem checked_28Q : checkRate (makeRate row28 false).code = true := by decide +kernel
private theorem checked_29P : checkRate (makeRate row29 true).code = true := by decide +kernel
private theorem checked_29Q : checkRate (makeRate row29 false).code = true := by decide +kernel
private theorem checked_30P : checkRate (makeRate row30 true).code = true := by decide +kernel
private theorem checked_30Q : checkRate (makeRate row30 false).code = true := by decide +kernel
private theorem checked_31P : checkRate (makeRate row31 true).code = true := by decide +kernel
private theorem checked_31Q : checkRate (makeRate row31 false).code = true := by decide +kernel
private theorem checked_32P : checkRate (makeRate row32 true).code = true := by decide +kernel
private theorem checked_32Q : checkRate (makeRate row32 false).code = true := by decide +kernel
private theorem checked_33P : checkRate (makeRate row33 true).code = true := by decide +kernel
private theorem checked_33Q : checkRate (makeRate row33 false).code = true := by decide +kernel
private theorem checked_34P : checkRate (makeRate row34 true).code = true := by decide +kernel
private theorem checked_34Q : checkRate (makeRate row34 false).code = true := by decide +kernel
private theorem checked_35P : checkRate (makeRate row35 true).code = true := by decide +kernel
private theorem checked_35Q : checkRate (makeRate row35 false).code = true := by decide +kernel
private theorem checked_36P : checkRate (makeRate row36 true).code = true := by decide +kernel
private theorem checked_36Q : checkRate (makeRate row36 false).code = true := by decide +kernel
private theorem checked_37P : checkRate (makeRate row37 true).code = true := by decide +kernel
private theorem checked_37Q : checkRate (makeRate row37 false).code = true := by decide +kernel
private theorem checked_38P : checkRate (makeRate row38 true).code = true := by decide +kernel
private theorem checked_38Q : checkRate (makeRate row38 false).code = true := by decide +kernel
private theorem checked_39P : checkRate (makeRate row39 true).code = true := by decide +kernel
private theorem checked_39Q : checkRate (makeRate row39 false).code = true := by decide +kernel
private theorem checked_40P : checkRate (makeRate row40 true).code = true := by decide +kernel
private theorem checked_40Q : checkRate (makeRate row40 false).code = true := by decide +kernel
private theorem checked_41P : checkRate (makeRate row41 true).code = true := by decide +kernel
private theorem checked_41Q : checkRate (makeRate row41 false).code = true := by decide +kernel
private theorem checked_42P : checkRate (makeRate row42 true).code = true := by decide +kernel
private theorem checked_42Q : checkRate (makeRate row42 false).code = true := by decide +kernel
private theorem checked_43P : checkRate (makeRate row43 true).code = true := by decide +kernel
private theorem checked_43Q : checkRate (makeRate row43 false).code = true := by decide +kernel
private theorem checked_44P : checkRate (makeRate row44 true).code = true := by decide +kernel
private theorem checked_44Q : checkRate (makeRate row44 false).code = true := by decide +kernel
private theorem checked_45P : checkRate (makeRate row45 true).code = true := by decide +kernel
private theorem checked_45Q : checkRate (makeRate row45 false).code = true := by decide +kernel

theorem all_checked : rates.all (fun r => checkRate r.code) = true := by
  simp only [rates,rows,rows₂,rows₃,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.all_append,List.all_cons,List.all_nil,checked_0P,checked_0Q,checked_1P,checked_1Q,checked_2P,checked_2Q,checked_3P,checked_3Q,checked_4P,checked_4Q,checked_5P,checked_5Q,checked_6P,checked_6Q,checked_7P,checked_7Q,checked_8P,checked_8Q,checked_9P,checked_9Q,checked_10P,checked_10Q,checked_11P,checked_11Q,checked_12P,checked_12Q,checked_13P,checked_13Q,checked_14P,checked_14Q,checked_15P,checked_15Q,checked_16P,checked_16Q,checked_17P,checked_17Q,checked_18P,checked_18Q,checked_19P,checked_19Q,checked_20P,checked_20Q,checked_21P,checked_21Q,checked_22P,checked_22Q,checked_23P,checked_23Q,checked_24P,checked_24Q,checked_25P,checked_25Q,checked_26P,checked_26Q,checked_27P,checked_27Q,checked_28P,checked_28Q,checked_29P,checked_29Q,checked_30P,checked_30Q,checked_31P,checked_31Q,checked_32P,checked_32Q,checked_33P,checked_33Q,checked_34P,checked_34Q,checked_35P,checked_35Q,checked_36P,checked_36Q,checked_37P,checked_37Q,checked_38P,checked_38Q,checked_39P,checked_39Q,checked_40P,checked_40Q,checked_41P,checked_41Q,checked_42P,checked_42Q,checked_43P,checked_43Q,checked_44P,checked_44Q,checked_45P,checked_45Q,Bool.true_and]

theorem all_contacts_checked : rows.all checkContact = true := by decide +kernel

theorem row_counts : rows₂.length = 22 ∧ rows₃.length = 24 ∧ rows.length = 46 := by
  decide

theorem rate_count : rates.length = 92 := by decide

theorem all_degree_guards : rates.all (fun r => decide (validDegrees r)) = true := by
  decide +kernel

theorem all_parameters : rates.all (fun r => decide (r.nstar = 625000 ∧ r.saving = 0)) = true := by
  decide +kernel

private theorem rate_mem {r : Row} (hr : r ∈ rows) (num : Bool) :
    makeRate r num ∈ rates := by
  apply List.mem_flatMap.mpr
  refine ⟨r,hr,?_⟩
  cases num <;> simp

/-- All 92 actual positive Padé sums, at BOTH adjacent floor degrees and
EVERY integer scale N>=625000. No rate, prime, or size hypothesis remains. -/
theorem all_actual_size_bounds {r : SourceRate} (hr : r ∈ rates)
    {N p' : ℕ} (hN : 625000 ≤ N)
    (hp' : p' = floorP r N ∨ p' = floorP r N+1) :
    selectedSize r N p' ≤ Real.exp ((N:ℝ)*((r.rate:ℝ)*Real.log 2)) := by
  have hparam := of_decide_eq_true (List.all_eq_true.mp all_parameters r hr)
  have hNR : (r.nstar:ℝ) ≤ N := by
    rw [hparam.1]
    exact_mod_cast hN
  have hb := source_adjacent_size_bound
    (List.all_eq_true.mp all_checked r hr)
    (of_decide_eq_true (List.all_eq_true.mp all_degree_guards r hr)) hNR hp'
  simpa only [hparam.2,Rat.cast_zero,add_zero] using hb

/-- The two printed source rates on the SAME source row and floor pair. -/
theorem row_actual_size_bounds {r : Row} (hr : r ∈ rows)
    {N p' : ℕ} (hN : 625000 ≤ N)
    (hp' : p' = floorP (makeRate r true) N ∨ p' = floorP (makeRate r true) N+1) :
    selectedSize (makeRate r true) N p' ≤
        Real.exp ((N:ℝ)*(((r.p40:ℝ)/(2:ℝ)^40)*Real.log 2)) ∧
    selectedSize (makeRate r false) N p' ≤
        Real.exp ((N:ℝ)*(((r.q40:ℝ)/(2:ℝ)^40)*Real.log 2)) := by
  have hp := all_actual_size_bounds (rate_mem hr true) hN hp'
  have hp'Q : p' = floorP (makeRate r false) N ∨ p' = floorP (makeRate r false) N+1 := hp'
  have hq := all_actual_size_bounds (rate_mem hr false) hN hp'Q
  constructor
  · simpa only [makeRate,ite_true,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] using hp
  · simpa only [makeRate,Bool.false_eq_true,ite_false,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] using hq

private theorem contact_rate {r : Row} (hr : r ∈ rows) :
    (r.d:ℝ)*Real.log 2 ≤ ((r.a:ℝ)+(r.b:ℝ)-1/625000)*
      (if r.three then 2*Real.log 3 else 3*Real.log 2) := by
  have h := List.all_eq_true.mp all_contacts_checked r hr
  cases ht : r.three with
  | false =>
      have hrat : r.d ≤ 3*(r.a+r.b-1/625000) := by
        simpa only [checkContact,ht,Bool.false_eq_true,ite_false,decide_eq_true_eq] using h
      have hreal : (r.d:ℝ) ≤ ((3*(r.a+r.b-1/625000):ℚ):ℝ) := by
        exact Rat.cast_le.mpr hrat
      push_cast at hreal
      have hm := mul_le_mul_of_nonneg_right hreal (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      simp only [Bool.false_eq_true,ite_false]
      nlinarith only [hm]
  | true =>
      have hc : checkLinear [⟨r.d,2⟩,⟨-2*(r.a+r.b-1/625000),3⟩] 0 = true := by
        simpa only [checkContact,ht,ite_true] using h
      have hm := checkLinear_sound hc
      simp only [linearValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,termValue] at hm
      push_cast at hm
      simp only [ite_true]
      nlinarith only [hm]

/-- All 46 printed contact/divisibility rates at actual floor degrees,
including either adjacent numerator choice. Natural logarithms avoid any
unproved approximation to log₂3. -/
theorem contact_order_log {r : Row} (hr : r ∈ rows)
    {N p' : ℕ} (hN : 625000 ≤ N)
    (hp' : p' = floorP (makeRate r true) N ∨ p' = floorP (makeRate r true) N+1) :
    (N:ℝ)*(r.d:ℝ)*Real.log 2 ≤
      ((p'+floorQ (makeRate r true) N+1:ℕ):ℝ)*
        (if r.three then 2*Real.log 3 else 3*Real.log 2) := by
  have hNR : (625000:ℝ) ≤ N := by exact_mod_cast hN
  have hfrac : (1:ℝ) ≤ (N:ℝ)/625000 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 625000)).mpr
    simpa only [one_mul] using hNR
  have hpa := (Nat.lt_floor_add_one ((r.a:ℝ)*(N:ℝ))).le
  have hqb := (Nat.lt_floor_add_one ((r.b:ℝ)*(N:ℝ))).le
  change (r.a:ℝ)*N ≤ (floorP (makeRate r true) N:ℝ)+1 at hpa
  change (r.b:ℝ)*N ≤ (floorQ (makeRate r true) N:ℝ)+1 at hqb
  have hpp : (floorP (makeRate r true) N:ℝ) ≤ p' := by
    rcases hp' with rfl | rfl
    · exact le_rfl
    · exact_mod_cast Nat.le_succ (floorP (makeRate r true) N)
  have hfloor : (N:ℝ)*((r.a:ℝ)+(r.b:ℝ)-1/625000) ≤
      (p':ℝ)+(floorQ (makeRate r true) N:ℝ)+1 := by
    nlinarith only [hfrac,hpa,hqb,hpp]
  have hk : (0:ℝ) ≤ (if r.three then 2*Real.log 3 else 3*Real.log 2) := by
    cases r.three <;> norm_num [Real.log_nonneg]
  calc
    _ ≤ (N:ℝ)*(((r.a:ℝ)+(r.b:ℝ)-1/625000)*
        (if r.three then 2*Real.log 3 else 3*Real.log 2)) :=
      by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (contact_rate hr) (Nat.cast_nonneg N)
    _ = ((N:ℝ)*((r.a:ℝ)+(r.b:ℝ)-1/625000))*
        (if r.three then 2*Real.log 3 else 3*Real.log 2) := by ring
    _ ≤ ((p':ℝ)+(floorQ (makeRate r true) N:ℝ)+1)*
        (if r.three then 2*Real.log 3 else 3*Real.log 2) :=
      mul_le_mul_of_nonneg_right hfloor hk
    _ = _ := by push_cast; rfl

/-- The original source convention: d*N <= 3*order or 2*log₂3*order. -/
theorem contact_order_bits {r : Row} (hr : r ∈ rows)
    {N p' : ℕ} (hN : 625000 ≤ N)
    (hp' : p' = floorP (makeRate r true) N ∨ p' = floorP (makeRate r true) N+1) :
    (N:ℝ)*(r.d:ℝ) ≤
      (if r.three then 2*(Real.log 3/Real.log 2) else 3)*
        ((p'+floorQ (makeRate r true) N+1:ℕ):ℝ) := by
  have h := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
    (contact_order_log hr hN hp')
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2))
  have he : (((p'+floorQ (makeRate r true) N+1:ℕ):ℝ)*
        (if r.three then 2*Real.log 3 else 3*Real.log 2))/Real.log 2 =
      (if r.three then 2*(Real.log 3/Real.log 2) else 3)*
        ((p'+floorQ (makeRate r true) N+1:ℕ):ℝ) := by
    cases r.three <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    all_goals field_simp
  exact h.trans_eq he

#print axioms all_checked
#print axioms all_contacts_checked
#print axioms all_degree_guards
#print axioms all_actual_size_bounds
#print axioms row_actual_size_bounds
#print axioms contact_order_log
#print axioms contact_order_bits
end CollatzConjecture.PadeExtraZeroPrimeRows
