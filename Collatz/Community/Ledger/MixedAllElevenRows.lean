import Collatz.Community.Ledger.MixedTerminalCriterion
namespace CollatzConjecture.MixedAllElevenRows
open MixedTerminalCriterion
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000

private def part0 : List ℕ := [37, 39, 54, 82, 96, 100, 144, 215, 219, 221]
private theorem checked0 : part0.all test=true := by decide +kernel
private def part1 : List ℕ := [271, 333, 351, 494, 510, 529, 582, 587, 639, 674]
private theorem checked1 : part1.all test=true := by decide +kernel
private def part2 : List ℕ := [743, 758, 786, 824, 925, 962, 1006, 1068, 1095, 1110]
private theorem checked2 : part2.all test=true := by decide +kernel
private def part3 : List ℕ := [1182, 1220, 1226, 1250, 1277, 1279, 1286, 1343, 1368, 1447]
private theorem checked3 : part3.all test=true := by decide +kernel
private def part4 : List ℕ := [1490, 1504, 1541, 1639, 1695, 1741, 1759, 1865, 1869, 1910]
private theorem checked4 : part4.all test=true := by decide +kernel
private def part5 : List ℕ := [1954, 1990, 2018, 2037, 2069, 2100, 2167, 2177, 2194, 2207]
private theorem checked5 : part5.all test=true := by decide +kernel
private def part6 : List ℕ := [2232, 2331, 2333, 2370, 2373, 2516, 2518, 2523, 2658, 2685]
private theorem checked6 : part6.all test=true := by decide +kernel
private def part7 : List ℕ := [2694, 2722, 2804, 2841, 2853, 2868, 2870, 2898, 2912, 2952]
private theorem checked7 : part7.all test=true := by decide +kernel
private def part8 : List ℕ := [3021, 3035, 3037, 3149, 3156, 3180, 3213, 3220, 3279, 3318]
private theorem checked8 : part8.all test=true := by decide +kernel
private def part9 : List ℕ := [3341, 3358, 3398, 3403, 3421, 3455, 3488, 3494, 3559, 3602]
private theorem checked9 : part9.all test=true := by decide +kernel
private def part10 : List ℕ := [3739, 3741, 3778, 3873, 3884, 3926, 4073, 4093, 4102, 4107]
private theorem checked10 : part10.all test=true := by decide +kernel
private def part11 : List ℕ := [4221, 4306, 4342, 4360, 4390, 4628, 4718, 4726, 4770, 4806]
private theorem checked11 : part11.all test=true := by decide +kernel
private def part12 : List ℕ := [4834, 4916, 4982, 5010, 5146, 5171, 5186, 5317, 5332, 5334]
private theorem checked12 : part12.all test=true := by decide +kernel
private def part13 : List ℕ := [5449, 5464, 5501, 5510, 5515, 5567, 5657, 5669, 5671, 5684]
private theorem checked13 : part13.all test=true := by decide +kernel
private def part14 : List ℕ := [5686, 5714, 5851, 5853, 5972, 5983, 5998, 6036, 6214, 6219]
private theorem checked14 : part14.all test=true := by decide +kernel
private def part15 : List ℕ := [6237, 6271, 6280, 6306, 6355, 6375, 6391, 6401, 6418, 6456]
private theorem checked15 : part15.all test=true := by decide +kernel
private def part16 : List ℕ := [6594, 6608, 6625, 6678, 6700, 6742, 6814, 6867, 6882, 6900]
private theorem checked16 : part16.all test=true := by decide +kernel
private def part17 : List ℕ := [6907, 6909, 6918, 6923, 6946, 6975, 7000, 7028, 7122, 7136]
private theorem checked17 : part17.all test=true := by decide +kernel
private def part18 : List ℕ := [7164, 7206, 7373, 7437, 7565, 7586, 7622, 7626, 7650, 7732]
private theorem checked18 : part18.all test=true := by decide +kernel
private def part19 : List ℕ := [7776, 7799, 7809, 7826, 7965, 8002, 8114, 8133, 8148, 8150]
private theorem checked19 : part19.all test=true := by decide +kernel
private def part20 : List ℕ := [8222, 8271, 8317, 8326, 8354, 8383, 8436, 8485, 8502, 8530]
private theorem checked20 : part20.all test=true := by decide +kernel
private def part21 : List ℕ := [8548, 8568, 8667, 8669, 8789, 8812, 8845, 8881, 8942, 8950]
private theorem checked21 : part21.all test=true := by decide +kernel
private def part22 : List ℕ := [8973, 9030, 9035, 9087, 9104, 9175, 9191, 9195, 9206, 9234]
private theorem checked22 : part22.all test=true := by decide +kernel
private def part23 : List ℕ := [9371, 9395, 9410, 9438, 9516, 9558, 9674, 9703, 9723, 9725]
private theorem checked23 : part23.all test=true := by decide +kernel
private def part24 : List ℕ := [9734, 9866, 9895, 9938, 9989, 9992, 10079, 10207, 10220, 10260]
private theorem checked24 : part24.all test=true := by decide +kernel
private def part25 : List ℕ := [10350, 10381, 10402, 10424, 10438, 10466, 10530, 10548, 10592, 10614]
private theorem checked25 : part25.all test=true := by decide +kernel
private def part26 : List ℕ := [10642, 10680, 10803, 10813, 10818, 10964, 10966, 11054, 11133, 11142]
private theorem checked26 : part26.all test=true := by decide +kernel
private def part27 : List ℕ := [11147, 11301, 11303, 11304, 11318, 11346, 11360, 11408, 11483, 11485]
private theorem checked27 : part27.all test=true := by decide +kernel
private def part28 : List ℕ := [11535, 11605, 11615, 11697, 11802, 11806, 11846, 11851, 11879, 11903]
private theorem checked28 : part28.all test=true := by decide +kernel
private def part29 : List ℕ := [11920, 11938, 12007, 12022, 12050, 12088, 12211, 12226, 12332, 12359]
private theorem checked29 : part29.all test=true := by decide +kernel
private def part30 : List ℕ := [12374, 12446, 12514, 12541, 12543, 12550, 12607, 12632, 12711, 12754]
private theorem checked30 : part30.all test=true := by decide +kernel
private def part31 : List ℕ := [12768, 12959, 13005, 13218, 13254, 13282, 13301, 13346, 13364, 13431]
private theorem checked31 : part31.all test=true := by decide +kernel
private def part32 : List ℕ := [13441, 13458, 13496, 13594, 13595, 13597, 13634, 13637, 13780, 13782]
private theorem checked32 : part32.all test=true := by decide +kernel
private def part33 : List ℕ := [13922, 13949, 13958, 13986, 14068, 14117, 14132, 14134, 14162, 14164]
private theorem checked33 : part33.all test=true := by decide +kernel
private def part34 : List ℕ := [14216, 14224, 14299, 14301, 14351, 14413, 14444, 14477, 14582, 14605]
private theorem checked34 : part34.all test=true := by decide +kernel
private def part35 : List ℕ := [14622, 14662, 14667, 14685, 14719, 14823, 14866, 15003, 15005, 15042]
private theorem checked35 : part35.all test=true := by decide +kernel
private def part36 : List ℕ := [15073, 15148, 15175, 15181, 15190, 15357, 15366, 15418, 15570, 15606]
private theorem checked36 : part36.all test=true := by decide +kernel
private def part37 : List ℕ := [15624, 15654, 15682, 15881, 15892, 15982, 15990, 16034, 16070, 16098]
private theorem checked37 : part37.all test=true := by decide +kernel
private def part38 : List ℕ := [16117, 16134, 16180, 16246, 16274, 16410, 16411, 16435, 16450, 16453]
private theorem checked38 : part38.all test=true := by decide +kernel
private def part39 : List ℕ := [16581, 16596, 16598, 16670, 16728, 16765, 16772, 16774, 16779, 16831]
private theorem checked39 : part39.all test=true := by decide +kernel
private def part40 : List ℕ := [16921, 16933, 16935, 16950, 16978, 17032, 17115, 17117, 17128, 17139]
private theorem checked40 : part40.all test=true := by decide +kernel
private def part41 : List ℕ := [17236, 17247, 17300, 17478, 17483, 17535, 17570, 17639, 17655, 17665]
private theorem checked41 : part41.all test=true := by decide +kernel
private def part42 : List ℕ := [17682, 17720, 17858, 17889, 17964, 18006, 18066, 18078, 18146, 18151]
private theorem checked42 : part42.all test=true := by decide +kernel
private def part43 : List ℕ := [18164, 18173, 18182, 18187, 18210, 18239, 18264, 18292, 18386, 18400]
private theorem checked43 : part43.all test=true := by decide +kernel
private def part44 : List ℕ := [18422, 18428, 18527, 18637, 18663, 18668, 18701, 18829, 18850, 18886]
private theorem checked44 : part44.all test=true := by decide +kernel
private def part45 : List ℕ := [18890, 18914, 18932, 18996, 19063, 19073, 19090, 19104, 19229, 19266]
private theorem checked45 : part45.all test=true := by decide +kernel
private def part46 : List ℕ := [19412, 19414, 19486, 19544, 19581, 19590, 19601, 19618, 19700, 19749]
private theorem checked46 : part46.all test=true := by decide +kernel
private def part47 : List ℕ := [19766, 19794, 19812, 19931, 19933, 20053, 20076, 20109, 20145, 20206]
private theorem checked47 : part47.all test=true := by decide +kernel
private def part48 : List ℕ := [20214, 20237, 20294, 20299, 20351, 20368, 20428, 20455, 20458, 20471]
private theorem checked48 : part48.all test=true := by decide +kernel
private def part49 : List ℕ := [20481, 20498, 20523, 20635, 20659, 20674, 20749, 20780, 20822, 20938]
private theorem checked49 : part49.all test=true := by decide +kernel
private def part50 : List ℕ := [20941, 20967, 20987, 20989, 20998, 21026, 21108, 21202, 21244, 21253]
private theorem checked50 : part50.all test=true := by decide +kernel
private def part51 : List ℕ := [21256, 21343, 21407, 21471, 21484, 21517, 21524, 21614, 21666, 21702]
private theorem checked51 : part51.all test=true := by decide +kernel
private def part52 : List ℕ := [21730, 21784, 21794, 21812, 21856, 21878, 21906, 22067, 22077, 22082]
private theorem checked52 : part52.all test=true := by decide +kernel
private def part53 : List ℕ := [22105, 22197, 22228, 22230, 22330, 22370, 22397, 22406, 22411, 22477]
private theorem checked53 : part53.all test=true := by decide +kernel

def book : List ℕ := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17 ++ part18 ++ part19 ++ part20 ++ part21 ++ part22 ++ part23 ++ part24 ++ part25 ++ part26 ++ part27 ++ part28 ++ part29 ++ part30 ++ part31 ++ part32 ++ part33 ++ part34 ++ part35 ++ part36 ++ part37 ++ part38 ++ part39 ++ part40 ++ part41 ++ part42 ++ part43 ++ part44 ++ part45 ++ part46 ++ part47 ++ part48 ++ part49 ++ part50 ++ part51 ++ part52 ++ part53

private theorem correct : book.all test=true := by
  simp only [book,List.all_append,
    checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,
    checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,
    checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,
    checked30,checked31,checked32,checked33,checked34,checked35,checked36,checked37,checked38,checked39,
    checked40,checked41,checked42,checked43,checked44,checked45,checked46,checked47,checked48,checked49,
    checked50,checked51,checked52,checked53,Bool.true_and]

theorem count : book.toFinset.card=540 ∧ ∀ t∈book,t<22528 := by
  have sorted : book.IsChain (·<·) := by decide +kernel
  have no : book.Nodup := (List.isChain_iff_pairwise.mp sorted).imp (fun h=>Nat.ne_of_lt h)
  constructor
  · rw [List.toFinset_card_of_nodup no];rfl
  · have bound : book.all (fun t=>decide (t<22528))=true := by decide +kernel
    intro t h;exact of_decide_eq_true (List.all_eq_true.mp bound t h)

theorem per_remainder : (List.range 11).map (fun i=>(book.filter (fun s=>r s==i)).length)=
    [3,105,18,142,4,50,38,21,74,46,39] := by decide +kernel

theorem terminal {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s : ℕ)
    (member : s%22528∈book) : P (16*term s-17) ↔ P (27*term s-17) :=
  MixedTerminalCriterion.terminal inv s (List.all_eq_true.mp correct _ member)

#print axioms count
#print axioms per_remainder
#print axioms terminal
end CollatzConjecture.MixedAllElevenRows
