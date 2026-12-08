import Collatz.Community.Ledger.TriplingIntervalChargedExceptTreeA

/-! Repaired 38-interval cover, second half of the parts, and `initial_interval_except`. -/

namespace CollatzConjecture.TriplingIntervalChargedExcept

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def part71 : Tree :=
  decode [143,801,85,85,518,1,518,85,85,1,0,85,518,85,1,85,85,518,1,0,0,518,86,86,1,86,518,86,1,0,86,
    86,518,1,518,86,86,1,0,0,0,0,0,171,802,171,0,171,754,131,131,1,0,803,0,0,0,741,0,580,680,
    131,131,1,144,0,0,129,0,804,123,0,804,804,0,759,0,0,0,698,752,805,0,0,0,0,164,0,338,131,131,
    338,338,338,131,188,131,1,0,0,0,338,0,338,0,1,0,0,0]
theorem verified71 : ok part71 6399 20736 := by decide +kernel

def part72 : Tree :=
  decode [122,363,465,188,1,188,363,465,1,0,465,188,362,1,362,465,188,1,0,0,188,365,445,1,465,188,465,
    1,0,107,465,107,1,734,0,0,0,465,188,235,1,235,465,188,1,0,188,352,806,1,465,188,352,1,0,0,
    375,364,188,1,188,465,364,1,0,364,188,807,1,77,0,0,0,0,0]
theorem verified72 : ok part72 16767 20736 := by decide +kernel

def part70 : Tree :=
  .two part71 part72
theorem verified70 : ok part70 6399 10368 := two verified71 verified72

def part68 : Tree :=
  .two part69 part70
theorem verified68 : ok part68 1215 5184 := two verified69 verified70

def part73 : Tree :=
  decode [52,38,508,808,508,0,508,0,0,508,128,0,0,409,53,0,0,0,54,265,0,441,152,542,0,0,516,95,0,0,72,
    476,0,0,0,726,732,0,604,96,477,627,809,0,0,0,0,73,696,0,0,0,0,810,62,62,577,1,765,599,0,0,0,
    62,62,188,62,62,1,1,62,62,188,1,62,62,1,0,0,62,188,62,62,1,62,1,472,62,62,602,1,0,0,565,200,
    0,0,0,731,410,97,0,529,0,0,61,61,528,1,761,0,471,61,61,528,1,0,0,0,557,61,188,61,61,1,61,1,
    0,351,74,0,0,0,0,0,0,0]
theorem verified73 : ok part73 3807 5184 := by decide +kernel

def part67 : Tree :=
  .two part68 part73
theorem verified67 : ok part67 1215 2592 := two verified68 verified73

def part74 : Tree :=
  decode [132,378,508,0,0,53,409,0,0,38,0,62,96,652,0,604,0,254,73,0,0,106,603,0,533,0,0,586,83,0,0,0,
    0,52,0,82,336,799,0,63,534,84,615,0,0,0,0,0,488,365,0,535,107,0,0,363,0,689,0,122,0,311,131,
    0,0,0,0]
theorem verified74 : ok part74 2079 2592 := by decide +kernel

def part65 : Tree :=
  .three part66 part67 part74
theorem verified65 : ok part65 351 864 := three verified66 verified67 verified74

def part75 : Tree :=
  decode [16,203,36,0,222,189,0,189,49,0,0,0,22,0,37,205,371,564,0,325,0,0,0,87,136,347,347,1,108,0,0,
    234,69,109,0,0,0,263,0,552,0,0,0,0,205,317,564,317,0,0,0,37,0,551,0,22,36,203,0,634,222,189,
    0,0,0,0,0,16,0,16,416,796,0,416,0,51,300,0,0,347,0,756,437,330,188,390,1,0,0,373,70,0,188,
    389,301,1,0,369,0,0,0,381,317,0,50,68,237,464,0,0,317,0,0,0,37,0,0,634,545,0,36,203,0,0,22,
    0,22,348,222,0,634,0,203,36,0,0,0,188,1,0,0,1]
theorem verified75 : ok part75 783 864 := by decide +kernel

def part64 : Tree :=
  .two part65 part75
theorem verified64 : ok part64 351 432 := two verified65 verified75

def part56 : Tree :=
  .three part57 part61 part64
theorem verified56 : ok part56 63 144 := three verified57 verified61 verified64

def part77 : Tree :=
  decode [6,16,6,6,613,70,373,0,0,589,0,287,6,158,6,6,1,6,1,774,93,0,0,633,0,0,0,621,133,587,0,0,108,
    0,87,0,234,69,109,0,0,0,51,300,0,811,0,0,0,611,0,1,651,572,0,203,36,0,0,22,0,6,6,1,0,0,6,1,
    6,6,16,6,183,6,1,6,6,183,1,0,0,6,1,1]
theorem verified77 : ok part77 111 288 := by decide +kernel

def part79 : Tree :=
  decode [311,131,0,122,640,597,399,546,0,0,0,454,0,107,535,0,488,365,0,0,0,689,0,0,0,82,534,84,678,0,
    0,63,0,336,799,0,0,0,0,183,6,6,1,52,0,0,52,6,0,6,6,131,0,0,6,82,0,0,0,6,82,0,131,6,0,6,0,0,
    52,6,0,0,1]
theorem verified79 : ok part79 255 864 := by decide +kernel

def part80 : Tree :=
  decode [6,52,0,82,6,0,6,6,131,0,0,0,0,6,131,6,0,0,6,82,0,0,6,52,0,0,52,38,409,53,0,6,231,6,1,0,0,6,
    6,279,1,533,0,254,73,0,604,652,96,0,0,0,0,83,586,0,0,62,0,0,0,311,131,0,122,689,535,107,0,
    365,488,0,0,454,640,597,399,546,0,0,0,0,0,0,0,0,82,63,6,279,6,1,0,812,0,0,0,0,1]
theorem verified80 : ok part80 543 864 := by decide +kernel

def part81 : Tree :=
  decode [82,6,0,6,131,6,0,0,0,52,6,0,0,6,52,0,157,0,131,6,0,6,0,82,6,0,0,6,52,0,0,1]
theorem verified81 : ok part81 831 864 := by decide +kernel

def part78 : Tree :=
  .three part79 part80 part81
theorem verified78 : ok part78 255 288 := three verified79 verified80 verified81

def part76 : Tree :=
  .two part77 part78
theorem verified76 : ok part76 111 144 := two verified77 verified78

def part35 : Tree :=
  .three part36 part56 part76
theorem verified35 : ok part35 15 48 := three verified36 verified56 verified76

def part83 : Tree :=
  decode [5]
theorem verified83 : ok part83 31 144 := by decide +kernel

def part87 : Tree :=
  decode [16,202,496,612,481,747,743,0,446,0,359,0,170,0,328,496,496,322,496,322,496,239,1,1,1,0,0,0,
    1,813,416,0,300,51,0,0,228,0,496,622,814,0,622,0,1,0,0,22,36,203,0,229,0,0,0,0]
theorem verified87 : ok part87 79 2592 := by decide +kernel

def part89 : Tree :=
  decode [52,744,592,592,1,455,333,584,0,537,815,537,0,0,0,320,0,0,721,697,0,733,471,0,180,334,0,758,
    618,0,0,0,0,0,417,514,582,411,247,1,247,582,411,1,0,0,200,247,582,444,1,541,0,0,0,0,0,0,595,
    468,595,595,1,394,53,0,750,0,1,38,0,0,0]
theorem verified89 : ok part89 1375 5184 := by decide +kernel

def part90 : Tree :=
  decode [122,268,670,0,102,722,0,0,0,338,165,711,165,1,338,0,0,338,0,571,449,0,482,736,0,755,0,0,164,
    0,0,143,816,99,0,789,0,412,412,154,0,0,0,431,165,292,165,1,0,430,0,0,0,0,0,568,568,248,1,
    650,212,212,1,211,650,211,1,0,568,568,650,1,289,568,568,1,0,0,0,191,290,191,1,191,191,291,1,
    0,55,191,817,191,1,0,0,266,75,0,284,635,0,0,192,249,192,1,192,192,249,1,0,0,0,0,82,0,0]
theorem verified90 : ok part90 3967 5184 := by decide +kernel

def part88 : Tree :=
  .two part89 part90
theorem verified88 : ok part88 1375 2592 := two verified89 verified90

def part86 : Tree :=
  .two part87 part88
theorem verified86 : ok part86 79 1296 := two verified87 verified88

def part91 : Tree :=
  decode [165,692,0,568,0,595,38,0,582,303,0,592,0,0,52,0,0,16,659,22,0,22,659,0,452,1,452,496,202,0,
    202,496,0,1,0,0,0]
theorem verified91 : ok part91 511 1296 := by decide +kernel

def part93 : Tree :=
  decode [22,229,203,36,0,0,0,622,622,796,622,0,0,0,622,0,622,0,202,0,0,16,0]
theorem verified93 : ok part93 943 2592 := by decide +kernel

def part94 : Tree :=
  decode [191,191,191,167,614,1,1,167,614,191,1,191,191,1,0,192,614,192,167,1,192,1,635,284,0,266,75,
    0,0,0,0,614,568,167,1,568,568,1,212,167,614,212,1,212,1,0,568,568,167,614,1,614,568,167,1,0,
    568,1,0,0,82,0,143,628,0,164,559,0,338,269,269,269,269,269,433,165,165,1,165,165,1,165,165,
    1,0,0,0,0,0,0,338,0,338,0,0,0,122,606,0,0,0,52,38,500,167,576,1,500,595,1,0,592,197,576,167,
    197,1,582,1,582,197,197,576,167,1,1,0,704,475,0,0,320,815,547,0,547,0,547,0,0,351,74,0,0,
    197,197,576,167,1,303,1,547,0,0,0,0,0,0,0]
theorem verified94 : ok part94 2239 2592 := by decide +kernel

def part92 : Tree :=
  .two part93 part94
theorem verified92 : ok part92 943 1296 := two verified93 verified94

def part85 : Tree :=
  .three part86 part91 part92
theorem verified85 : ok part85 79 432 := three verified86 verified91 verified92

def part97 : Tree :=
  decode [52,60,60,60,60,184,60,1,60,60,184,1,0,53,684,0,0,1,38,0,60,1,60,60,662,658,351,74,0,818,320,
    0,0,0,0,592,0,1,0,60,60,1,0,628,143,0,338,666,60,60,1,0,164,647,0,0,0,122,606,0,0,82,60,625,
    60,60,1,60,1,60,60,60,625,60,1,1,0,60,625,60,1,60,60,1,60,60,60,625,1,60,1,0,0,55,60,60,645,
    1,0,616,56,0,60,685,60,1,0,0,60,60,625,60,1,60,1,284,635,0,75,266,0,0,0,0,0,0,0,0]
theorem verified97 : ok part97 223 2592 := by decide +kernel

def part98 : Tree :=
  decode [228,51,300,0,416,416,796,0,0,0,0,70,373,0,527,554,264,116,0,0,185,0,0,60,60,1,0,262,0,328,
    60,556,118,0,742,140,0,575,785,0,0,0,792,60,60,1,574,0,683,773,60,60,1,0,0,673,671,0,0,0,
    819,757,739,0,0,117,329,0,0,93,0,0,60,1,0,735,170,0,0,0,0,202,0,60,22,427,0,60,1,0,16,0]
theorem verified98 : ok part98 1519 2592 := by decide +kernel

def part96 : Tree :=
  .two part97 part98
theorem verified96 : ok part96 223 1296 := two verified97 verified98

def part99 : Tree :=
  decode [60]
theorem verified99 : ok part99 655 1296 := by decide +kernel

def part101 : Tree :=
  decode [82,685,645,55,0,0,728,266,75,0,0,60,60,664,60,60,1,1,0,0,60,60,285,1,60,60,1,60,669,60,60,1,
    60,1,0,60,60,60,60,519,60,1,1,60,1,0,0,0,606,122,0,143,628,0,559,164,0,338,338,666,60,60,1,
    0,0,0,0,0,0,52,320,339,815,339,0,339,0,0,0,351,74,0,0,60,60,60,213,60,1,1,339,0,0,623,475,0,
    60,60,213,1,60,60,1,60,213,60,60,1,60,1,0,0,0,592,0,38,94,283,0,350,0,151,0,331,60,230,60,1,
    0,60,60,230,1,230,60,60,1,0,0,0,71,484,119,0,0,128,0,0,53,684,0,0,60,60,1,0,0,0,0]
theorem verified101 : ok part101 1087 2592 := by decide +kernel

def part102 : Tree :=
  decode [16,202,416,796,416,0,0,300,51,0,0,228,0,438,0,0,22,427,0,0,0]
theorem verified102 : ok part102 2383 2592 := by decide +kernel

def part100 : Tree :=
  .two part101 part102
theorem verified100 : ok part100 1087 1296 := two verified101 verified102

def part95 : Tree :=
  .three part96 part99 part100
theorem verified95 : ok part95 223 432 := three verified96 verified99 verified100

def part105 : Tree :=
  decode [202,228,416,416,796,0,0,300,51,0,0,0,262,638,638,304,1,638,749,1,0,763,672,763,581,1,170,
    735,0,307,304,307,1,763,304,763,1,556,118,0,0,0,304,763,763,1,0,328,0,0,1,0,0,0,22,229,36,
    203,0,0,0,0,16,0]
theorem verified105 : ok part105 367 2592 := by decide +kernel

def part107 : Tree :=
  decode [606,122,0,628,143,0,619,39,261,261,1,619,1,619,619,1,338,0,338,0,559,164,0,0,0,0,596,767,
    570,0,0,82,0,82,594,605,55,0,0,480,266,75,0,0,717,179,0,178,0,788,361,0,39,219,219,1,0,0,
    566,98,0,219,219,39,1,0,153,0,0,0,0,596,596,1,332,261,261,1,261,39,261,1,261,261,218,687,0,
    1,1,0,0,448,23,715,1,561,218,687,0,302,1,607,770,770,1,1,596,0,82,0,1,0]
theorem verified107 : ok part107 1663 5184 := by decide +kernel

def part108 : Tree :=
  decode [217,592,0,515,38,0,0,38,630,675,414,0,0,486,0,220,0,0,639,467,0,200,676,0,514,688,820,0,0,0,
    667,475,0,0,0,592,0,0,592,217,217,39,217,217,1,1,475,0,217,217,39,217,1,217,1,217,217,217,
    217,39,1,1,0,0,74,351,0,216,216,216,39,1,216,1,0,383,0,0,0,38,515,261,515,261,1,515,1,0,0,1,
    52,0]
theorem verified108 : ok part108 4255 5184 := by decide +kernel

def part106 : Tree :=
  .two part107 part108
theorem verified106 : ok part106 1663 2592 := two verified107 verified108

def part104 : Tree :=
  .two part105 part106
theorem verified104 : ok part104 367 1296 := two verified105 verified106

def part110 : Tree :=
  decode [38,723,675,414,0,414,675,0,1,630,0,486,0,220,0,0,592,475,667,0,820,688,0,514,0,676,200,0,0,
    0,467,324,351,74,0,0,0,0,0,0,52,0,82,376,376,665,376,376,1,1,570,767,0,767,570,0,1,570,767,
    0,767,570,0,1,596,0,0,122,606,0,619,0,0,0]
theorem verified110 : ok part110 799 2592 := by decide +kernel

def part111 : Tree :=
  decode [229,203,36,0,0,22,0,202,170,735,0,328,376,215,682,1,682,376,215,1,0,0,0,70,373,0,527,215,
    771,376,1,0,0,262,0,0,228,300,51,0,821,416,0,0,0,0,729,492,1,228,416,821,0,51,300,0,0,0,24,
    24,24,643,24,1,1,24,194,1,194,643,24,24,1,24,24,1,24,1,0,24,24,776,24,1,194,1,373,70,0,0,
    262,0,0,0,373,70,0,250,267,267,1,267,267,393,1,267,1,0,262,0,735,170,0,328,267,250,267,1,
    429,267,267,1,267,1,0,0,0,228,300,51,0,416,821,0,0,0,0,1,0,0,16,0]
theorem verified111 : ok part111 2095 2592 := by decide +kernel

def part109 : Tree :=
  .two part110 part111
theorem verified109 : ok part109 799 1296 := two verified110 verified111

def part112 : Tree :=
  decode [16,193,202,0,252,252,130,252,1,202,193,0,1,193,28,193,1,202,0,1,36,203,0,229,0,22,0,0,0,52,
    466,466,252,252,130,252,1,1,28,466,466,1,676,200,0,820,688,0,514,0,0,667,475,0,0,467,639,0,
    0,592,0,0,1,0,619,338,338,269,447,210,272,1,0,0,0,338,0,583,1,466,619,164,559,0,1,0,143,628,
    0,0,606,122,0,0,82,596,605,466,1,55,0,594,466,594,1,616,56,0,0,0,466,240,252,596,1,596,1,
    266,75,0,284,635,0,0,0,0,466,252,767,1,767,466,1,242,767,242,242,1,767,1,0,570,466,466,252,
    570,1,1,447,570,570,1,570,570,1,0,0,0,0,0,0,0]
theorem verified112 : ok part112 1231 1296 := by decide +kernel

def part103 : Tree :=
  .three part104 part109 part112
theorem verified103 : ok part103 367 432 := three verified104 verified109 verified112

def part84 : Tree :=
  .three part85 part95 part103
theorem verified84 : ok part84 79 144 := three verified85 verified95 verified103

def part114 : Tree :=
  decode [531,531,377,377,377,377,377,246,377,246,246,1,377,1,377,377,1,377,377,1,1,271,0,1,377,1,0,0,
    181,775,656,585,244,0,0,0,0,82,0,0,27,38,29,286,29,0,0,0,0,52,0,0,52,822,81,0,0,377,82,120,
    0,0,0,271,271,271,271,271,271,271,377,377,221,166,221,1,1,0,0,0,0,0,271,0,271,0,0,0,271,0,1,
    48,22,229,203,36,0,0,0,48,1,26,693,0,26,300,48,0,26,0,0,26,0,26,714,26,714,0,0,0,1,48,0,48,
    26,300,48,0,26,0,26,0,0,0,26,51,300,0,0,26,0,26,0,202,0,1,0,16,0,0]
theorem verified114 : ok part114 127 432 := by decide +kernel

def part116 : Tree :=
  decode [16,202,169,26,636,26,1,328,0,0,791,262,0,0,228,300,51,0,796,416,0,416,0,0,0,0,0,636,48,0,
    103,636,48,0,1,48,636,0,48,300,0,26,0,26,0,26,0,48,0,48,636,0,1,1,48,22,229,203,36,0,0,0,48,
    48,1,48,1,0,0]
theorem verified116 : ok part116 271 864 := by decide +kernel

def part117 : Tree :=
  decode [120,82,0,145,531,0,0,52,81,81,286,0,81,0,0,81,0,0,0,286,81,0,81,0,81,0,81,0,52,0,82,120,0,
    531,531,531,145,145,338,660,0,338,0,1,0,0,0,0,0,122,606,0,647,164,0,145,305,145,1,145,145,1,
    0,629,143,0,0,0,782,57,57,306,1,121,617,0,0,485,0,0,746,768,0,783,703,58,335,58,1,0,0,0,0,
    434,777,0,0,766,120,120,1,674,585,0,0,0,168,661,0,0,82,0,0,81,823,0,81,81,286,0,0,81,0,81,0,
    690,592,0,713,53,0,241,0,38,0,0,1,52,0,0,1]
theorem verified117 : ok part117 703 864 := by decide +kernel

def part115 : Tree :=
  .two part116 part117
theorem verified115 : ok part115 271 432 := two verified116 verified117

def part118 : Tree :=
  decode [11,16,48,26,48,300,0,26,0,0,26,0,0,48,0,0,52,824,0,531,531,338,338,338,338,243,25,243,1,338,
    0,0,0,0,0,270,270,1,531,0,0,0,120,82,0,0,0,0,143,163,0,164,190,0,7,78,78,1,270,78,1,0,0,122,
    142,0,0,82,120,0,0,81,81,81,825,0,0,0,81,0,52,0,0,16,48,48,48,48,48,48,300,0,0,0,0,0,0,0,0,1]
theorem verified118 : ok part118 415 432 := by decide +kernel

def part113 : Tree :=
  .three part114 part115 part118
theorem verified113 : ok part113 127 144 := three verified114 verified115 verified118

def part82 : Tree :=
  .three part83 part84 part113
theorem verified82 : ok part82 31 48 := three verified83 verified84 verified113

def part119 : Tree :=
  decode [3]
theorem verified119 : ok part119 47 48 := by decide +kernel

def part34 : Tree :=
  .three part35 part82 part119
theorem verified34 : ok part34 15 16 := three verified35 verified82 verified119

def part23 : Tree :=
  .two part24 part34
theorem verified23 : ok part23 7 8 := two verified24 verified34

def part3 : Tree :=
  .two part4 part23
theorem verified3 : ok part3 3 4 := two verified4 verified23

def part120 : Tree :=
  decode [4]
theorem verified120 : ok part120 5 4 := by decide +kernel

def part2 : Tree :=
  .two part3 part120
theorem verified2 : ok part2 3 2 := two verified3 verified120

def part0 : Tree :=
  .two part1 part2
theorem verified0 : ok part0 2 1 := two verified1 verified2

/-- **The 38-interval with the charged classes exempted from clause 3.** -/
theorem initial_interval_except {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : CompatibleExcept charged W) {B n : ℕ}
    (below : TriplingAgreementBelowWith W P B) (hn : 0 < n) (small : 38 * n < W B) :
    P n ↔ P 1 := by
  apply initial_segment_of_integer_descent (N := n) _ n hn le_rfl
  intro z hz hzn
  obtain ⟨u, v, j, w, hz', pass⟩ := covers_tree part0 2 1 (z - 2) verified0
  have hz2 : z = u + v * j := by omega
  rw [hz2]
  exact checkS_sound hp hw pass j below (by rw [← hz2]; omega)

end CollatzConjecture.TriplingIntervalChargedExcept
