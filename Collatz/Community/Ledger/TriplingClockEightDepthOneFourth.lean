import Collatz.Community.Ledger.TriplingClockEightPairReduction
import Collatz.Community.Ledger.TriplingClockEightMiddleSandwich
import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich
import Collatz.Community.Ledger.TriplingDyadicRankHighClocks
import Collatz.Community.Ledger.TriplingDyadicRankInterval

/-! The two incoming flank paths cover the full mixed binary and ternary center. -/
namespace CollatzConjecture.TriplingClockEightDepthOneFourth
open TriplingAffineRoute TriplingAffinePairRoute TriplingClockNineZeroPriceBank
open private coordinatesA target from Collatz.Community.Ledger.TriplingClockEightMiddleSandwich
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
set_option maxRecDepth 26000
set_option maxHeartbeats 8000000
private def wallet (a s : ℕ) : Form := (5986+9216*a,9216*s)
private def form (grade a s : ℕ) : Form := (grade*(316+486*a)-1,grade*486*s)
private def interval (p : List ℕ) : Route := .interval p []
private def low := decode "ODGOHHIDIIDIDIDIIIIIIIIII"
private def high := decode "IDDDDIIIDDDIIDIRHOHHHOHOHH"
private def test (a s _ : ℕ) : List ℕ → Bool
  | [] => accepts rule (interval low) (wallet a s) (form 1 a s) (1,0) &&
      accepts rule (interval high) (wallet a s) (form 9 a s) (1,0)
  | 0 :: w => accepts rule (interval w) (wallet a s) (form 3 a s) (1,0)
  | _ :: _ => accepts rule target (wallet a s) (105+162*a,162*s) (form 3 a s)
private def w0 : TriplingDescentWords.Tree := .leaf (0::decode "IDIDIDGOHOHHORHODDDDIDIIRHHOOHOOHH")
private def w1 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOHODDIDDDDIDIRHOHOHHHH")
private def w2 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOHHH")
private def w3 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOHHOOHH")
private def w4 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOHHI")
private def w5 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOHHOH")
private def w6 : TriplingDescentWords.Tree := .leaf (0::decode "IDIDDDDDIDIRHOHOHHHOOHOOHH")
private def w7 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOOHHIDIDDDDIIDIDIDIIIIIIIIII")
private def w8 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOOHODDIIDDDDIDIRHOHOHHHH")
private def w9 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOOOOHHIDIIIDGOHHIDIIDDDIIIRH")
private def w10 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOOOOHODDIIIIDDDDIDIRHOHOHHHH")
private def w11 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHIDIIODGOHOHOOOOHODDIIIRHHHII")
private def w12 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHIDIIODGOHOHGHOOHHOHHHHHHH")
private def w13 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHIDIIODGOHOHGHOOHHOHHHHHHII")
private def w14 : TriplingDescentWords.Tree := .leaf (0::decode "IGHOOOHHIDIDGOHOHOHOOHOHHHOHHHHII")
private def w15 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOOOOOHHIDIIIIDGOHHIDIIDDDIIIRH")
private def w16 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOOOOOHODDIIIIIDDDDIDIRHOHOHHHH")
private def w17 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOOOHODDIIIDDDDIDIRHOHOHHHH")
private def w18 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOOOHHIDIIIOOOHOHODDDDDDDDIIRHHOHOHHH")
private def w19 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOOOHHIDIIIOOOHOHH")
private def w20 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHOOOHHIDIIIODGOHHHOODDDDIDIDIRHOHOOHHHHI")
private def w21 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHHODDDDDDIDIRHOHOHHHOH")
private def w22 : TriplingDescentWords.Tree := .leaf (0::decode "OOHHHH")
private def w23 : TriplingDescentWords.Tree := .leaf (0::decode "OOHODDIIRHH")
private def w24 : TriplingDescentWords.Tree := .leaf (0::decode "IDIDIDGOHOHHORHODDDDIDIIRHHOOHODDIIDGOHHHHHOHHOH")
private def w25 : TriplingDescentWords.Tree := .leaf (0::decode "DDIDGIDDIDIIIIRHHHHOOHH")
private def w26 : TriplingDescentWords.Tree := .leaf (0::decode "IDIDIDGOHOHHORHODDDDIDIIRHHOOHODDIIDGOHHHHHOHHI")
private def w27 : TriplingDescentWords.Tree := .leaf (0::decode "IDIDIDGOHOHHORHODDDDIDIIRHHOOHODDIIDGOHHHHHOHHOOHH")
private def w28 : TriplingDescentWords.Tree := .leaf (0::decode "IDIDIDGOHOHHORHODDDDIDIIRHHOOHODDIIDGOHHHHHOHHH")
private def w29 : TriplingDescentWords.Tree := .leaf (0::decode "OOOHODDIIIIDDDDIIIDDDIIDIRHOHHHOHOHH")
private def w30 : TriplingDescentWords.Tree := .leaf (0::decode "IDIDIDGOHOHHORHODDDDIDIIRHHOOHODDIIDGOHHHHHOHOHH")
private def w31 : TriplingDescentWords.Tree := .leaf (0::decode "IDIDIDGOHOHHORHODDDDIDIIRHHOOHOOHOHOH")
private def w32 : TriplingDescentWords.Tree := .leaf (0::decode "OOOOHODDIIIIRHH")
private def w33 : TriplingDescentWords.Tree := .leaf (0::decode "IDIDIDGOHOHHORHODDDDIDIIRHHOOHOOHOHH")
private def w34 : TriplingDescentWords.Tree := .leaf (0::decode "OHHHODDIDDDDIIDDDIRHOOHOOOHHOOHODDIIIDDIDIDROOHOHHHHH")
private def w35 : TriplingDescentWords.Tree := .leaf (0::decode "IDIDDDDDDDIIIRHHHIII")
private def w36 : TriplingDescentWords.Tree := .leaf (0::decode "DDIDDIDIDIIDDIIIRHHH")
private def w37 : TriplingDescentWords.Tree := .leaf (0::decode "OHHHOH")
private def w38 : TriplingDescentWords.Tree := .leaf (0::decode "OHHHH")
private def w39 : TriplingDescentWords.Tree := .leaf (0::decode "IGHOHHHODDIIDDDIDIIRHHOOHODDIIDGOHHHHHHH")
private def w40 : TriplingDescentWords.Tree := .leaf (0::decode "OHHOHODDIIDDDDIIDIDIIDDDIIDIRHOHHHOHOHODDDDDDIDROOHHOOHOOHHHHI")
private def w41 : TriplingDescentWords.Tree := .leaf (0::decode "OHHIDIOHOOHH")
private def w42 : TriplingDescentWords.Tree := .leaf (0::decode "IGHOHHHHIOOHH")
private def w43 : TriplingDescentWords.Tree := .leaf (0::decode "IGHOHHHHII")
private def w44 : TriplingDescentWords.Tree := .leaf (0::decode "IGHOHHHHIOH")
private def w45 : TriplingDescentWords.Tree := .leaf (0::decode "OHODDIRHI")
private def w46 : TriplingDescentWords.Tree := .leaf (0::decode "OHODDIRHOOHH")
private def book6 : TriplingDescentWords.Tree := w0
private theorem ok6 : TriplingDescentWords.accepts test 0 book6 0 96=true := by decide +kernel
private def book8 : TriplingDescentWords.Tree := w0
private theorem ok8 : TriplingDescentWords.accepts test 0 book8 32 288=true := by decide +kernel
private def book9 : TriplingDescentWords.Tree := w0
private theorem ok9 : TriplingDescentWords.accepts test 0 book9 128 288=true := by decide +kernel
private def book13 : TriplingDescentWords.Tree := w0
private theorem ok13 : TriplingDescentWords.accepts test 0 book13 224 7776=true := by decide +kernel
private def book14 : TriplingDescentWords.Tree := w0
private theorem ok14 : TriplingDescentWords.accepts test 0 book14 2816 7776=true := by decide +kernel
private def book16 : TriplingDescentWords.Tree := w0
private theorem ok16 : TriplingDescentWords.accepts test 0 book16 5408 23328=true := by decide +kernel
private def book18 : TriplingDescentWords.Tree := w0
private theorem ok18 : TriplingDescentWords.accepts test 0 book18 13184 69984=true := by decide +kernel
private def book20 : TriplingDescentWords.Tree := w0
private theorem ok20 : TriplingDescentWords.accepts test 0 book20 36512 209952=true := by decide +kernel
private def book21 : TriplingDescentWords.Tree := w0
private theorem ok21 : TriplingDescentWords.accepts test 0 book21 106496 209952=true := by decide +kernel
private def book23 : TriplingDescentWords.Tree := w0
private theorem ok23 : TriplingDescentWords.accepts test 0 book23 176480 629856=true := by decide +kernel
private def book25 : TriplingDescentWords.Tree := w0
private theorem ok25 : TriplingDescentWords.accepts test 0 book25 386432 1889568=true := by decide +kernel
private def book27 : TriplingDescentWords.Tree := w0
private theorem ok27 : TriplingDescentWords.accepts test 0 book27 1016288 5668704=true := by decide +kernel
private def book28 : TriplingDescentWords.Tree := w0
private theorem ok28 : TriplingDescentWords.accepts test 0 book28 2905856 5668704=true := by decide +kernel
private def book30 : TriplingDescentWords.Tree := w1
private theorem ok30 : TriplingDescentWords.accepts test 0 book30 4795424 11337408=true := by decide +kernel
private def book31 : TriplingDescentWords.Tree := (.two w2 (.two (.two (.two w3 w4) (.two w4 w4)) w5))
private theorem ok31 : TriplingDescentWords.accepts test 0 book31 10464128 11337408=true := by decide +kernel
private def book29 : TriplingDescentWords.Tree := .two book30 book31
private theorem ok29 : TriplingDescentWords.accepts test 0 book29 4795424 5668704=true := Bool.and_eq_true_iff.mpr ⟨ok30,ok31⟩
private def book26 : TriplingDescentWords.Tree := .three book27 book28 book29
private theorem ok26 : TriplingDescentWords.accepts test 0 book26 1016288 1889568=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok27,ok28⟩,ok29⟩
private def book32 : TriplingDescentWords.Tree := w0
private theorem ok32 : TriplingDescentWords.accepts test 0 book32 1646144 1889568=true := by decide +kernel
private def book24 : TriplingDescentWords.Tree := .three book25 book26 book32
private theorem ok24 : TriplingDescentWords.accepts test 0 book24 386432 629856=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok25,ok26⟩,ok32⟩
private def book33 : TriplingDescentWords.Tree := w0
private theorem ok33 : TriplingDescentWords.accepts test 0 book33 596384 629856=true := by decide +kernel
private def book22 : TriplingDescentWords.Tree := .three book23 book24 book33
private theorem ok22 : TriplingDescentWords.accepts test 0 book22 176480 209952=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok23,ok24⟩,ok33⟩
private def book19 : TriplingDescentWords.Tree := .three book20 book21 book22
private theorem ok19 : TriplingDescentWords.accepts test 0 book19 36512 69984=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok20,ok21⟩,ok22⟩
private def book34 : TriplingDescentWords.Tree := w0
private theorem ok34 : TriplingDescentWords.accepts test 0 book34 59840 69984=true := by decide +kernel
private def book17 : TriplingDescentWords.Tree := .three book18 book19 book34
private theorem ok17 : TriplingDescentWords.accepts test 0 book17 13184 23328=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok18,ok19⟩,ok34⟩
private def book35 : TriplingDescentWords.Tree := w0
private theorem ok35 : TriplingDescentWords.accepts test 0 book35 20960 23328=true := by decide +kernel
private def book15 : TriplingDescentWords.Tree := .three book16 book17 book35
private theorem ok15 : TriplingDescentWords.accepts test 0 book15 5408 7776=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok16,ok17⟩,ok35⟩
private def book12 : TriplingDescentWords.Tree := .three book13 book14 book15
private theorem ok12 : TriplingDescentWords.accepts test 0 book12 224 2592=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok13,ok14⟩,ok15⟩
private def book36 : TriplingDescentWords.Tree := w0
private theorem ok36 : TriplingDescentWords.accepts test 0 book36 1088 2592=true := by decide +kernel
private def book37 : TriplingDescentWords.Tree := w0
private theorem ok37 : TriplingDescentWords.accepts test 0 book37 1952 2592=true := by decide +kernel
private def book11 : TriplingDescentWords.Tree := .three book12 book36 book37
private theorem ok11 : TriplingDescentWords.accepts test 0 book11 224 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok12,ok36⟩,ok37⟩
private def book38 : TriplingDescentWords.Tree := w0
private theorem ok38 : TriplingDescentWords.accepts test 0 book38 512 864=true := by decide +kernel
private def book39 : TriplingDescentWords.Tree := w0
private theorem ok39 : TriplingDescentWords.accepts test 0 book39 800 864=true := by decide +kernel
private def book10 : TriplingDescentWords.Tree := .three book11 book38 book39
private theorem ok10 : TriplingDescentWords.accepts test 0 book10 224 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok11,ok38⟩,ok39⟩
private def book7 : TriplingDescentWords.Tree := .three book8 book9 book10
private theorem ok7 : TriplingDescentWords.accepts test 0 book7 32 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok8,ok9⟩,ok10⟩
private def book40 : TriplingDescentWords.Tree := (.three w0 (.three w0 w6 w0) w0)
private theorem ok40 : TriplingDescentWords.accepts test 0 book40 64 96=true := by decide +kernel
private def book5 : TriplingDescentWords.Tree := .three book6 book7 book40
private theorem ok5 : TriplingDescentWords.accepts test 0 book5 0 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok6,ok7⟩,ok40⟩
private def book42 : TriplingDescentWords.Tree := (.three (.three w6 w0 w0) w0 w0)
private theorem ok42 : TriplingDescentWords.accepts test 0 book42 16 96=true := by decide +kernel
private def book43 : TriplingDescentWords.Tree := w0
private theorem ok43 : TriplingDescentWords.accepts test 0 book43 48 96=true := by decide +kernel
private def book46 : TriplingDescentWords.Tree := w0
private theorem ok46 : TriplingDescentWords.accepts test 0 book46 80 864=true := by decide +kernel
private def book47 : TriplingDescentWords.Tree := w0
private theorem ok47 : TriplingDescentWords.accepts test 0 book47 368 864=true := by decide +kernel
private def book49 : TriplingDescentWords.Tree := w0
private theorem ok49 : TriplingDescentWords.accepts test 0 book49 656 2592=true := by decide +kernel
private def book54 : TriplingDescentWords.Tree := w0
private theorem ok54 : TriplingDescentWords.accepts test 0 book54 1520 209952=true := by decide +kernel
private def book58 : TriplingDescentWords.Tree := w0
private theorem ok58 : TriplingDescentWords.accepts test 0 book58 71504 5668704=true := by decide +kernel
private def book60 : TriplingDescentWords.Tree := (.two w7 w8)
private theorem ok60 : TriplingDescentWords.accepts test 0 book60 1961072 11337408=true := by decide +kernel
private def book63 : TriplingDescentWords.Tree := (.two w9 w10)
private theorem ok63 : TriplingDescentWords.accepts test 0 book63 7629776 45349632=true := by decide +kernel
private def book67 : TriplingDescentWords.Tree := w11
private theorem ok67 : TriplingDescentWords.accepts test 0 book67 30304592 362797056=true := by decide +kernel
private def book69 : TriplingDescentWords.Tree := w11
private theorem ok69 : TriplingDescentWords.accepts test 0 book69 211703120 725594112=true := by decide +kernel
private def book71 : TriplingDescentWords.Tree := (.two w11 (.two w11 (.two w12 (.two w11 (.two w13 w14)))))
private theorem ok71 : TriplingDescentWords.accepts test 0 book71 574500176 1451188224=true := by decide +kernel
private def book72 : TriplingDescentWords.Tree := w11
private theorem ok72 : TriplingDescentWords.accepts test 0 book72 1300094288 1451188224=true := by decide +kernel
private def book70 : TriplingDescentWords.Tree := .two book71 book72
private theorem ok70 : TriplingDescentWords.accepts test 0 book70 574500176 725594112=true := Bool.and_eq_true_iff.mpr ⟨ok71,ok72⟩
private def book68 : TriplingDescentWords.Tree := .two book69 book70
private theorem ok68 : TriplingDescentWords.accepts test 0 book68 211703120 362797056=true := Bool.and_eq_true_iff.mpr ⟨ok69,ok70⟩
private def book66 : TriplingDescentWords.Tree := .two book67 book68
private theorem ok66 : TriplingDescentWords.accepts test 0 book66 30304592 181398528=true := Bool.and_eq_true_iff.mpr ⟨ok67,ok68⟩
private def book73 : TriplingDescentWords.Tree := w11
private theorem ok73 : TriplingDescentWords.accepts test 0 book73 121003856 181398528=true := by decide +kernel
private def book65 : TriplingDescentWords.Tree := .two book66 book73
private theorem ok65 : TriplingDescentWords.accepts test 0 book65 30304592 90699264=true := Bool.and_eq_true_iff.mpr ⟨ok66,ok73⟩
private def book74 : TriplingDescentWords.Tree := (.two w15 w16)
private theorem ok74 : TriplingDescentWords.accepts test 0 book74 75654224 90699264=true := by decide +kernel
private def book64 : TriplingDescentWords.Tree := .two book65 book74
private theorem ok64 : TriplingDescentWords.accepts test 0 book64 30304592 45349632=true := Bool.and_eq_true_iff.mpr ⟨ok65,ok74⟩
private def book62 : TriplingDescentWords.Tree := .two book63 book64
private theorem ok62 : TriplingDescentWords.accepts test 0 book62 7629776 22674816=true := Bool.and_eq_true_iff.mpr ⟨ok63,ok64⟩
private def book75 : TriplingDescentWords.Tree := (.two w17 (.two (.two w18 w19) w20))
private theorem ok75 : TriplingDescentWords.accepts test 0 book75 18967184 22674816=true := by decide +kernel
private def book61 : TriplingDescentWords.Tree := .two book62 book75
private theorem ok61 : TriplingDescentWords.accepts test 0 book61 7629776 11337408=true := Bool.and_eq_true_iff.mpr ⟨ok62,ok75⟩
private def book59 : TriplingDescentWords.Tree := .two book60 book61
private theorem ok59 : TriplingDescentWords.accepts test 0 book59 1961072 5668704=true := Bool.and_eq_true_iff.mpr ⟨ok60,ok61⟩
private def book76 : TriplingDescentWords.Tree := w0
private theorem ok76 : TriplingDescentWords.accepts test 0 book76 3850640 5668704=true := by decide +kernel
private def book57 : TriplingDescentWords.Tree := .three book58 book59 book76
private theorem ok57 : TriplingDescentWords.accepts test 0 book57 71504 1889568=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok58,ok59⟩,ok76⟩
private def book77 : TriplingDescentWords.Tree := w0
private theorem ok77 : TriplingDescentWords.accepts test 0 book77 701360 1889568=true := by decide +kernel
private def book78 : TriplingDescentWords.Tree := w0
private theorem ok78 : TriplingDescentWords.accepts test 0 book78 1331216 1889568=true := by decide +kernel
private def book56 : TriplingDescentWords.Tree := .three book57 book77 book78
private theorem ok56 : TriplingDescentWords.accepts test 0 book56 71504 629856=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok57,ok77⟩,ok78⟩
private def book79 : TriplingDescentWords.Tree := w0
private theorem ok79 : TriplingDescentWords.accepts test 0 book79 281456 629856=true := by decide +kernel
private def book80 : TriplingDescentWords.Tree := w0
private theorem ok80 : TriplingDescentWords.accepts test 0 book80 491408 629856=true := by decide +kernel
private def book55 : TriplingDescentWords.Tree := .three book56 book79 book80
private theorem ok55 : TriplingDescentWords.accepts test 0 book55 71504 209952=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok56,ok79⟩,ok80⟩
private def book81 : TriplingDescentWords.Tree := w0
private theorem ok81 : TriplingDescentWords.accepts test 0 book81 141488 209952=true := by decide +kernel
private def book53 : TriplingDescentWords.Tree := .three book54 book55 book81
private theorem ok53 : TriplingDescentWords.accepts test 0 book53 1520 69984=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok54,ok55⟩,ok81⟩
private def book82 : TriplingDescentWords.Tree := w0
private theorem ok82 : TriplingDescentWords.accepts test 0 book82 24848 69984=true := by decide +kernel
private def book83 : TriplingDescentWords.Tree := w0
private theorem ok83 : TriplingDescentWords.accepts test 0 book83 48176 69984=true := by decide +kernel
private def book52 : TriplingDescentWords.Tree := .three book53 book82 book83
private theorem ok52 : TriplingDescentWords.accepts test 0 book52 1520 23328=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok53,ok82⟩,ok83⟩
private def book84 : TriplingDescentWords.Tree := w0
private theorem ok84 : TriplingDescentWords.accepts test 0 book84 9296 23328=true := by decide +kernel
private def book85 : TriplingDescentWords.Tree := w0
private theorem ok85 : TriplingDescentWords.accepts test 0 book85 17072 23328=true := by decide +kernel
private def book51 : TriplingDescentWords.Tree := .three book52 book84 book85
private theorem ok51 : TriplingDescentWords.accepts test 0 book51 1520 7776=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok52,ok84⟩,ok85⟩
private def book86 : TriplingDescentWords.Tree := w0
private theorem ok86 : TriplingDescentWords.accepts test 0 book86 4112 7776=true := by decide +kernel
private def book87 : TriplingDescentWords.Tree := w0
private theorem ok87 : TriplingDescentWords.accepts test 0 book87 6704 7776=true := by decide +kernel
private def book50 : TriplingDescentWords.Tree := .three book51 book86 book87
private theorem ok50 : TriplingDescentWords.accepts test 0 book50 1520 2592=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok51,ok86⟩,ok87⟩
private def book88 : TriplingDescentWords.Tree := w0
private theorem ok88 : TriplingDescentWords.accepts test 0 book88 2384 2592=true := by decide +kernel
private def book48 : TriplingDescentWords.Tree := .three book49 book50 book88
private theorem ok48 : TriplingDescentWords.accepts test 0 book48 656 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok49,ok50⟩,ok88⟩
private def book45 : TriplingDescentWords.Tree := .three book46 book47 book48
private theorem ok45 : TriplingDescentWords.accepts test 0 book45 80 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok46,ok47⟩,ok48⟩
private def book89 : TriplingDescentWords.Tree := w0
private theorem ok89 : TriplingDescentWords.accepts test 0 book89 176 288=true := by decide +kernel
private def book90 : TriplingDescentWords.Tree := w0
private theorem ok90 : TriplingDescentWords.accepts test 0 book90 272 288=true := by decide +kernel
private def book44 : TriplingDescentWords.Tree := .three book45 book89 book90
private theorem ok44 : TriplingDescentWords.accepts test 0 book44 80 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok45,ok89⟩,ok90⟩
private def book41 : TriplingDescentWords.Tree := .three book42 book43 book44
private theorem ok41 : TriplingDescentWords.accepts test 0 book41 16 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok42,ok43⟩,ok44⟩
private def book4 : TriplingDescentWords.Tree := .two book5 book41
private theorem ok4 : TriplingDescentWords.accepts test 0 book4 0 16=true := Bool.and_eq_true_iff.mpr ⟨ok5,ok41⟩
private def book91 : TriplingDescentWords.Tree := (.two w21 w22)
private theorem ok91 : TriplingDescentWords.accepts test 0 book91 8 16=true := by decide +kernel
private def book3 : TriplingDescentWords.Tree := .two book4 book91
private theorem ok3 : TriplingDescentWords.accepts test 0 book3 0 8=true := Bool.and_eq_true_iff.mpr ⟨ok4,ok91⟩
private def book92 : TriplingDescentWords.Tree := w23
private theorem ok92 : TriplingDescentWords.accepts test 0 book92 4 8=true := by decide +kernel
private def book2 : TriplingDescentWords.Tree := .two book3 book92
private theorem ok2 : TriplingDescentWords.accepts test 0 book2 0 4=true := Bool.and_eq_true_iff.mpr ⟨ok3,ok92⟩
private def book98 : TriplingDescentWords.Tree := w24
private theorem ok98 : TriplingDescentWords.accepts test 0 book98 2 288=true := by decide +kernel
private def book100 : TriplingDescentWords.Tree := w24
private theorem ok100 : TriplingDescentWords.accepts test 0 book100 98 864=true := by decide +kernel
private def book102 : TriplingDescentWords.Tree := (.three w24 (.three (.leaf []) w24 w24) w24)
private theorem ok102 : TriplingDescentWords.accepts test 0 book102 386 2592=true := by decide +kernel
private def book103 : TriplingDescentWords.Tree := w24
private theorem ok103 : TriplingDescentWords.accepts test 0 book103 1250 2592=true := by decide +kernel
private def book104 : TriplingDescentWords.Tree := w24
private theorem ok104 : TriplingDescentWords.accepts test 0 book104 2114 2592=true := by decide +kernel
private def book101 : TriplingDescentWords.Tree := .three book102 book103 book104
private theorem ok101 : TriplingDescentWords.accepts test 0 book101 386 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok102,ok103⟩,ok104⟩
private def book105 : TriplingDescentWords.Tree := w24
private theorem ok105 : TriplingDescentWords.accepts test 0 book105 674 864=true := by decide +kernel
private def book99 : TriplingDescentWords.Tree := .three book100 book101 book105
private theorem ok99 : TriplingDescentWords.accepts test 0 book99 98 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok100,ok101⟩,ok105⟩
private def book106 : TriplingDescentWords.Tree := w24
private theorem ok106 : TriplingDescentWords.accepts test 0 book106 194 288=true := by decide +kernel
private def book97 : TriplingDescentWords.Tree := .three book98 book99 book106
private theorem ok97 : TriplingDescentWords.accepts test 0 book97 2 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok98,ok99⟩,ok106⟩
private def book109 : TriplingDescentWords.Tree := w24
private theorem ok109 : TriplingDescentWords.accepts test 0 book109 34 864=true := by decide +kernel
private def book110 : TriplingDescentWords.Tree := w24
private theorem ok110 : TriplingDescentWords.accepts test 0 book110 322 864=true := by decide +kernel
private def book112 : TriplingDescentWords.Tree := (.three w25 (.three w25 w24 w25) w25)
private theorem ok112 : TriplingDescentWords.accepts test 0 book112 610 2592=true := by decide +kernel
private def book113 : TriplingDescentWords.Tree := w25
private theorem ok113 : TriplingDescentWords.accepts test 0 book113 1474 2592=true := by decide +kernel
private def book114 : TriplingDescentWords.Tree := w24
private theorem ok114 : TriplingDescentWords.accepts test 0 book114 2338 2592=true := by decide +kernel
private def book111 : TriplingDescentWords.Tree := .three book112 book113 book114
private theorem ok111 : TriplingDescentWords.accepts test 0 book111 610 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok112,ok113⟩,ok114⟩
private def book108 : TriplingDescentWords.Tree := .three book109 book110 book111
private theorem ok108 : TriplingDescentWords.accepts test 0 book108 34 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok109,ok110⟩,ok111⟩
private def book115 : TriplingDescentWords.Tree := w24
private theorem ok115 : TriplingDescentWords.accepts test 0 book115 130 288=true := by decide +kernel
private def book116 : TriplingDescentWords.Tree := w24
private theorem ok116 : TriplingDescentWords.accepts test 0 book116 226 288=true := by decide +kernel
private def book107 : TriplingDescentWords.Tree := .three book108 book115 book116
private theorem ok107 : TriplingDescentWords.accepts test 0 book107 34 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok108,ok115⟩,ok116⟩
private def book117 : TriplingDescentWords.Tree := w24
private theorem ok117 : TriplingDescentWords.accepts test 0 book117 66 96=true := by decide +kernel
private def book96 : TriplingDescentWords.Tree := .three book97 book107 book117
private theorem ok96 : TriplingDescentWords.accepts test 0 book96 2 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok97,ok107⟩,ok117⟩
private def book119 : TriplingDescentWords.Tree := (.two (.two w26 w27) (.two w26 w26))
private theorem ok119 : TriplingDescentWords.accepts test 0 book119 18 96=true := by decide +kernel
private def book121 : TriplingDescentWords.Tree := (.two (.two w26 w26) (.two w27 w26))
private theorem ok121 : TriplingDescentWords.accepts test 0 book121 50 288=true := by decide +kernel
private def book122 : TriplingDescentWords.Tree := (.two (.two w26 w27) (.two w26 w26))
private theorem ok122 : TriplingDescentWords.accepts test 0 book122 146 288=true := by decide +kernel
private def book124 : TriplingDescentWords.Tree := (.two (.two w26 w26) (.two w27 w26))
private theorem ok124 : TriplingDescentWords.accepts test 0 book124 242 864=true := by decide +kernel
private def book125 : TriplingDescentWords.Tree := (.two (.two w26 w27) (.two w26 w26))
private theorem ok125 : TriplingDescentWords.accepts test 0 book125 530 864=true := by decide +kernel
private def book127 : TriplingDescentWords.Tree := (.two (.two w26 w26) (.two w27 w26))
private theorem ok127 : TriplingDescentWords.accepts test 0 book127 818 2592=true := by decide +kernel
private def book129 : TriplingDescentWords.Tree := (.two (.two w26 w27) (.two w26 w26))
private theorem ok129 : TriplingDescentWords.accepts test 0 book129 1682 7776=true := by decide +kernel
private def book130 : TriplingDescentWords.Tree := (.two (.two w26 w26) (.two w26 w27))
private theorem ok130 : TriplingDescentWords.accepts test 0 book130 4274 7776=true := by decide +kernel
private def book132 : TriplingDescentWords.Tree := (.two (.two w27 w26) (.two w26 w26))
private theorem ok132 : TriplingDescentWords.accepts test 0 book132 6866 23328=true := by decide +kernel
private def book133 : TriplingDescentWords.Tree := (.leaf [])
private theorem ok133 : TriplingDescentWords.accepts test 0 book133 14642 23328=true := by decide +kernel
private def book134 : TriplingDescentWords.Tree := (.two (.two w26 w27) (.two w26 w26))
private theorem ok134 : TriplingDescentWords.accepts test 0 book134 22418 23328=true := by decide +kernel
private def book131 : TriplingDescentWords.Tree := .three book132 book133 book134
private theorem ok131 : TriplingDescentWords.accepts test 0 book131 6866 7776=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok132,ok133⟩,ok134⟩
private def book128 : TriplingDescentWords.Tree := .three book129 book130 book131
private theorem ok128 : TriplingDescentWords.accepts test 0 book128 1682 2592=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok129,ok130⟩,ok131⟩
private def book135 : TriplingDescentWords.Tree := (.two (.two w26 w26) (.two w26 w27))
private theorem ok135 : TriplingDescentWords.accepts test 0 book135 2546 2592=true := by decide +kernel
private def book126 : TriplingDescentWords.Tree := .three book127 book128 book135
private theorem ok126 : TriplingDescentWords.accepts test 0 book126 818 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok127,ok128⟩,ok135⟩
private def book123 : TriplingDescentWords.Tree := .three book124 book125 book126
private theorem ok123 : TriplingDescentWords.accepts test 0 book123 242 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok124,ok125⟩,ok126⟩
private def book120 : TriplingDescentWords.Tree := .three book121 book122 book123
private theorem ok120 : TriplingDescentWords.accepts test 0 book120 50 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok121,ok122⟩,ok123⟩
private def book137 : TriplingDescentWords.Tree := (.two (.two w27 w26) (.two w26 w26))
private theorem ok137 : TriplingDescentWords.accepts test 0 book137 82 288=true := by decide +kernel
private def book140 : TriplingDescentWords.Tree := w25
private theorem ok140 : TriplingDescentWords.accepts test 0 book140 178 2592=true := by decide +kernel
private def book141 : TriplingDescentWords.Tree := (.two (.two w26 w27) (.two w26 w26))
private theorem ok141 : TriplingDescentWords.accepts test 0 book141 1042 2592=true := by decide +kernel
private def book143 : TriplingDescentWords.Tree := w25
private theorem ok143 : TriplingDescentWords.accepts test 0 book143 1906 7776=true := by decide +kernel
private def book144 : TriplingDescentWords.Tree := w25
private theorem ok144 : TriplingDescentWords.accepts test 0 book144 4498 7776=true := by decide +kernel
private def book145 : TriplingDescentWords.Tree := (.three w25 w25 (.two (.two w26 w26) (.two w26 w27)))
private theorem ok145 : TriplingDescentWords.accepts test 0 book145 7090 7776=true := by decide +kernel
private def book142 : TriplingDescentWords.Tree := .three book143 book144 book145
private theorem ok142 : TriplingDescentWords.accepts test 0 book142 1906 2592=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok143,ok144⟩,ok145⟩
private def book139 : TriplingDescentWords.Tree := .three book140 book141 book142
private theorem ok139 : TriplingDescentWords.accepts test 0 book139 178 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok140,ok141⟩,ok142⟩
private def book146 : TriplingDescentWords.Tree := (.two (.two w27 w26) (.two w26 w26))
private theorem ok146 : TriplingDescentWords.accepts test 0 book146 466 864=true := by decide +kernel
private def book147 : TriplingDescentWords.Tree := (.two (.two w26 w26) (.two w27 w26))
private theorem ok147 : TriplingDescentWords.accepts test 0 book147 754 864=true := by decide +kernel
private def book138 : TriplingDescentWords.Tree := .three book139 book146 book147
private theorem ok138 : TriplingDescentWords.accepts test 0 book138 178 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok139,ok146⟩,ok147⟩
private def book148 : TriplingDescentWords.Tree := (.two (.two w26 w27) (.two w26 w26))
private theorem ok148 : TriplingDescentWords.accepts test 0 book148 274 288=true := by decide +kernel
private def book136 : TriplingDescentWords.Tree := .three book137 book138 book148
private theorem ok136 : TriplingDescentWords.accepts test 0 book136 82 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok137,ok138⟩,ok148⟩
private def book118 : TriplingDescentWords.Tree := .three book119 book120 book136
private theorem ok118 : TriplingDescentWords.accepts test 0 book118 18 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok119,ok120⟩,ok136⟩
private def book95 : TriplingDescentWords.Tree := .two book96 book118
private theorem ok95 : TriplingDescentWords.accepts test 0 book95 2 16=true := Bool.and_eq_true_iff.mpr ⟨ok96,ok118⟩
private def book152 : TriplingDescentWords.Tree := w28
private theorem ok152 : TriplingDescentWords.accepts test 0 book152 10 288=true := by decide +kernel
private def book154 : TriplingDescentWords.Tree := w28
private theorem ok154 : TriplingDescentWords.accepts test 0 book154 106 864=true := by decide +kernel
private def book156 : TriplingDescentWords.Tree := w28
private theorem ok156 : TriplingDescentWords.accepts test 0 book156 394 2592=true := by decide +kernel
private def book157 : TriplingDescentWords.Tree := (.three (.three w25 w25 w28) w25 w25)
private theorem ok157 : TriplingDescentWords.accepts test 0 book157 1258 2592=true := by decide +kernel
private def book158 : TriplingDescentWords.Tree := w25
private theorem ok158 : TriplingDescentWords.accepts test 0 book158 2122 2592=true := by decide +kernel
private def book155 : TriplingDescentWords.Tree := .three book156 book157 book158
private theorem ok155 : TriplingDescentWords.accepts test 0 book155 394 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok156,ok157⟩,ok158⟩
private def book159 : TriplingDescentWords.Tree := w28
private theorem ok159 : TriplingDescentWords.accepts test 0 book159 682 864=true := by decide +kernel
private def book153 : TriplingDescentWords.Tree := .three book154 book155 book159
private theorem ok153 : TriplingDescentWords.accepts test 0 book153 106 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok154,ok155⟩,ok159⟩
private def book160 : TriplingDescentWords.Tree := w28
private theorem ok160 : TriplingDescentWords.accepts test 0 book160 202 288=true := by decide +kernel
private def book151 : TriplingDescentWords.Tree := .three book152 book153 book160
private theorem ok151 : TriplingDescentWords.accepts test 0 book151 10 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok152,ok153⟩,ok160⟩
private def book161 : TriplingDescentWords.Tree := w28
private theorem ok161 : TriplingDescentWords.accepts test 0 book161 42 96=true := by decide +kernel
private def book163 : TriplingDescentWords.Tree := w28
private theorem ok163 : TriplingDescentWords.accepts test 0 book163 74 288=true := by decide +kernel
private def book166 : TriplingDescentWords.Tree := w28
private theorem ok166 : TriplingDescentWords.accepts test 0 book166 170 2592=true := by decide +kernel
private def book167 : TriplingDescentWords.Tree := (.three (.three w29 (.leaf []) w28) w28 w29)
private theorem ok167 : TriplingDescentWords.accepts test 0 book167 1034 2592=true := by decide +kernel
private def book168 : TriplingDescentWords.Tree := w28
private theorem ok168 : TriplingDescentWords.accepts test 0 book168 1898 2592=true := by decide +kernel
private def book165 : TriplingDescentWords.Tree := .three book166 book167 book168
private theorem ok165 : TriplingDescentWords.accepts test 0 book165 170 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok166,ok167⟩,ok168⟩
private def book169 : TriplingDescentWords.Tree := w28
private theorem ok169 : TriplingDescentWords.accepts test 0 book169 458 864=true := by decide +kernel
private def book170 : TriplingDescentWords.Tree := w28
private theorem ok170 : TriplingDescentWords.accepts test 0 book170 746 864=true := by decide +kernel
private def book164 : TriplingDescentWords.Tree := .three book165 book169 book170
private theorem ok164 : TriplingDescentWords.accepts test 0 book164 170 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok165,ok169⟩,ok170⟩
private def book171 : TriplingDescentWords.Tree := w28
private theorem ok171 : TriplingDescentWords.accepts test 0 book171 266 288=true := by decide +kernel
private def book162 : TriplingDescentWords.Tree := .three book163 book164 book171
private theorem ok162 : TriplingDescentWords.accepts test 0 book162 74 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok163,ok164⟩,ok171⟩
private def book150 : TriplingDescentWords.Tree := .three book151 book161 book162
private theorem ok150 : TriplingDescentWords.accepts test 0 book150 10 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok151,ok161⟩,ok162⟩
private def book175 : TriplingDescentWords.Tree := w28
private theorem ok175 : TriplingDescentWords.accepts test 0 book175 26 864=true := by decide +kernel
private def book176 : TriplingDescentWords.Tree := w28
private theorem ok176 : TriplingDescentWords.accepts test 0 book176 314 864=true := by decide +kernel
private def book178 : TriplingDescentWords.Tree := w28
private theorem ok178 : TriplingDescentWords.accepts test 0 book178 602 2592=true := by decide +kernel
private def book179 : TriplingDescentWords.Tree := w28
private theorem ok179 : TriplingDescentWords.accepts test 0 book179 1466 2592=true := by decide +kernel
private def book180 : TriplingDescentWords.Tree := (.three w29 (.three w28 w29 (.leaf [])) w28)
private theorem ok180 : TriplingDescentWords.accepts test 0 book180 2330 2592=true := by decide +kernel
private def book177 : TriplingDescentWords.Tree := .three book178 book179 book180
private theorem ok177 : TriplingDescentWords.accepts test 0 book177 602 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok178,ok179⟩,ok180⟩
private def book174 : TriplingDescentWords.Tree := .three book175 book176 book177
private theorem ok174 : TriplingDescentWords.accepts test 0 book174 26 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok175,ok176⟩,ok177⟩
private def book181 : TriplingDescentWords.Tree := w28
private theorem ok181 : TriplingDescentWords.accepts test 0 book181 122 288=true := by decide +kernel
private def book182 : TriplingDescentWords.Tree := w28
private theorem ok182 : TriplingDescentWords.accepts test 0 book182 218 288=true := by decide +kernel
private def book173 : TriplingDescentWords.Tree := .three book174 book181 book182
private theorem ok173 : TriplingDescentWords.accepts test 0 book173 26 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok174,ok181⟩,ok182⟩
private def book184 : TriplingDescentWords.Tree := w28
private theorem ok184 : TriplingDescentWords.accepts test 0 book184 58 288=true := by decide +kernel
private def book185 : TriplingDescentWords.Tree := w28
private theorem ok185 : TriplingDescentWords.accepts test 0 book185 154 288=true := by decide +kernel
private def book187 : TriplingDescentWords.Tree := w28
private theorem ok187 : TriplingDescentWords.accepts test 0 book187 250 864=true := by decide +kernel
private def book188 : TriplingDescentWords.Tree := w28
private theorem ok188 : TriplingDescentWords.accepts test 0 book188 538 864=true := by decide +kernel
private def book190 : TriplingDescentWords.Tree := w25
private theorem ok190 : TriplingDescentWords.accepts test 0 book190 826 2592=true := by decide +kernel
private def book191 : TriplingDescentWords.Tree := w28
private theorem ok191 : TriplingDescentWords.accepts test 0 book191 1690 2592=true := by decide +kernel
private def book192 : TriplingDescentWords.Tree := (.three w25 (.three w28 w25 w25) w25)
private theorem ok192 : TriplingDescentWords.accepts test 0 book192 2554 2592=true := by decide +kernel
private def book189 : TriplingDescentWords.Tree := .three book190 book191 book192
private theorem ok189 : TriplingDescentWords.accepts test 0 book189 826 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok190,ok191⟩,ok192⟩
private def book186 : TriplingDescentWords.Tree := .three book187 book188 book189
private theorem ok186 : TriplingDescentWords.accepts test 0 book186 250 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok187,ok188⟩,ok189⟩
private def book183 : TriplingDescentWords.Tree := .three book184 book185 book186
private theorem ok183 : TriplingDescentWords.accepts test 0 book183 58 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok184,ok185⟩,ok186⟩
private def book193 : TriplingDescentWords.Tree := w28
private theorem ok193 : TriplingDescentWords.accepts test 0 book193 90 96=true := by decide +kernel
private def book172 : TriplingDescentWords.Tree := .three book173 book183 book193
private theorem ok172 : TriplingDescentWords.accepts test 0 book172 26 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok173,ok183⟩,ok193⟩
private def book149 : TriplingDescentWords.Tree := .two book150 book172
private theorem ok149 : TriplingDescentWords.accepts test 0 book149 10 16=true := Bool.and_eq_true_iff.mpr ⟨ok150,ok172⟩
private def book94 : TriplingDescentWords.Tree := .two book95 book149
private theorem ok94 : TriplingDescentWords.accepts test 0 book94 2 8=true := Bool.and_eq_true_iff.mpr ⟨ok95,ok149⟩
private def book197 : TriplingDescentWords.Tree := w30
private theorem ok197 : TriplingDescentWords.accepts test 0 book197 6 96=true := by decide +kernel
private def book199 : TriplingDescentWords.Tree := w30
private theorem ok199 : TriplingDescentWords.accepts test 0 book199 38 288=true := by decide +kernel
private def book201 : TriplingDescentWords.Tree := w30
private theorem ok201 : TriplingDescentWords.accepts test 0 book201 134 864=true := by decide +kernel
private def book202 : TriplingDescentWords.Tree := w30
private theorem ok202 : TriplingDescentWords.accepts test 0 book202 422 864=true := by decide +kernel
private def book204 : TriplingDescentWords.Tree := (.three w30 w30 (.three (.leaf []) w30 w30))
private theorem ok204 : TriplingDescentWords.accepts test 0 book204 710 2592=true := by decide +kernel
private def book205 : TriplingDescentWords.Tree := w30
private theorem ok205 : TriplingDescentWords.accepts test 0 book205 1574 2592=true := by decide +kernel
private def book206 : TriplingDescentWords.Tree := w30
private theorem ok206 : TriplingDescentWords.accepts test 0 book206 2438 2592=true := by decide +kernel
private def book203 : TriplingDescentWords.Tree := .three book204 book205 book206
private theorem ok203 : TriplingDescentWords.accepts test 0 book203 710 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok204,ok205⟩,ok206⟩
private def book200 : TriplingDescentWords.Tree := .three book201 book202 book203
private theorem ok200 : TriplingDescentWords.accepts test 0 book200 134 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok201,ok202⟩,ok203⟩
private def book207 : TriplingDescentWords.Tree := w30
private theorem ok207 : TriplingDescentWords.accepts test 0 book207 230 288=true := by decide +kernel
private def book198 : TriplingDescentWords.Tree := .three book199 book200 book207
private theorem ok198 : TriplingDescentWords.accepts test 0 book198 38 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok199,ok200⟩,ok207⟩
private def book211 : TriplingDescentWords.Tree := w30
private theorem ok211 : TriplingDescentWords.accepts test 0 book211 70 2592=true := by decide +kernel
private def book212 : TriplingDescentWords.Tree := (.three w25 w25 (.three w25 w30 w25))
private theorem ok212 : TriplingDescentWords.accepts test 0 book212 934 2592=true := by decide +kernel
private def book213 : TriplingDescentWords.Tree := w25
private theorem ok213 : TriplingDescentWords.accepts test 0 book213 1798 2592=true := by decide +kernel
private def book210 : TriplingDescentWords.Tree := .three book211 book212 book213
private theorem ok210 : TriplingDescentWords.accepts test 0 book210 70 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok211,ok212⟩,ok213⟩
private def book214 : TriplingDescentWords.Tree := w30
private theorem ok214 : TriplingDescentWords.accepts test 0 book214 358 864=true := by decide +kernel
private def book215 : TriplingDescentWords.Tree := w30
private theorem ok215 : TriplingDescentWords.accepts test 0 book215 646 864=true := by decide +kernel
private def book209 : TriplingDescentWords.Tree := .three book210 book214 book215
private theorem ok209 : TriplingDescentWords.accepts test 0 book209 70 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok210,ok214⟩,ok215⟩
private def book216 : TriplingDescentWords.Tree := w30
private theorem ok216 : TriplingDescentWords.accepts test 0 book216 166 288=true := by decide +kernel
private def book217 : TriplingDescentWords.Tree := w30
private theorem ok217 : TriplingDescentWords.accepts test 0 book217 262 288=true := by decide +kernel
private def book208 : TriplingDescentWords.Tree := .three book209 book216 book217
private theorem ok208 : TriplingDescentWords.accepts test 0 book208 70 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok209,ok216⟩,ok217⟩
private def book196 : TriplingDescentWords.Tree := .three book197 book198 book208
private theorem ok196 : TriplingDescentWords.accepts test 0 book196 6 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok197,ok198⟩,ok208⟩
private def book220 : TriplingDescentWords.Tree := w31
private theorem ok220 : TriplingDescentWords.accepts test 0 book220 22 288=true := by decide +kernel
private def book221 : TriplingDescentWords.Tree := w31
private theorem ok221 : TriplingDescentWords.accepts test 0 book221 118 288=true := by decide +kernel
private def book223 : TriplingDescentWords.Tree := w31
private theorem ok223 : TriplingDescentWords.accepts test 0 book223 214 864=true := by decide +kernel
private def book225 : TriplingDescentWords.Tree := w25
private theorem ok225 : TriplingDescentWords.accepts test 0 book225 502 2592=true := by decide +kernel
private def book226 : TriplingDescentWords.Tree := w31
private theorem ok226 : TriplingDescentWords.accepts test 0 book226 1366 2592=true := by decide +kernel
private def book227 : TriplingDescentWords.Tree := (.three (.three w31 w25 w25) w25 w25)
private theorem ok227 : TriplingDescentWords.accepts test 0 book227 2230 2592=true := by decide +kernel
private def book224 : TriplingDescentWords.Tree := .three book225 book226 book227
private theorem ok224 : TriplingDescentWords.accepts test 0 book224 502 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok225,ok226⟩,ok227⟩
private def book228 : TriplingDescentWords.Tree := w31
private theorem ok228 : TriplingDescentWords.accepts test 0 book228 790 864=true := by decide +kernel
private def book222 : TriplingDescentWords.Tree := .three book223 book224 book228
private theorem ok222 : TriplingDescentWords.accepts test 0 book222 214 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok223,ok224⟩,ok228⟩
private def book219 : TriplingDescentWords.Tree := .three book220 book221 book222
private theorem ok219 : TriplingDescentWords.accepts test 0 book219 22 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok220,ok221⟩,ok222⟩
private def book229 : TriplingDescentWords.Tree := w31
private theorem ok229 : TriplingDescentWords.accepts test 0 book229 54 96=true := by decide +kernel
private def book231 : TriplingDescentWords.Tree := w31
private theorem ok231 : TriplingDescentWords.accepts test 0 book231 86 288=true := by decide +kernel
private def book232 : TriplingDescentWords.Tree := w31
private theorem ok232 : TriplingDescentWords.accepts test 0 book232 182 288=true := by decide +kernel
private def book235 : TriplingDescentWords.Tree := w31
private theorem ok235 : TriplingDescentWords.accepts test 0 book235 278 2592=true := by decide +kernel
private def book236 : TriplingDescentWords.Tree := w31
private theorem ok236 : TriplingDescentWords.accepts test 0 book236 1142 2592=true := by decide +kernel
private def book237 : TriplingDescentWords.Tree := (.three (.three w31 w31 (.leaf [])) w31 w31)
private theorem ok237 : TriplingDescentWords.accepts test 0 book237 2006 2592=true := by decide +kernel
private def book234 : TriplingDescentWords.Tree := .three book235 book236 book237
private theorem ok234 : TriplingDescentWords.accepts test 0 book234 278 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok235,ok236⟩,ok237⟩
private def book238 : TriplingDescentWords.Tree := w31
private theorem ok238 : TriplingDescentWords.accepts test 0 book238 566 864=true := by decide +kernel
private def book239 : TriplingDescentWords.Tree := w31
private theorem ok239 : TriplingDescentWords.accepts test 0 book239 854 864=true := by decide +kernel
private def book233 : TriplingDescentWords.Tree := .three book234 book238 book239
private theorem ok233 : TriplingDescentWords.accepts test 0 book233 278 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok234,ok238⟩,ok239⟩
private def book230 : TriplingDescentWords.Tree := .three book231 book232 book233
private theorem ok230 : TriplingDescentWords.accepts test 0 book230 86 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok231,ok232⟩,ok233⟩
private def book218 : TriplingDescentWords.Tree := .three book219 book229 book230
private theorem ok218 : TriplingDescentWords.accepts test 0 book218 22 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok219,ok229⟩,ok230⟩
private def book195 : TriplingDescentWords.Tree := .two book196 book218
private theorem ok195 : TriplingDescentWords.accepts test 0 book195 6 16=true := Bool.and_eq_true_iff.mpr ⟨ok196,ok218⟩
private def book241 : TriplingDescentWords.Tree := w32
private theorem ok241 : TriplingDescentWords.accepts test 0 book241 14 32=true := by decide +kernel
private def book243 : TriplingDescentWords.Tree := w33
private theorem ok243 : TriplingDescentWords.accepts test 0 book243 30 96=true := by decide +kernel
private def book247 : TriplingDescentWords.Tree := (.three (.three (.leaf []) w33 w33) w33 w33)
private theorem ok247 : TriplingDescentWords.accepts test 0 book247 62 2592=true := by decide +kernel
private def book248 : TriplingDescentWords.Tree := w33
private theorem ok248 : TriplingDescentWords.accepts test 0 book248 926 2592=true := by decide +kernel
private def book249 : TriplingDescentWords.Tree := w33
private theorem ok249 : TriplingDescentWords.accepts test 0 book249 1790 2592=true := by decide +kernel
private def book246 : TriplingDescentWords.Tree := .three book247 book248 book249
private theorem ok246 : TriplingDescentWords.accepts test 0 book246 62 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok247,ok248⟩,ok249⟩
private def book250 : TriplingDescentWords.Tree := w33
private theorem ok250 : TriplingDescentWords.accepts test 0 book250 350 864=true := by decide +kernel
private def book251 : TriplingDescentWords.Tree := w33
private theorem ok251 : TriplingDescentWords.accepts test 0 book251 638 864=true := by decide +kernel
private def book245 : TriplingDescentWords.Tree := .three book246 book250 book251
private theorem ok245 : TriplingDescentWords.accepts test 0 book245 62 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok246,ok250⟩,ok251⟩
private def book252 : TriplingDescentWords.Tree := w33
private theorem ok252 : TriplingDescentWords.accepts test 0 book252 158 288=true := by decide +kernel
private def book253 : TriplingDescentWords.Tree := w33
private theorem ok253 : TriplingDescentWords.accepts test 0 book253 254 288=true := by decide +kernel
private def book244 : TriplingDescentWords.Tree := .three book245 book252 book253
private theorem ok244 : TriplingDescentWords.accepts test 0 book244 62 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok245,ok252⟩,ok253⟩
private def book255 : TriplingDescentWords.Tree := w33
private theorem ok255 : TriplingDescentWords.accepts test 0 book255 94 288=true := by decide +kernel
private def book256 : TriplingDescentWords.Tree := w33
private theorem ok256 : TriplingDescentWords.accepts test 0 book256 190 288=true := by decide +kernel
private def book259 : TriplingDescentWords.Tree := (.three (.three w25 w33 w25) w25 w25)
private theorem ok259 : TriplingDescentWords.accepts test 0 book259 286 2592=true := by decide +kernel
private def book260 : TriplingDescentWords.Tree := w25
private theorem ok260 : TriplingDescentWords.accepts test 0 book260 1150 2592=true := by decide +kernel
private def book261 : TriplingDescentWords.Tree := w33
private theorem ok261 : TriplingDescentWords.accepts test 0 book261 2014 2592=true := by decide +kernel
private def book258 : TriplingDescentWords.Tree := .three book259 book260 book261
private theorem ok258 : TriplingDescentWords.accepts test 0 book258 286 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok259,ok260⟩,ok261⟩
private def book262 : TriplingDescentWords.Tree := w33
private theorem ok262 : TriplingDescentWords.accepts test 0 book262 574 864=true := by decide +kernel
private def book263 : TriplingDescentWords.Tree := w33
private theorem ok263 : TriplingDescentWords.accepts test 0 book263 862 864=true := by decide +kernel
private def book257 : TriplingDescentWords.Tree := .three book258 book262 book263
private theorem ok257 : TriplingDescentWords.accepts test 0 book257 286 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok258,ok262⟩,ok263⟩
private def book254 : TriplingDescentWords.Tree := .three book255 book256 book257
private theorem ok254 : TriplingDescentWords.accepts test 0 book254 94 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok255,ok256⟩,ok257⟩
private def book242 : TriplingDescentWords.Tree := .three book243 book244 book254
private theorem ok242 : TriplingDescentWords.accepts test 0 book242 30 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok243,ok244⟩,ok254⟩
private def book240 : TriplingDescentWords.Tree := .two book241 book242
private theorem ok240 : TriplingDescentWords.accepts test 0 book240 14 16=true := Bool.and_eq_true_iff.mpr ⟨ok241,ok242⟩
private def book194 : TriplingDescentWords.Tree := .two book195 book240
private theorem ok194 : TriplingDescentWords.accepts test 0 book194 6 8=true := Bool.and_eq_true_iff.mpr ⟨ok195,ok240⟩
private def book93 : TriplingDescentWords.Tree := .two book94 book194
private theorem ok93 : TriplingDescentWords.accepts test 0 book93 2 4=true := Bool.and_eq_true_iff.mpr ⟨ok94,ok194⟩
private def book1 : TriplingDescentWords.Tree := .two book2 book93
private theorem ok1 : TriplingDescentWords.accepts test 0 book1 0 2=true := Bool.and_eq_true_iff.mpr ⟨ok2,ok93⟩
private def book269 : TriplingDescentWords.Tree := w34
private theorem ok269 : TriplingDescentWords.accepts test 0 book269 1 96=true := by decide +kernel
private def book271 : TriplingDescentWords.Tree := w34
private theorem ok271 : TriplingDescentWords.accepts test 0 book271 33 288=true := by decide +kernel
private def book273 : TriplingDescentWords.Tree := w34
private theorem ok273 : TriplingDescentWords.accepts test 0 book273 129 864=true := by decide +kernel
private def book277 : TriplingDescentWords.Tree := w34
private theorem ok277 : TriplingDescentWords.accepts test 0 book277 417 23328=true := by decide +kernel
private def book278 : TriplingDescentWords.Tree := w34
private theorem ok278 : TriplingDescentWords.accepts test 0 book278 8193 23328=true := by decide +kernel
private def book280 : TriplingDescentWords.Tree := w34
private theorem ok280 : TriplingDescentWords.accepts test 0 book280 15969 69984=true := by decide +kernel
private def book282 : TriplingDescentWords.Tree := w34
private theorem ok282 : TriplingDescentWords.accepts test 0 book282 39297 209952=true := by decide +kernel
private def book283 : TriplingDescentWords.Tree := (.three w34 (.three (.leaf [1]) w34 w34) w34)
private theorem ok283 : TriplingDescentWords.accepts test 0 book283 109281 209952=true := by decide +kernel
private def book284 : TriplingDescentWords.Tree := w34
private theorem ok284 : TriplingDescentWords.accepts test 0 book284 179265 209952=true := by decide +kernel
private def book281 : TriplingDescentWords.Tree := .three book282 book283 book284
private theorem ok281 : TriplingDescentWords.accepts test 0 book281 39297 69984=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok282,ok283⟩,ok284⟩
private def book285 : TriplingDescentWords.Tree := w34
private theorem ok285 : TriplingDescentWords.accepts test 0 book285 62625 69984=true := by decide +kernel
private def book279 : TriplingDescentWords.Tree := .three book280 book281 book285
private theorem ok279 : TriplingDescentWords.accepts test 0 book279 15969 23328=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok280,ok281⟩,ok285⟩
private def book276 : TriplingDescentWords.Tree := .three book277 book278 book279
private theorem ok276 : TriplingDescentWords.accepts test 0 book276 417 7776=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok277,ok278⟩,ok279⟩
private def book286 : TriplingDescentWords.Tree := w34
private theorem ok286 : TriplingDescentWords.accepts test 0 book286 3009 7776=true := by decide +kernel
private def book287 : TriplingDescentWords.Tree := w34
private theorem ok287 : TriplingDescentWords.accepts test 0 book287 5601 7776=true := by decide +kernel
private def book275 : TriplingDescentWords.Tree := .three book276 book286 book287
private theorem ok275 : TriplingDescentWords.accepts test 0 book275 417 2592=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok276,ok286⟩,ok287⟩
private def book288 : TriplingDescentWords.Tree := w34
private theorem ok288 : TriplingDescentWords.accepts test 0 book288 1281 2592=true := by decide +kernel
private def book289 : TriplingDescentWords.Tree := w34
private theorem ok289 : TriplingDescentWords.accepts test 0 book289 2145 2592=true := by decide +kernel
private def book274 : TriplingDescentWords.Tree := .three book275 book288 book289
private theorem ok274 : TriplingDescentWords.accepts test 0 book274 417 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok275,ok288⟩,ok289⟩
private def book290 : TriplingDescentWords.Tree := w34
private theorem ok290 : TriplingDescentWords.accepts test 0 book290 705 864=true := by decide +kernel
private def book272 : TriplingDescentWords.Tree := .three book273 book274 book290
private theorem ok272 : TriplingDescentWords.accepts test 0 book272 129 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok273,ok274⟩,ok290⟩
private def book291 : TriplingDescentWords.Tree := (.three (.three w34 w34 w35) w34 w34)
private theorem ok291 : TriplingDescentWords.accepts test 0 book291 225 288=true := by decide +kernel
private def book270 : TriplingDescentWords.Tree := .three book271 book272 book291
private theorem ok270 : TriplingDescentWords.accepts test 0 book270 33 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok271,ok272⟩,ok291⟩
private def book296 : TriplingDescentWords.Tree := w34
private theorem ok296 : TriplingDescentWords.accepts test 0 book296 65 7776=true := by decide +kernel
private def book297 : TriplingDescentWords.Tree := w34
private theorem ok297 : TriplingDescentWords.accepts test 0 book297 2657 7776=true := by decide +kernel
private def book298 : TriplingDescentWords.Tree := (.three (.three w36 w34 w34) w34 w34)
private theorem ok298 : TriplingDescentWords.accepts test 0 book298 5249 7776=true := by decide +kernel
private def book295 : TriplingDescentWords.Tree := .three book296 book297 book298
private theorem ok295 : TriplingDescentWords.accepts test 0 book295 65 2592=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok296,ok297⟩,ok298⟩
private def book299 : TriplingDescentWords.Tree := w34
private theorem ok299 : TriplingDescentWords.accepts test 0 book299 929 2592=true := by decide +kernel
private def book300 : TriplingDescentWords.Tree := w34
private theorem ok300 : TriplingDescentWords.accepts test 0 book300 1793 2592=true := by decide +kernel
private def book294 : TriplingDescentWords.Tree := .three book295 book299 book300
private theorem ok294 : TriplingDescentWords.accepts test 0 book294 65 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok295,ok299⟩,ok300⟩
private def book301 : TriplingDescentWords.Tree := w34
private theorem ok301 : TriplingDescentWords.accepts test 0 book301 353 864=true := by decide +kernel
private def book302 : TriplingDescentWords.Tree := w34
private theorem ok302 : TriplingDescentWords.accepts test 0 book302 641 864=true := by decide +kernel
private def book293 : TriplingDescentWords.Tree := .three book294 book301 book302
private theorem ok293 : TriplingDescentWords.accepts test 0 book293 65 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok294,ok301⟩,ok302⟩
private def book303 : TriplingDescentWords.Tree := w34
private theorem ok303 : TriplingDescentWords.accepts test 0 book303 161 288=true := by decide +kernel
private def book304 : TriplingDescentWords.Tree := w34
private theorem ok304 : TriplingDescentWords.accepts test 0 book304 257 288=true := by decide +kernel
private def book292 : TriplingDescentWords.Tree := .three book293 book303 book304
private theorem ok292 : TriplingDescentWords.accepts test 0 book292 65 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok293,ok303⟩,ok304⟩
private def book268 : TriplingDescentWords.Tree := .three book269 book270 book292
private theorem ok268 : TriplingDescentWords.accepts test 0 book268 1 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok269,ok270⟩,ok292⟩
private def book305 : TriplingDescentWords.Tree := w37
private theorem ok305 : TriplingDescentWords.accepts test 0 book305 17 32=true := by decide +kernel
private def book267 : TriplingDescentWords.Tree := .two book268 book305
private theorem ok267 : TriplingDescentWords.accepts test 0 book267 1 16=true := Bool.and_eq_true_iff.mpr ⟨ok268,ok305⟩
private def book306 : TriplingDescentWords.Tree := w38
private theorem ok306 : TriplingDescentWords.accepts test 0 book306 9 16=true := by decide +kernel
private def book266 : TriplingDescentWords.Tree := .two book267 book306
private theorem ok266 : TriplingDescentWords.accepts test 0 book266 1 8=true := Bool.and_eq_true_iff.mpr ⟨ok267,ok306⟩
private def book311 : TriplingDescentWords.Tree := w39
private theorem ok311 : TriplingDescentWords.accepts test 0 book311 5 288=true := by decide +kernel
private def book312 : TriplingDescentWords.Tree := w39
private theorem ok312 : TriplingDescentWords.accepts test 0 book312 101 288=true := by decide +kernel
private def book315 : TriplingDescentWords.Tree := w39
private theorem ok315 : TriplingDescentWords.accepts test 0 book315 197 2592=true := by decide +kernel
private def book316 : TriplingDescentWords.Tree := w39
private theorem ok316 : TriplingDescentWords.accepts test 0 book316 1061 2592=true := by decide +kernel
private def book318 : TriplingDescentWords.Tree := w39
private theorem ok318 : TriplingDescentWords.accepts test 0 book318 1925 7776=true := by decide +kernel
private def book319 : TriplingDescentWords.Tree := w39
private theorem ok319 : TriplingDescentWords.accepts test 0 book319 4517 7776=true := by decide +kernel
private def book320 : TriplingDescentWords.Tree := (.three w40 w39 (.three w40 w39 w40))
private theorem ok320 : TriplingDescentWords.accepts test 0 book320 7109 7776=true := by decide +kernel
private def book317 : TriplingDescentWords.Tree := .three book318 book319 book320
private theorem ok317 : TriplingDescentWords.accepts test 0 book317 1925 2592=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok318,ok319⟩,ok320⟩
private def book314 : TriplingDescentWords.Tree := .three book315 book316 book317
private theorem ok314 : TriplingDescentWords.accepts test 0 book314 197 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok315,ok316⟩,ok317⟩
private def book321 : TriplingDescentWords.Tree := w39
private theorem ok321 : TriplingDescentWords.accepts test 0 book321 485 864=true := by decide +kernel
private def book322 : TriplingDescentWords.Tree := w39
private theorem ok322 : TriplingDescentWords.accepts test 0 book322 773 864=true := by decide +kernel
private def book313 : TriplingDescentWords.Tree := .three book314 book321 book322
private theorem ok313 : TriplingDescentWords.accepts test 0 book313 197 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok314,ok321⟩,ok322⟩
private def book310 : TriplingDescentWords.Tree := .three book311 book312 book313
private theorem ok310 : TriplingDescentWords.accepts test 0 book310 5 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok311,ok312⟩,ok313⟩
private def book324 : TriplingDescentWords.Tree := w39
private theorem ok324 : TriplingDescentWords.accepts test 0 book324 37 288=true := by decide +kernel
private def book326 : TriplingDescentWords.Tree := w39
private theorem ok326 : TriplingDescentWords.accepts test 0 book326 133 864=true := by decide +kernel
private def book328 : TriplingDescentWords.Tree := w25
private theorem ok328 : TriplingDescentWords.accepts test 0 book328 421 2592=true := by decide +kernel
private def book329 : TriplingDescentWords.Tree := w39
private theorem ok329 : TriplingDescentWords.accepts test 0 book329 1285 2592=true := by decide +kernel
private def book330 : TriplingDescentWords.Tree := (.three w25 w25 (.three w39 w25 w25))
private theorem ok330 : TriplingDescentWords.accepts test 0 book330 2149 2592=true := by decide +kernel
private def book327 : TriplingDescentWords.Tree := .three book328 book329 book330
private theorem ok327 : TriplingDescentWords.accepts test 0 book327 421 864=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok328,ok329⟩,ok330⟩
private def book331 : TriplingDescentWords.Tree := w39
private theorem ok331 : TriplingDescentWords.accepts test 0 book331 709 864=true := by decide +kernel
private def book325 : TriplingDescentWords.Tree := .three book326 book327 book331
private theorem ok325 : TriplingDescentWords.accepts test 0 book325 133 288=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok326,ok327⟩,ok331⟩
private def book332 : TriplingDescentWords.Tree := w39
private theorem ok332 : TriplingDescentWords.accepts test 0 book332 229 288=true := by decide +kernel
private def book323 : TriplingDescentWords.Tree := .three book324 book325 book332
private theorem ok323 : TriplingDescentWords.accepts test 0 book323 37 96=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok324,ok325⟩,ok332⟩
private def book333 : TriplingDescentWords.Tree := w39
private theorem ok333 : TriplingDescentWords.accepts test 0 book333 69 96=true := by decide +kernel
private def book309 : TriplingDescentWords.Tree := .three book310 book323 book333
private theorem ok309 : TriplingDescentWords.accepts test 0 book309 5 32=true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok310,ok323⟩,ok333⟩
private def book334 : TriplingDescentWords.Tree := w41
private theorem ok334 : TriplingDescentWords.accepts test 0 book334 21 32=true := by decide +kernel
private def book308 : TriplingDescentWords.Tree := .two book309 book334
private theorem ok308 : TriplingDescentWords.accepts test 0 book308 5 16=true := Bool.and_eq_true_iff.mpr ⟨ok309,ok334⟩
private def book335 : TriplingDescentWords.Tree := (.two (.two (.two w42 w43) (.two w43 w43)) w44)
private theorem ok335 : TriplingDescentWords.accepts test 0 book335 13 16=true := by decide +kernel
private def book307 : TriplingDescentWords.Tree := .two book308 book335
private theorem ok307 : TriplingDescentWords.accepts test 0 book307 5 8=true := Bool.and_eq_true_iff.mpr ⟨ok308,ok335⟩
private def book265 : TriplingDescentWords.Tree := .two book266 book307
private theorem ok265 : TriplingDescentWords.accepts test 0 book265 1 4=true := Bool.and_eq_true_iff.mpr ⟨ok266,ok307⟩
private def book336 : TriplingDescentWords.Tree := (.two (.two w45 w45) (.two w46 w45))
private theorem ok336 : TriplingDescentWords.accepts test 0 book336 3 4=true := by decide +kernel
private def book264 : TriplingDescentWords.Tree := .two book265 book336
private theorem ok264 : TriplingDescentWords.accepts test 0 book264 1 2=true := Bool.and_eq_true_iff.mpr ⟨ok265,ok336⟩
private def book0 : TriplingDescentWords.Tree := .two book1 book264
private theorem ok0 : TriplingDescentWords.accepts test 0 book0 0 1=true := Bool.and_eq_true_iff.mpr ⟨ok1,ok264⟩

/-- A parent affording this progression funds the upper cofactor with its own induction hypothesis. -/
theorem receiver {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {parent : ℕ} (k : ℕ)
    (room : 5986+9216*k≤rank base parent)
    (below : TriplingAgreementBelowWith (rank base) P parent) : P (947+1458*k)↔P 1 := by
  obtain ⟨a,s,j,p,rep,ok⟩:=TriplingDescentWords.covers_tree book0 0 1 k ok0
  simp only [one_mul,zero_add] at rep
  have val : value (wallet a s) j=5986+9216*k := by rw [rep];dsimp [value,wallet];ring
  have fval (grade : ℕ) (pos : 0<grade) : value (form grade a s) j=grade*(316+486*k)-1 := by
    have lower := Nat.mul_pos pos (show 0<316+486*a by omega)
    rw [rep];dsimp only [value,form]
    simp only [Nat.mul_add,Nat.mul_assoc] at *
    omega
  have pay := fun n pos cost => initial_interval (P:=P) (V:=rank base) hp (prices hb) below (n:=n) pos cost
  have wallet' : value (wallet a s) j≤rank base parent := val ▸ room
  have get (grade : ℕ) (pos : 0<grade) (w : List ℕ)
      (pass : accepts rule (interval w) (wallet a s) (form grade a s) (1,0)=true) :
      P (grade*(316+486*k)-1)↔P 1 := by
    have h:=sound hp (prices hb) below pay _ _ _ _ j wallet' pass
    rw [fval grade pos] at h
    simpa only [value,zero_mul,Nat.add_zero] using h
  have vform : 3*(316+486*k)-1=947+1458*k := by omega
  rw [←vform]
  cases p with
  | nil =>
    obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp ok
    rcases TriplingLowerFirstHeightOneSandwich.neighbors hp (show 0<316+486*k by omega) with lo|hi
    · exact lo.symm.trans (by simpa only [one_mul] using get 1 (by decide) low l)
    · exact hi.symm.trans (get 9 (by decide) high r)
  | cons c w =>
    cases c with
    | zero => exact get 3 (by decide) w ok
    | succ c =>
      have hit:=sound hp (prices hb) below pay target (wallet a s) (105+162*a,162*s) (form 3 a s) j wallet' ok
      have aval : value (105+162*a,162*s) j=105+162*k := by rw [rep];dsimp only [value];ring
      rw [aval,fval 3 (by decide)] at hit
      exact hit.symm.trans (pay _ (by omega) ((show 38*(105+162*k)<5986+9216*k by omega).trans_le room))

/-- Both physical cofactors are funded at the original parent. -/
theorem cofactors {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (2*u)%9=1) (shape : 81*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (2*u)) : (P u↔P 1) ∧ (P v↔P 1) := by
  let k:=u/4608
  have uk : u=2993+4608*k := coordinatesA adm (Nat.odd_iff.mp odd) shape
  have vk : v=947+1458*k := by clear * -uk shape;omega
  have low:=TriplingClockEightPairReduction.middle_labels (D:=4) hp (Or.inl rfl) shape
    (show 3*(316+486*k)=v+1 by omega)
  have foot := (extendedTriplingWeight_ge (2*u)).trans ((hb.1 _).trans (bounds hb _).1)
  have funded : P (316+486*k)↔P 1 := by
    have fq := (TriplingClockEightFundedBase.sites (d:=1) (D:=4) hp hb odd adm (.inr rfl) (.inl rfl) shape below).2.1
    simpa only [show (v+1)/3=316+486*k by omega] using fq
  exact ⟨low.trans funded, by rw [vk];exact receiver hp hb k ((show 5986+9216*k=2*u by omega) ▸ foot) below⟩

/-- The full parent comparison in the depth-one, fourth-exponent profile of clock eight. -/
theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {u v : ℕ}
    (odd : Odd v) (adm : (2*u)%9=1) (shape : 81*u=1+256*v)
    (below : TriplingAgreementBelowWith (rank base) P (2*u)) : P (2*u)↔P (9*(2*u)-1) := by
  obtain ⟨pu,pv⟩:=cofactors hp hb odd adm shape below
  have up:=triplingUpperHalving_upperLabel hp (h:=1) (d:=4) (v:=v)
    (show 0<u by omega) (by decide : 2≤8) (Or.inr rfl) shape
  have lo:=labels hp (shortcutFork_halvings 1 u)
  exact lo.trans (pu.trans (pv.symm.trans up.symm))

#print axioms receiver
#print axioms cofactors
#print axioms agreement
end CollatzConjecture.TriplingClockEightDepthOneFourth
