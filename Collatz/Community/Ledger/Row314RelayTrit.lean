import Collatz.Community.Ledger.Row314RelayLimit
import Collatz.Community.Ledger.Row314RelayAway

/-!
Finite derivations of equations of invariant labels on affine forms.
The initial rule compares x and 1+19683x on x=1 mod 3.
A forward derivation of the row 532 equation follows in 415 steps.
-/
namespace CollatzConjecture.Row314RelayTrit
open Row314CriticalTransfer (Inv Active Valid)
open Row314RelayLimit (All Need Prior Remaining Cover)
open Row314RelayAway (Single Off Pivot)
open ThreeLowPairRank (Q)
open Row314RelayInterval (contact)
open ThreeHeightSixGateCertificates (Form value upper)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 72000
set_option maxHeartbeats 136000000

structure Cell where
  a : ℕ
  m : ℕ

def atN (x : Cell) (t : ℕ) := x.a+x.m*t

def move (x : Cell) (j : ℕ) : Cell :=
  if j<2 then
    let a := x.a+x.m*j
    if a%2=0 then ⟨a/2,x.m⟩ else ⟨(3*a+1)/2,3*x.m⟩
  else ⟨x.a+x.m*(j-2),x.m*3⟩

theorem bit (x : Cell) (j t : ℕ) (small : j<2) :
    atN (move x j) t = shortcutStep (atN x (2*t+j)) := by
  have e : atN x (2*t+j) = (x.a+x.m*j)+2*(x.m*t) := by unfold atN;ring
  rw [e]
  by_cases v : (x.a+x.m*j)%2=0
  · have p : Even (x.a+x.m*j+2*(x.m*t)) := by rw [Nat.even_iff];omega
    simp only [atN,move,if_pos small,if_pos v,shortcutStep,if_pos p]
    omega
  have p : ¬Even (x.a+x.m*j+2*(x.m*t)) := by rw [Nat.even_iff];omega
  simp only [atN,move,if_pos small,if_neg v,shortcutStep,if_neg p,Nat.mul_assoc]
  omega

theorem trit (x : Cell) (j t : ℕ) (lo : 2≤j) :
    atN (move x j) t = atN x (3*t+(j-2)) := by
  simp only [atN,move,if_neg (not_lt_of_ge lo)]
  ring

def MatchAt (P : ℕ → Prop) (x y : Cell) :=
  ∀ t, P (atN x t) ↔ P (atN y t)
def Rule (a b x y : Cell) :=
  ∀ P : ℕ → Prop, Inv P → MatchAt P a b → MatchAt P x y

theorem initial (a b : Cell) : Rule a b a b := fun _ _ p => p

theorem flip (a b x y : Cell) (u : Rule a b x y) : Rule a b y x :=
  fun P i h t => (u P i h t).symm

theorem link (a b x y z : Cell) (u : Rule a b x y) (v : Rule a b y z) :
    Rule a b x z :=
  fun P i h t => (u P i h t).trans (v P i h t)

theorem derive (a b x y : Cell) (j : ℕ) (u : Rule a b x y) :
    Rule a b (move x j) (move y j) := by
  intro P i h t
  by_cases k : j<2
  · rw [bit x j t k,bit y j t k]
    exact (i _).symm.trans ((u P i h _).trans (i _))
  rw [trit x j t (by omega),trit y j t (by omega)]
  exact u P i h _

theorem join3 (a b x y : Cell)
    (u : Rule a b (move x 2) (move y 2))
    (v : Rule a b (move x 3) (move y 3))
    (w : Rule a b (move x 4) (move y 4)) : Rule a b x y := by
  intro P i h t
  have part (j : ℕ) (lo : 2≤j) (e : t=3*(t/3)+(j-2))
      (p : Rule a b (move x j) (move y j)) : P (atN x t) ↔ P (atN y t) := by
    have m:=p P i h (t/3)
    rw [trit _ _ _ lo,trit _ _ _ lo,←e] at m
    exact m
  rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with r|r|r
  · exact part 2 (by decide) (by omega) u
  · exact part 3 (by decide) (by omega) v
  exact part 4 (by decide) (by omega) w


abbrev D := Rule ⟨1,3⟩ ⟨19684,59049⟩
variable {x y z : Cell}

theorem rev : D x y → D y x := flip _ _ _ _
theorem cat : D x y → D y z → D x z := link _ _ _ _ _
theorem step (j : ℕ) : D x y → D (move x j) (move y j) := derive _ _ _ _ j

theorem generated : D ⟨25,27⟩ ⟨2020,2187⟩ := by
  have p0 : D ⟨1,3⟩ ⟨19684,59049⟩ := initial _ _
  have p1 : D ⟨2,9⟩ ⟨9842,59049⟩ := step 0 p0
  have p2 : D ⟨2,3⟩ ⟨118100,177147⟩ := step 1 p0
  have p3 : D ⟨1,9⟩ ⟨4921,59049⟩ := step 0 p1
  have p4 : D ⟨17,27⟩ ⟨103337,177147⟩ := step 1 p1
  have p5 : D ⟨1,3⟩ ⟨59050,177147⟩ := step 0 p2
  have p6 : D ⟨2,27⟩ ⟨7382,177147⟩ := step 0 p3
  have p7 : D ⟨5,9⟩ ⟨31985,59049⟩ := step 1 p3
  have p8 : D ⟨22,27⟩ ⟨140242,177147⟩ := step 1 p4
  have p9 : D ⟨2,9⟩ ⟨29525,177147⟩ := step 0 p5
  have p10 : D ⟨1,27⟩ ⟨3691,177147⟩ := step 0 p6
  have p11 : D ⟨8,27⟩ ⟨47978,177147⟩ := step 0 p7
  have p12 : D ⟨7,9⟩ ⟨45517,59049⟩ := step 1 p7
  have p13 : D ⟨11,27⟩ ⟨70121,177147⟩ := step 0 p8
  have p14 : D ⟨1,9⟩ ⟨44288,531441⟩ := step 0 p9
  have p15 : D ⟨17,27⟩ ⟨103336,177147⟩ := step 1 p9
  have p16 : D ⟨2,81⟩ ⟨5537,531441⟩ := step 0 p10
  have p17 : D ⟨14,27⟩ ⟨90419,177147⟩ := step 1 p10
  have p18 : D ⟨4,27⟩ ⟨23989,177147⟩ := step 0 p11
  have p19 : D ⟨11,27⟩ ⟨68276,177147⟩ := step 0 p12
  have p20 : D ⟨8,9⟩ ⟨52283,59049⟩ := step 1 p12
  have p21 : D ⟨16,27⟩ ⟨104566,177147⟩ := step 3 p12
  have p22 : D ⟨19,27⟩ ⟨123634,177147⟩ := step 1 p13
  have p23 : D ⟨2,27⟩ ⟨22144,531441⟩ := step 0 p14
  have p24 : D ⟨5,9⟩ ⟨863594,1594323⟩ := step 1 p14
  have p25 : D ⟨26,81⟩ ⟨51668,177147⟩ := step 0 p15
  have p26 : D ⟨22,27⟩ ⟨420725,531441⟩ := step 1 p15
  have p27 : D ⟨125,243⟩ ⟨268489,531441⟩ := step 1 p16
  have p28 : D ⟨62,81⟩ ⟨133783,177147⟩ := step 1 p17
  have p29 : D ⟨2,27⟩ ⟨35984,531441⟩ := step 0 p18
  have p30 : D ⟨17,81⟩ ⟨34138,177147⟩ := step 0 p19
  have p31 : D ⟨4,9⟩ ⟨78425,177147⟩ := step 0 p20
  have p32 : D ⟨26,27⟩ ⟨55666,59049⟩ := step 1 p20
  have p33 : D ⟨8,27⟩ ⟨52283,177147⟩ := step 2 p20
  have p34 : D ⟨43,81⟩ ⟨281713,531441⟩ := step 3 p21
  have p35 : D ⟨29,81⟩ ⟨61817,177147⟩ := step 0 p22
  have p36 : D ⟨1,27⟩ ⟨11072,531441⟩ := step 0 p23
  have p37 : D ⟨13,81⟩ ⟨25834,177147⟩ := step 0 p25
  have p38 : D ⟨74,81⟩ ⟨476083,531441⟩ := step 1 p26
  have p39 : D ⟨184,243⟩ ⟨399965,531441⟩ := step 1 p27
  have p40 : D ⟨31,81⟩ ⟨200675,531441⟩ := step 0 p28
  have p41 : D ⟨1,27⟩ ⟨17992,531441⟩ := step 0 p29
  have p42 : D ⟨26,243⟩ ⟨17069,177147⟩ := step 0 p30
  have p43 : D ⟨2,9⟩ ⟨117638,531441⟩ := step 0 p31
  have p44 : D ⟨20,27⟩ ⟨127786,177147⟩ := step 1 p31
  have p45 : D ⟨13,27⟩ ⟨27833,59049⟩ := step 0 p32
  have p46 : D ⟨53,81⟩ ⟨114715,177147⟩ := step 3 p32
  have p47 : D ⟨62,81⟩ ⟨406577,531441⟩ := step 4 p33
  have p48 : D ⟨43,243⟩ ⟨281713,1594323⟩ := step 2 p34
  have p49 : D ⟨55,81⟩ ⟨119482,177147⟩ := step 1 p35
  have p50 : D ⟨2,81⟩ ⟨5536,531441⟩ := step 0 p36
  have p51 : D ⟨20,243⟩ ⟨12917,177147⟩ := step 0 p37
  have p52 : D ⟨233,243⟩ ⟨503762,531441⟩ := step 1 p38
  have p53 : D ⟨641,729⟩ ⟨465703,531441⟩ := step 1 p39
  have p54 : D ⟨56,81⟩ ⟨366058,531441⟩ := step 1 p40
  have p55 : D ⟨2,81⟩ ⟨8996,531441⟩ := step 0 p41
  have p56 : D ⟨13,243⟩ ⟨25604,531441⟩ := step 0 p42
  have p57 : D ⟨1,9⟩ ⟨58819,531441⟩ := step 0 p43
  have p58 : D ⟨11,27⟩ ⟨649079,1594323⟩ := step 3 p43
  have p59 : D ⟨10,27⟩ ⟨63893,177147⟩ := step 0 p44
  have p60 : D ⟨20,81⟩ ⟨41750,177147⟩ := step 0 p45
  have p61 : D ⟨20,27⟩ ⟨43441,59049⟩ := step 1 p45
  have p62 : D ⟨67,81⟩ ⟨145931,177147⟩ := step 4 p45
  have p63 : D ⟨215,243⟩ ⟨469009,531441⟩ := step 4 p46
  have p64 : D ⟨143,243⟩ ⟨938018,1594323⟩ := step 3 p47
  have p65 : D ⟨83,243⟩ ⟨59741,177147⟩ := step 0 p49
  have p66 : D ⟨1,81⟩ ⟨2768,531441⟩ := step 0 p50
  have p67 : D ⟨395,729⟩ ⟨95032,177147⟩ := step 1 p51
  have p68 : D ⟨350,729⟩ ⟨251881,531441⟩ := step 0 p52
  have p69 : D ⟨685,729⟩ ⟨498572,531441⟩ := step 1 p53
  have p70 : D ⟨28,81⟩ ⟨183029,531441⟩ := step 0 p54
  have p71 : D ⟨1,81⟩ ⟨4498,531441⟩ := step 0 p55
  have p72 : D ⟨20,729⟩ ⟨12802,531441⟩ := step 0 p56
  have p73 : D ⟨19,27⟩ ⟨1121701,1594323⟩ := step 4 p57
  have p74 : D ⟨56,81⟩ ⟨120520,177147⟩ := step 1 p59
  have p75 : D ⟨10,81⟩ ⟨20875,177147⟩ := step 0 p60
  have p76 : D ⟨152,243⟩ ⟨328346,531441⟩ := step 1 p60
  have p77 : D ⟨10,27⟩ ⟨65162,177147⟩ := step 0 p61
  have p78 : D ⟨71,81⟩ ⟨51245,59049⟩ := step 1 p61
  have p79 : D ⟨229,243⟩ ⟨500225,531441⟩ := step 4 p62
  have p80 : D ⟨215,729⟩ ⟨469009,1594323⟩ := step 2 p63
  have p81 : D ⟨163,243⟩ ⟨118444,177147⟩ := step 1 p65
  have p82 : D ⟨2,243⟩ ⟨1384,531441⟩ := step 0 p66
  have p83 : D ⟨562,729⟩ ⟨408269,531441⟩ := step 1 p67
  have p84 : D ⟨1619,2187⟩ ⟨391661,531441⟩ := step 1 p68
  have p85 : D ⟨1028,2187⟩ ⟨249286,531441⟩ := step 0 p69
  have p86 : D ⟨164,243⟩ ⟨357235,531441⟩ := step 1 p70
  have p87 : D ⟨2,243⟩ ⟨2249,531441⟩ := step 0 p71
  have p88 : D ⟨10,729⟩ ⟨6401,531441⟩ := step 0 p72
  have p89 : D ⟨28,81⟩ ⟨60260,177147⟩ := step 0 p74
  have p90 : D ⟨5,81⟩ ⟨31313,531441⟩ := step 0 p75
  have p91 : D ⟨137,243⟩ ⟨99011,177147⟩ := step 1 p75
  have p92 : D ⟨76,243⟩ ⟨164173,531441⟩ := step 0 p76
  have p93 : D ⟨5,27⟩ ⟨32581,177147⟩ := step 0 p77
  have p94 : D ⟨76,81⟩ ⟨55147,59049⟩ := step 1 p78
  have p95 : D ⟨472,729⟩ ⟨1031666,1594323⟩ := step 3 p79
  have p96 : D ⟨245,729⟩ ⟨59222,177147⟩ := step 0 p81
  have p97 : D ⟨1,243⟩ ⟨692,531441⟩ := step 0 p82
  have p98 : D ⟨1937,2187⟩ ⟨469855,531441⟩ := step 1 p83
  have p99 : D ⟨1903,2187⟩ ⟨461551,531441⟩ := step 1 p84
  have p100 : D ⟨514,2187⟩ ⟨124643,531441⟩ := step 0 p85
  have p101 : D ⟨82,243⟩ ⟨535853,1594323⟩ := step 0 p86
  have p102 : D ⟨368,729⟩ ⟨266845,531441⟩ := step 1 p87
  have p103 : D ⟨5,729⟩ ⟨9602,1594323⟩ := step 0 p88
  have p104 : D ⟨14,81⟩ ⟨30130,177147⟩ := step 0 p89
  have p105 : D ⟨43,81⟩ ⟨281377,531441⟩ := step 1 p90
  have p106 : D ⟨190,243⟩ ⟨138079,177147⟩ := step 1 p91
  have p107 : D ⟨479,729⟩ ⟨347807,531441⟩ := step 1 p92
  have p108 : D ⟨8,81⟩ ⟨48872,531441⟩ := step 0 p93
  have p109 : D ⟨38,81⟩ ⟨82721,177147⟩ := step 0 p94
  have p110 : D ⟨236,243⟩ ⟨57098,59049⟩ := step 1 p94
  have p111 : D ⟨368,2187⟩ ⟨29611,177147⟩ := step 0 p96
  have p112 : D ⟨2,729⟩ ⟨346,531441⟩ := step 0 p97
  have p113 : D ⟨2062,2187⟩ ⟨500648,531441⟩ := step 1 p98
  have p114 : D ⟨2045,2187⟩ ⟨496496,531441⟩ := step 1 p99
  have p115 : D ⟨4052,6561⟩ ⟨328042,531441⟩ := step 1 p100
  have p116 : D ⟨488,729⟩ ⟨1065088,1594323⟩ := step 1 p101
  have p117 : D ⟨1646,2187⟩ ⟨399143,531441⟩ := step 1 p102
  have p118 : D ⟨7,81⟩ ⟨15065,177147⟩ := step 0 p104
  have p119 : D ⟨62,81⟩ ⟨406409,531441⟩ := step 1 p105
  have p120 : D ⟨650,729⟩ ⟨157613,177147⟩ := step 1 p106
  have p121 : D ⟨604,729⟩ ⟨439624,531441⟩ := step 1 p107
  have p122 : D ⟨4,81⟩ ⟨24436,531441⟩ := step 0 p108
  have p123 : D ⟨19,81⟩ ⟨124082,531441⟩ := step 0 p109
  have p124 : D ⟨118,243⟩ ⟨28549,59049⟩ := step 0 p110
  have p125 : D ⟨184,2187⟩ ⟨44417,531441⟩ := step 0 p111
  have p126 : D ⟨1,729⟩ ⟨173,531441⟩ := step 0 p112
  have p127 : D ⟨1031,2187⟩ ⟨250324,531441⟩ := step 0 p113
  have p128 : D ⟨2116,2187⟩ ⟨1541906,1594323⟩ := step 1 p114
  have p129 : D ⟨2026,6561⟩ ⟨164021,531441⟩ := step 0 p115
  have p130 : D ⟨244,729⟩ ⟨532544,1594323⟩ := step 0 p116
  have p131 : D ⟨5750,6561⟩ ⟨465292,531441⟩ := step 1 p117
  have p132 : D ⟨44,81⟩ ⟨96106,177147⟩ := step 1 p118
  have p133 : D ⟨31,81⟩ ⟨609614,1594323⟩ := step 0 p119
  have p134 : D ⟨215,243⟩ ⟨468925,531441⟩ := step 1 p119
  have p135 : D ⟨325,729⟩ ⟨236420,531441⟩ := step 0 p120
  have p136 : D ⟨302,729⟩ ⟨219812,531441⟩ := step 0 p121
  have p137 : D ⟨128,243⟩ ⟨833816,1594323⟩ := step 1 p122
  have p138 : D ⟨29,243⟩ ⟨62041,531441⟩ := step 0 p123
  have p139 : D ⟨542,729⟩ ⟨43799,59049⟩ := step 1 p124
  have p140 : D ⟨3557,6561⟩ ⟨287929,531441⟩ := step 1 p125
  have p141 : D ⟨2,2187⟩ ⟨260,1594323⟩ := step 0 p126
  have p142 : D ⟨365,729⟩ ⟨265807,531441⟩ := step 1 p126
  have p143 : D ⟨1547,6561⟩ ⟨125162,531441⟩ := step 0 p127
  have p144 : D ⟨1058,2187⟩ ⟨770953,1594323⟩ := step 0 p128
  have p145 : D ⟨12881,19683⟩ ⟨347731,531441⟩ := step 1 p129
  have p146 : D ⟨122,729⟩ ⟨266272,1594323⟩ := step 0 p130
  have p147 : D ⟨2875,6561⟩ ⟨232646,531441⟩ := step 0 p131
  have p148 : D ⟨22,81⟩ ⟨48053,177147⟩ := step 0 p132
  have p149 : D ⟨47,243⟩ ⟨304807,1594323⟩ := step 0 p133
  have p150 : D ⟨229,243⟩ ⟨500183,531441⟩ := step 1 p134
  have p151 : D ⟨488,2187⟩ ⟨118210,531441⟩ := step 0 p135
  have p152 : D ⟨1547,2187⟩ ⟨1126880,1594323⟩ := step 1 p136
  have p153 : D ⟨64,243⟩ ⟨416908,1594323⟩ := step 0 p137
  have p154 : D ⟨136,243⟩ ⟨296741,531441⟩ := step 1 p138
  have p155 : D ⟨271,729⟩ ⟨65699,177147⟩ := step 0 p139
  have p156 : D ⟨5059,6561⟩ ⟨409685,531441⟩ := step 1 p140
  have p157 : D ⟨1,2187⟩ ⟨130,1594323⟩ := step 0 p141
  have p158 : D ⟨547,729⟩ ⟨398624,531441⟩ := step 1 p142
  have p159 : D ⟨4054,6561⟩ ⟨984905,1594323⟩ := step 1 p143
  have p160 : D ⟨4868,6561⟩ ⟨1182638,1594323⟩ := step 1 p144
  have p161 : D ⟨16282,19683⟩ ⟨439586,531441⟩ := step 1 p145
  have p162 : D ⟨61,729⟩ ⟨133136,1594323⟩ := step 0 p146
  have p163 : D ⟨4313,19683⟩ ⟨116323,531441⟩ := step 0 p147
  have p164 : D ⟨11,81⟩ ⟨72080,531441⟩ := step 0 p148
  have p165 : D ⟨145,243⟩ ⟨949565,1594323⟩ := step 1 p149
  have p166 : D ⟨236,243⟩ ⟨515812,531441⟩ := step 1 p150
  have p167 : D ⟨715,729⟩ ⟨1563065,1594323⟩ := step 4 p150
  have p168 : D ⟨244,2187⟩ ⟨59105,531441⟩ := step 0 p151
  have p169 : D ⟨2321,6561⟩ ⟨563440,1594323⟩ := step 0 p152
  have p170 : D ⟨32,243⟩ ⟨208454,1594323⟩ := step 0 p153
  have p171 : D ⟨569,729⟩ ⟨414091,531441⟩ := step 1 p154
  have p172 : D ⟨500,729⟩ ⟨121423,177147⟩ := step 1 p155
  have p173 : D ⟨7589,19683⟩ ⟨614528,1594323⟩ := step 0 p156
  have p174 : D ⟨821,2187⟩ ⟨199312,531441⟩ := step 0 p158
  have p175 : D ⟨2434,6561⟩ ⟨591319,1594323⟩ := step 0 p160
  have p176 : D ⟨8141,19683⟩ ⟨219793,531441⟩ := step 0 p161
  have p177 : D ⟨92,2187⟩ ⟨66568,1594323⟩ := step 0 p162
  have p178 : D ⟨11998,19683⟩ ⟨323882,531441⟩ := step 1 p163
  have p179 : D ⟨17,243⟩ ⟨36040,531441⟩ := step 0 p164
  have p180 : D ⟨194,243⟩ ⟨1271944,1594323⟩ := step 1 p165
  have p181 : D ⟨118,243⟩ ⟨257906,531441⟩ := step 0 p166
  have p182 : D ⟨122,2187⟩ ⟨88658,1594323⟩ := step 0 p168
  have p183 : D ⟨3647,6561⟩ ⟨295273,531441⟩ := step 1 p168
  have p184 : D ⟨3482,19683⟩ ⟨281720,1594323⟩ := step 0 p169
  have p185 : D ⟨16,243⟩ ⟨104227,1594323⟩ := step 0 p170
  have p186 : D ⟨649,729⟩ ⟨472766,531441⟩ := step 1 p171
  have p187 : D ⟨1844,2187⟩ ⟨149285,177147⟩ := step 1 p172
  have p188 : D ⟨11384,59049⟩ ⟨307264,1594323⟩ := step 0 p173
  have p189 : D ⟨1504,2187⟩ ⟨1096130,1594323⟩ := step 1 p174
  have p190 : D ⟨13493,19683⟩ ⟨1092821,1594323⟩ := step 1 p175
  have p191 : D ⟨13912,19683⟩ ⟨375617,531441⟩ := step 1 p176
  have p192 : D ⟨46,2187⟩ ⟨33284,1594323⟩ := step 0 p177
  have p193 : D ⟨5999,19683⟩ ⟨161941,531441⟩ := step 0 p178
  have p194 : D ⟨26,729⟩ ⟨18020,531441⟩ := step 0 p179
  have p195 : D ⟨59,243⟩ ⟨128953,531441⟩ := step 0 p181
  have p196 : D ⟨61,2187⟩ ⟨44329,1594323⟩ := step 0 p182
  have p197 : D ⟨5104,6561⟩ ⟨413357,531441⟩ := step 1 p183
  have p198 : D ⟨1741,19683⟩ ⟨140860,1594323⟩ := step 0 p184
  have p199 : D ⟨389,729⟩ ⟨849275,1594323⟩ := step 1 p185
  have p200 : D ⟨974,2187⟩ ⟨236383,531441⟩ := step 0 p186
  have p201 : D ⟨922,2187⟩ ⟨223928,531441⟩ := step 0 p187
  have p202 : D ⟨5692,59049⟩ ⟨153632,1594323⟩ := step 0 p188
  have p203 : D ⟨752,2187⟩ ⟨548065,1594323⟩ := step 0 p189
  have p204 : D ⟨16588,19683⟩ ⟨1343572,1594323⟩ := step 1 p190
  have p205 : D ⟨6956,19683⟩ ⟨563426,1594323⟩ := step 0 p191
  have p206 : D ⟨23,2187⟩ ⟨16642,1594323⟩ := step 0 p192
  have p207 : D ⟨12841,19683⟩ ⟨346691,531441⟩ := step 1 p193
  have p208 : D ⟨13,729⟩ ⟨9010,531441⟩ := step 0 p194
  have p209 : D ⟨59,729⟩ ⟨128953,1594323⟩ := step 2 p195
  have p210 : D ⟨1124,2187⟩ ⟨819326,1594323⟩ := step 1 p196
  have p211 : D ⟨2552,6561⟩ ⟨620036,1594323⟩ := step 0 p197
  have p212 : D ⟨559,729⟩ ⟨1221799,1594323⟩ := step 1 p199
  have p213 : D ⟨4742,6561⟩ ⟨383912,531441⟩ := step 1 p200
  have p214 : D ⟨461,2187⟩ ⟨111964,531441⟩ := step 0 p201
  have p215 : D ⟨2846,59049⟩ ⟨76816,1594323⟩ := step 0 p202
  have p216 : D ⟨4409,6561⟩ ⟨1071194,1594323⟩ := step 1 p203
  have p217 : D ⟨8294,19683⟩ ⟨671786,1594323⟩ := step 0 p204
  have p218 : D ⟨281713,1594323⟩ ⟨3478,19683⟩ := step 0 (rev p205)
  have p219 : D ⟨35,6561⟩ ⟨8321,1594323⟩ := step 0 p206
  have p220 : D ⟨16262,19683⟩ ⟨439066,531441⟩ := step 1 p207
  have p221 : D ⟨20,2187⟩ ⟨4505,531441⟩ := step 0 p208
  have p222 : D ⟨562,2187⟩ ⟨409663,1594323⟩ := step 0 p210
  have p223 : D ⟨644,729⟩ ⟨1408061,1594323⟩ := step 1 p212
  have p224 : D ⟨2371,6561⟩ ⟨191956,531441⟩ := step 0 p213
  have p225 : D ⟨1324,2187⟩ ⟨965108,1594323⟩ := step 1 p214
  have p226 : D ⟨1423,59049⟩ ⟨38408,1594323⟩ := step 0 p215
  have p227 : D ⟨6614,19683⟩ ⟨535597,1594323⟩ := step 0 p216
  have p228 : D ⟨4147,19683⟩ ⟨335893,1594323⟩ := step 0 p217
  have p229 : D ⟨65,729⟩ ⟨1739,19683⟩ := step 0 (cat p48 p218)
  have p230 : D ⟨938018,1594323⟩ ⟨34742,59049⟩ := step 1 p218
  have p231 : D ⟨8131,19683⟩ ⟨219533,531441⟩ := step 0 p220
  have p232 : D ⟨3311,6561⟩ ⟨267973,531441⟩ := step 1 p221
  have p233 : D ⟨4124,6561⟩ ⟨1001993,1594323⟩ := step 1 p222
  have p234 : D ⟨2060,2187⟩ ⟨1501192,1594323⟩ := step 1 p223
  have p235 : D ⟨3557,19683⟩ ⟨95978,531441⟩ := step 0 p224
  have p236 : D ⟨2135,177147⟩ ⟨19204,1594323⟩ := step 0 p226
  have p237 : D ⟨39446,59049⟩ ⟨1064960,1594323⟩ := step 1 p227
  have p238 : D ⟨11915,19683⟩ ⟨965108,1594323⟩ := step 1 p228
  have p239 : D ⟨397,729⟩ ⟨10711,19683⟩ := step 1 p229
  have p240 : D ⟨469009,1594323⟩ ⟨17371,59049⟩ := step 0 p230
  have p241 : D ⟨193,243⟩ ⟨140687,177147⟩ := step 1 (cat p64 p230)
  have p242 : D ⟨13907,19683⟩ ⟨375487,531441⟩ := step 1 p231
  have p243 : D ⟨4936,6561⟩ ⟨399707,531441⟩ := step 1 p232
  have p244 : D ⟨16028,19683⟩ ⟨1298158,1594323⟩ := step 1 p233
  have p245 : D ⟨1030,2187⟩ ⟨750596,1594323⟩ := step 0 p234
  have p246 : D ⟨11620,19683⟩ ⟨941129,1594323⟩ := step 1 p235
  have p247 : D ⟨3203,531441⟩ ⟨9602,1594323⟩ := step 0 p236
  have p248 : D ⟨19723,59049⟩ ⟨532480,1594323⟩ := step 0 p237
  have p249 : D ⟨5267,6561⟩ ⟨15799,19683⟩ := step 1 (cat p225 (rev p238))
  have p250 : D ⟨1126,2187⟩ ⟨30394,59049⟩ := step 3 p239
  have p251 : D ⟨323,2187⟩ ⟨26057,177147⟩ := step 0 (cat p80 p240)
  have p252 : D ⟨1031666,1594323⟩ ⟨38210,59049⟩ := step 1 p240
  have p253 : D ⟨218,243⟩ ⟨158917,177147⟩ := step 1 p241
  have p254 : D ⟨16795,19683⟩ ⟨453464,531441⟩ := step 1 p242
  have p255 : D ⟨17246,19683⟩ ⟨465574,531441⟩ := step 1 p243
  have p256 : D ⟨8014,19683⟩ ⟨649079,1594323⟩ := step 0 p244
  have p257 : D ⟨515,2187⟩ ⟨375298,1594323⟩ := step 0 p245
  have p258 : D ⟨46955,59049⟩ ⟨1267726,1594323⟩ := step 1 p246
  have p259 : D ⟨1463,2187⟩ ⟨1066085,1594323⟩ := step 4 (cat p103 (rev p247))
  have p260 : D ⟨29585,177147⟩ ⟨266240,1594323⟩ := step 0 p248
  have p261 : D ⟨5914,6561⟩ ⟨17741,19683⟩ := step 1 p249
  have p262 : D ⟨1255,2187⟩ ⟨101602,177147⟩ := step 1 p251
  have p263 : D ⟨1802,2187⟩ ⟨145889,177147⟩ := step 1 (cat p95 p252)
  have p264 : D ⟨692,729⟩ ⟨168032,177147⟩ := step 1 p253
  have p265 : D ⟨36478,59049⟩ ⟨984905,1594323⟩ := step 3 p254
  have p266 : D ⟨55394,59049⟩ ⟨1495523,1594323⟩ := step 1 p255
  have p267 : D ⟨17,81⟩ ⟨4007,19683⟩ := step 0 (cat p58 (rev p256))
  have p268 : D ⟨1121701,1594323⟩ ⟨41546,59049⟩ := step 1 (rev p256)
  have p269 : D ⟨38,81⟩ ⟨27697,59049⟩ := step 3 (cat p58 (rev p256))
  have p270 : D ⟨773,6561⟩ ⟨187649,1594323⟩ := step 0 p257
  have p271 : D ⟨70433,177147⟩ ⟨633863,1594323⟩ := step 0 p258
  have p272 : D ⟨44378,531441⟩ ⟨133120,1594323⟩ := step 0 p260
  have p273 : D ⟨2957,6561⟩ ⟨26612,59049⟩ := step 0 p261
  have p274 : D ⟨1721,2187⟩ ⟨418124,531441⟩ := step 1 p262
  have p275 : D ⟨5984,6561⟩ ⟨161518,177147⟩ := step 1 p263
  have p276 : D ⟨6176,6561⟩ ⟨500183,531441⟩ := step 4 p263
  have p277 : D ⟨346,729⟩ ⟨84016,177147⟩ := step 0 p264
  have p278 : D ⟨2027,6561⟩ ⟨18239,59049⟩ := step 0 (cat p159 (rev p265))
  have p279 : D ⟨49,81⟩ ⟨11845,19683⟩ := step 1 p267
  have p280 : D ⟨29,81⟩ ⟨20773,59049⟩ := step 0 (cat p73 p268)
  have p281 : D ⟨38,243⟩ ⟨27697,177147⟩ := step 2 p269
  have p282 : D ⟨3667,6561⟩ ⟨890986,1594323⟩ := step 1 p270
  have p283 : D ⟨123790,177147⟩ ⟨1114093,1594323⟩ := step 1 p271
  have p284 : D ⟨22189,531441⟩ ⟨66560,1594323⟩ := step 0 p272
  have p285 : D ⟨4436,19683⟩ ⟨13306,59049⟩ := step 0 p273
  have p286 : D ⟨2582,6561⟩ ⟨209062,531441⟩ := step 0 p274
  have p287 : D ⟨2992,6561⟩ ⟨80759,177147⟩ := step 0 p275
  have p288 : D ⟨1563065,1594323⟩ ⟨19298,19683⟩ := step 4 (rev p276)
  have p289 : D ⟨173,729⟩ ⟨42008,177147⟩ := step 0 p277
  have p290 : D ⟨4294,6561⟩ ⟨38644,59049⟩ := step 1 p278
  have p291 : D ⟨74,243⟩ ⟨17768,59049⟩ := step 0 p279
  have p292 : D ⟨211,243⟩ ⟨51211,59049⟩ := step 4 p279
  have p293 : D ⟨55,81⟩ ⟨39911,59049⟩ := step 1 p280
  have p294 : D ⟨281,729⟩ ⟨204844,531441⟩ := step 3 p281
  have p295 : D ⟨33284,1594323⟩ ⟨33280,1594323⟩ := step 0 p284
  have p296 : D ⟨36179,59049⟩ ⟨108533,177147⟩ := step 1 p285
  have p297 : D ⟨15704,19683⟩ ⟨1271944,1594323⟩ := step 4 p286
  have p298 : D ⟨14330,19683⟩ ⟨128953,177147⟩ := step 1 p287
  have p299 : D ⟨715,2187⟩ ⟨19298,59049⟩ := step 2 (cat p167 p288)
  have p300 : D ⟨260,2187⟩ ⟨21004,177147⟩ := step 0 p289
  have p301 : D ⟨16283,19683⟩ ⟨146540,177147⟩ := step 1 p290
  have p302 : D ⟨37,243⟩ ⟨8884,59049⟩ := step 0 p291
  have p303 : D ⟨211,729⟩ ⟨51211,177147⟩ := step 2 p292
  have p304 : D ⟨68,81⟩ ⟨49480,59049⟩ := step 1 p293
  have p305 : D ⟨1739,2187⟩ ⟨1267726,1594323⟩ := step 4 p294
  have p306 : D ⟨16642,1594323⟩ ⟨16640,1594323⟩ := step 0 p295
  have p307 : D ⟨47614,59049⟩ ⟨142840,177147⟩ := step 1 p296
  have p308 : D ⟨656,729⟩ ⟨53081,59049⟩ := step 1 (cat p180 (rev p297))
  have p309 : D ⟨14330,59049⟩ ⟨128953,531441⟩ := step 2 p298
  have p310 : D ⟨2902,6561⟩ ⟨78347,177147⟩ := step 3 p299
  have p311 : D ⟨130,2187⟩ ⟨10502,177147⟩ := step 0 p300
  have p312 : D ⟨24425,59049⟩ ⟨73270,177147⟩ := step 0 p301
  have p313 : D ⟨140,243⟩ ⟨101900,177147⟩ := step 1 p302
  have p314 : D ⟨211,2187⟩ ⟨51211,531441⟩ := step 2 p303
  have p315 : D ⟨34,81⟩ ⟨24740,59049⟩ := step 0 p304
  have p316 : D ⟨53002,59049⟩ ⟨1963,2187⟩ := step 1 (cat p258 (rev p305))
  have p317 : D ⟨8321,1594323⟩ ⟨8320,1594323⟩ := step 0 p306
  have p318 : D ⟨23807,59049⟩ ⟨71420,177147⟩ := step 0 p307
  have p319 : D ⟨328,729⟩ ⟨79622,177147⟩ := step 0 p308
  have p320 : D ⟨128953,1594323⟩ ⟨14330,177147⟩ := step 2 (rev p309)
  have p321 : D ⟨16024,19683⟩ ⟨432641,531441⟩ := step 4 p310
  have p322 : D ⟨65,2187⟩ ⟨5251,177147⟩ := step 0 p311
  have p323 : D ⟨41737,59049⟩ ⟨375626,531441⟩ := step 1 p312
  have p324 : D ⟨70,243⟩ ⟨50950,177147⟩ := step 0 p313
  have p325 : D ⟨4585,6561⟩ ⟨1114093,1594323⟩ := step 4 p314
  have p326 : D ⟨17,81⟩ ⟨12370,59049⟩ := step 0 p315
  have p327 : D ⟨112051,177147⟩ ⟨4150,6561⟩ := step 3 p316
  have p328 : D ⟨53,19683⟩ ⟨4160,1594323⟩ := step 0 (cat p219 p317)
  have p329 : D ⟨41428,59049⟩ ⟨372851,531441⟩ := step 1 p318
  have p330 : D ⟨164,729⟩ ⟨39811,177147⟩ := step 0 p319
  have p331 : D ⟨59,2187⟩ ⟨14330,531441⟩ := step 2 (cat p209 p320)
  have p332 : D ⟨55390,59049⟩ ⟨1495523,1594323⟩ := step 4 p321
  have p333 : D ⟨4439,6561⟩ ⟨359545,531441⟩ := step 4 p322
  have p334 : D ⟨62606,177147⟩ ⟨187813,531441⟩ := step 0 p323
  have p335 : D ⟨35,243⟩ ⟨25475,177147⟩ := step 0 p324
  have p336 : D ⟨61895,177147⟩ ⟨6878,19683⟩ := step 0 (cat p283 (rev p325))
  have p337 : D ⟨26,243⟩ ⟨6185,59049⟩ := step 0 p326
  have p338 : D ⟨289198,531441⟩ ⟨10711,19683⟩ := step 3 p327
  have p339 : D ⟨80,59049⟩ ⟨2080,1594323⟩ := step 0 p328
  have p340 : D ⟨20714,59049⟩ ⟨559277,1594323⟩ := step 0 p329
  have p341 : D ⟨82,729⟩ ⟨59717,531441⟩ := step 0 p330
  have p342 : D ⟨59,6561⟩ ⟨14330,1594323⟩ := step 2 p331
  have p343 : D ⟨55394,177147⟩ ⟨55390,177147⟩ := step 2 (cat p266 (rev p332))
  have p344 : D ⟨11000,19683⟩ ⟨890986,1594323⟩ := step 3 p333
  have p345 : D ⟨31303,177147⟩ ⟨281720,1594323⟩ := step 0 p334
  have p346 : D ⟨53,729⟩ ⟨38213,531441⟩ := step 0 p335
  have p347 : D ⟨39842,59049⟩ ⟨119521,177147⟩ := step 1 (rev p336)
  have p348 : D ⟨13,243⟩ ⟨9278,177147⟩ := step 0 p337
  have p349 : D ⟨30394,59049⟩ ⟨820639,1594323⟩ := step 3 (rev p338)
  have p350 : D ⟨40,59049⟩ ⟨1040,1594323⟩ := step 0 p339
  have p351 : D ⟨119645,177147⟩ ⟨1076800,1594323⟩ := step 1 p340
  have p352 : D ⟨1217,2187⟩ ⟨295579,531441⟩ := step 1 p341
  have p353 : D ⟨409688,531441⟩ ⟨409684,531441⟩ := step 4 p343
  have p354 : D ⟨46025,59049⟩ ⟨5114,6561⟩ := step 1 (cat p344 (rev p282))
  have p355 : D ⟨140860,1594323⟩ ⟨46955,531441⟩ := step 0 (rev p345)
  have p356 : D ⟨80,2187⟩ ⟨57320,1594323⟩ := step 0 p346
  have p357 : D ⟨19921,59049⟩ ⟨179282,531441⟩ := step 0 p347
  have p358 : D ⟨20,729⟩ ⟨4639,177147⟩ := step 0 p348
  have p359 : D ⟨20,59049⟩ ⟨520,1594323⟩ := step 0 p350
  have p360 : D ⟨179468,531441⟩ ⟨538400,1594323⟩ := step 0 p351
  have p361 : D ⟨1702,2187⟩ ⟨413510,531441⟩ := step 1 p352
  have p362 : D ⟨1472570,1594323⟩ ⟨1472566,1594323⟩ := step 4 p353
  have p363 : D ⟨52537,59049⟩ ⟨17513,19683⟩ := step 1 p354
  have p364 : D ⟨289198,531441⟩ ⟨10712,19683⟩ := step 1 (cat (rev p355) (rev p198))
  have p365 : D ⟨40,2187⟩ ⟨28660,1594323⟩ := step 0 p356
  have p366 : D ⟨39485,59049⟩ ⟨1066085,1594323⟩ := step 1 p357
  have p367 : D ⟨10,729⟩ ⟨6959,531441⟩ := step 0 p358
  have p368 : D ⟨10,59049⟩ ⟨260,1594323⟩ := step 0 p359
  have p369 : D ⟨851,2187⟩ ⟨206755,531441⟩ := step 0 p361
  have p370 : D ⟨78806,177147⟩ ⟨26270,59049⟩ := step 0 p363
  have p371 : D ⟨820639,1594323⟩ ⟨30395,59049⟩ := step 3 p364
  have p372 : D ⟨20,2187⟩ ⟨14330,1594323⟩ := step 0 p365
  have p373 : D ⟨2195,6561⟩ ⟨59228,177147⟩ := step 0 (cat p259 (rev p366))
  have p374 : D ⟨739,2187⟩ ⟨538400,1594323⟩ := step 3 p367
  have p375 : D ⟨130,1594323⟩ ⟨5,59049⟩ := step 0 (rev p368)
  have p376 : D ⟨1519,2187⟩ ⟨369098,531441⟩ := step 1 p369
  have p377 : D ⟨39403,177147⟩ ⟨13135,59049⟩ := step 0 p370
  have p378 : D ⟨3313,6561⟩ ⟨89444,177147⟩ := step 3 (cat (cat p250 p349) p371)
  have p379 : D ⟨3311,6561⟩ ⟨3310,6561⟩ := step 1 (cat p372 (rev p342))
  have p380 : D ⟨3293,19683⟩ ⟨29614,177147⟩ := step 0 p373
  have p381 : D ⟨1463,2187⟩ ⟨1066364,1594323⟩ := step 1 (cat p374 (rev p360))
  have p382 : D ⟨1094,2187⟩ ⟨29527,59049⟩ := step 1 (cat p157 p375)
  have p383 : D ⟨1853,2187⟩ ⟨1350809,1594323⟩ := step 1 p376
  have p384 : D ⟨59105,531441⟩ ⟨19703,177147⟩ := step 0 p377
  have p385 : D ⟨9874,19683⟩ ⟨266591,531441⟩ := step 3 p378
  have p386 : D ⟨4936,6561⟩ ⟨14807,19683⟩ := step 1 p379
  have p387 : D ⟨4940,59049⟩ ⟨14807,177147⟩ := step 0 p380
  have p388 : D ⟨2195,6561⟩ ⟨533182,1594323⟩ := step 0 p381
  have p389 : D ⟨4922,6561⟩ ⟨44288,59049⟩ := step 1 p382
  have p390 : D ⟨2020,2187⟩ ⟨1472566,1594323⟩ := step 1 p383
  have p391 : D ⟨295273,531441⟩ ⟨98425,177147⟩ := step 1 p384
  have p392 : D ⟨9874,59049⟩ ⟨266591,1594323⟩ := step 2 p385
  have p393 : D ⟨17246,19683⟩ ⟨17245,19683⟩ := step 1 p386
  have p394 : D ⟨95984,177147⟩ ⟨95977,177147⟩ := step 1 p387
  have p395 : D ⟨3293,19683⟩ ⟨266591,1594323⟩ := step 0 p388
  have p396 : D ⟨17225,19683⟩ ⟨155006,177147⟩ := step 1 p389
  have p397 : D ⟨413357,531441⟩ ⟨137786,177147⟩ := step 1 p391
  have p398 : D ⟨55394,59049⟩ ⟨18464,19683⟩ := step 1 p393
  have p399 : D ⟨136562,177147⟩ ⟨409697,531441⟩ := step 1 (rev p394)
  have p400 : D ⟨4940,59049⟩ ⟨4937,59049⟩ := step 0 (cat p395 (rev p392))
  have p401 : D ⟨36908,59049⟩ ⟨332153,531441⟩ := step 3 p396
  have p402 : D ⟨620036,1594323⟩ ⟨68893,177147⟩ := step 0 p397
  have p403 : D ⟨55394,177147⟩ ⟨18464,59049⟩ := step 2 p398
  have p404 : D ⟨490856,531441⟩ ⟨1472579,1594323⟩ := step 4 p399
  have p405 : D ⟨95984,177147⟩ ⟨31993,59049⟩ := step 1 p400
  have p406 : D ⟨95957,177147⟩ ⟨863594,1594323⟩ := step 3 p401
  have p407 : D ⟨13670,19683⟩ ⟨123020,177147⟩ := step 1 (cat p211 p402)
  have p408 : D ⟨409688,531441⟩ ⟨136562,177147⟩ := step 4 p403
  have p409 : D ⟨409697,531441⟩ ⟨45521,59049⟩ := step 1 p405
  have p410 : D ⟨7,9⟩ ⟨136552,177147⟩ := step 1 (cat p24 (rev p406))
  have p411 : D ⟨450251,531441⟩ ⟨50030,59049⟩ := step 1 (rev p407)
  have p412 : D ⟨1472570,1594323⟩ ⟨490856,531441⟩ := step 4 p408
  have p413 : D ⟨1472579,1594323⟩ ⟨163619,177147⟩ := step 4 p409
  have p414 : D ⟨25,27⟩ ⟨490846,531441⟩ := step 4 p410
  have p415 : D ⟨490846,531441⟩ ⟨163619,177147⟩ := step 1 p411
  exact (cat (cat (cat (cat (cat (cat p414 p415) (rev p413)) (rev p404)) (rev p412)) p362) (rev p390))

variable {P S : ℕ → Prop} {d : ℕ}

theorem normal (i : Inv P) (t : ℕ) :
    Q P (532+576*t) ↔ (P (25+27*t) ↔ P (2020+2187*t)) := by
  let f : Form := ⟨532,576⟩
  have l:=contact (x:=f) (y:=⟨25,27⟩) (i:=6) (j:=0) i (by decide +kernel) t
  have r:=contact (x:=upper f) (y:=⟨2020,2187⟩) (i:=6) (j:=0) i (by decide +kernel) t
  rw [upper_value f t (by decide)] at r
  exact iff_congr l r

theorem sufficient (s : ∀ d, S d → Single d) (x y : Cell)
    (q : Rule x y ⟨25,27⟩ ⟨2020,2187⟩)
    (buy : ∀ P : ℕ → Prop, Inv P → All S P → MatchAt P x y) : Cover S where
  sound _ h := Row314RelayAway.narrow (s _ h)
  total := by
    intro b v P i H
    have paid := q P i (buy P i H)
    obtain ⟨ys,_,gates,solve⟩:=WalletSinglePaths.cover b v.2
    apply solve P i
    intro d h
    have u : d%576=532 := (gates d h).1
    rw [show d=532+576*(d/576) by omega]
    exact (normal i _).mpr (paid _)

def High (P : ℕ → Prop) := ∀ x : ℕ, x%3=1 → (P x ↔ P (1+19683*x))

theorem seed (H : High P) : MatchAt P ⟨1,3⟩ ⟨19684,59049⟩ := by
  intro t
  change P (1+3*t) ↔ P (19684+59049*t)
  rw [show 19684+59049*t=1+19683*(1+3*t) by omega]
  exact H _ (by omega)

theorem ground (i : Inv P) (H : High P) (d : ℕ) (s : Single d) : Q P d := by
  unfold Single at s
  rw [show d=532+576*(d/576) by omega]
  exact (normal i _).mpr (generated P i (seed H) _)

theorem buy_all (i : Inv P) (H : High P) (d : ℕ) (v : Valid d) : Q P d := by
  obtain ⟨ys,_,gates,solve⟩:=WalletSinglePaths.cover d v.2
  exact solve P i (fun z h => ground i H z (gates z h).1)

theorem restrict (s : ∀ d, S d → Single d)
    (h : ∀ P : ℕ → Prop, Inv P → All S P → High P) : Cover S :=
  sufficient s _ _ generated (fun _ i a => seed (h _ i a))

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ High ReachesOne := by
  constructor
  · intro done u m
    have ok:=collatz_of_open_steps done.1 done.2
    exact iff_of_true (ok _ (by omega)) (ok _ (by omega))
  intro H
  apply Row314FilteredPairs.open_steps_iff.mpr
  intro h _ _
  exact buy_all OneFamilyChainEndToEnd.reachesOne_shortcut_invariant H
    (Row314CommonRank.parent h)
    ⟨by unfold Row314CommonRank.parent;omega,by unfold Row314CommonRank.parent;omega⟩

#print axioms bit
#print axioms trit
#print axioms initial
#print axioms flip
#print axioms link
#print axioms derive
#print axioms join3
#print axioms rev
#print axioms cat
#print axioms step
#print axioms generated
#print axioms normal
#print axioms sufficient
#print axioms seed
#print axioms ground
#print axioms buy_all
#print axioms restrict
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayTrit
