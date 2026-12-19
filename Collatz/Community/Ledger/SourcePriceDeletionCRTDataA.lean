import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Mathlib.Tactic.FinCases

namespace CollatzConjecture.SourcePriceDeletionCRT

open TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyPaperRequestBounds (decodeChunk)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- Check every row against both possible intersections of arithmetic progressions.
    Each chunk is decoded once for this conjunction. -/
def rowOK (r : RequestRay) : Bool :=
  let g := r.parentStride.gcd 429981696
  let h := r.parentStride.gcd 1528823808
  (if r.parentBase % g = 171946 % g then
     decide (r = ⟨615,576,154,144⟩ ∨ r = ⟨815151,497664,171946,104976⟩)
   else true) &&
  (if r.parentBase % h = 20375434 % h then
     decide (r = ⟨615,576,154,144⟩ ∨ r = ⟨64071,41472,911242,589824⟩ ∨
       r = ⟨537243,497664,20375434,18874368⟩)
   else true)

def blockOK (c : ℕ × ℕ × String) : Bool := (decodeChunk c).all rowOK
def checkAt (i : ℕ) : Bool := blockOK (chunks[i]!)

private theorem checked_000 : checkAt 0=true := by decide +kernel
private theorem checked_001 : checkAt 1=true := by decide +kernel
private theorem checked_002 : checkAt 2=true := by decide +kernel
private theorem checked_003 : checkAt 3=true := by decide +kernel
private theorem checked_004 : checkAt 4=true := by decide +kernel
private theorem checked_005 : checkAt 5=true := by decide +kernel
private theorem checked_006 : checkAt 6=true := by decide +kernel
private theorem checked_007 : checkAt 7=true := by decide +kernel
private theorem checked_008 : checkAt 8=true := by decide +kernel
private theorem checked_009 : checkAt 9=true := by decide +kernel
private theorem checked_010 : checkAt 10=true := by decide +kernel
private theorem checked_011 : checkAt 11=true := by decide +kernel
private theorem checked_012 : checkAt 12=true := by decide +kernel
private theorem checked_013 : checkAt 13=true := by decide +kernel
private theorem checked_014 : checkAt 14=true := by decide +kernel
private theorem checked_015 : checkAt 15=true := by decide +kernel
private theorem checked_016 : checkAt 16=true := by decide +kernel
private theorem checked_017 : checkAt 17=true := by decide +kernel
private theorem checked_018 : checkAt 18=true := by decide +kernel
private theorem checked_019 : checkAt 19=true := by decide +kernel
private theorem checked_020 : checkAt 20=true := by decide +kernel
private theorem checked_021 : checkAt 21=true := by decide +kernel
private theorem checked_022 : checkAt 22=true := by decide +kernel
private theorem checked_023 : checkAt 23=true := by decide +kernel
private theorem checked_024 : checkAt 24=true := by decide +kernel
private theorem checked_025 : checkAt 25=true := by decide +kernel
private theorem checked_026 : checkAt 26=true := by decide +kernel
private theorem checked_027 : checkAt 27=true := by decide +kernel
private theorem checked_028 : checkAt 28=true := by decide +kernel
private theorem checked_029 : checkAt 29=true := by decide +kernel
private theorem checked_030 : checkAt 30=true := by decide +kernel
private theorem checked_031 : checkAt 31=true := by decide +kernel
private theorem checked_032 : checkAt 32=true := by decide +kernel
private theorem checked_033 : checkAt 33=true := by decide +kernel
private theorem checked_034 : checkAt 34=true := by decide +kernel
private theorem checked_035 : checkAt 35=true := by decide +kernel
private theorem checked_036 : checkAt 36=true := by decide +kernel
private theorem checked_037 : checkAt 37=true := by decide +kernel
private theorem checked_038 : checkAt 38=true := by decide +kernel
private theorem checked_039 : checkAt 39=true := by decide +kernel
private theorem checked_040 : checkAt 40=true := by decide +kernel
private theorem checked_041 : checkAt 41=true := by decide +kernel
private theorem checked_042 : checkAt 42=true := by decide +kernel
private theorem checked_043 : checkAt 43=true := by decide +kernel
private theorem checked_044 : checkAt 44=true := by decide +kernel
private theorem checked_045 : checkAt 45=true := by decide +kernel
private theorem checked_046 : checkAt 46=true := by decide +kernel
private theorem checked_047 : checkAt 47=true := by decide +kernel
private theorem checked_048 : checkAt 48=true := by decide +kernel
private theorem checked_049 : checkAt 49=true := by decide +kernel
private theorem checked_050 : checkAt 50=true := by decide +kernel
private theorem checked_051 : checkAt 51=true := by decide +kernel
private theorem checked_052 : checkAt 52=true := by decide +kernel
private theorem checked_053 : checkAt 53=true := by decide +kernel
private theorem checked_054 : checkAt 54=true := by decide +kernel
private theorem checked_055 : checkAt 55=true := by decide +kernel
private theorem checked_056 : checkAt 56=true := by decide +kernel
private theorem checked_057 : checkAt 57=true := by decide +kernel
private theorem checked_058 : checkAt 58=true := by decide +kernel
private theorem checked_059 : checkAt 59=true := by decide +kernel
private theorem checked_060 : checkAt 60=true := by decide +kernel
private theorem checked_061 : checkAt 61=true := by decide +kernel
private theorem checked_062 : checkAt 62=true := by decide +kernel
private theorem checked_063 : checkAt 63=true := by decide +kernel
private theorem checked_064 : checkAt 64=true := by decide +kernel
private theorem checked_065 : checkAt 65=true := by decide +kernel
private theorem checked_066 : checkAt 66=true := by decide +kernel
private theorem checked_067 : checkAt 67=true := by decide +kernel
private theorem checked_068 : checkAt 68=true := by decide +kernel
private theorem checked_069 : checkAt 69=true := by decide +kernel
private theorem checked_070 : checkAt 70=true := by decide +kernel
private theorem checked_071 : checkAt 71=true := by decide +kernel
private theorem checked_072 : checkAt 72=true := by decide +kernel
private theorem checked_073 : checkAt 73=true := by decide +kernel
private theorem checked_074 : checkAt 74=true := by decide +kernel
private theorem checked_075 : checkAt 75=true := by decide +kernel
private theorem checked_076 : checkAt 76=true := by decide +kernel
private theorem checked_077 : checkAt 77=true := by decide +kernel
private theorem checked_078 : checkAt 78=true := by decide +kernel
private theorem checked_079 : checkAt 79=true := by decide +kernel
private theorem checked_080 : checkAt 80=true := by decide +kernel
private theorem checked_081 : checkAt 81=true := by decide +kernel
private theorem checked_082 : checkAt 82=true := by decide +kernel
private theorem checked_083 : checkAt 83=true := by decide +kernel
private theorem checked_084 : checkAt 84=true := by decide +kernel
private theorem checked_085 : checkAt 85=true := by decide +kernel
private theorem checked_086 : checkAt 86=true := by decide +kernel
private theorem checked_087 : checkAt 87=true := by decide +kernel
private theorem checked_088 : checkAt 88=true := by decide +kernel
private theorem checked_089 : checkAt 89=true := by decide +kernel
private theorem checked_090 : checkAt 90=true := by decide +kernel
private theorem checked_091 : checkAt 91=true := by decide +kernel
private theorem checked_092 : checkAt 92=true := by decide +kernel
private theorem checked_093 : checkAt 93=true := by decide +kernel
private theorem checked_094 : checkAt 94=true := by decide +kernel
private theorem checked_095 : checkAt 95=true := by decide +kernel
private theorem checked_096 : checkAt 96=true := by decide +kernel
private theorem checked_097 : checkAt 97=true := by decide +kernel
private theorem checked_098 : checkAt 98=true := by decide +kernel
private theorem checked_099 : checkAt 99=true := by decide +kernel
private theorem checked_100 : checkAt 100=true := by decide +kernel
private theorem checked_101 : checkAt 101=true := by decide +kernel
private theorem checked_102 : checkAt 102=true := by decide +kernel
private theorem checked_103 : checkAt 103=true := by decide +kernel
private theorem checked_104 : checkAt 104=true := by decide +kernel
private theorem checked_105 : checkAt 105=true := by decide +kernel
private theorem checked_106 : checkAt 106=true := by decide +kernel
private theorem checked_107 : checkAt 107=true := by decide +kernel
private theorem checked_108 : checkAt 108=true := by decide +kernel
private theorem checked_109 : checkAt 109=true := by decide +kernel
private theorem checked_110 : checkAt 110=true := by decide +kernel
private theorem checked_111 : checkAt 111=true := by decide +kernel
private theorem checked_112 : checkAt 112=true := by decide +kernel
private theorem checked_113 : checkAt 113=true := by decide +kernel
private theorem checked_114 : checkAt 114=true := by decide +kernel
private theorem checked_115 : checkAt 115=true := by decide +kernel
private theorem checked_116 : checkAt 116=true := by decide +kernel
private theorem checked_117 : checkAt 117=true := by decide +kernel
private theorem checked_118 : checkAt 118=true := by decide +kernel
private theorem checked_119 : checkAt 119=true := by decide +kernel
private theorem checked_120 : checkAt 120=true := by decide +kernel
private theorem checked_121 : checkAt 121=true := by decide +kernel
private theorem checked_122 : checkAt 122=true := by decide +kernel
private theorem checked_123 : checkAt 123=true := by decide +kernel
private theorem checked_124 : checkAt 124=true := by decide +kernel
private theorem checked_125 : checkAt 125=true := by decide +kernel
private theorem checked_126 : checkAt 126=true := by decide +kernel
private theorem checked_127 : checkAt 127=true := by decide +kernel
private theorem checked_128 : checkAt 128=true := by decide +kernel
private theorem checked_129 : checkAt 129=true := by decide +kernel
private theorem checked_130 : checkAt 130=true := by decide +kernel
private theorem checked_131 : checkAt 131=true := by decide +kernel
private theorem checked_132 : checkAt 132=true := by decide +kernel
private theorem checked_133 : checkAt 133=true := by decide +kernel
private theorem checked_134 : checkAt 134=true := by decide +kernel
private theorem checked_135 : checkAt 135=true := by decide +kernel
private theorem checked_136 : checkAt 136=true := by decide +kernel
private theorem checked_137 : checkAt 137=true := by decide +kernel
private theorem checked_138 : checkAt 138=true := by decide +kernel
private theorem checked_139 : checkAt 139=true := by decide +kernel
private theorem checked_140 : checkAt 140=true := by decide +kernel
private theorem checked_141 : checkAt 141=true := by decide +kernel
private theorem checked_142 : checkAt 142=true := by decide +kernel
private theorem checked_143 : checkAt 143=true := by decide +kernel
private theorem checked_144 : checkAt 144=true := by decide +kernel
private theorem checked_145 : checkAt 145=true := by decide +kernel
private theorem checked_146 : checkAt 146=true := by decide +kernel
private theorem checked_147 : checkAt 147=true := by decide +kernel

theorem first_half (i : Fin 148) : checkAt (i.val) = true := by
  fin_cases i
  · exact checked_000
  · exact checked_001
  · exact checked_002
  · exact checked_003
  · exact checked_004
  · exact checked_005
  · exact checked_006
  · exact checked_007
  · exact checked_008
  · exact checked_009
  · exact checked_010
  · exact checked_011
  · exact checked_012
  · exact checked_013
  · exact checked_014
  · exact checked_015
  · exact checked_016
  · exact checked_017
  · exact checked_018
  · exact checked_019
  · exact checked_020
  · exact checked_021
  · exact checked_022
  · exact checked_023
  · exact checked_024
  · exact checked_025
  · exact checked_026
  · exact checked_027
  · exact checked_028
  · exact checked_029
  · exact checked_030
  · exact checked_031
  · exact checked_032
  · exact checked_033
  · exact checked_034
  · exact checked_035
  · exact checked_036
  · exact checked_037
  · exact checked_038
  · exact checked_039
  · exact checked_040
  · exact checked_041
  · exact checked_042
  · exact checked_043
  · exact checked_044
  · exact checked_045
  · exact checked_046
  · exact checked_047
  · exact checked_048
  · exact checked_049
  · exact checked_050
  · exact checked_051
  · exact checked_052
  · exact checked_053
  · exact checked_054
  · exact checked_055
  · exact checked_056
  · exact checked_057
  · exact checked_058
  · exact checked_059
  · exact checked_060
  · exact checked_061
  · exact checked_062
  · exact checked_063
  · exact checked_064
  · exact checked_065
  · exact checked_066
  · exact checked_067
  · exact checked_068
  · exact checked_069
  · exact checked_070
  · exact checked_071
  · exact checked_072
  · exact checked_073
  · exact checked_074
  · exact checked_075
  · exact checked_076
  · exact checked_077
  · exact checked_078
  · exact checked_079
  · exact checked_080
  · exact checked_081
  · exact checked_082
  · exact checked_083
  · exact checked_084
  · exact checked_085
  · exact checked_086
  · exact checked_087
  · exact checked_088
  · exact checked_089
  · exact checked_090
  · exact checked_091
  · exact checked_092
  · exact checked_093
  · exact checked_094
  · exact checked_095
  · exact checked_096
  · exact checked_097
  · exact checked_098
  · exact checked_099
  · exact checked_100
  · exact checked_101
  · exact checked_102
  · exact checked_103
  · exact checked_104
  · exact checked_105
  · exact checked_106
  · exact checked_107
  · exact checked_108
  · exact checked_109
  · exact checked_110
  · exact checked_111
  · exact checked_112
  · exact checked_113
  · exact checked_114
  · exact checked_115
  · exact checked_116
  · exact checked_117
  · exact checked_118
  · exact checked_119
  · exact checked_120
  · exact checked_121
  · exact checked_122
  · exact checked_123
  · exact checked_124
  · exact checked_125
  · exact checked_126
  · exact checked_127
  · exact checked_128
  · exact checked_129
  · exact checked_130
  · exact checked_131
  · exact checked_132
  · exact checked_133
  · exact checked_134
  · exact checked_135
  · exact checked_136
  · exact checked_137
  · exact checked_138
  · exact checked_139
  · exact checked_140
  · exact checked_141
  · exact checked_142
  · exact checked_143
  · exact checked_144
  · exact checked_145
  · exact checked_146
  · exact checked_147

end CollatzConjecture.SourcePriceDeletionCRT
