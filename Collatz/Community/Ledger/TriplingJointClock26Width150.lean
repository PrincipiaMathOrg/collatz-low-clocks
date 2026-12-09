import Collatz.Ledger.TriplingRevisedRank
import Collatz.Ledger.TriplingUpperHalvingReturn
import Collatz.Ledger.TriplingJointReturnClosure
import Collatz.Ledger.TriplingIntervalRoute

namespace CollatzConjecture.TriplingDescentWords
open TriplingAffineRoute
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private def readWord (s : String) : List ℕ := s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

-- Shared paths are listed in increasing order of length.
private def w0 := readWord "H"
private def w1 := readWord "I"
private def w2 := readWord "OH"
private def w3 := readWord "DII"
private def w4 := readWord "OOR"
private def w5 := readWord "OOHH"
private def w6 := readWord "OOHOH"
private def w7 := readWord "OOOHH"
private def w8 := readWord "DIDIII"
private def w9 := readWord "ODDIDR"
private def w10 := readWord "ODDIDIR"
private def w11 := readWord "OOHOOHH"
private def w12 := readWord "OOOHOHH"
private def w13 := readWord "OOOOHHI"
private def w14 := readWord "DDDIDIIR"
private def w15 := readWord "OOHODDIR"
private def w16 := readWord "OOHOOHOH"
private def w17 := readWord "OOOHOHOH"
private def w18 := readWord "OOOHOOHH"
private def w19 := readWord "OOOOHOHH"
private def w20 := readWord "DDDDDIIRH"
private def w21 := readWord "ODDIDDIIR"
private def w22 := readWord "OOOHODDIIR"
private def w23 := readWord "OOOOHOOHHI"
private def w24 := readWord "OOOOOHOHHI"
private def w25 := readWord "DDDIDIIIIII"
private def w26 := readWord "OOHODDIIDDIR"
private def w27 := readWord "OOOOHODDIIIR"
private def w28 := readWord "OOOOHOOOHHHH"
private def w29 := readWord "OOOOOHHIDIII"
private def w30 := readWord "OOOOOHOHOHHI"
private def w31 := readWord "ODDIIGHOHHHHI"
private def w32 := readWord "ODDIIGHOHHHOHH"
private def w33 := readWord "OOHODDIIIDIIII"
private def w34 := readWord "OOOOOHODDIIIIR"
private def w35 := readWord "OOOOOOHHIDIIII"
private def w36 := readWord "DIDIDDGOOHHHHORH"
private def w37 := readWord "ODGOHHIDIIDIDIIR"
private def w38 := readWord "OOOHODDIIIIDIIII"
private def w39 := readWord "OOOOHODDIIIIIDIR"
private def w40 := readWord "ODGOHHIDIIDIDIIIR"
private def w41 := readWord "OOHODDIIDGOHHHHHHI"
private def w42 := readWord "OOOOHODDIIIIIDIIII"
private def w43 := readWord "ODGOHHIDIIDDDIIIIRH"
private def w44 := readWord "OOHODDIIDGOHHHHHOHH"
private def w45 := readWord "ODDIDDIIGHOHHHOOHHHH"
private def w46 := readWord "ODDIDIIDGOHHHOHHHOHH"
private def w47 := readWord "ODGOHHIDIIDIDIIIIIII"
private def w48 := readWord "OOOHODDIIIIGHOOHHHHI"
private def w49 := readWord "OOOOOHODDIIIIIIDIIII"
private def w50 := readWord "OOHOOHODDIDDDDIDIRHOR"
private def w51 := readWord "OOOHODDIIIIGHOOHHHOHH"
private def w52 := readWord "OOOOHODDIIIIIDIIIDIII"
private def w53 := readWord "ODDIDIDDGOOHHHHHOHHHHI"
private def w54 := readWord "ODDIDIIDDGOOHOHHORHHHI"
private def w55 := readWord "OODDDDIDDDIIDIRHOHHHOH"
private def w56 := readWord "OOHODDIIIDIIGHOHOOHHHH"
private def w57 := readWord "OOHOOHODDIIDDIDDDIIRHH"
private def w58 := readWord "OOODDDDDDIIDIRHOHHHOHH"
private def w59 := readWord "ODDIDDIIIDGOHHOOHHHHHHI"
private def w60 := readWord "ODDIDIIDDGOOHOHHORHHOHH"
private def w61 := readWord "ODGIDDIDIIGHOHOHHHHHHHH"
private def w62 := readWord "OOOOHODDIIIDDDDDDIRHORH"
private def w63 := readWord "OOOOHODDIIIIDGOHHOHHHHH"
private def w64 := readWord "ODDDDDDIDROOHHOOHOOHHHHI"
private def w65 := readWord "OOHOODDDDIDIDIDIIRHHOOHH"
private def w66 := readWord "OOHOOHODDIDDDDDDIIIRHHHI"
private def w67 := readWord "ODDIDDIIGHOHHHOOHOOHHOHHI"
private def w68 := readWord "ODDIDDIIGHOHHHOOHOOHOHHHH"
private def w69 := readWord "ODDIIDDGOOHOHOHOOHHHHHHII"
private def w70 := readWord "ODDIIDIIDGOHHHOOOHHOHHOHH"
private def w71 := readWord "ODGIDDIDIIDGOHHHOHHHHHHHH"
private def w72 := readWord "OOHOOHODDIDDDDIDIRHOHOHHI"
private def w73 := readWord "OOOODDDDIDDDIDIRHOHOHHORH"
private def w74 := readWord "ODDIDDDIDIDGOHOHHHHHHOHHHH"
private def w75 := readWord "ODGOHHIDIIGIDDIDIDDIRHORHH"
private def w76 := readWord "ODGOHHIDIIGIDGOHOHHORHHHHH"
private def w77 := readWord "ODGIDGOHHHHHHOHHIDIDDIIDIR"
private def w78 := readWord "OOOHOHODDDDDDDDIIRHHOHOHHH"
private def w79 := readWord "ODDIDDDDDDIDIDROOHOHHORHOHH"
private def w80 := readWord "ODGOHHIDIIDIDIDGOHOHHORHHHI"
private def w81 := readWord "ODGIDGIDGOHHHHOHHHHHHIDDIRH"
private def w82 := readWord "OOHOODDDDIDIDIDIRHOHOOHOHHI"
private def w83 := readWord "OOHOOHODDIIDDIDDDIRHOOHOHHI"
private def w84 := readWord "OOODDDDDDIIDIDROOHODDIRHORH"
private def w85 := readWord "OOOOOHODDIIIIIDDDDIIDIRHOHH"
private def w86 := readWord "ODGOHHOHODDIDDDDIDIIIRHHHIII"
private def w87 := readWord "ODGOHHIDIIDIDIIIIIGHOOHOHHOR"
private def w88 := readWord "OOHOOHODDIIDGIDDDDIIIRHHHIII"
private def w89 := readWord "OOOHOHODDIDDIDIDIDROOHOHOHHH"
private def w90 := readWord "OOOOHODDIIIIIDDDDDIDIRHOHOHH"
private def w91 := readWord "DDDDDIIIDGOHHOOHOOHHOHHHHOHHI"
private def w92 := readWord "ODDIDDDDDDIDDDIRHOOHOHHORHOHH"
private def w93 := readWord "ODGOHHHOODDDDIDIDIRHOHOOHHHHI"
private def w94 := readWord "ODGIDGOHHHHHHIDDIDDDIDIIIIRHH"
private def w95 := readWord "OODDDGIDDIDIIDIDIIRHHOOHHHOHH"
private def w96 := readWord "OOHOOHOODDDDIDIDDDIDDIRHORHHH"
private def w97 := readWord "OOOOHOOOHHHODDIDDIDIDROOHOHHI"
private def w98 := readWord "OOOOOOHODDIIIIIIDDDDIIDIRHOHH"
private def w99 := readWord "DDGIDDIDIIDROOOOOHOHOHHOOHHHHH"
private def w100 := readWord "OOHOOHODDIIDGIDDIDIIRHHOOHOHHI"
private def w101 := readWord "OOOOHODDIIIIIDDDDDDDIIRHHOHOHH"
private def w102 := readWord "OOOOODDDDDDIDDIIDIDDIRHORHHHHH"
private def w103 := readWord "OOOOOHODDDDDDIDDDDDIRHORHORHHH"
private def w104 := readWord "GHOODDDGIDDDDIIRDIDIRHOHOHHORH"
private def w105 := readWord "GIDGOHOHOHHODDDDIDIRHOHOHHHHII"
private def w106 := readWord "DDDDDDDDDIDROOHHOOHOHOHHOOHHHHH"
private def w107 := readWord "OODDDDIDIDDGOOHHHHHHOHHIDIIDIRH"
private def w108 := readWord "OOHOOHODDDDDDDDIDDIIRHHOHHHOHHI"
private def w109 := readWord "OOOHOODDDDDDIDDIDIRHOROOHOHOHHH"
private def w110 := readWord "DDDDDIIIDGIDGOHHHHHHHHOOHHOHOHHH"
private def w111 := readWord "OODDDGIDDDDIIIIDIRHOHHIGHOHHHHHH"
private def w112 := readWord "OOOHOHODDDDDDIDIIDDIRHOOOHHHOHHH"
private def w113 := readWord "OOOOHOOHODDDDDDDDIIDIRHOHHHOHHHH"
private def w114 := readWord "DDDDDIIIDDDGOOOHHOHHHHHOOHHHHOHHI"
private def w115 := readWord "OOOOHODDIIIIDDIDDDDIDIDROOHOHHORH"
private def w116 := readWord "OOOOHOHODDIDDDDIDDIDIRHOROOHOHOHH"
private def w117 := readWord "OOOHODDIIDDDDIDIDGOHOHHHHOHHHHHHII"
private def w118 := readWord "OOOHODDIIIDGIDGOHHHHHHHHIDDDIIDIRH"
private def w119 := readWord "DIDDGOOHHHOODDDDIDDDIIRHHOHOOHHHHHH"
private def w120 := readWord "ODGOHHIDIIGIDDIDIIGHOHOHHHOHOHHHHHH"
private def w121 := readWord "OOOOHOHODDIDDDDIDDIDIRHOHOHOHOHHHOH"
private def w122 := readWord "OOODDDDDDIIDIDGOHOHOHHHHIIDDDIRHORHI"
private def w123 := readWord "OOOOHODDIIIIDDIIIDIDDGOOHHHOOHHHHHHH"
private def w124 := readWord "OOOOHOHODDIDDIDIDIDDDIIRHHOHOOHOHOHH"
private def w125 := readWord "ODDIDDGIDGOHHIDIIGHOHOOHHHHHHOHHIDIRH"
private def w126 := readWord "OOOODDDGOOOOHHIDIIIIIDIDROOHODDIRHORH"
private def w127 := readWord "OOOOHOHODDIDDDDIDDIDIIRHHOOHOHOHOOHHH"
private def w128 := readWord "DIDDGOOHHHOODDDDIDDDIIRHHOHOOHHHHHOOHH"
private def w129 := readWord "ODDDDDGIDDIDIRHOHOHOOHODDIRHOOHOOHHHHI"
private def w130 := readWord "ODGOHHOOOHODDIDDDDIDDDIDIRHOHOHHORHHHH"
private def w131 := readWord "OOHOOHODDIDDDGIDDIDIDDIIRHHOHHHHOHOHHI"
private def w132 := readWord "OOOHOHODDIDGIDDDDIIRHHOHOHOOOHODDIIRHH"
private def w133 := readWord "OOOHOOHODDIIDGIDDDDIIRDIDROOHHOHOHOHHH"
private def w134 := readWord "OOOOHODDIIDDDGOOOHHIDIIIIDDDIRHORHOHHI"
private def w135 := readWord "ODDDDDDIDIDDGOOHHHHHHOOOHHIDIIIIDIRHOHH"
private def w136 := readWord "ODDIIDDGOOHOHOHHHHIDDDDDDIDIRHOHOHHHOHH"
private def w137 := readWord "ODDIIDIDDDGOOOHOHHORHODDDDIDIRHOHOHHHHI"
private def w138 := readWord "ODGOHHIDIIGHOHODDIDDIDDDIRHOOHOHHHOHHHHI"
private def w139 := readWord "OOHOOHODDIDDDGOOOHODDIIIIIDDIDDIRHORHHHR"
private def w140 := readWord "OOHOOHODDIIDGIDGIDDIDIDDIRHORHHHHOOHOHHI"
private def w141 := readWord "OOOOHOOODDDDDDIIDDDIDDIIRHHOHHHOHOHOHHHH"
private def w142 := readWord "OOOOOHODDIIIDDDGOOOHHIDIIIIDDDIRHORHOHHI"
private def w143 := readWord "DDGIDGOHHOOOHHHHHHIDDIDDDIIIDROOOHHOHOHHH"
private def w144 := readWord "OOHOODDDDIDIDDDIRHOOHOHOHHODDDDIDIRHOHOHHI"
private def w145 := readWord "OODDDDIDIDDGOOHHHHHHOHHIDIDDIIIIGHOOHHHHHHH"
private def w146 := readWord "OOHOOHODDIDDDDIDDDDDDDIIDIRHOHHHOHHHHOHOHHI"
private def w147 := readWord "OOOOHODDIIIDDDDIDDDIDGOHOOHHHHHHHHIDIIDIIRH"
private def w148 := readWord "OOHOODDDDDDIDDIDROOHHHOHOOHODDIRDIDIDROOHOHHI"
private def w149 := readWord "OOHOOHODDIDDDGOOOHODDIIIIIDDIDDIRHORHHHOHOHHI"
private def w150 := readWord "OOOHODDIIIDGOHHOOHHODDDDIDIDIDIRHOHOOHOHHHHII"
private def w151 := readWord "OOOODDDDIDDDIDIIDGOHHHOHHOHHIDIDROOHODDIRHORH"
private def w152 := readWord "ODDDDDDDDIDROOHHOOHOHOODDDDIDDDIIRHHOHOOHHHHHHH"
private def w153 := readWord "ODGOHHIDIIGHOHOODDDDIDIDIIIIIGHOOHOHHORHHOHHHHI"
private def w154 := readWord "OODDDGOOOHHIDIIIIDIDIDDGOOHHHHORHOOHHIDIDDIIRHI"
private def w155 := readWord "ODDIDIDDDGOOOHOHOHHODDDDIDIRHOHOHHHHIDDIDROOHHHH"
private def w156 := readWord "ODGOHHIDIIGHOHOODDDDIDIDIIIIIDGOHHOHOHHORHHOHHHHI"
private def w157 := readWord "OODDDDIDRODDIDGOHOOOOHHHHHHIDGIDDIDIIRHHOOHOHHHHI"
private def w158 := readWord "ODDIDIDDDDGOOOOHHHOHHODDDDIDIRHOHOHHHHIDDIDROOHHHH"
private def w159 := readWord "ODGOHHIDIDDIDDIDIDDGOOHHHHHOOHHIDDDIDROOHHOHHHHHHI"
private def w160 := readWord "ODGOHHIDIIGIDGOHOHHORHODDDDDDIIIIIDROOOHOHHHOHHHHI"
private def w161 := readWord "OOHODDIIDDIDDDGOOOHOOHHHHHHIIDGIDDIDIIRHHOOHOHHHHI"
private def w162 := readWord "OOOHOODDDDIDDDIDDIDROOHHHOHOHODDIDDIDIIRHHOOHOHOHHH"
private def w163 := readWord "OOOOHODDDDDDDDIDDIIDIRHOHHHOOOOOOOOHODDIIIIIIIRHHHI"
private def w164 := readWord "ODGOHHIDIIGIDGOHOHHOHHIDIDIDIDIIDDIIDGOHHHHHHHHHHHHI"
private def w165 := readWord "ODGOHHIDIIGIDGOHOHHORHODDDDDDIIIIDDIRHOOOHOHHHOHHHHI"
private def w166 := readWord "OOHODDIDDDDDDIRHOOHHOOOHODDIDDDDIDDDIDIRHOHOHHORHHHI"
private def w167 := readWord "OOOODDDDDDIIDDDDDIRHOOHHOHHOHODDIIDGOHHHHHOHHHHIIIII"
private def w168 := readWord "ODGOHHIDIIDIDDDDGOOOOHHHHORDIDIDIIDDIIDGOHHHHHHHHHHHHI"
private def w169 := readWord "ODGOHHIDIIGIDGOHOHHORHOODDDDDDIIDIIDDIRHOOOHHHHHOHHHHI"
private def w170 := readWord "OOODDDGOOOHHIDIIIIGIDDIDIDDIRHOOOOOHOHHHHOHHIDIDDIRHOR"
private def w171 := readWord "OOOHOODDDDIDDDIDDIDROOHHHOHOHOOHODDIRDIDIDIDROOHOHOHHH"
private def w172 := readWord "OOOOHOODDDDDDIDDDDIIRHHOHOHOHOHHOODDDDDDIIDIRHOHHHOHHHH"
private def w173 := readWord "ODDIDIDDGOOHHHHHODDIDDIIGHOHHHODDIIDDDIDIRHOHOHHOHHOHHHH"
private def w174 := readWord "OOOHODDIIDDDDDDIRHOOHHOOOOHODDIIDDDDIDDDIDIRHOHOHHORHHHI"
private def w175 := readWord "ODDIDGOHOOOHHHODDIDDIDIDROOHODDIRHOOHHIDIDDIIGHOHHHOHHHHI"
private def w176 := readWord "OOHOOODDDDIDDDIDDDIIRHHOHGHOHHOHOOHODDIIDDIDDDIRHORHOHOHHI"
private def w177 := readWord "OOOHOODDDDIDDDIDDDDIRHOOHHHOHOHOOHODDIRHODDDDDDIIRHHOHOHHH"
private def w178 := readWord "OOOOHODDIIIIDGOHHIDIIGIDGOHOHHORHOHHIDIDIDDIIIIGHOOHHHHHHH"
private def w179 := readWord "OOOODDDDIDDDDDIIRHHOHOHHOOODDDGOOOHHIDIIIIDIDROOHODDIRHORHHH"
private def w180 := readWord "OODDDDIDIDDGOOHHHHHHOHHIDIIDIIDGOHHHOODDDDIDIDIRHOHOOHHHHHHII"
private def w181 := readWord "ODGOHHOHODDIIDGOHHIDIIDIDDDIRHOOHOHOOOOHODDIIIIDDIDROOHHHHHHII"
private def w182 := readWord "OOHODDIIIGHOOOHHODDDDDDIDDIDROOHHHOHOOHODDIIDDIDIIRHHOOHOHHHHI"
private def w183 := readWord "OOHOODDDDIDDDIDGOHOOHHHHHHIIDDIDIDIDIDIDGOHOHHOHHHOHHHHIIDIIRH"
private def w184 := readWord "OOOHOODDDDDDIDDIDIRHOHOHOHOHGIDDDDIIRHHOHOHODDIDDDDIRHOOHHHOHHH"
private def w185 := readWord "OOHOODDDDIDIDDDIIGHOHHOHHHODDIDDIDIRHOHOHOHOOHODDIRHODDDDDDIIIRHHHI"
private def w186 := readWord "OOOHOODDDDDDIDDIDIRHOHOHOHOHHODDDGIDDIDIIDROOOOOHODDIIIIRHHHHOHOHHH"
private def w187 := readWord "OOOOODDDDDDIDDIDDIRHOOOOHOOOHHHODDIDDIDIDROOHODDIRHOOHHIDIIDIRHOHHI"
private def w188 := readWord "OOODDDGOOOHHIDIIIIDIDIIDDGOOHOHHOROOHODDIRHOOHHIDIIDIDDIIGHOHHHOHHHHIII"
private def w189 := readWord "ODDIDDGIDGOHHIDIIGHOHOOHHHHHHIIDDIDDIIGHOHHHODDIIDDDDDIIRHHOHOHHOHHOHHHH"
private def w190 := readWord "ODDIDDDDGOOOOHHIDIIIIIGHOOHOHHHHIDDDDIIDIIIDGOHHOOOHOHHHOHHHHIIIDDIDROOHHHH"
private def w191 := readWord "ODDIDDGIDGOHHIDIIGHOHOOHHHHHHIIDDIDDIIGHOHHHOOHODDIDDDDIDIIDIRHOHHHHOHHOHHHH"
private def w192 := readWord "OOHOODDDDIDIDDDIIGHOHHOHHHODDIDDIDIRHOHOHOHOOHODDIRHOODDDDDDIDDIIRHHOHHHOHHI"
private def w193 := readWord "OOOHODDDDDDDDIIDDDIDROOHHOHHOHOOHODDIIDGOHHIDIIDIDIDROOHOHOOOOHODDIIIRHHHIRH"
private def w194 := readWord "DDDIDDGOOHHOHHOHHIDDDIDIIDDGOOHOHHORHOHHIDDDIIIDROOOHHOHODDIDDDDIDIRHOHOHHHHI"
private def w195 := readWord "OOOOHOODDDDDDDDDDIDROOHHIDDDIDIDROOHODDIRHOOHHHOHOHOHHOODDDDDDIIDIRHOHHHOHHHH"
private def w196 := readWord "ODDIDDGIDGOHHIDIIGHOHOOHHHHHHIIDDIDDIIGHOHHHOOHODDIIDGOHHIDIIDDDIRHORHOHHOHHHH"
private def w197 := readWord "OOOODDDDIDDDIDIIIGHOOOOOHHHHHHIDGIDDIDIRHOROOHODDIRHOOODDDDIDDDIDIRHOHOHHORHHH"
private def w198 := readWord "OODDDDIDIDDGOOHHHHHHOHHIDIIDIIDGOHHIDIIGHOHOHOOHODDIRHOOODDDDIDDDIDIRHOHOHHORHHHH"
private def w199 := readWord "ODGOHHIDIIDIDDDDGOOOOHHIDIIIIIGHOOHOHHOHHHGIDDIDIIDDIRHOOOHHIDIIDDIIDGOHHHHHHHHHHHHI"
private def w200 := readWord "OODDDDIDIDDGOOHHHHHHOHHIDIIDIIDGOHHIDIIGHOHOHOOHODDIRHOOHHIDIIDIDDIDDIIGHOHHHOOHHHHHHI"
private def w201 := readWord "OOODDDDDDIIGHOHHOOOOHHIDIIIIDDDIIIIDGOHHOHHHOHHOOHHIDIIDIIGHOHODDIDDIDDDIRHOOHOHHHOHHHHIII"
private def w202 := readWord "ODGOHHODDDDIDIDIDDDIDROOHHOHOHOHOOHODDIDDDDIDRDIDROOHODDIRHOOOHHHOODDDDIDDDIIRHHOHOOHHHHHHII"
private def w203 := readWord "OOOHODDDDDDIDDDDDIIRHHOHOHHODDDGOOOHHIDIIIIGHOOHHOHHIDDDDDIRHOOHHIDIIDROOOOOOOHODDIIIIIIRHHHI"
private def w204 := readWord "OOODDDDDDIIDIDGOHOHOHHHHIIDIDIIGHOHOHOOHODDIRHOOHHIDIIDIDDIIDDGOOHOHOHHHHIDDDDDDIDIRHOHOHHHOHHHHIII"
private def w205 := readWord "ODDIDDGIDGOHHIDIIGHOHOOHHHHHHIIDDIDDIIGHOHHHOOHODDIDDDDIDIIDIRHOHHHHOHHOHHIDDDIDIDDGOOHHHHHHHHIDIDIR"
private def w206 := readWord "ODDIDIDGOHOHHHODDIDDIIGHOHHHOOHODDIIDGOHHIDIIDDDIRHORHOHHOHHIDDGOOHHIDIIIDIDIDDGOOHHHHORHOHHIDDDIIRH"
private def w207 := readWord "OOODDDDDDIIDROOOOHHIDIIDGOHHIDIIGHOHOHOOHODDIRHOOHHIDIIDIDDIIDDGOOHOHOHHHHIDDDDDDIDIRHOHOHHHOHHHHIII"
private def w208 := readWord "OOODDDGOOOHHIDIIIIGHODDIIDDIIDROOOOHOHHHHOHHIDIIDIIDDGOOHOHHHHIDGIDDIDIRHOHOHODDDDDDIDIRHOHOHHHOHHHHIII"
private def w209 := readWord "OOOOODDDDDDIDDIDDIRHOOOOHOOOHHHODDIDDIDIDROOHODDIRHOOHHIDIIDIIDGOHHHOODDDDIDIDIRHOHOOHHHHHHIIDDIDIDGOHOHHHOHHHHIII"
private def w210 := readWord "OOODDDDDDIIDIDGOHOHOHHHHIIDDDIRHOOHOOHODDIDDDDDDIIRHHOHOHHHHIDDIIDDGOOHOHOHOOHODDIRHOODDDDDDIIDIIIDROOOHHHHHOHHHHIII"
private def w211 := readWord "OOODDDDDDIIDIIDDGOOHOHHHHHHIDDDIIDGOHHHHOHODDIIDDIIDROOOOHOHHHHOHHIDIIDIIDDGOOHOHHHHIDGIDDIDIRHOHOHODDDDDDIDIRHOHOHHHOHHHHIII"
private def w212 := readWord "OODDDDDDIRHOOHHOOODDDDIDDDIDROOHHOHODDIIDGOHHIDIIGHOHOHHOHHIDDDIIIDIRHOHHODDDGOOOHHIDIIIIGHOOHHOHHIDDDDDIRHOOHHIDIDDIIRHHOHHHH"
private def w213 := readWord "OOODDDDDDIIGHOHHOOOOHHIDIIIIDIDIIDGOHHHOHOOHODDIRHOOHHIDIIDIIGIDGOHOHHOOHHIDIIGIDDIDIIIIIGHOOHOHHOHHHHHHIIDIDDIIIIGHOOHHHHHHII"
private def w214 := readWord "OOOOODDDDDDIDDIIDIRHOHHHODDIDGOHOOOHHHODDIDDIDIDROOHODDIRHOOHHIDIDDIIGHOHHHOHHHHIIIDDIDDDDIDDGOOHHOHOHHHHHOHODDIDDIDIDROOHODDIRHOOHHIDIDDIDDIIDGOHHHHHOOHHHHHHIII"
private def w215 := readWord "OOOODDDDIDDDIDIIDGOHHHOHHOHHIDIDROOHODDIRHODDDDIDIDGOHOHHHHOHHOHODDIDDDDIDIIRHHODDIDDIIGHOHHHOOHHHHHHIIIDDIDGOHOOOHHHODDIDDIDIDROOHODDIRHOOHHIDIDDIIGHOHHHOHHHHIII"
private def w216 := readWord "OOOODDDDIDDDIDIIDGOHHHOHHOHHIDIDROOHODDIRHODDDDIDIDGOHOHHHHOHHOHODDIDDDDIDIIRHHOOHOOHODDIIDGOHHIDIIDIDIDROOHODDIRHOOHOOHODDIIDGOHHIDIIGHOHOHHOHHIDDDIIIDIIIRHHHOHHHH"
private def w217 := readWord "OOODDDDDDIIDIIDDGOOHOHHHHHHOOOHHIDIDDDDDDIIIRHHHOOHOOHODDDDDDDDIIDIRHOHHHOHHHHODDDGOOOHHIDIIIIDDDIIRHHOHOODDDGOOOHHIDIIIIGHOOHHOHHIDDDIDIIGHOHOHHOHHIDDDIIDDIIIIRHHHHOHHHH"
private def w218 := readWord "OOOOOODDDDIDDDDDIRHOOHHOHODDIIDGOHHIDIIDIDIDROOHODDIRHOOHOOHODDIIDGOHHIDIIGHOHOHHOHHIDDDIIIDIIIIDGOHHOHHOHHHHHHIIIIDDIDGOHOOOHHHODDIDDIDIDROOHODDIRHOOHHIDIDDIIGHOHHHOHHHHIII"
private def w219 := readWord "OOOOODDDDDDIDDIDDIRHOOOOHOOOHHHODDIDDIDIDROOHODDIRHOOHHOHODDIIDGIDDIDIRHOROOHODDIRHODDDDIDIIGHOHOHHOOHHOHODDIDDDDIDIIRHHOOHODDIIDGOHHHHHOHHHHIIIIIDGOHHIDIIGHOHODDIDDIDDDIRHOOHOHHHOHHHHIII"

private def routeCheck (a s C : ℕ) (w : List ℕ) :=
  checkLightRoute a s C w
private abbrev test := accepts routeCheck 869
private theorem two_ok {x y : Tree} {a s : ℕ}
    (hx : test x a (2*s)=true) (hy : test y (a+s) (2*s)=true) :
    test (.two x y) a s=true := by
  change (test x a (2*s) && test y (a+s) (2*s))=true
  simp only [hx,hy,Bool.true_and]

private theorem three_ok {x y z : Tree} {a s : ℕ}
    (hx : test x a (3*s)=true) (hy : test y (a+s) (3*s)=true)
    (hz : test z (a+2*s) (3*s)=true) : test (.three x y z) a s=true := by
  change ((test x a (3*s) && test y (a+s) (3*s)) && test z (a+2*s) (3*s))=true
  simp only [hx,hy,hz,Bool.true_and]

private def segment2_2 : Tree :=
  (.leaf w0)

private def segment16_3 : Tree :=
  (.leaf w5)

private def segment48_11 : Tree :=
  (.leaf w1)

private def segment144_27 : Tree :=
  (.two (.three (.three (.two (.leaf w182) (.two (.leaf w11) (.three (.leaf w57) (.leaf w50) (.leaf w50)))) (.two (.two (.leaf w72) (.leaf w11)) (.leaf w176)) (.leaf w183)) (.three (.leaf w144) (.leaf w173) (.leaf w71)) (.three (.leaf w183) (.leaf w183) (.leaf w158))) (.three (.three (.leaf w6) (.leaf w6) (.leaf w6)) (.three (.leaf w6) (.leaf w6) (.leaf w6)) (.three (.leaf w6) (.leaf w6) (.leaf w6))))

private def segment432_75 : Tree :=
  (.three (.leaf w206) (.two (.two (.two (.three (.leaf w9) (.leaf w83) (.leaf w139)) (.leaf w11)) (.leaf w4)) (.leaf w4)) (.two (.leaf w4) (.two (.leaf w190) (.leaf w4))))

private def segment432_219 : Tree :=
  (.two (.three (.two (.leaf w4) (.two (.three (.two (.three (.leaf w10) (.leaf w46) (.leaf w46)) (.leaf w4)) (.leaf w146) (.leaf w46)) (.leaf w11))) (.leaf w155) (.two (.leaf w157) (.two (.leaf w11) (.leaf w149)))) (.three (.leaf w6) (.leaf w4) (.leaf w4)))

private def segment432_363 : Tree :=
  (.two (.three (.leaf w4) (.leaf w6) (.leaf w4)) (.three (.leaf w61) (.two (.two (.leaf w88) (.leaf w11)) (.leaf w4)) (.two (.two (.three (.leaf w4) (.leaf w4) (.leaf w60)) (.three (.leaf w60) (.leaf w4) (.leaf w4))) (.two (.leaf w131) (.leaf w11)))))

private def segment144_75 : Tree := .three segment432_75 segment432_219 segment432_363

private def segment432_123 : Tree :=
  (.three (.two (.leaf w196) (.leaf w6)) (.leaf w205) (.two (.two (.leaf w161) (.two (.three (.leaf w100) (.two (.leaf w16) (.three (.leaf w100) (.leaf w100) (.leaf w65))) (.leaf w100)) (.leaf w11))) (.leaf w6)))

private def segment432_267 : Tree :=
  (.two (.three (.leaf w6) (.leaf w6) (.leaf w6)) (.three (.two (.two (.leaf w11) (.three (.leaf w26) (.two (.leaf w16) (.leaf w96)) (.leaf w56))) (.two (.leaf w125) (.three (.two (.leaf w81) (.three (.leaf w26) (.leaf w82) (.leaf w26))) (.leaf w56) (.leaf w26)))) (.two (.leaf w161) (.two (.leaf w11) (.three (.leaf w74) (.two (.leaf w96) (.leaf w16)) (.leaf w140)))) (.leaf w191)))

private def segment432_411 : Tree :=
  (.three (.two (.leaf w148) (.leaf w6)) (.two (.leaf w6) (.leaf w189)) (.leaf w33))

private def segment144_123 : Tree := .three segment432_123 segment432_267 segment432_411

private def segment48_27 : Tree := .three segment144_27 segment144_75 segment144_123

private def segment144_43 : Tree :=
  (.three (.two (.three (.leaf w6) (.leaf w6) (.leaf w6)) (.three (.leaf w136) (.two (.two (.leaf w11) (.three (.leaf w108) (.leaf w45) (.leaf w108))) (.leaf w41)) (.leaf w192))) (.three (.two (.two (.two (.leaf w11) (.three (.leaf w66) (.leaf w108) (.leaf w66))) (.leaf w41)) (.leaf w6)) (.leaf w166) (.two (.leaf w185) (.leaf w6))) (.two (.three (.leaf w6) (.leaf w6) (.leaf w6)) (.three (.leaf w192) (.leaf w32) (.two (.two (.leaf w11) (.leaf w108)) (.leaf w41)))))

private def segment144_91 : Tree :=
  (.three (.leaf w15) (.three (.leaf w15) (.leaf w15) (.two (.leaf w6) (.two (.leaf w41) (.two (.three (.leaf w15) (.leaf w15) (.two (.leaf w16) (.leaf w44))) (.leaf w11))))) (.three (.leaf w15) (.two (.leaf w6) (.two (.two (.leaf w11) (.three (.two (.leaf w16) (.leaf w44)) (.leaf w15) (.leaf w15))) (.leaf w41))) (.leaf w15)))

private def segment144_139 : Tree :=
  (.leaf w3)

private def segment48_43 : Tree := .three segment144_43 segment144_91 segment144_139

private def segment16_11 : Tree := .three segment48_11 segment48_27 segment48_43

private def segment8_3 : Tree := .two segment16_3 segment16_11

private def segment432_7 : Tree :=
  (.three (.leaf w31) (.two (.leaf w7) (.two (.leaf w118) (.leaf w162))) (.two (.two (.two (.leaf w150) (.three (.leaf w31) (.leaf w31) (.two (.leaf w133) (.leaf w18)))) (.two (.leaf w12) (.leaf w132))) (.leaf w7)))

private def segment432_151 : Tree :=
  (.two (.three (.leaf w7) (.leaf w7) (.leaf w7)) (.two (.two (.three (.leaf w132) (.leaf w132) (.leaf w89)) (.three (.leaf w12) (.leaf w12) (.leaf w12))) (.three (.two (.three (.leaf w109) (.leaf w129) (.leaf w109)) (.leaf w150)) (.two (.leaf w150) (.leaf w186)) (.leaf w171))))

private def segment432_295 : Tree :=
  (.two (.three (.leaf w174) (.leaf w203) (.two (.leaf w184) (.two (.leaf w12) (.leaf w132)))) (.three (.leaf w7) (.leaf w7) (.leaf w7)))

private def segment144_7 : Tree := .three segment432_7 segment432_151 segment432_295

private def segment432_55 : Tree :=
  (.two (.three (.leaf w7) (.leaf w7) (.leaf w7)) (.three (.two (.two (.leaf w150) (.three (.leaf w22) (.leaf w64) (.leaf w22))) (.two (.leaf w12) (.leaf w112))) (.leaf w22) (.leaf w22)))

private def segment432_199 : Tree :=
  (.three (.two (.leaf w22) (.leaf w7)) (.two (.leaf w7) (.leaf w22)) (.leaf w8))

private def segment432_343 : Tree :=
  (.two (.three (.leaf w7) (.leaf w7) (.leaf w7)) (.three (.two (.two (.leaf w12) (.leaf w132)) (.two (.three (.two (.leaf w18) (.three (.leaf w22) (.leaf w22) (.leaf w104))) (.leaf w22) (.leaf w22)) (.leaf w117))) (.leaf w22) (.leaf w22)))

private def segment144_55 : Tree := .three segment432_55 segment432_199 segment432_343

private def segment144_103 : Tree :=
  (.leaf w3)

private def segment48_7 : Tree := .three segment144_7 segment144_55 segment144_103

private def segment48_23 : Tree :=
  (.leaf w1)

private def segment144_39 : Tree :=
  (.three (.three (.leaf w4) (.leaf w4) (.two (.two (.two (.leaf w12) (.leaf w78)) (.leaf w93)) (.leaf w7))) (.leaf w4) (.three (.two (.two (.two (.leaf w78) (.leaf w12)) (.leaf w93)) (.leaf w7)) (.leaf w4) (.leaf w4)))

private def segment432_87 : Tree :=
  (.two (.three (.leaf w7) (.leaf w7) (.leaf w7)) (.three (.two (.two (.leaf w12) (.leaf w78)) (.leaf w93)) (.two (.leaf w93) (.two (.leaf w12) (.leaf w78))) (.leaf w38)))

private def segment432_231 : Tree :=
  (.two (.three (.leaf w164) (.two (.two (.leaf w78) (.leaf w12)) (.leaf w93)) (.two (.leaf w93) (.two (.leaf w78) (.leaf w12)))) (.three (.leaf w7) (.leaf w7) (.leaf w7)))

private def segment432_375 : Tree :=
  (.three (.two (.leaf w7) (.two (.two (.leaf w12) (.leaf w78)) (.leaf w93))) (.two (.two (.leaf w80) (.two (.leaf w78) (.leaf w12))) (.leaf w7)) (.leaf w212))

private def segment144_87 : Tree := .three segment432_87 segment432_231 segment432_375

private def segment288_135 : Tree :=
  (.three (.three (.two (.two (.leaf w12) (.leaf w78)) (.leaf w48)) (.leaf w193) (.two (.two (.leaf w78) (.leaf w12)) (.leaf w177))) (.two (.three (.leaf w48) (.leaf w48) (.leaf w93)) (.two (.three (.leaf w12) (.leaf w12) (.leaf w12)) (.three (.leaf w78) (.leaf w78) (.leaf w78)))) (.two (.two (.three (.leaf w78) (.leaf w78) (.three (.two (.leaf w17) (.leaf w51)) (.leaf w78) (.leaf w78))) (.three (.leaf w12) (.leaf w12) (.leaf w12))) (.three (.leaf w48) (.leaf w48) (.leaf w48))))

private def segment288_279 : Tree :=
  (.three (.three (.leaf w7) (.leaf w7) (.leaf w7)) (.three (.leaf w7) (.leaf w7) (.leaf w7)) (.three (.leaf w7) (.leaf w7) (.leaf w7)))

private def segment144_135 : Tree := .two segment288_135 segment288_279

private def segment48_39 : Tree := .three segment144_39 segment144_87 segment144_135

private def segment16_7 : Tree := .three segment48_7 segment48_23 segment48_39

private def segment5184_15 : Tree :=
  (.leaf w13)

private def segment10368_2607 : Tree :=
  (.three (.leaf w147) (.two (.leaf w19) (.leaf w121)) (.two (.leaf w121) (.leaf w19)))

private def segment62208_7791 : Tree :=
  (.leaf w77)

private def segment373248_38895 : Tree :=
  (.three (.leaf w101) (.two (.leaf w76) (.two (.three (.leaf w95) (.two (.leaf w28) (.leaf w97)) (.two (.leaf w97) (.leaf w28))) (.leaf w76))) (.two (.two (.leaf w76) (.three (.two (.leaf w28) (.leaf w97)) (.two (.leaf w97) (.leaf w28)) (.leaf w40))) (.leaf w76)))

private def segment373248_163311 : Tree :=
  (.two (.three (.leaf w76) (.leaf w76) (.leaf w76)) (.two (.three (.three (.leaf w43) (.leaf w87) (.two (.leaf w97) (.leaf w28))) (.two (.three (.leaf w28) (.leaf w28) (.leaf w28)) (.three (.leaf w97) (.leaf w97) (.leaf w97))) (.two (.three (.leaf w97) (.leaf w97) (.leaf w97)) (.three (.leaf w28) (.leaf w28) (.leaf w28)))) (.three (.leaf w76) (.leaf w76) (.leaf w76))))

private def segment373248_287727 : Tree :=
  (.three (.leaf w47) (.two (.leaf w76) (.two (.leaf w76) (.two (.three (.leaf w28) (.leaf w28) (.leaf w28)) (.three (.leaf w97) (.leaf w97) (.leaf w97))))) (.two (.two (.two (.three (.leaf w28) (.leaf w28) (.leaf w28)) (.three (.leaf w97) (.leaf w97) (.leaf w97))) (.leaf w76)) (.leaf w76)))

private def segment124416_38895 : Tree := .three segment373248_38895 segment373248_163311 segment373248_287727

private def segment124416_101103 : Tree :=
  (.three (.leaf w76) (.leaf w76) (.leaf w76))

private def segment62208_38895 : Tree := .two segment124416_38895 segment124416_101103

private def segment31104_7791 : Tree := .two segment62208_7791 segment62208_38895

private def segment31104_18159 : Tree :=
  (.leaf w147)

private def segment31104_28527 : Tree :=
  (.two (.three (.leaf w77) (.two (.leaf w113) (.leaf w23)) (.leaf w77)) (.three (.two (.leaf w76) (.three (.two (.leaf w76) (.two (.three (.leaf w90) (.leaf w37) (.leaf w37)) (.leaf w76))) (.two (.two (.leaf w76) (.three (.leaf w37) (.leaf w90) (.leaf w37))) (.leaf w76)) (.leaf w37))) (.leaf w123) (.two (.leaf w76) (.three (.leaf w115) (.leaf w94) (.two (.two (.leaf w76) (.three (.leaf w75) (.leaf w75) (.two (.leaf w28) (.leaf w97)))) (.leaf w76))))))

private def segment10368_7791 : Tree := .three segment31104_7791 segment31104_18159 segment31104_28527

private def segment5184_2607 : Tree := .two segment10368_2607 segment10368_7791

private def segment2592_15 : Tree := .two segment5184_15 segment5184_2607

private def segment2592_879 : Tree :=
  (.leaf w199)

private def segment2592_1743 : Tree :=
  (.leaf w217)

private def segment864_15 : Tree := .three segment2592_15 segment2592_879 segment2592_1743

private def segment5184_303 : Tree :=
  (.leaf w42)

private def segment5184_2031 : Tree :=
  (.two (.two (.three (.three (.leaf w120) (.leaf w120) (.leaf w52)) (.leaf w120) (.leaf w120)) (.three (.two (.three (.leaf w113) (.leaf w113) (.leaf w113)) (.three (.leaf w23) (.leaf w23) (.leaf w23))) (.leaf w130) (.leaf w130))) (.two (.three (.leaf w116) (.leaf w124) (.leaf w116)) (.three (.leaf w19) (.leaf w19) (.leaf w19))))

private def segment5184_3759 : Tree :=
  (.two (.two (.three (.leaf w19) (.leaf w19) (.leaf w19)) (.three (.leaf w116) (.leaf w121) (.leaf w116))) (.two (.three (.leaf w120) (.leaf w120) (.leaf w120)) (.three (.leaf w130) (.leaf w130) (.three (.two (.leaf w23) (.leaf w113)) (.leaf w39) (.two (.leaf w23) (.leaf w113))))))

private def segment1728_303 : Tree := .three segment5184_303 segment5184_2031 segment5184_3759

private def segment1728_1167 : Tree :=
  (.three (.leaf w13) (.leaf w13) (.leaf w13))

private def segment864_303 : Tree := .two segment1728_303 segment1728_1167

private def segment864_591 : Tree :=
  (.three (.leaf w197) (.leaf w80) (.leaf w179))

private def segment288_15 : Tree := .three segment864_15 segment864_303 segment864_591

private def segment288_159 : Tree :=
  (.three (.two (.three (.leaf w80) (.two (.leaf w29) (.three (.leaf w80) (.leaf w103) (.leaf w80))) (.two (.leaf w103) (.leaf w29))) (.three (.leaf w165) (.leaf w181) (.leaf w156))) (.three (.leaf w211) (.two (.leaf w208) (.leaf w181)) (.leaf w168)) (.three (.leaf w214) (.two (.leaf w86) (.two (.leaf w29) (.leaf w49))) (.two (.two (.leaf w103) (.leaf w29)) (.leaf w159))))

private def segment144_15 : Tree := .two segment288_15 segment288_159

private def segment144_63 : Tree :=
  (.three (.three (.leaf w202) (.two (.leaf w151) (.leaf w216)) (.two (.two (.leaf w151) (.leaf w153)) (.leaf w151))) (.two (.three (.leaf w151) (.leaf w73) (.leaf w151)) (.two (.three (.leaf w169) (.leaf w160) (.leaf w53)) (.three (.leaf w151) (.leaf w151) (.leaf w73)))) (.two (.three (.leaf w215) (.two (.leaf w218) (.leaf w188)) (.two (.leaf w151) (.leaf w169))) (.three (.leaf w151) (.leaf w151) (.two (.leaf w13) (.two (.leaf w195) (.three (.leaf w126) (.leaf w152) (.leaf w58)))))))

private def segment288_111 : Tree :=
  (.three (.three (.leaf w4) (.two (.leaf w13) (.two (.three (.leaf w4) (.leaf w4) (.leaf w122)) (.three (.leaf w122) (.leaf w4) (.leaf w4)))) (.leaf w4)) (.three (.leaf w4) (.leaf w4) (.leaf w4)) (.three (.leaf w4) (.two (.leaf w13) (.two (.three (.leaf w4) (.leaf w54) (.leaf w4)) (.three (.leaf w4) (.leaf w4) (.leaf w54)))) (.leaf w4)))

private def segment288_255 : Tree :=
  (.three (.three (.two (.leaf w138) (.two (.three (.leaf w54) (.leaf w4) (.leaf w4)) (.leaf w29))) (.leaf w207) (.leaf w204)) (.three (.two (.two (.leaf w4) (.leaf w29)) (.leaf w138)) (.two (.leaf w138) (.two (.leaf w4) (.leaf w29))) (.leaf w204)) (.three (.leaf w204) (.leaf w210) (.two (.leaf w138) (.two (.leaf w4) (.leaf w29)))))

private def segment144_111 : Tree := .two segment288_111 segment288_255

private def segment48_15 : Tree := .three segment144_15 segment144_63 segment144_111

private def segment144_31 : Tree :=
  (.leaf w3)

private def segment432_79 : Tree :=
  (.three (.leaf w180) (.two (.leaf w194) (.two (.leaf w13) (.two (.three (.leaf w145) (.leaf w145) (.leaf w137)) (.three (.leaf w137) (.two (.three (.leaf w62) (.leaf w70) (.leaf w62)) (.leaf w63)) (.two (.leaf w63) (.three (.leaf w59) (.leaf w62) (.two (.three (.leaf w59) (.leaf w59) (.leaf w21)) (.three (.leaf w21) (.leaf w59) (.leaf w59))))))))) (.two (.two (.leaf w178) (.leaf w13)) (.leaf w213)))

private def segment1296_223 : Tree :=
  (.two (.two (.two (.leaf w29) (.three (.two (.three (.leaf w31) (.two (.three (.leaf w31) (.leaf w31) (.two (.two (.three (.leaf w31) (.leaf w55) (.leaf w31)) (.three (.leaf w31) (.leaf w31) (.leaf w55))) (.two (.leaf w30) (.three (.leaf w31) (.leaf w55) (.leaf w31))))) (.leaf w24)) (.leaf w31)) (.three (.leaf w31) (.leaf w31) (.leaf w106))) (.leaf w31) (.leaf w31))) (.leaf w200)) (.two (.two (.leaf w198) (.three (.leaf w31) (.two (.leaf w19) (.leaf w127)) (.leaf w31))) (.leaf w13)))

private def segment1296_655 : Tree :=
  (.leaf w31)

private def segment1296_1087 : Tree :=
  (.leaf w107)

private def segment432_223 : Tree := .three segment1296_223 segment1296_655 segment1296_1087

private def segment2592_367 : Tree :=
  (.two (.leaf w163) (.leaf w13))

private def segment10368_1663 : Tree :=
  (.leaf w167)

private def segment31104_6847 : Tree :=
  (.leaf w135)

private def segment31104_17215 : Tree :=
  (.two (.leaf w35) (.two (.three (.leaf w114) (.three (.leaf w84) (.leaf w114) (.leaf w84)) (.three (.leaf w84) (.leaf w92) (.leaf w84))) (.three (.three (.leaf w92) (.leaf w84) (.leaf w84)) (.three (.leaf w84) (.leaf w25) (.leaf w84)) (.three (.leaf w84) (.leaf w84) (.two (.leaf w68) (.two (.three (.leaf w14) (.leaf w84) (.leaf w84)) (.three (.leaf w84) (.leaf w14) (.leaf w84))))))))

private def segment31104_27583 : Tree :=
  (.two (.two (.three (.three (.leaf w102) (.leaf w20) (.leaf w102)) (.three (.leaf w111) (.leaf w102) (.leaf w98)) (.three (.leaf w102) (.leaf w79) (.leaf w102))) (.three (.three (.leaf w79) (.leaf w91) (.leaf w91)) (.three (.leaf w91) (.leaf w91) (.leaf w20)) (.leaf w91))) (.leaf w35))

private def segment10368_6847 : Tree := .three segment31104_6847 segment31104_17215 segment31104_27583

private def segment5184_1663 : Tree := .two segment10368_1663 segment10368_6847

private def segment31104_4255 : Tree :=
  (.two (.two (.three (.leaf w67) (.leaf w67) (.leaf w67)) (.three (.three (.leaf w102) (.leaf w79) (.leaf w99)) (.three (.leaf w20) (.leaf w102) (.leaf w102)) (.three (.leaf w102) (.leaf w85) (.leaf w110)))) (.two (.three (.three (.leaf w102) (.leaf w85) (.leaf w111)) (.three (.leaf w79) (.leaf w102) (.leaf w102)) (.three (.leaf w102) (.leaf w102) (.leaf w20))) (.three (.leaf w24) (.leaf w24) (.leaf w24))))

private def segment31104_14623 : Tree :=
  (.leaf w135)

private def segment31104_24991 : Tree :=
  (.two (.leaf w143) (.two (.three (.leaf w24) (.leaf w24) (.leaf w24)) (.three (.three (.leaf w25) (.leaf w84) (.leaf w84)) (.three (.leaf w84) (.two (.leaf w69) (.two (.three (.leaf w84) (.leaf w14) (.leaf w84)) (.three (.leaf w84) (.leaf w84) (.leaf w14)))) (.leaf w84)) (.three (.leaf w84) (.leaf w92) (.leaf w84)))))

private def segment10368_4255 : Tree := .three segment31104_4255 segment31104_14623 segment31104_24991

private def segment10368_9439 : Tree :=
  (.leaf w29)

private def segment5184_4255 : Tree := .two segment10368_4255 segment10368_9439

private def segment2592_1663 : Tree := .two segment5184_1663 segment5184_4255

private def segment1296_367 : Tree := .two segment2592_367 segment2592_1663

private def segment1296_799 : Tree :=
  (.leaf w180)

private def segment1296_1231 : Tree :=
  (.leaf w180)

private def segment432_367 : Tree := .three segment1296_367 segment1296_799 segment1296_1231

private def segment144_79 : Tree := .three segment432_79 segment432_223 segment432_367

private def segment432_127 : Tree :=
  (.two (.three (.leaf w219) (.leaf w119) (.leaf w201)) (.two (.two (.three (.leaf w27) (.leaf w105) (.leaf w27)) (.three (.two (.three (.leaf w128) (.leaf w128) (.leaf w128)) (.three (.leaf w27) (.leaf w27) (.leaf w27))) (.leaf w172) (.leaf w172))) (.three (.leaf w13) (.leaf w13) (.leaf w13))))

private def segment432_271 : Tree :=
  (.two (.two (.three (.leaf w13) (.leaf w13) (.leaf w13)) (.two (.three (.leaf w172) (.three (.leaf w134) (.leaf w36) (.leaf w134)) (.three (.leaf w134) (.leaf w134) (.two (.leaf w27) (.leaf w141)))) (.three (.leaf w27) (.three (.leaf w134) (.leaf w27) (.leaf w27)) (.leaf w27)))) (.three (.two (.leaf w175) (.two (.leaf w29) (.leaf w34))) (.leaf w187) (.two (.leaf w175) (.two (.three (.leaf w34) (.leaf w34) (.leaf w142)) (.leaf w29)))))

private def segment432_415 : Tree :=
  (.three (.leaf w8) (.two (.leaf w154) (.leaf w209)) (.two (.two (.leaf w175) (.leaf w170)) (.two (.leaf w13) (.two (.leaf w27) (.leaf w172)))))

private def segment144_127 : Tree := .three segment432_127 segment432_271 segment432_415

private def segment48_31 : Tree := .three segment144_31 segment144_79 segment144_127

private def segment48_47 : Tree :=
  (.leaf w1)

private def segment16_15 : Tree := .three segment48_15 segment48_31 segment48_47

private def segment8_7 : Tree := .two segment16_7 segment16_15

private def segment4_3 : Tree := .two segment8_3 segment8_7

private def segment4_5 : Tree :=
  (.leaf w2)

private def segment2_3 : Tree := .two segment4_3 segment4_5

private def segment1_2 : Tree := .two segment2_2 segment2_3

private theorem verified2_2 : test segment2_2 2 2=true := by decide +kernel
private theorem verified16_3 : test segment16_3 3 16=true := by decide +kernel
private theorem verified48_11 : test segment48_11 11 48=true := by decide +kernel
private theorem verified144_27 : test segment144_27 27 144=true := by decide +kernel
private theorem verified432_75 : test segment432_75 75 432=true := by decide +kernel
private theorem verified432_219 : test segment432_219 219 432=true := by decide +kernel
private theorem verified432_363 : test segment432_363 363 432=true := by decide +kernel
private theorem verified144_75 : test segment144_75 75 144=true := three_ok verified432_75 verified432_219 verified432_363
private theorem verified432_123 : test segment432_123 123 432=true := by decide +kernel
private theorem verified432_267 : test segment432_267 267 432=true := by decide +kernel
private theorem verified432_411 : test segment432_411 411 432=true := by decide +kernel
private theorem verified144_123 : test segment144_123 123 144=true := three_ok verified432_123 verified432_267 verified432_411
private theorem verified48_27 : test segment48_27 27 48=true := three_ok verified144_27 verified144_75 verified144_123
private theorem verified144_43 : test segment144_43 43 144=true := by decide +kernel
private theorem verified144_91 : test segment144_91 91 144=true := by decide +kernel
private theorem verified144_139 : test segment144_139 139 144=true := by decide +kernel
private theorem verified48_43 : test segment48_43 43 48=true := three_ok verified144_43 verified144_91 verified144_139
private theorem verified16_11 : test segment16_11 11 16=true := three_ok verified48_11 verified48_27 verified48_43
private theorem verified8_3 : test segment8_3 3 8=true := two_ok verified16_3 verified16_11
private theorem verified432_7 : test segment432_7 7 432=true := by decide +kernel
private theorem verified432_151 : test segment432_151 151 432=true := by decide +kernel
private theorem verified432_295 : test segment432_295 295 432=true := by decide +kernel
private theorem verified144_7 : test segment144_7 7 144=true := three_ok verified432_7 verified432_151 verified432_295
private theorem verified432_55 : test segment432_55 55 432=true := by decide +kernel
private theorem verified432_199 : test segment432_199 199 432=true := by decide +kernel
private theorem verified432_343 : test segment432_343 343 432=true := by decide +kernel
private theorem verified144_55 : test segment144_55 55 144=true := three_ok verified432_55 verified432_199 verified432_343
private theorem verified144_103 : test segment144_103 103 144=true := by decide +kernel
private theorem verified48_7 : test segment48_7 7 48=true := three_ok verified144_7 verified144_55 verified144_103
private theorem verified48_23 : test segment48_23 23 48=true := by decide +kernel
private theorem verified144_39 : test segment144_39 39 144=true := by decide +kernel
private theorem verified432_87 : test segment432_87 87 432=true := by decide +kernel
private theorem verified432_231 : test segment432_231 231 432=true := by decide +kernel
private theorem verified432_375 : test segment432_375 375 432=true := by decide +kernel
private theorem verified144_87 : test segment144_87 87 144=true := three_ok verified432_87 verified432_231 verified432_375
private theorem verified288_135 : test segment288_135 135 288=true := by decide +kernel
private theorem verified288_279 : test segment288_279 279 288=true := by decide +kernel
private theorem verified144_135 : test segment144_135 135 144=true := two_ok verified288_135 verified288_279
private theorem verified48_39 : test segment48_39 39 48=true := three_ok verified144_39 verified144_87 verified144_135
private theorem verified16_7 : test segment16_7 7 16=true := three_ok verified48_7 verified48_23 verified48_39
private theorem verified5184_15 : test segment5184_15 15 5184=true := by decide +kernel
private theorem verified10368_2607 : test segment10368_2607 2607 10368=true := by decide +kernel
private theorem verified62208_7791 : test segment62208_7791 7791 62208=true := by decide +kernel
private theorem verified373248_38895 : test segment373248_38895 38895 373248=true := by decide +kernel
private theorem verified373248_163311 : test segment373248_163311 163311 373248=true := by decide +kernel
private theorem verified373248_287727 : test segment373248_287727 287727 373248=true := by decide +kernel
private theorem verified124416_38895 : test segment124416_38895 38895 124416=true := three_ok verified373248_38895 verified373248_163311 verified373248_287727
private theorem verified124416_101103 : test segment124416_101103 101103 124416=true := by decide +kernel
private theorem verified62208_38895 : test segment62208_38895 38895 62208=true := two_ok verified124416_38895 verified124416_101103
private theorem verified31104_7791 : test segment31104_7791 7791 31104=true := two_ok verified62208_7791 verified62208_38895
private theorem verified31104_18159 : test segment31104_18159 18159 31104=true := by decide +kernel
private theorem verified31104_28527 : test segment31104_28527 28527 31104=true := by decide +kernel
private theorem verified10368_7791 : test segment10368_7791 7791 10368=true := three_ok verified31104_7791 verified31104_18159 verified31104_28527
private theorem verified5184_2607 : test segment5184_2607 2607 5184=true := two_ok verified10368_2607 verified10368_7791
private theorem verified2592_15 : test segment2592_15 15 2592=true := two_ok verified5184_15 verified5184_2607
private theorem verified2592_879 : test segment2592_879 879 2592=true := by decide +kernel
private theorem verified2592_1743 : test segment2592_1743 1743 2592=true := by decide +kernel
private theorem verified864_15 : test segment864_15 15 864=true := three_ok verified2592_15 verified2592_879 verified2592_1743
private theorem verified5184_303 : test segment5184_303 303 5184=true := by decide +kernel
private theorem verified5184_2031 : test segment5184_2031 2031 5184=true := by decide +kernel
private theorem verified5184_3759 : test segment5184_3759 3759 5184=true := by decide +kernel
private theorem verified1728_303 : test segment1728_303 303 1728=true := three_ok verified5184_303 verified5184_2031 verified5184_3759
private theorem verified1728_1167 : test segment1728_1167 1167 1728=true := by decide +kernel
private theorem verified864_303 : test segment864_303 303 864=true := two_ok verified1728_303 verified1728_1167
private theorem verified864_591 : test segment864_591 591 864=true := by decide +kernel
private theorem verified288_15 : test segment288_15 15 288=true := three_ok verified864_15 verified864_303 verified864_591
private theorem verified288_159 : test segment288_159 159 288=true := by decide +kernel
private theorem verified144_15 : test segment144_15 15 144=true := two_ok verified288_15 verified288_159
private theorem verified144_63 : test segment144_63 63 144=true := by decide +kernel
private theorem verified288_111 : test segment288_111 111 288=true := by decide +kernel
private theorem verified288_255 : test segment288_255 255 288=true := by decide +kernel
private theorem verified144_111 : test segment144_111 111 144=true := two_ok verified288_111 verified288_255
private theorem verified48_15 : test segment48_15 15 48=true := three_ok verified144_15 verified144_63 verified144_111
private theorem verified144_31 : test segment144_31 31 144=true := by decide +kernel
private theorem verified432_79 : test segment432_79 79 432=true := by decide +kernel
private theorem verified1296_223 : test segment1296_223 223 1296=true := by decide +kernel
private theorem verified1296_655 : test segment1296_655 655 1296=true := by decide +kernel
private theorem verified1296_1087 : test segment1296_1087 1087 1296=true := by decide +kernel
private theorem verified432_223 : test segment432_223 223 432=true := three_ok verified1296_223 verified1296_655 verified1296_1087
private theorem verified2592_367 : test segment2592_367 367 2592=true := by decide +kernel
private theorem verified10368_1663 : test segment10368_1663 1663 10368=true := by decide +kernel
private theorem verified31104_6847 : test segment31104_6847 6847 31104=true := by decide +kernel
private theorem verified31104_17215 : test segment31104_17215 17215 31104=true := by decide +kernel
private theorem verified31104_27583 : test segment31104_27583 27583 31104=true := by decide +kernel
private theorem verified10368_6847 : test segment10368_6847 6847 10368=true := three_ok verified31104_6847 verified31104_17215 verified31104_27583
private theorem verified5184_1663 : test segment5184_1663 1663 5184=true := two_ok verified10368_1663 verified10368_6847
private theorem verified31104_4255 : test segment31104_4255 4255 31104=true := by decide +kernel
private theorem verified31104_14623 : test segment31104_14623 14623 31104=true := by decide +kernel
private theorem verified31104_24991 : test segment31104_24991 24991 31104=true := by decide +kernel
private theorem verified10368_4255 : test segment10368_4255 4255 10368=true := three_ok verified31104_4255 verified31104_14623 verified31104_24991
private theorem verified10368_9439 : test segment10368_9439 9439 10368=true := by decide +kernel
private theorem verified5184_4255 : test segment5184_4255 4255 5184=true := two_ok verified10368_4255 verified10368_9439
private theorem verified2592_1663 : test segment2592_1663 1663 2592=true := two_ok verified5184_1663 verified5184_4255
private theorem verified1296_367 : test segment1296_367 367 1296=true := two_ok verified2592_367 verified2592_1663
private theorem verified1296_799 : test segment1296_799 799 1296=true := by decide +kernel
private theorem verified1296_1231 : test segment1296_1231 1231 1296=true := by decide +kernel
private theorem verified432_367 : test segment432_367 367 432=true := three_ok verified1296_367 verified1296_799 verified1296_1231
private theorem verified144_79 : test segment144_79 79 144=true := three_ok verified432_79 verified432_223 verified432_367
private theorem verified432_127 : test segment432_127 127 432=true := by decide +kernel
private theorem verified432_271 : test segment432_271 271 432=true := by decide +kernel
private theorem verified432_415 : test segment432_415 415 432=true := by decide +kernel
private theorem verified144_127 : test segment144_127 127 144=true := three_ok verified432_127 verified432_271 verified432_415
private theorem verified48_31 : test segment48_31 31 48=true := three_ok verified144_31 verified144_79 verified144_127
private theorem verified48_47 : test segment48_47 47 48=true := by decide +kernel
private theorem verified16_15 : test segment16_15 15 16=true := three_ok verified48_15 verified48_31 verified48_47
private theorem verified8_7 : test segment8_7 7 8=true := two_ok verified16_7 verified16_15
private theorem verified4_3 : test segment4_3 3 4=true := two_ok verified8_3 verified8_7
private theorem verified4_5 : test segment4_5 5 4=true := by decide +kernel
private theorem verified2_3 : test segment2_3 3 2=true := two_ok verified4_3 verified4_5
private theorem verified1_2 : test segment1_2 2 1=true := two_ok verified2_2 verified2_3

theorem light_cover : Covers checkLightRoute 869 := by
  intro n hn
  rw [show n=2+1*(n-2) by omega]
  exact covers_tree _ _ _ _ verified1_2

theorem initial_interval {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B n : ℕ}
    (below : TriplingAgreementBelowWith W P B) (hn : 0<n) (small : 869*n<W B) :
    P n ↔ P 1 :=
  blanket_of_priced_routes hp hw below (covers_priced_of_light light_cover) n hn small

end CollatzConjecture.TriplingDescentWords

namespace CollatzConjecture.TriplingPricedClockReturn

private theorem clock_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (i x : ℕ) : P x ↔ P (shortcutStep^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (hp _)

private theorem agreement_of_lower_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {d D g u v : ℕ}
    (hg : 2 ≤ g) (hv : 0 < v) (phase : D = d+2 ∨ D = d+3)
    (shape : 3^D*u = 1+2^g*v) (low : P u ↔ P 1) (budget : 869*3^D ≤ 2^(d+g))
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have hu : 0 < u := by
    by_contra! h
    have : u = 0 := by omega
    simp [this] at shape
    omega
  have rank := (extendedTriplingWeight_ge (2^d*u)).trans (hw.1 _)
  have scaled : 3^D*(2^d*u) = 2^d+2^(d+g)*v := by
    calc 3^D*(2^d*u) = 2^d*(3^D*u) := by ring
         _ = _ := by rw [shape,pow_add]; ring
  have cash : 3^D*(869*v) ≤ 2^(d+g)*v := by
    rw [show 3^D*(869*v)=(869*3^D)*v by ring]
    exact Nat.mul_le_mul_right v budget
  have price : 869*v < 2^d*u := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (3^D) h
    have pos : 0 < (2:ℕ)^d := by positivity
    omega
  have pv := TriplingDescentWords.initial_interval hp hw below hv (price.trans_le rank)
  have first := clock_label hp d (2^d*u)
  rw [shortcutFork_halvings] at first
  exact first.trans (low.trans (pv.symm.trans
    (triplingUpperHalving_upperLabel hp hu hg phase shape).symm))

theorem agreement_of_budget {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {d D g u v : ℕ}
    (hd : 10 ≤ d) (hg : 2 ≤ g) (hv : 0 < v) (phase : D = d+2 ∨ D = d+3)
    (shape : 3^D*u = 1+2^g*v) (budget : 869*3^D ≤ 2^(d+g))
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have depth : 869 < (2:ℕ)^d := lt_of_lt_of_le (by decide : 869 < (2:ℕ)^10)
    (Nat.pow_le_pow_right (by decide) hd)
  have hu : 0<u := by by_contra! h; simp [show u=0 by omega] at shape; omega
  have rank := (extendedTriplingWeight_ge (2^d*u)).trans (hw.1 _)
  have low := TriplingDescentWords.initial_interval hp hw below hu
    ((Nat.mul_lt_mul_of_pos_right depth hu).trans_le rank)
  exact agreement_of_lower_label hp hw hg hv phase shape low budget below

private theorem at_clock {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {d D g G u v : ℕ}
    (hd : 10 ≤ d) (hg : 2 ≤ g) (hG : G ≤ g) (hv : 0 < v)
    (phase : D = d+2 ∨ D = d+3) (shape : 3^D*u = 1+2^g*v)
    (row : 869*3^(d+3) ≤ 2^(d+G))
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  apply agreement_of_budget hp hw hd hg hv phase shape _ below
  exact (Nat.mul_le_mul_left 869 (Nat.pow_le_pow_right (by decide) (show D≤d+3 by omega))).trans
    (row.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem agreement_shallow_band {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {d D g u v : ℕ}
    (hlo : 20 ≤ D) (hhi : D ≤ 25) (hg : 28 ≤ g) (hv : 0 < v)
    (phase : D = d+2 ∨ D = d+3) (shape : 3^D*u = 1+2^g*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have rows : ∀ i : Fin 24, 869*3^(i.val+3) ≤ 2^(i.val+28) := by decide
  exact at_clock hp hw (by omega) (by omega) hg hv phase shape (rows ⟨d,by omega⟩) below

theorem agreement_high_depth {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {d D g u v : ℕ}
    (hlo : 10 ≤ d) (hhi : d ≤ 39) (hg : 38 ≤ g) (hv : 0 < v)
    (phase : D = d+2 ∨ D = d+3) (shape : 3^D*u = 1+2^g*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have rows : ∀ i : Fin 40, 869*3^(i.val+3) ≤ 2^(i.val+38) := by decide
  exact at_clock hp hw hlo (by omega) hg hv phase shape (rows ⟨d,by omega⟩) below

-- 44739243 is the inverse of 3 modulo 2^26.
private def seed (D : ℕ) := 44739243^D % 2^26

-- Each word acts on the entire congruence 3^D*u ≡ 1 mod 2^26.
-- D/H double or halve, O/I follow an odd shortcut or its inverse, and G/R
-- traverse a paid comparison in either direction. The same word works for both
-- possible depths at a given phase.
private def clock26Word (D : ℕ) : List ℕ :=
  let word : String := match D with
    | 2 => "OHOOHOHOHOHOHOHOHOHOHOHOHODDDDDDIDRDDDIIDIRHOHHHOHOHOHOHODDDDDDIDRDDDIIDIRHOHHHOHOHOHOHOHODDIDDIDIIDDIIGHOHHHHHHHOHOH"
    | 3 => "OOHHOOHOHOHOHOHOHOHOHOHOHODDDDDDIDRDDDIIDIRHOHHHOHODDIDDDDIIRHHOHOHOHOHODDIDDDDIIRHHOHOHOHOHOHOH"
    | 4 => "OHOHHHOHOOHOHOHOHOHOHOHOHODDIDDIDIIDDIIGHOHHHHIDDDDIIRHHOHOHOHOHODDIDDDDIIRHHOHOH"
    | 5 => "OOHOOHHHOOHODDIRHOOHOHOHOHODDIDDIDIRHOHOHOHOHOHOHODDIDDIDIIDDIIDROOOOHOHHOHHH"
    | 6 => "OHOOOOHHHHORHOHOOHOHOHOH"
    | 7 => "OOHHHHOHOHOOOHHOHOHOHOHOH"
    | 8 => "OHOHOOOHHHOOOHHOHOHOHOHOHODDIDDIDIIIDIDDIIIIGHOOHHHHHHI"
    | 9 => "OOHOHHHOOHOOHHOOOOHHHOH"
    | 10 => "OHOOHHOHHI"
    | 11 => "OOHHOHH"
    | 12 => "OHOH"
    | _ => ""
  word.toList.map fun c => match c with
    | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem clock26Rows : ∀ (i : Fin 10) (j : Fin 2),
    let D := i.val+2+j.val
    let a := seed D
    a<2^26 ∧ 3^D*a%2^26=1 ∧
      TriplingAffineRoute.checkIntervalRoute a (2^26) (2^i.val) 869 (clock26Word D)=true := by
  decide +kernel

theorem agreement_low_depth_26 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {d D g u v : ℕ}
    (hd : d≤9) (hg : 26≤g) (hv : 0<v) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  let i : Fin 10 := ⟨d, by omega⟩
  let j : Fin 2 := ⟨D-(d+2), by omega⟩
  have dp : i.val+2+j.val=D := by dsimp [i,j]; omega
  have row := clock26Rows i j
  dsimp only at row
  rw [dp] at row
  obtain ⟨short,inv,pass⟩ := row
  let a := seed D
  have div : 3^D*u ≡ 3^D*a [MOD 2^26] := by
    change (3^D*u)%2^26=(3^D*a)%2^26
    rw [shape,show g=26+(g-26) by omega,pow_add,Nat.mul_assoc,Nat.add_mul_mod_self_left,inv]
    decide
  have cop : Nat.Coprime (2^26) (3^D) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have rem : u%2^26 = a%2^26 := div.cancel_left_of_coprime cop
  have residue := rem.trans (Nat.mod_eq_of_lt short)
  let k := u/2^26
  have split : u=a+2^26*k := (Nat.mod_add_div u (2^26)).symm.trans
    (congrArg (fun t : ℕ => t+2^26*k) residue)
  have low : P u ↔ P 1 := by
    rw [split] at below ⊢
    obtain ⟨y,pos,cheap,labels⟩ := TriplingAffineRoute.interval_route_sound hp hw pass k below
    have rank := (extendedTriplingWeight_ge _).trans (hw.1 (2^d*(a+2^26*k)))
    exact labels.trans (TriplingDescentWords.initial_interval hp hw below pos (cheap.trans_le rank))
  have caps : ∀ i : Fin 10, 869*3^(i.val+3) ≤ 2^(i.val+26) := by decide
  have budget : 869*3^D ≤ 2^(d+g) :=
    (Nat.mul_le_mul_left 869 (Nat.pow_le_pow_right (by decide) (show D≤d+3 by omega))).trans
      ((caps i).trans (Nat.pow_le_pow_right (by decide) (show i.val+26≤d+g by dsimp [i]; omega)))
  exact agreement_of_lower_label hp hw (by omega) hv phase shape low budget below

end CollatzConjecture.TriplingPricedClockReturn

namespace CollatzConjecture.TriplingUpperCofactorClock

open TriplingAffineRoute

private theorem iterate_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hp _)

private theorem pow_two_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P (2^k*n) ↔ P n := by
  simpa only [shortcutFork_halvings] using iterate_label hp k (2^k*n)

private theorem seed {w : ℕ} (dvd : 43046721 ∣ 1+2^26*w) :
    ∃ k, w = 35972669 + 43046721*k := by
  have m := (Nat.modEq_zero_iff_dvd.mpr dvd).trans
    (show Nat.ModEq 43046721 0 (1+2^26*35972669) by decide)
  have rem := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 43046721 (2^26)=1)
    (m.add_left_cancel' 1)
  change w%43046721=35972669 at rem
  exact ⟨w/43046721, by rw [← rem]; exact (Nat.mod_add_div _ _).symm⟩

private theorem entry (k : ℕ) :
    shortcutStep^[6] (9*(9474283+11337408*k)-1) = 35972669+43046721*k := by
  rw [show 9*(9474283+11337408*k)-1=2+2^6*(1332321+1594323*k) by omega,
    shortcutIterate_add_pow, show shortcutStep^[6] 2=2 by decide,
    show shortcutSlope 6 2=27 by decide]
  omega

private def route : List ℕ := [
  2,2,1,2,0,0,3,5,1,2,2,1,2,0,0,3,3,3,3,0,3,5,1,2,1,1,2,1,1,3,
  0,0,0,0,0,3,0,0,3,0,3,5,1,2,1,2,1,2,1,2,1,1,3]

private theorem paid_upper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B w : ℕ}
    (below : TriplingAgreementBelowWith W P B) (small : w<3*B)
    (dvd : 43046721 ∣ 1+2^26*w) : P w ↔ P 1 := by
  obtain ⟨k,eqn⟩ := seed dvd
  let c := 9474283+11337408*k
  have hc : c<B := by clear * - small eqn; dsimp only [c]; omega
  have lightC := light_sound hw (c:=(9474283,11337408)) (by decide) k
  change W c ≤ c at lightC
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have gate := below c (by dsimp [c]; omega) (by dsimp [c]; omega) (lightC.trans_lt (hc.trans_le rank))
  have meet := iterate_label hp 6 (9*c-1)
  rw [entry k,←eqn] at meet
  have earlier : TriplingAgreementBelowWith W P c := fun x hx hr cost =>
    below x hx hr (cost.trans_le (lightC.trans (hc.le.trans rank)))
  obtain ⟨y,hy,price,labels⟩ := interval_route_sound hp hw
    (a:=9474283) (s:=11337408) (F:=1) (den:=869) (w:=route) (by decide) k (by simpa using earlier)
  simp only [one_mul] at price
  exact meet.symm.trans (gate.symm.trans (labels.trans
    (TriplingDescentWords.initial_interval hp hw below hy (price.trans (hc.trans_le rank)))))

theorem agreement_high_depth_26 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {d D g u v : ℕ}
    (hlo : 10 ≤ d) (hhi : d ≤ 39) (hg : 26 ≤ g) (hv : 0 < v)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  by_cases hD : D<16
  · apply TriplingPricedClockReturn.agreement_of_budget hp hw hlo (by omega) hv phase shape _ below
    exact (Nat.mul_le_mul_left 869 (Nat.pow_le_pow_right (by decide) (show D≤15 by omega))).trans
      ((by decide : 869*3^15 ≤ 2^36).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  let w := 2^(g-26)*v
  have norm : 3^D*u=1+2^26*w := by
    dsimp only [w]; rw [←Nat.mul_assoc, ←pow_add,show 26+(g-26)=g by omega]; exact shape
  have dvd : 3^16 ∣ 1+2^26*w := by
    rw [←norm]; exact (Nat.pow_dvd_pow 3 (by omega : 16≤D)).trans (dvd_mul_right _ _)
  have rows : ∀ i : Fin 40, 3^(i.val+3) ≤ 3*2^(i.val+26) := by decide
  have rate : 3^D ≤ 3*2^(d+26) :=
    (Nat.pow_le_pow_right (by decide) (show D≤d+3 by omega)).trans (rows ⟨d,by omega⟩)
  have hu : 0<u := by by_contra! z; rw [show u=0 by omega,mul_zero] at shape; omega
  have small : w<3*(2^d*u) := by
    have strict : 2^26*w < 3^D*u := by omega
    have lim := Nat.mul_le_mul_right u rate
    rw [show 3*2^(d+26)*u=2^26*(3*(2^d*u)) by rw [pow_add]; ring] at lim
    exact (Nat.mul_lt_mul_left (by decide : 0<2^26)).mp (strict.trans_le lim)
  have upper := paid_upper hp hw below small dvd
  have rank := (extendedTriplingWeight_ge (2^d*u)).trans (hw.1 _)
  have loPrice := Nat.mul_lt_mul_of_pos_right
    ((by decide : 869<2^10).trans_le (Nat.pow_le_pow_right (by decide) hlo)) hu
  have lower := TriplingDescentWords.initial_interval hp hw below hu (loPrice.trans_le rank)
  exact (pow_two_label hp d u).trans (lower.trans (upper.symm.trans
    ((pow_two_label hp (g-26) v).trans (triplingUpperHalving_upperLabel hp hu (by omega) phase shape).symm)))

theorem agreement_of_clock_26 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {d D g u v : ℕ}
    (hd : d ≤ 39) (hg : 26 ≤ g) (hv : 0 < v)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  by_cases h : d≤9
  · exact TriplingPricedClockReturn.agreement_low_depth_26 hp hw h hg hv phase shape below
  · exact agreement_high_depth_26 hp hw (by omega) hd hg hv phase shape below

theorem finite_upper_agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {b d u g v : ℕ}
    (params : TriplingFiniteUpperParameters b d u g v) (hg : 26 ≤ g)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  have phase : triplingFiniteUpperPhase d u=d+2 ∨ triplingFiniteUpperPhase d u=d+3 := by
    unfold triplingFiniteUpperPhase
    split <;> simp
  rw [params.base] at below ⊢
  exact agreement_of_clock_26 hp hw params.depth_le hg params.odd_v.pos phase params.upper below

end CollatzConjecture.TriplingUpperCofactorClock

namespace CollatzConjecture.TriplingUpperCofactorClock

/-- One valuation tuple describes both arms of the joint-return comparison. -/
def JointClockWidth (b : ℕ) : Prop :=
  ∃ d u g v s t a z : ℕ, TriplingFiniteUpperParameters b d u g v ∧
    2 ≤ g ∧ g < 26 ∧ u = u % 4 + 2 ^ s * t ∧ Odd t ∧ 2 ≤ s ∧ s < 150 ∧
    3 ^ (triplingFiniteUpperPhase d u) * (u % 4) = 1 + 2 ^ a * z ∧ Odd z ∧
    ((g < a ∧ s = g) ∨ (g = a ∧ a < s) ∨ (a < g ∧ s = a))

/-- A single set of joint return coordinates suffices for the ranked induction. -/
theorem collatz_of_joint_clock_26_width_150 {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (hge : ∀ b, shallowAdaptiveTriplingWeight b ≤ W b)
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b →
      JointClockWidth b →
      TriplingAgreementBelowWith W ReachesOne b → (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  apply collatz_of_jointReturnComplementWith hw hge ?_ n hn
  intro b hb adm uncovered remaining below
  have coordinates := remaining
  unfold TriplingJointReturnRemaining at coordinates
  repeat' (guard_hyp coordinates : And _ _; obtain ⟨_, coordinates⟩ := coordinates)
  obtain ⟨d,u,g,v,s,t,a,z,hp,rest⟩ := coordinates
  by_cases early : g < 26
  · apply hs b hb adm uncovered remaining _ below
    refine ⟨d,u,g,v,s,t,a,z,hp,hp.halving_ge,early,?_⟩
    repeat' (guard_hyp rest : And _ _; obtain ⟨item, rest⟩ := rest)
    exact ⟨by assumption, by assumption, by assumption, by first | assumption | omega,
      by assumption, by assumption, rest⟩
  · have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
      rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
      exact (shortcutReachesOne_step_iff x).symm
    exact finite_upper_agreement inv hw hp (by omega) below

/-- The numeric and valuation conditions alone are also a sufficient residual hypothesis. -/
theorem collatz_of_clock_width_coordinates {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (hge : ∀ b, shallowAdaptiveTriplingWeight b ≤ W b)
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      JointClockWidth b → TriplingAgreementBelowWith W ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9*b-1))) (n : ℕ) (hn : 0 < n) : ReachesOne n :=
  collatz_of_joint_clock_26_width_150 hw hge (fun b hb adm outside _ => hs b hb adm outside) n hn

#print axioms collatz_of_joint_clock_26_width_150
#print axioms collatz_of_clock_width_coordinates

end CollatzConjecture.TriplingUpperCofactorClock
