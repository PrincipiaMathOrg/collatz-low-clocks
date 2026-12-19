import Collatz.Community.Ledger.TriplingChargedClassRank
namespace CollatzConjecture.TriplingClockTwoFourthCenters
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- Exact retained M9 plus the whole admitted (2;2,4) class. -/
def marks : List (Nat × Nat) := [(288, 244), (36, 1), (72, 55), (144, 19), (144, 64), (288, 100), (288, 226), (288, 262), (288, 136), (576, 172), (576, 280)]
private def word (s : String) : List Nat := s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6
private def w0 := word "OH"
private def w1 := word "ODGOHHOHOHHHOOHH"
private def w2 := word "ODGOHHOHOHHHOOOH"
private def w3 := word "ODGOHHOHOHHHOOHOHH"
private def w4 := word "ODGOHHOHOHHHOOOHHI"
private def w5 := word "ODDDDIIIDIIIDDDIRHI"
private def w6 := word "ODGOHHOHOHHHOOHOHOH"
private def w7 := word "ODGOHHOHOHHHOOOHOHH"
private def w8 := word "ODGOHHOHOHHHOOOOHOHHI"
private def w9 := word "OOOOOOHOOOOOOHOHHHHHH"
private def w10 := word "ODDDDIIIDIIIDIDROOHOOHH"
private def w11 := word "ODGOHHOHOHHHOOOHOOOHHHH"
private def w12 := word "ODGOHHOHOHHHOOOOHHIDIII"
private def w13 := word "ODGOHHOHOHHHOOOOHOHOHHI"
private def w14 := word "ODGOHHOHOHHHOOOOHOOHHHH"
private def w15 := word "OODDDDDDIIIDIDIIRHHOOHH"
private def w16 := word "ODDDDIIIDIIIDIDIDIDDIRHI"
private def w17 := word "ODGOHHOHOHHHOOOOHOHOHOHH"
private def w18 := word "ODDIDIDIDROOHODDIRHOOHOHH"
private def w19 := word "ODDDDIIIDIIDDIDDIDIDDIIIRHHH"
private def w20 := word "ODDDDIIIDIIIDIDDDIRHOOHOHOOHH"
private def w21 := word "ODDDDIIIDIIDDIDDDDIIDDIIIRHHHII"
private def w22 := word "ODGOHHOHOHHHOOOOHODDIIIIDGOHHOHHHHHH"
private def w23 := word "OODDDDDDIIIDDDIIIIIDIIIDIDROOHOOHHHHI"
private def w24 := word "ODDDDIIIDIIDDIDDDDIIDDIRHOOOHHOHHHOHHH"
private def w25 := word "ODDDDIIIDIIIDIDDDIIIDGOHHOOHOHHORHOHHI"
private def w26 := word "ODDDDIIIDIIIDIDIDIIDGOHHHOHOHOOHHOHHHH"
private def w27 := word "ODGOHHIDIIGHOHOOOOOHHHOOOOHODDIIIRHHHI"
private def w28 := word "OOOOOOHODDIIIIIIIDDGOOHOOOHHHHHOOHHHHI"
private def w29 := word "ODGOHHOHOHHHOOOOHODDIIIIDGOHHOHHHOHOHHH"
private def w30 := word "OOOOOOHODDIIIIIIIDDGOOHOOOHHHHHOOHHHOHH"
private def w31 := word "OOOOOOHOOOOOOHOHHHHHOODDDDIDIDDDIRHORHI"
private def w32 := word "ODGOHHOHOHHHOOOHOOOHHHODDIDDIDIDROOHOHHH"
private def w33 := word "ODDDDIIDDIIIDDDDIIIIDIDROOHOOHOOOHOHOHHHHH"
private def w34 := word "ODDDDIIIDIIIDIDDDIDDIIDDIRHOOOHHOOOHHHOHHH"
private def w35 := word "ODDIDDDDDIDIDDIIIDIDIDIRHOHOOHOOOHOHOHHHHH"
private def w36 := word "ODGOHHOHOHHHOOOHOHODDIDDIDIDIDROOHOHOHHHOH"
private def w37 := word "ODDDDIIDDIIIDGOHHOOHHOOHOOOHHHOHHOHOOHHOHHI"
private def w38 := word "OOOOOOHODDIIIIIIIDDGOOHOOOHHHHHOOHOHOOHHHHI"
private def w39 := word "ODGOHHOHOHHHOOOHODDIIIDGOHHIDIIGHOHOOHHHHHHII"
private def w40 := word "ODGOHHOHOHHHOOOHOOOHODDIIIDDIDIDIDROOHOHOHHHH"
private def w41 := word "OOOOOOHODDIIIIIIIDDDIDIIDDDIIDIDROOHOOOHHHHOR"
private def w42 := word "ODGOHHOHOHHHOOOOHOHOHOHODDIDGIDDIDIIDIRHOHHHHI"
private def w43 := word "ODDDDIIIDIIDDIDDIDIIDIIIIDGOHHOHHOHOOOHOHHHHHHI"
private def w44 := word "OOOOOOHODDIIIIIIIDDDIDIIDDDIIDDDIRHOOHOOOHHHHOR"
private def w45 := word "OOOOOOHODDIIIIIIIDDDIDIIDIDDDIDIDIRHOHOOHHHOOHH"
private def w46 := word "OOOOOOHODDIIIIIIIDDDIDIIDIDDDIDIDROOHOHHOHOHHOR"
private def w47 := word "ODDDDIIIDIDDDDIDIDIIDIDIDIRHOHOOHOOHOOOHOHOHHHHH"
private def w48 := word "ODGOHHOHOHHHODDIDDIDDIIDDIDIDIIIDDIIDIRHOHHHOOHH"
private def w49 := word "OOOOOOHOOOOOHOOHOOOOHOOOHHHOOOOHODDIIIRHHHIIIIIII"
private def w50 := word "ODGOHHOHOHHHODDIDDIIDIDDIIIDDDIDDIIDIDIIRHHOOHHHOOHH"
private def w51 := word "ODGOHHOHOHHHODDIDDIIDIDDIIIDDDIDDIIDIDIRHOHOOOHHHHOR"
private def w52 := word "ODGOHHIDIIGHOHOOOOOHHHOOOHHHODDIDDIDIDIRHOHOOHHOHOHHI"
private def w53 := word "ODGOHHOHOHHHOOOOHOOHHHODDIDDDDIIDDDIDIDIRHOHOOHHHOHHI"
private def w54 := word "ODDDDIIIDIIIDIDIDIIDIDGOHOHOHOHOHOOOHHHHOOOHHIDIIIDIDR"
private def w55 := word "ODGOHHOHOHHHODDIDDIDDIIDDIDIDIIIDDIDDIIIRHHHOOOHHIDIII"
private def w56 := word "ODGOHHOHOHHHODDIDDIIDIIDIDGOHOHOHOOHHHOOOOHODDIIIRHHHII"
private def w57 := word "ODGOHHOHOHHHODDIDDIIDIIDIDGIDDDDIIIIIDIIIDIRHOHHOOHHHOOHH"
private def w58 := word "OOOOOOHODDIIIIIIDDIDDIIDIDDIDDDIRHOOHOHGIDDIDIIDIRHOHHHHI"
private def w59 := word "ODDDDIIIDIIIDIDIDIIDIIDIDGOHOHOHOOHODDIRHOOOOOOHOHOHHHHIIDIDR"
private def w60 := word "ODGOHHOHOHGOOHOOHOHHHHIDDDDIDDIIIDIDDDDIIIDIDIIIIDIIDIRHOHHHHH"
private def w61 := word "OOOOOOHODDIIIIIIDDIDDIIDIDDIDDDIRHOOHOHHHODDIDDIIDIDIRHOHOOOHHH"
private def w62 := word "ODDDDIIDDIIIDGOHHOOHHOOHOOOHHHOHHOHOOHHOOOHHIDIIDDIDIIGHOHOHHHHH"
private def w63 := word "OOOOOOHODDIIIIIIDDIDDIIDIDDIDIDROOHOHHHOOOOHODDIIIIDDDDIDDIRHORHH"
private def w64 := word "OOOOOOHODDIIIIIIDDIDDIIDIDDIDDDIRHOOHOHHHODDIDDIIDIDROOHODDIRHOOOHHH"
private def w65 := word "OOOOOOHODDIIIIIIDDIDDIIDIDDIDDDIRHOOHOHHHOOOOHODDIIIIDDDDIDDIIIRHHHII"
private def w66 := word "ODGOHHIDIIGHOHOOOOOHHHOOOHHIDIDGOHOHOHHOOHHIDIDDIIIDIDIIIDDIDDIIIRHHHI"
private def w67 := word "ODGOHHOHOHHHOOOOHODDIIIIDDDDIIDIDDIRDDDIDDIRDDDIDDIIIIIDIDROOHOOHOHHHHH"
private def w68 := word "ODGOHHOHOHHHOOOOHODDIIIIDDDDIIDIIDIIDIDIDDIIIDDIIDDIIIDIRHOHHOOOHHIDIII"
private def w69 := word "ODGOHHOHOHHHOOOOHODDIIIIDGOHHOHHHOHOHHODDDDIDIIIDIDIDIDROOHOHOHOOHHHOHH"
private def w70 := word "OOOOOOHODDIIIIIIDDIDDIIDIDDIDDDIRHOOHOHHHOOOOHODDIIIIDDDDIIDIIRHHOOOHHH"
private def w71 := word "OOOOOOHOOOOOOHOHHHHIDDIDDDIIDIIDIDIIDIIDIIDGOHHHOOOOHOOHOHHHOHOHOHHHHII"
private def w72 := word "OOODDDGOOOHHIDIIIIDDDIRHOOHOOHOOHOHOOHODDIRDDDIIDIIDIIGHOHOOOOHOHHHOHHHHIIII"
private def w73 := word "ODGOHHOHOHHHOOOOHODDIIIIDGOHHOHHHOHODDIDDIDIIDIDDIIDIIDIIDIIIIIDDIIIDDIDIDROOHOHHHHH"
private def w74 := word "ODGOHHOHOHHHOOOOHODDIIIIDGOHHOHHHOHODDIDDIDIIDIDDIIDIIDIIDIIIIIIDIIDDIIDDIRHOOOHHIDIII"
private def w75 := word "ODGOHHOHOHHHODDIDDIIDIIDIDGOHOHOHOOHHHOOOOHHIDIIDDIDIDIIIIDDDIIIIIDIDDDIDDIIIRHHHOOOHHIDIIII"
private def w76 := word "ODGOHHOHOHHHOOOOHODDIIIIDDDDIIDIDDIRHOOOOOOOHOOHOOHHOHHIDDDIDIIDIDDIIDIIDIIDIIIIIDDIIIDDIDIDROOHOHHHHH"
private def w77 := word "ODGOHHOHOHHHOOOOHODDIIIIDDDDIIDIDDIRHOOOOOOOHOOHOOHHOHHIDDDIDIIDIDDIIDIIDIIDIIIIIIDIIDDIIDDIRHOOOHHIDIII"
private def w78 := word "ODGOHHOHOHHHOOOOHODDIIIIDDDDIIDIDDIRHOOOOOOOHOOHOOHHOOHHIDIDDIDIIDIDDIIDIIDIIDIIIIIDDIIIDDIDIDROOHOHHHHH"
private def w79 := word "ODGOHHOHOHHHOOOOHODDIIIIDDDDIIDIDDIRHOOOOOOOHOOHOOHHOOHHIDIDDIDIIDIDDIIDIIDIIDIIIIIIDIIDDIIDDIRHOOOHHIDIII"
private theorem pair {l r : NCover} {a s : Nat}
    (hl : gSafe marks 38 38 l a (2*s)=true)
    (hr : gSafe marks 38 38 r (a+s) (2*s)=true) :
    gSafe marks 38 38 (.two l r) a s=true := Bool.and_eq_true_iff.mpr ⟨hl,hr⟩
private theorem triple {l m r : NCover} {a s : Nat}
    (hl : gSafe marks 38 38 l a (3*s)=true)
    (hm : gSafe marks 38 38 m (a+s) (3*s)=true)
    (hr : gSafe marks 38 38 r (a+2*s) (3*s)=true) :
    gSafe marks 38 38 (.three l m r) a s=true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hl,hm⟩,hr⟩
def ta : NCover := (.two (.two (.two (.two (.word w39) (.two (.word w39) (.two (.two (.two (.two (.word w39) (.two (.word w39) (.two (.two (.word w39) (.two (.word w39) (.two (.two (.word w39) (.two (.two (.word w39) (.two (.word w49) (.word w39))) (.word w39))) (.word w39)))) (.word w39)))) (.word w39)) (.word w39)) (.word w39)))) (.word w39)) (.word w60)) (.two (.word w40) (.two (.word w38) (.two (.word w11) (.word w32)))))
theorem ca : gSafe marks 38 38 ta 5973734847 11609505792=true := by decide +kernel
def tb : NCover := (.two (.two (.word w60) (.two (.word w39) (.two (.two (.word w39) (.two (.two (.word w39) (.two (.word w39) (.two (.word w39) (.two (.word w39) (.two (.word w39) (.two (.word w39) (.two (.word w39) (.two (.two (.word w39) (.two (.word w39) (.two (.word w39) (.two (.word w39) (.word w49))))) (.word w39))))))))) (.word w39))) (.word w39)))) (.two (.two (.word w38) (.two (.word w11) (.word w32))) (.word w40)))
theorem cb : gSafe marks 38 38 tb 1673917887 11609505792=true := by decide +kernel
def toriginal_0 : NCover := (.three (.three (.word w44) (.word w10) (.word w63)) (.three (.word w55) (.word w41) (.word w5)) (.word w51))
theorem coriginal_0 : gSafe marks 38 38 toriginal_0 3259839 13436928=true := by decide +kernel
def toriginal_1_0_0 : NCover := (.word w50)
theorem coriginal_1_0_0 : gSafe marks 38 38 toriginal_1_0_0 7738815 120932352=true := by decide +kernel
def toriginal_1_0_1_0 : NCover := (.word w58)
theorem coriginal_1_0_1_0 : gSafe marks 38 38 toriginal_1_0_1_0 48049599 362797056=true := by decide +kernel
def toriginal_1_0_1_1_0_0 : NCover := (.two (.two (.two (.fork w2 w0 w18) (.two (.two (.two (.two (.word w39) (.two (.word w39) (.two (.two (.two (.two (.word w39) (.two (.word w39) (.two (.two (.word w39) (.two (.word w39) (.two (.two (.word w39) (.two (.two (.word w39) (.two (.word w49) (.word w39))) (.word w39))) (.word w39)))) (.word w39)))) (.word w39)) (.word w39)) (.word w39)))) (.word w39)) (.word w60)) (.two (.word w40) (.two (.word w38) (.two (.word w11) (.word w32)))))) (.two (.word w7) (.word w36))) (.word w4))
theorem coriginal_1_0_1_1_0_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_0 168981951 1451188224=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_0 : NCover := (.word w56)
theorem coriginal_1_0_1_1_0_1_0_0_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_0 894576063 11609505792=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_0 : NCover := (.word w56)
theorem coriginal_1_0_1_1_0_1_0_0_1_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_0 6699328959 23219011584=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_1_0 : NCover := (.word w27)
theorem coriginal_1_0_1_1_0_1_0_0_1_1_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_0 18308834751 46438023168=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_0 : NCover := (.word w27)
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_0 41527846335 185752092672=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_0 : NCover := (.word w27)
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_0 134403892671 371504185344=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_0 : NCover := (.word w27)
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_0 320155985343 743008370688=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_0 : NCover := (.word w27)
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_0 691660170687 1486016741376=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_0 : NCover := (.word w27)
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_0 1434668541375 2972033482752=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0_0 : NCover := (.two (.two (.two (.word w27) (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.two (.two (.word w27) (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.two (.word w27) (.two (.two (.two (.two (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.word w27) (.two (.two (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.word w27)))) (.word w27)) (.word w27)) (.word w27))) (.word w27)))))) (.word w27))))) (.word w27)) (.word w27)) (.word w27)) (.word w27)) (.word w27))) (.word w27)) (.word w27))))) (.word w27))) (.word w27)) (.word w27)) (.word w27))))) (.word w27))) (.word w27)) (.word w27))
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0_0 2920685282751 47552535724032=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0_1 : NCover := (.word w27)
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0_1 26696953144767 47552535724032=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0 : NCover := .two toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0_0 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0_1
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0 2920685282751 23776267862016=true := pair coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0_0 coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0_1
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_1 : NCover := (.word w27)
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_1 14808819213759 23776267862016=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0 : NCover := .two toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_1
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0 2920685282751 11888133931008=true := pair coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_0 coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0_1
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_1 : NCover := (.word w27)
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_1 8864752248255 11888133931008=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0 : NCover := .two toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_1
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0 2920685282751 5944066965504=true := pair coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_0 coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0_1
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_1 : NCover := (.word w27)
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_1 5892718765503 5944066965504=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1 : NCover := .two toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_1
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1 2920685282751 2972033482752=true := pair coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_0 coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1_1
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1 : NCover := .two toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_0 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1 1434668541375 1486016741376=true := pair coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_0 coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1_1
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1 : NCover := .two toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_0 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1 691660170687 743008370688=true := pair coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_0 coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1_1
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1 : NCover := .two toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_0 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1 320155985343 371504185344=true := pair coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_0 coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1_1
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1 : NCover := .two toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_0 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1 134403892671 185752092672=true := pair coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_0 coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1_1
def toriginal_1_0_1_1_0_1_0_0_1_1_1_0 : NCover := .two toriginal_1_0_1_1_0_1_0_0_1_1_1_0_0 toriginal_1_0_1_1_0_1_0_0_1_1_1_0_1
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_0 41527846335 92876046336=true := pair coriginal_1_0_1_1_0_1_0_0_1_1_1_0_0 coriginal_1_0_1_1_0_1_0_0_1_1_1_0_1
def toriginal_1_0_1_1_0_1_0_0_1_1_1_1 : NCover := (.word w27)
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1_1 87965869503 92876046336=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0_0_1_1_1 : NCover := .two toriginal_1_0_1_1_0_1_0_0_1_1_1_0 toriginal_1_0_1_1_0_1_0_0_1_1_1_1
theorem coriginal_1_0_1_1_0_1_0_0_1_1_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1_1 41527846335 46438023168=true := pair coriginal_1_0_1_1_0_1_0_0_1_1_1_0 coriginal_1_0_1_1_0_1_0_0_1_1_1_1
def toriginal_1_0_1_1_0_1_0_0_1_1 : NCover := .two toriginal_1_0_1_1_0_1_0_0_1_1_0 toriginal_1_0_1_1_0_1_0_0_1_1_1
theorem coriginal_1_0_1_1_0_1_0_0_1_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1_1 18308834751 23219011584=true := pair coriginal_1_0_1_1_0_1_0_0_1_1_0 coriginal_1_0_1_1_0_1_0_0_1_1_1
def toriginal_1_0_1_1_0_1_0_0_1 : NCover := .two toriginal_1_0_1_1_0_1_0_0_1_0 toriginal_1_0_1_1_0_1_0_0_1_1
theorem coriginal_1_0_1_1_0_1_0_0_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0_1 6699328959 11609505792=true := pair coriginal_1_0_1_1_0_1_0_0_1_0 coriginal_1_0_1_1_0_1_0_0_1_1
def toriginal_1_0_1_1_0_1_0_0 : NCover := .two toriginal_1_0_1_1_0_1_0_0_0 toriginal_1_0_1_1_0_1_0_0_1
theorem coriginal_1_0_1_1_0_1_0_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_0 894576063 5804752896=true := pair coriginal_1_0_1_1_0_1_0_0_0 coriginal_1_0_1_1_0_1_0_0_1
def toriginal_1_0_1_1_0_1_0_1 : NCover := (.word w72)
theorem coriginal_1_0_1_1_0_1_0_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0_1 3796952511 5804752896=true := by decide +kernel
def toriginal_1_0_1_1_0_1_0 : NCover := .two toriginal_1_0_1_1_0_1_0_0 toriginal_1_0_1_1_0_1_0_1
theorem coriginal_1_0_1_1_0_1_0 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_0 894576063 2902376448=true := pair coriginal_1_0_1_1_0_1_0_0 coriginal_1_0_1_1_0_1_0_1
def toriginal_1_0_1_1_0_1_1 : NCover := (.two (.two (.three (.two (.word w37) (.word w76)) (.three (.two (.word w77) (.word w37)) (.three (.word w43) (.word w34) (.word w68)) (.three (.word w23) (.word w19) (.word w67))) (.word w61)) (.two (.word w8) (.three (.two (.word w73) (.word w78)) (.word w61) (.three (.two (.word w74) (.word w79)) (.three (.word w67) (.word w19) (.word w23)) (.three (.word w43) (.word w68) (.word w34)))))) (.word w12))
theorem coriginal_1_0_1_1_0_1_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1_1 2345764287 2902376448=true := by decide +kernel
def toriginal_1_0_1_1_0_1 : NCover := .two toriginal_1_0_1_1_0_1_0 toriginal_1_0_1_1_0_1_1
theorem coriginal_1_0_1_1_0_1 : gSafe marks 38 38 toriginal_1_0_1_1_0_1 894576063 1451188224=true := pair coriginal_1_0_1_1_0_1_0 coriginal_1_0_1_1_0_1_1
def toriginal_1_0_1_1_0 : NCover := .two toriginal_1_0_1_1_0_0 toriginal_1_0_1_1_0_1
theorem coriginal_1_0_1_1_0 : gSafe marks 38 38 toriginal_1_0_1_1_0 168981951 725594112=true := pair coriginal_1_0_1_1_0_0 coriginal_1_0_1_1_0_1
def toriginal_1_0_1_1_1 : NCover := (.two (.word w1) (.two (.two (.word w3) (.two (.word w6) (.word w30))) (.word w28)))
theorem coriginal_1_0_1_1_1 : gSafe marks 38 38 toriginal_1_0_1_1_1 531779007 725594112=true := by decide +kernel
def toriginal_1_0_1_1 : NCover := .two toriginal_1_0_1_1_0 toriginal_1_0_1_1_1
theorem coriginal_1_0_1_1 : gSafe marks 38 38 toriginal_1_0_1_1 168981951 362797056=true := pair coriginal_1_0_1_1_0 coriginal_1_0_1_1_1
def toriginal_1_0_1_2 : NCover := (.word w70)
theorem coriginal_1_0_1_2 : gSafe marks 38 38 toriginal_1_0_1_2 289914303 362797056=true := by decide +kernel
def toriginal_1_0_1 : NCover := .three toriginal_1_0_1_0 toriginal_1_0_1_1 toriginal_1_0_1_2
theorem coriginal_1_0_1 : gSafe marks 38 38 toriginal_1_0_1 48049599 120932352=true := triple coriginal_1_0_1_0 coriginal_1_0_1_1 coriginal_1_0_1_2
def toriginal_1_0_2 : NCover := (.three (.word w64) (.word w65) (.word w45))
theorem coriginal_1_0_2 : gSafe marks 38 38 toriginal_1_0_2 88360383 120932352=true := by decide +kernel
def toriginal_1_0 : NCover := .three toriginal_1_0_0 toriginal_1_0_1 toriginal_1_0_2
theorem coriginal_1_0 : gSafe marks 38 38 toriginal_1_0 7738815 40310784=true := triple coriginal_1_0_0 coriginal_1_0_1 coriginal_1_0_2
def toriginal_1_1_0_0_0 : NCover := (.word w57)
theorem coriginal_1_1_0_0_0 : gSafe marks 38 38 toriginal_1_1_0_0_0 21175743 725594112=true := by decide +kernel
def toriginal_1_1_0_0_1_0 : NCover := (.word w57)
theorem coriginal_1_1_0_0_1_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_0 383972799 1451188224=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0_0_0 : NCover := (.word w27)
theorem coriginal_1_1_0_0_1_1_0_0_0_0_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_0 1109566911 46438023168=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_0 : NCover := (.word w27)
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_0 24328578495 371504185344=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_0 : NCover := (.word w27)
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_0 210080671167 743008370688=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_0 : NCover := (.word w27)
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_0 581584856511 1486016741376=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_0 : NCover := (.word w27)
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_0 1324593227199 2972033482752=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_0 : NCover := (.word w27)
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_0 2810609968575 5944066965504=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_0 : NCover := (.word w27)
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_0 5782643451327 11888133931008=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0_0 : NCover := (.two (.word w27) (.two (.two (.word w27) (.two (.two (.word w27) (.two (.two (.two (.two (.two (.word w27) (.two (.two (.two (.word w27) (.two (.word w27) (.two (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.two (.two (.two (.two (.two (.word w27) (.two (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.two (.two (.word w27) (.two (.two (.two (.two (.word w27) (.word w27)) (.word w27)) (.word w27)) (.word w27))) (.word w27)) (.word w27)) (.word w27))))) (.word w27)) (.word w27))) (.word w27)) (.word w27)) (.word w27)) (.word w27)) (.word w27)) (.word w27))))) (.word w27)) (.word w27)))) (.word w27)) (.word w27))) (.word w27)) (.word w27)) (.word w27)) (.word w27))) (.word w27))) (.word w27)))
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0_0 11726710416831 47552535724032=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0_1 : NCover := (.word w27)
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0_1 35502978278847 47552535724032=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0 : NCover := .two toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0_0 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0_1
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0 11726710416831 23776267862016=true := pair coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0_0 coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0_1
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_1 : NCover := (.word w27)
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_1 23614844347839 23776267862016=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1 : NCover := .two toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_1
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1 11726710416831 11888133931008=true := pair coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_0 coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1_1
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1 : NCover := .two toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_0 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1 5782643451327 5944066965504=true := pair coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_0 coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1_1
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1 : NCover := .two toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_0 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1 2810609968575 2972033482752=true := pair coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_0 coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1_1
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1 : NCover := .two toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_0 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1 1324593227199 1486016741376=true := pair coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_0 coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1_1
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1 : NCover := .two toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_0 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1 581584856511 743008370688=true := pair coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_0 coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1_1
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1 : NCover := .two toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_0 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1 210080671167 371504185344=true := pair coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_0 coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1_1
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0 : NCover := .two toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_0 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0 24328578495 185752092672=true := pair coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_0 coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0_1
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0_1 : NCover := (.word w27)
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_1 117204624831 185752092672=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0_0_1_0 : NCover := .two toriginal_1_1_0_0_1_1_0_0_0_0_1_0_0 toriginal_1_1_0_0_1_1_0_0_0_0_1_0_1
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_0 24328578495 92876046336=true := pair coriginal_1_1_0_0_1_1_0_0_0_0_1_0_0 coriginal_1_1_0_0_1_1_0_0_0_0_1_0_1
def toriginal_1_1_0_0_1_1_0_0_0_0_1_1 : NCover := (.word w27)
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1_1 70766601663 92876046336=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0_0_1 : NCover := .two toriginal_1_1_0_0_1_1_0_0_0_0_1_0 toriginal_1_1_0_0_1_1_0_0_0_0_1_1
theorem coriginal_1_1_0_0_1_1_0_0_0_0_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0_1 24328578495 46438023168=true := pair coriginal_1_1_0_0_1_1_0_0_0_0_1_0 coriginal_1_1_0_0_1_1_0_0_0_0_1_1
def toriginal_1_1_0_0_1_1_0_0_0_0 : NCover := .two toriginal_1_1_0_0_1_1_0_0_0_0_0 toriginal_1_1_0_0_1_1_0_0_0_0_1
theorem coriginal_1_1_0_0_1_1_0_0_0_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_0 1109566911 23219011584=true := pair coriginal_1_1_0_0_1_1_0_0_0_0_0 coriginal_1_1_0_0_1_1_0_0_0_0_1
def toriginal_1_1_0_0_1_1_0_0_0_1 : NCover := (.word w56)
theorem coriginal_1_1_0_0_1_1_0_0_0_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0_1 12719072703 23219011584=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0_0 : NCover := .two toriginal_1_1_0_0_1_1_0_0_0_0 toriginal_1_1_0_0_1_1_0_0_0_1
theorem coriginal_1_1_0_0_1_1_0_0_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_0 1109566911 11609505792=true := pair coriginal_1_1_0_0_1_1_0_0_0_0 coriginal_1_1_0_0_1_1_0_0_0_1
def toriginal_1_1_0_0_1_1_0_0_1 : NCover := (.word w56)
theorem coriginal_1_1_0_0_1_1_0_0_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0_1 6914319807 11609505792=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0_0 : NCover := .two toriginal_1_1_0_0_1_1_0_0_0 toriginal_1_1_0_0_1_1_0_0_1
theorem coriginal_1_1_0_0_1_1_0_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_0 1109566911 5804752896=true := pair coriginal_1_1_0_0_1_1_0_0_0 coriginal_1_1_0_0_1_1_0_0_1
def toriginal_1_1_0_0_1_1_0_1 : NCover := (.word w72)
theorem coriginal_1_1_0_0_1_1_0_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0_1 4011943359 5804752896=true := by decide +kernel
def toriginal_1_1_0_0_1_1_0 : NCover := .two toriginal_1_1_0_0_1_1_0_0 toriginal_1_1_0_0_1_1_0_1
theorem coriginal_1_1_0_0_1_1_0 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_0 1109566911 2902376448=true := pair coriginal_1_1_0_0_1_1_0_0 coriginal_1_1_0_0_1_1_0_1
def toriginal_1_1_0_0_1_1_1 : NCover := (.word w57)
theorem coriginal_1_1_0_0_1_1_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1_1 2560755135 2902376448=true := by decide +kernel
def toriginal_1_1_0_0_1_1 : NCover := .two toriginal_1_1_0_0_1_1_0 toriginal_1_1_0_0_1_1_1
theorem coriginal_1_1_0_0_1_1 : gSafe marks 38 38 toriginal_1_1_0_0_1_1 1109566911 1451188224=true := pair coriginal_1_1_0_0_1_1_0 coriginal_1_1_0_0_1_1_1
def toriginal_1_1_0_0_1 : NCover := .two toriginal_1_1_0_0_1_0 toriginal_1_1_0_0_1_1
theorem coriginal_1_1_0_0_1 : gSafe marks 38 38 toriginal_1_1_0_0_1 383972799 725594112=true := pair coriginal_1_1_0_0_1_0 coriginal_1_1_0_0_1_1
def toriginal_1_1_0_0 : NCover := .two toriginal_1_1_0_0_0 toriginal_1_1_0_0_1
theorem coriginal_1_1_0_0 : gSafe marks 38 38 toriginal_1_1_0_0 21175743 362797056=true := pair coriginal_1_1_0_0_0 coriginal_1_1_0_0_1
def toriginal_1_1_0_1 : NCover := (.word w25)
theorem coriginal_1_1_0_1 : gSafe marks 38 38 toriginal_1_1_0_1 142108095 362797056=true := by decide +kernel
def toriginal_1_1_0_2 : NCover := (.word w26)
theorem coriginal_1_1_0_2 : gSafe marks 38 38 toriginal_1_1_0_2 263040447 362797056=true := by decide +kernel
def toriginal_1_1_0 : NCover := .three toriginal_1_1_0_0 toriginal_1_1_0_1 toriginal_1_1_0_2
theorem coriginal_1_1_0 : gSafe marks 38 38 toriginal_1_1_0 21175743 120932352=true := triple coriginal_1_1_0_0 coriginal_1_1_0_1 coriginal_1_1_0_2
def toriginal_1_1_1 : NCover := (.word w46)
theorem coriginal_1_1_1 : gSafe marks 38 38 toriginal_1_1_1 61486527 120932352=true := by decide +kernel
def toriginal_1_1_2_0_0 : NCover := (.two (.word w1) (.two (.two (.word w3) (.two (.word w6) (.word w30))) (.word w28)))
theorem coriginal_1_1_2_0_0 : gSafe marks 38 38 toriginal_1_1_2_0_0 101797311 725594112=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_0 : NCover := (.word w56)
theorem coriginal_1_1_2_0_1_0_0_0_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_0 464594367 11609505792=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1_0_0 : NCover := (.word w27)
theorem coriginal_1_1_2_0_1_0_0_0_1_0_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_0 6269347263 46438023168=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1_0_1_0 : NCover := (.word w27)
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_0 29488358847 92876046336=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_0 : NCover := (.word w27)
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_0 75926382015 185752092672=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_0 : NCover := (.word w27)
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_0 168802428351 5944066965504=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_0 : NCover := (.word w27)
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_0 3140835911103 11888133931008=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0_0 : NCover := (.word w27)
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0_0 9084902876607 47552535724032=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0_1 : NCover := (.two (.word w27) (.two (.two (.two (.two (.word w27) (.two (.word w27) (.two (.two (.two (.word w27) (.two (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.word w27) (.two (.two (.two (.word w27) (.word w27)) (.word w27)) (.word w27))) (.word w27))))) (.word w27)) (.word w27)) (.word w27))))) (.word w27)) (.word w27)))))) (.word w27)) (.word w27)) (.word w27))))))) (.word w27)) (.word w27))) (.word w27)) (.word w27)))) (.word w27)) (.word w27)) (.word w27)))
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0_1 32861170738623 47552535724032=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0 : NCover := .two toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0_0 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0_1
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0 9084902876607 23776267862016=true := pair coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0_0 coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0_1
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_1 : NCover := (.word w27)
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_1 20973036807615 23776267862016=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1 : NCover := .two toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_1
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1 9084902876607 11888133931008=true := pair coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_0 coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1_1
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1 : NCover := .two toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_0 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1 3140835911103 5944066965504=true := pair coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_0 coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1_1
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0 : NCover := .two toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_0 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0 168802428351 2972033482752=true := pair coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_0 coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0_1
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_1 : NCover := (.word w27)
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_1 1654819169727 2972033482752=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0 : NCover := .two toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_1
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0 168802428351 1486016741376=true := pair coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_0 coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0_1
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_1 : NCover := (.word w27)
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_1 911810799039 1486016741376=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0 : NCover := .two toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_1
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0 168802428351 743008370688=true := pair coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_0 coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0_1
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_1 : NCover := (.word w27)
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_1 540306613695 743008370688=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0 : NCover := .two toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_1
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0 168802428351 371504185344=true := pair coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_0 coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0_1
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_1 : NCover := (.word w27)
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_1 354554521023 371504185344=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1 : NCover := .two toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_1
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1 168802428351 185752092672=true := pair coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_0 coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1_1
def toriginal_1_1_2_0_1_0_0_0_1_0_1_1 : NCover := .two toriginal_1_1_2_0_1_0_0_0_1_0_1_1_0 toriginal_1_1_2_0_1_0_0_0_1_0_1_1_1
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1_1 75926382015 92876046336=true := pair coriginal_1_1_2_0_1_0_0_0_1_0_1_1_0 coriginal_1_1_2_0_1_0_0_0_1_0_1_1_1
def toriginal_1_1_2_0_1_0_0_0_1_0_1 : NCover := .two toriginal_1_1_2_0_1_0_0_0_1_0_1_0 toriginal_1_1_2_0_1_0_0_0_1_0_1_1
theorem coriginal_1_1_2_0_1_0_0_0_1_0_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0_1 29488358847 46438023168=true := pair coriginal_1_1_2_0_1_0_0_0_1_0_1_0 coriginal_1_1_2_0_1_0_0_0_1_0_1_1
def toriginal_1_1_2_0_1_0_0_0_1_0 : NCover := .two toriginal_1_1_2_0_1_0_0_0_1_0_0 toriginal_1_1_2_0_1_0_0_0_1_0_1
theorem coriginal_1_1_2_0_1_0_0_0_1_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_0 6269347263 23219011584=true := pair coriginal_1_1_2_0_1_0_0_0_1_0_0 coriginal_1_1_2_0_1_0_0_0_1_0_1
def toriginal_1_1_2_0_1_0_0_0_1_1 : NCover := (.word w56)
theorem coriginal_1_1_2_0_1_0_0_0_1_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1_1 17878853055 23219011584=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0_0_1 : NCover := .two toriginal_1_1_2_0_1_0_0_0_1_0 toriginal_1_1_2_0_1_0_0_0_1_1
theorem coriginal_1_1_2_0_1_0_0_0_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0_1 6269347263 11609505792=true := pair coriginal_1_1_2_0_1_0_0_0_1_0 coriginal_1_1_2_0_1_0_0_0_1_1
def toriginal_1_1_2_0_1_0_0_0 : NCover := .two toriginal_1_1_2_0_1_0_0_0_0 toriginal_1_1_2_0_1_0_0_0_1
theorem coriginal_1_1_2_0_1_0_0_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_0 464594367 5804752896=true := pair coriginal_1_1_2_0_1_0_0_0_0 coriginal_1_1_2_0_1_0_0_0_1
def toriginal_1_1_2_0_1_0_0_1 : NCover := (.word w72)
theorem coriginal_1_1_2_0_1_0_0_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0_1 3366970815 5804752896=true := by decide +kernel
def toriginal_1_1_2_0_1_0_0 : NCover := .two toriginal_1_1_2_0_1_0_0_0 toriginal_1_1_2_0_1_0_0_1
theorem coriginal_1_1_2_0_1_0_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_0 464594367 2902376448=true := pair coriginal_1_1_2_0_1_0_0_0 coriginal_1_1_2_0_1_0_0_1
def toriginal_1_1_2_0_1_0_1 : NCover := (.word w75)
theorem coriginal_1_1_2_0_1_0_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_0_1 1915782591 2902376448=true := by decide +kernel
def toriginal_1_1_2_0_1_0 : NCover := .two toriginal_1_1_2_0_1_0_0 toriginal_1_1_2_0_1_0_1
theorem coriginal_1_1_2_0_1_0 : gSafe marks 38 38 toriginal_1_1_2_0_1_0 464594367 1451188224=true := pair coriginal_1_1_2_0_1_0_0 coriginal_1_1_2_0_1_0_1
def toriginal_1_1_2_0_1_1 : NCover := (.two (.word w4) (.two (.two (.word w7) (.word w36)) (.three (.word w54) (.word w35) (.three (.word w16) (.word w33) (.three (.word w59) (.word w21) (.word w47))))))
theorem coriginal_1_1_2_0_1_1 : gSafe marks 38 38 toriginal_1_1_2_0_1_1 1190188479 1451188224=true := by decide +kernel
def toriginal_1_1_2_0_1 : NCover := .two toriginal_1_1_2_0_1_0 toriginal_1_1_2_0_1_1
theorem coriginal_1_1_2_0_1 : gSafe marks 38 38 toriginal_1_1_2_0_1 464594367 725594112=true := pair coriginal_1_1_2_0_1_0 coriginal_1_1_2_0_1_1
def toriginal_1_1_2_0 : NCover := .two toriginal_1_1_2_0_0 toriginal_1_1_2_0_1
theorem coriginal_1_1_2_0 : gSafe marks 38 38 toriginal_1_1_2_0 101797311 362797056=true := pair coriginal_1_1_2_0_0 coriginal_1_1_2_0_1
def toriginal_1_1_2_1_0_0 : NCover := (.two (.word w4) (.two (.two (.two (.two (.word w60) (.two (.word w39) (.two (.two (.word w39) (.two (.two (.word w39) (.two (.word w39) (.two (.word w39) (.two (.word w39) (.two (.word w39) (.two (.word w39) (.two (.word w39) (.two (.two (.word w39) (.two (.word w39) (.two (.word w39) (.two (.word w39) (.word w49))))) (.word w39))))))))) (.word w39))) (.word w39)))) (.two (.two (.word w38) (.two (.word w11) (.word w32))) (.word w40))) (.fork w2 w0 w18)) (.two (.word w36) (.word w7))))
theorem coriginal_1_1_2_1_0_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_0 222729663 1451188224=true := by decide +kernel
def toriginal_1_1_2_1_0_1_0 : NCover := (.two (.word w12) (.two (.two (.word w8) (.two (.two (.word w62) (.two (.word w71) (.two (.two (.word w31) (.word w66)) (.word w9)))) (.two (.word w13) (.three (.two (.two (.word w42) (.word w17)) (.two (.word w29) (.word w69))) (.word w24) (.two (.two (.word w17) (.word w42)) (.two (.word w69) (.word w29))))))) (.two (.two (.two (.word w52) (.two (.word w53) (.word w14))) (.word w22)) (.word w37))))
theorem coriginal_1_1_2_1_0_1_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_0 948323775 2902376448=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_0 : NCover := (.word w56)
theorem coriginal_1_1_2_1_0_1_1_0_0_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_0 2399511999 23219011584=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_0 : NCover := (.word w27)
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_0 14009017791 185752092672=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_0 : NCover := (.word w27)
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_0 106885064127 371504185344=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_0 : NCover := (.word w27)
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_0 292637156799 743008370688=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_0 : NCover := (.word w27)
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_0 664141342143 2972033482752=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_0 : NCover := (.word w27)
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_0 2150158083519 5944066965504=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_0 : NCover := (.word w27)
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_0 5122191566271 23776267862016=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1_0 : NCover := (.two (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.two (.two (.word w27) (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.two (.two (.word w27) (.two (.two (.two (.word w27) (.two (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.two (.two (.two (.two (.word w27) (.two (.word w27) (.two (.two (.word w27) (.two (.word w27) (.two (.word w27) (.word w27)))) (.word w27)))) (.word w27)) (.word w27)) (.word w27))))) (.word w27)) (.word w27))) (.word w27)) (.word w27))) (.word w27)) (.word w27)) (.word w27))))) (.word w27))) (.word w27)) (.word w27)) (.word w27)))))) (.word w27))))) (.word w27)) (.word w27))
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1_0 17010325497279 47552535724032=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1_1 : NCover := (.word w27)
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1_1 40786593359295 47552535724032=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1 : NCover := .two toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1_0 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1_1
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1 17010325497279 23776267862016=true := pair coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1_0 coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1_1
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0 : NCover := .two toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_0 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0 5122191566271 11888133931008=true := pair coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_0 coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0_1
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_1 : NCover := (.word w27)
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_1 11066258531775 11888133931008=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1 : NCover := .two toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_1
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1 5122191566271 5944066965504=true := pair coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_0 coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1_1
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1 : NCover := .two toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_0 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1 2150158083519 2972033482752=true := pair coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_0 coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1_1
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0 : NCover := .two toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_0 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0 664141342143 1486016741376=true := pair coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_0 coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0_1
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_1 : NCover := (.word w27)
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_1 1407149712831 1486016741376=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1 : NCover := .two toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_1
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1 664141342143 743008370688=true := pair coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_0 coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1_1
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1 : NCover := .two toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_0 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1 292637156799 371504185344=true := pair coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_0 coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1_1
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1 : NCover := .two toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_0 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1 106885064127 185752092672=true := pair coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_0 coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1_1
def toriginal_1_1_2_1_0_1_1_0_0_1_0_0 : NCover := .two toriginal_1_1_2_1_0_1_1_0_0_1_0_0_0 toriginal_1_1_2_1_0_1_1_0_0_1_0_0_1
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_0 14009017791 92876046336=true := pair coriginal_1_1_2_1_0_1_1_0_0_1_0_0_0 coriginal_1_1_2_1_0_1_1_0_0_1_0_0_1
def toriginal_1_1_2_1_0_1_1_0_0_1_0_1 : NCover := (.word w27)
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0_1 60447040959 92876046336=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_1_0 : NCover := .two toriginal_1_1_2_1_0_1_1_0_0_1_0_0 toriginal_1_1_2_1_0_1_1_0_0_1_0_1
theorem coriginal_1_1_2_1_0_1_1_0_0_1_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_0 14009017791 46438023168=true := pair coriginal_1_1_2_1_0_1_1_0_0_1_0_0 coriginal_1_1_2_1_0_1_1_0_0_1_0_1
def toriginal_1_1_2_1_0_1_1_0_0_1_1 : NCover := (.word w27)
theorem coriginal_1_1_2_1_0_1_1_0_0_1_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1_1 37228029375 46438023168=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0_0_1 : NCover := .two toriginal_1_1_2_1_0_1_1_0_0_1_0 toriginal_1_1_2_1_0_1_1_0_0_1_1
theorem coriginal_1_1_2_1_0_1_1_0_0_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0_1 14009017791 23219011584=true := pair coriginal_1_1_2_1_0_1_1_0_0_1_0 coriginal_1_1_2_1_0_1_1_0_0_1_1
def toriginal_1_1_2_1_0_1_1_0_0 : NCover := .two toriginal_1_1_2_1_0_1_1_0_0_0 toriginal_1_1_2_1_0_1_1_0_0_1
theorem coriginal_1_1_2_1_0_1_1_0_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_0 2399511999 11609505792=true := pair coriginal_1_1_2_1_0_1_1_0_0_0 coriginal_1_1_2_1_0_1_1_0_0_1
def toriginal_1_1_2_1_0_1_1_0_1 : NCover := (.word w56)
theorem coriginal_1_1_2_1_0_1_1_0_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0_1 8204264895 11609505792=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1_0 : NCover := .two toriginal_1_1_2_1_0_1_1_0_0 toriginal_1_1_2_1_0_1_1_0_1
theorem coriginal_1_1_2_1_0_1_1_0 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_0 2399511999 5804752896=true := pair coriginal_1_1_2_1_0_1_1_0_0 coriginal_1_1_2_1_0_1_1_0_1
def toriginal_1_1_2_1_0_1_1_1 : NCover := (.word w72)
theorem coriginal_1_1_2_1_0_1_1_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1_1 5301888447 5804752896=true := by decide +kernel
def toriginal_1_1_2_1_0_1_1 : NCover := .two toriginal_1_1_2_1_0_1_1_0 toriginal_1_1_2_1_0_1_1_1
theorem coriginal_1_1_2_1_0_1_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1_1 2399511999 2902376448=true := pair coriginal_1_1_2_1_0_1_1_0 coriginal_1_1_2_1_0_1_1_1
def toriginal_1_1_2_1_0_1 : NCover := .two toriginal_1_1_2_1_0_1_0 toriginal_1_1_2_1_0_1_1
theorem coriginal_1_1_2_1_0_1 : gSafe marks 38 38 toriginal_1_1_2_1_0_1 948323775 1451188224=true := pair coriginal_1_1_2_1_0_1_0 coriginal_1_1_2_1_0_1_1
def toriginal_1_1_2_1_0 : NCover := .two toriginal_1_1_2_1_0_0 toriginal_1_1_2_1_0_1
theorem coriginal_1_1_2_1_0 : gSafe marks 38 38 toriginal_1_1_2_1_0 222729663 725594112=true := pair coriginal_1_1_2_1_0_0 coriginal_1_1_2_1_0_1
def toriginal_1_1_2_1_1 : NCover := (.two (.word w1) (.two (.word w28) (.two (.word w3) (.two (.word w30) (.word w6)))))
theorem coriginal_1_1_2_1_1 : gSafe marks 38 38 toriginal_1_1_2_1_1 585526719 725594112=true := by decide +kernel
def toriginal_1_1_2_1 : NCover := .two toriginal_1_1_2_1_0 toriginal_1_1_2_1_1
theorem coriginal_1_1_2_1 : gSafe marks 38 38 toriginal_1_1_2_1 222729663 362797056=true := pair coriginal_1_1_2_1_0 coriginal_1_1_2_1_1
def toriginal_1_1_2_2 : NCover := (.word w20)
theorem coriginal_1_1_2_2 : gSafe marks 38 38 toriginal_1_1_2_2 343662015 362797056=true := by decide +kernel
def toriginal_1_1_2 : NCover := .three toriginal_1_1_2_0 toriginal_1_1_2_1 toriginal_1_1_2_2
theorem coriginal_1_1_2 : gSafe marks 38 38 toriginal_1_1_2 101797311 120932352=true := triple coriginal_1_1_2_0 coriginal_1_1_2_1 coriginal_1_1_2_2
def toriginal_1_1 : NCover := .three toriginal_1_1_0 toriginal_1_1_1 toriginal_1_1_2
theorem coriginal_1_1 : gSafe marks 38 38 toriginal_1_1 21175743 40310784=true := triple coriginal_1_1_0 coriginal_1_1_1 coriginal_1_1_2
def toriginal_1_2 : NCover := (.word w48)
theorem coriginal_1_2 : gSafe marks 38 38 toriginal_1_2 34612671 40310784=true := by decide +kernel
def toriginal_1 : NCover := .three toriginal_1_0 toriginal_1_1 toriginal_1_2
theorem coriginal_1 : gSafe marks 38 38 toriginal_1 7738815 13436928=true := triple coriginal_1_0 coriginal_1_1 coriginal_1_2
def toriginal_2 : NCover := (.word w15)
theorem coriginal_2 : gSafe marks 38 38 toriginal_2 12217791 13436928=true := by decide +kernel
def toriginal : NCover := .three toriginal_0 toriginal_1 toriginal_2
theorem coriginal : gSafe marks 38 38 toriginal 3259839 4478976=true := triple coriginal_0 coriginal_1 coriginal_2
/-- The two last owned short cells close by a legal INTERNAL -17 center.
The prefix OOOOOOHOOOOOHOOH is (1594323n+1738387)/65536.
Refine its unique dyadic -17 tail to height18, append the previously proved
minus-seventeen receiver, and close every side cylinder at the original purse.
Credit: kolpakovalexander's ladders, FreshC7 literal integration, 313 internal
prefix transport, and Sven's template/packing guidance. -/
theorem centers_descent {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : Nat} (below : TriplingAgreementBelowWith V P B) (a k : Nat)
    (ha : a=5973734847 ∨ a=1673917887)
    (budget : 38*(a+11609505792*k) ≤ V B) :
    ∃ y,0<y ∧ y<a+11609505792*k ∧ (P (a+11609505792*k) ↔ P y) := by
  rcases ha with rfl|rfl
  · obtain ⟨y,pos,small,same⟩ := gSafe_sound hp prices below ta 5973734847 11609505792 k ca budget
    exact ⟨y,pos,by omega,same⟩
  · obtain ⟨y,pos,small,same⟩ := gSafe_sound hp prices below tb 1673917887 11609505792 k cb budget
    exact ⟨y,pos,by omega,same⟩
theorem original_descent {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : Nat} (below : TriplingAgreementBelowWith V P B) (k : Nat)
    (budget : 38*(3259839+4478976*k) ≤ V B) :
    ∃ y,0<y ∧ y<3259839+4478976*k ∧ (P (3259839+4478976*k) ↔ P y) := by
  obtain ⟨y,pos,small,same⟩ := gSafe_sound hp prices below toriginal 3259839 4478976 k coriginal budget
  exact ⟨y,pos,by omega,same⟩
#print axioms ca
#print axioms cb
#print axioms coriginal
#print axioms centers_descent
#print axioms original_descent
end CollatzConjecture.TriplingClockTwoFourthCenters
