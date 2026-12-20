import Collatz.Community.Ledger.TriplingChargedClassRank

/-! Exact trees from @williamblount's n-586d00fd22, findings--p254.
Finite original-root obligations only: this does not prove the global interval.
Route letters use the existing digits encoding, with both literal masks retained.
-/
namespace CollatzConjecture.TriplingFrozenAlternativeTransfers
open TriplingTowerForkRoute
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def alternative : List (ℕ × ℕ) := [(36,1),(72,55),(144,19),(144,64),(288,100),(288,172),(288,226),(288,262),(576,136),(576,280)]
def joint : List (ℕ × ℕ) := [(36,1),(72,55),(144,19),(144,64),(288,100),(288,136),(288,172),(288,226),(288,262),(576,280)]

/-- Literal 70-terminal tree for original chunk 45. -/
def root1 : NCover := (.two (.two (.three (.word (digits "OOOHOOOHOOOOHHIDIIDDIDDGOOHHIDIIIDIDIIDIIDIDIDROOHODDIRHOOHOOHOHOHHH")) (.word (digits "OOOHOOOHODDIIIDGRDIDIDDDIIDDIRHOOOHHOHOHOHHH")) (.three (.two (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHOHHI")) (.two (.word (digits "OOOHOOOHOOOOHHHOHH")) (.two (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHOHOHODDIDGRDIDIIIIDDIDIDIDIIIDIDROOHOOHHHOOHOHH")) (.fork (digits "OOOHOOOHODDIIIDGOHHOOHHOHHH") (digits "H") (digits "OOHHHHI"))))) (.three (.three (.two (.two (.fork (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHOH") (digits "H") (digits "ODDIDIIIIDDIDIDIDIIIDIDRDIDIDROOHODDIRH")) (.word (digits "OOOHOOOHOOOOHHHOHH"))) (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHOHHI"))) (.word (digits "ODDIDDIIIDIR")) (.two (.two (.word (digits "OOOHOOOHOOOOHHHOHH")) (.two (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHOHOHODDIDGRDIDIIIIDDIDIDIDIIIDIDROOHOOHHHOOHOHH")) (.fork (digits "OOOHOOOHODDIIIDGOHHOOHHOHHH") (digits "H") (digits "OOHHHHI")))) (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHOHHI")))) (.two (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHOHHI")) (.two (.two (.fork (digits "OOOHOOOHODDIIIDGOHHOOHHOHHH") (digits "H") (digits "OOHHHHI")) (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHOHOHODDIDGRDIDIIIIDDIDIDIDIIIDIDROOHOOHHHOOHOHH"))) (.word (digits "OOOHOOOHOOOOHHHOHH")))) (.word (digits "ODDIDDIIDDIIIDGOHHOOHHOOHHHHHHI"))) (.word (digits "OOOHODDIIDDDDIDIIDIDROOHODDIRHOOOHOOHOHOHHH")))) (.word (digits "OOOHOOOHOOOOHHHH"))) (.three (.word (digits "OOOHOOOHODDIIIDGRDIDIDDDIIDDIRHOOOHHOHOHOHHH")) (.word (digits "OOOHOOOHOOOOHHIDIIDDIDDGOOHHIDIIIDIDIIDIIDIDIDROOHODDIRHOOHOOHOHOHHH")) (.three (.word (digits "OOOHODDIIDDDDIDIIDIDROOHODDIRHOOOHOOHOHOHHH")) (.two (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHHH")) (.two (.two (.fork (digits "OOOHOOOHOOOOHHOOHHI") (digits "") (digits "ODDIDIDROOHOHHH")) (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHHOHH"))) (.two (.three (.word (digits "ODDIDDIIDDIIIDGOHHOOHHOOHHHHHHI")) (.three (.word (digits "ODDIDDIIIDIR")) (.two (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHHOOHHI")) (.two (.two (.two (.two (.fork (digits "OOOHOOOHOOOOHHOOOHHHOH") (digits "") (digits "ODDDDIIIDDIDDIIDIIIIDIIRHH")) (.word (digits "OOOHOOOHOOOOHHOOOHHHOHH"))) (.word (digits "OOOHOOOHOOOOHHOOOHHHOODDDDIDIDIIDDIIRHHOHH"))) (.word (digits "OOOHOOOHOOOOHHOOOHHHH"))) (.two (.word (digits "OOOHOOOHOOOOHHIDIIDGOHHHOOHOHOODDDDIDIDIRHOHOOHHHHH")) (.word (digits "ODDIIDIDGOHOHOHHOOOOHOHOHHOHOHHHOOHH"))))) (.two (.two (.two (.word (digits "OOOHOOOHOOOOHHIDIIDGOHHHOOHOHOODDDDIDIDIRHOHOOHHHHH")) (.word (digits "ODDIIDIDGOHOHOHHOOOOHOHOHHOHOHHHOOHH"))) (.two (.word (digits "OOOHOOOHOOOOHHOOOHHHH")) (.two (.two (.word (digits "OOOHOOOHOOOOHHOOOHHHOHH")) (.fork (digits "OOOHOOOHOOOOHHOOOHHHOH") (digits "") (digits "ODDDDIIIDDIDDIIDIIIIDIIRHH"))) (.word (digits "OOOHOOOHOOOOHHOOOHHHOODDDDIDIDIIDDIIRHHOHH"))))) (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHHOOHHI")))) (.two (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHHOOHHI")) (.two (.two (.three (.word (digits "ODDIDDIIIDIIIDGOHHOOOHHHOOOHHOOOHHHHI")) (.three (.two (.two (.word (digits "OOOHOOOHOOOOHHOOOHHHOHH")) (.fork (digits "OOOHOOOHOOOOHHOOOHHHOH") (digits "") (digits "ODDDDIIIDDIDDIIDIIIIDIIRHH"))) (.word (digits "OOOHOOOHOOOOHHOOOHHHOODDDDIDIDIIDDIIRHHOHH"))) (.two (.word (digits "OOOHOOOHOOOOHHOOOHHHOODDDDIDIDIIDDIIRHHOHH")) (.two (.word (digits "OOOHOOOHOOOOHHOOOHHHOHH")) (.fork (digits "OOOHOOOHOOOOHHOOOHHHOH") (digits "") (digits "ODDDDIIIDDIDDIIDIIIIDIIRHH")))) (.word (digits "ODDIDDIIIDIIIIII"))) (.two (.word (digits "OOOHOOOHOOOOHHOOOHHHOODDDDIDIDIIDDIIRHHOHH")) (.two (.word (digits "OOOHOOOHOOOOHHOOOHHHOHH")) (.fork (digits "OOOHOOOHOOOOHHOOOHHHOH") (digits "") (digits "ODDDDIIIDDIDDIIDIIIIDIIRHH"))))) (.word (digits "OOOHOOOHOOOOHHOOOHHHH"))) (.two (.word (digits "ODDIIDIDGOHOHOHHOOOOHOHOHHOHOHHHOOHH")) (.word (digits "OOOHOOOHOOOOHHIDIIDGOHHHOOHOHOODDDDIDIDIRHOHOOHHHHH")))))) (.word (digits "DDDIDDGOOHHOHHOHOOOHOOHHOOOOHHIDIIRHH"))))) (.two (.two (.two (.two (.two (.two (.two (.word (digits "OOOHOOOHOOOOHHOOOHHHOODDDDIDIDIIDDIIRHHOHH")) (.two (.word (digits "OOOHOOOHOOOOHHOOOHHHOHH")) (.fork (digits "OOOHOOOHOOOOHHOOOHHHOH") (digits "") (digits "ODDDDIIIDDIDDIIDIIIIDIIRHH")))) (.word (digits "OOOHOOOHOOOOHHOOOHHHH"))) (.two (.word (digits "OOOHOOOHOOOOHHIDIIDGOHHHOOHOHOODDDDIDIDIRHOHOOHHHHH")) (.word (digits "ODDIIDIDGOHOHOHHOOOOHOHOHHOHOHHHOOHH")))) (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHHOOHHI"))) (.word (digits "DDDIDDGOOHHOHHOHOOOHOOHHOOOOHHIDIIRHH"))) (.two (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHHOHH")) (.fork (digits "OOOHOOOHOOOOHHOOHHI") (digits "") (digits "ODDIDIDROOHOHHH")))) (.word (digits "OOOHOOOHODDIIIDGOHHOOHHOHHHHH"))))))

/-- Literal 15-terminal tree for original chunk 135. -/
def root2 : NCover := (.three (.word (digits "OOOOOOHODDIIIIIDDDDIDIIDIIRHHOOOHOOOOHHHOH")) (.word (digits "OOOOOOHODDIIIIIIDGOHHIDIIDDDIRHOOHODDIIIDDIIIDDGOOHOOHHOHHOOOHOOOHHOHHHHHHIII")) (.three (.fork (digits "") (digits "") (digits "ODGOHHIDIIDIDIIDIDIRHI")) (.three (.fork (digits "OOOOOOHOOOOOOHHIDIIIDDDDIDIIDIDDIRHOOOOOOOOHHIDIIIIIIIIDIII") (digits "OOHH") (digits "ODDIIDDIRHOOOHHIDII")) (.three (.word (digits "OOOOOOHODDIIIIIDDDDIDIDDIIIIIDIDROOHOOHOHHHHI")) (.fork (digits "") (digits "") (digits "OOODDDDDDIIDIIDIIDDIIIRHHHOOOOOHOOHHHHI")) (.three (.word (digits "DDDDDIIIDIDDDIIDDIRHOOOHHOHOHOOHHOHH")) (.three (.three (.word (digits "OOOOOOHODDIIIIIIDDIDDGOOHHIDIIIDIDIRDDDIDDIDDIIIRHHHOOOHHIDIII")) (.word (digits "OOOOOOHODDIIIIIIDGOHHIDIIDDDIRHOOHODDIIIDDIIIDIDDIIDDIRHOOOHHIDIII")) (.word (digits "ODDIDDIIDDDIDIIIIDIDIDROOHODDIRHI"))) (.word (digits "OOOOOOHODDIIIIIIDGOHHIDIIDIDIIDDDIIIIDIDIRHOHOOOOOOHOOHHHHI")) (.word (digits "OOOOOOHODDIIIIIIDGOHHIDIIDDDIRHOOHODDIIIDDIIDDIIDDIDIDROOHOHHHHII"))) (.word (digits "OOOOOOHOOOOOOHHIDIIIIDDDDIIDIIDIDDIDDIRDIDDDIIIDIRHOHHOOOOOHOOHHHHI")))) (.word (digits "DDDDDIIIDIDIDROOHODDIRH"))) (.word (digits "OOOOOOHOOOOOOHHIDIIIIDDDDIIDIIDIDDIDDIRDIDIDROOHOHHHHH"))))

/-- Literal 7-terminal tree for original chunk 135. -/
def root3 : NCover := (.three (.three (.word (digits "OODDDDIDIDDDIDIIIIIDIDROOHODDIRHOOOOOHOHHHHI")) (.word (digits "ODDIDDIIDDDIDIIIDIDROOHOOHHHOHH")) (.three (.word (digits "OOOOOOHODDIIIIIIDDIDDGOOHHIDIIIDIDIRHODDDDDDIIDDIIIRHHHOOOOOOOHHIDIIIIIIII")) (.word (digits "ODDIIDDDDDIIDDIIDIDIDIRHOHOOHOOHHHOHH")) (.word (digits "OOOOOOHODDIIIIIIDGOHHIDIIDIDIIDIDIIIDIDDIRHOOOOOOHOHHHHI")))) (.word (digits "OOOOOOHODDIIIIIIDGOHHIDIIDIDIIDIDIIIDIIGHOHOOHHOOOHHOOOHHOHOOHHOHHOHH")) (.fork (digits "ODDIIDI") (digits "H") (digits "ODDIIDDDIDIDIRHOHOOHHHOHH")))

theorem alternative_root1 : gSafe alternative 38 38 root1 1280743 1327104 = true := by decide
#print axioms alternative_root1

theorem joint_root1 : gSafe joint 38 38 root1 1280743 1327104 = true := by decide
#print axioms joint_root1

theorem alternative_root2 : gSafe alternative 38 38 root2 28657087 47775744 = true := by decide
#print axioms alternative_root2

theorem joint_root2 : gSafe joint 38 38 root2 28657087 47775744 = true := by decide
#print axioms joint_root2

theorem alternative_root3 : gSafe alternative 38 38 root3 125701567 161243136 = true := by decide
#print axioms alternative_root3

theorem joint_root3 : gSafe joint 38 38 root3 125701567 161243136 = true := by decide
#print axioms joint_root3

end CollatzConjecture.TriplingFrozenAlternativeTransfers
