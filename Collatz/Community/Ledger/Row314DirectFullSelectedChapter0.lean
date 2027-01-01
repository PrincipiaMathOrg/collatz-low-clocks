import Collatz.Community.Ledger.Row314EnvelopeLocateAvoid
import Collatz.Community.Ledger.Row314DirectFullGroups
import Collatz.Community.Ledger.Row314CompFiveLocateChapter0

namespace CollatzConjecture.Row314DirectFullSelected
open Row314EnvelopeLocateAvoid (ChosenSafe locate_safe empty push)
open Row314CompFiveLocate
open Row314CompFiveSelector
open Row314DirectFullGroups (bad)
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

open private prior0 tree0 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

/-- Certify the initial chapter against the direct-caller exclusions. -/
theorem safe0 : ChosenSafe bad take0 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior0) (tree:=tree0) (n:=root0)
    (by decide +kernel) empty

open private prior1 tree1 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe1 : ChosenSafe bad take1 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior1) (tree:=tree1) (n:=root1)
    (by decide +kernel) empty

open private prior2 tree2 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe2 : ChosenSafe bad take2 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior2) (tree:=tree2) (n:=root2)
    (by decide +kernel) (push empty safe0)

open private prior3 tree3 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe3 : ChosenSafe bad take3 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior3) (tree:=tree3) (n:=root3)
    (by decide +kernel) empty

open private prior4 tree4 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe4 : ChosenSafe bad take4 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior4) (tree:=tree4) (n:=root4)
    (by decide +kernel) empty

open private prior5 tree5 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe5 : ChosenSafe bad take5 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior5) (tree:=tree5) (n:=root5)
    (by decide +kernel) empty

open private prior6 tree6 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe6 : ChosenSafe bad take6 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior6) (tree:=tree6) (n:=root6)
    (by decide +kernel) empty

open private prior7 tree7 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe7 : ChosenSafe bad take7 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior7) (tree:=tree7) (n:=root7)
    (by decide +kernel) empty

open private prior8 tree8 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe8 : ChosenSafe bad take8 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior8) (tree:=tree8) (n:=root8)
    (by decide +kernel) (push empty safe7)

open private prior9 tree9 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe9 : ChosenSafe bad take9 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior9) (tree:=tree9) (n:=root9)
    (by decide +kernel) (push empty safe4)

open private prior10 tree10 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe10 : ChosenSafe bad take10 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior10) (tree:=tree10) (n:=root10)
    (by decide +kernel) (push empty safe8)

open private prior11 tree11 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe11 : ChosenSafe bad take11 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior11) (tree:=tree11) (n:=root11)
    (by decide +kernel) empty

open private prior12 tree12 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe12 : ChosenSafe bad take12 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior12) (tree:=tree12) (n:=root12)
    (by decide +kernel) empty

open private prior13 tree13 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe13 : ChosenSafe bad take13 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior13) (tree:=tree13) (n:=root13)
    (by decide +kernel) empty

open private prior14 tree14 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe14 : ChosenSafe bad take14 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior14) (tree:=tree14) (n:=root14)
    (by decide +kernel) empty

open private prior15 tree15 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe15 : ChosenSafe bad take15 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior15) (tree:=tree15) (n:=root15)
    (by decide +kernel) (push empty safe13)

open private prior16 tree16 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe16 : ChosenSafe bad take16 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior16) (tree:=tree16) (n:=root16)
    (by decide +kernel) empty

open private prior17 tree17 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe17 : ChosenSafe bad take17 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior17) (tree:=tree17) (n:=root17)
    (by decide +kernel) empty

open private prior18 tree18 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe18 : ChosenSafe bad take18 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior18) (tree:=tree18) (n:=root18)
    (by decide +kernel) (push empty safe17)

open private prior19 tree19 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe19 : ChosenSafe bad take19 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior19) (tree:=tree19) (n:=root19)
    (by decide +kernel) empty

open private prior20 tree20 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe20 : ChosenSafe bad take20 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior20) (tree:=tree20) (n:=root20)
    (by decide +kernel) empty

open private prior21 tree21 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe21 : ChosenSafe bad take21 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior21) (tree:=tree21) (n:=root21)
    (by decide +kernel) empty

open private prior22 tree22 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe22 : ChosenSafe bad take22 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior22) (tree:=tree22) (n:=root22)
    (by decide +kernel) empty

open private prior23 tree23 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe23 : ChosenSafe bad take23 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior23) (tree:=tree23) (n:=root23)
    (by decide +kernel) (push empty safe22)

open private prior24 tree24 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe24 : ChosenSafe bad take24 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior24) (tree:=tree24) (n:=root24)
    (by decide +kernel) (push (push (push empty safe16) safe18) safe19)

open private prior25 tree25 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe25 : ChosenSafe bad take25 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior25) (tree:=tree25) (n:=root25)
    (by decide +kernel) (push (push (push (push empty safe11) safe12) safe15) safe14)

open private prior26 tree26 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe26 : ChosenSafe bad take26 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior26) (tree:=tree26) (n:=root26)
    (by decide +kernel) (push (push (push (push empty safe9) safe6) safe5) safe10)

open private prior27 tree27 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

theorem safe27 : ChosenSafe bad take27 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior27) (tree:=tree27) (n:=root27)
    (by decide +kernel) empty

end CollatzConjecture.Row314DirectFullSelected
