import Collatz.Community.Ledger.Row314EnvelopeLocateAvoid
import Collatz.Community.Ledger.Row314CompFiveLocate
import Collatz.Community.Ledger.Row314BoardIssuerVisibilityBase

namespace CollatzConjecture.Row314BoardIssuerVisibility
open Row314EnvelopeLocateAvoid (ChosenSafe locate_safe empty push)
open Row314CompFiveLocate
open Row314CompFiveSelector
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

open private prior28 tree28 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe28 : ChosenSafe blocked take28 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior28) (tree:=tree28) (n:=root28)
    (by decide +kernel) empty

open private prior29 tree29 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe29 : ChosenSafe blocked take29 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior29) (tree:=tree29) (n:=root29)
    (by decide +kernel) empty

open private prior30 tree30 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe30 : ChosenSafe blocked take30 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior30) (tree:=tree30) (n:=root30)
    (by decide +kernel) (push empty safe27)

open private prior31 tree31 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe31 : ChosenSafe blocked take31 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior31) (tree:=tree31) (n:=root31)
    (by decide +kernel) empty

open private prior32 tree32 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe32 : ChosenSafe blocked take32 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior32) (tree:=tree32) (n:=root32)
    (by decide +kernel) empty

open private prior33 tree33 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe33 : ChosenSafe blocked take33 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior33) (tree:=tree33) (n:=root33)
    (by decide +kernel) empty

open private prior34 tree34 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe34 : ChosenSafe blocked take34 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior34) (tree:=tree34) (n:=root34)
    (by decide +kernel) empty

open private prior35 tree35 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe35 : ChosenSafe blocked take35 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior35) (tree:=tree35) (n:=root35)
    (by decide +kernel) empty

open private prior36 tree36 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe36 : ChosenSafe blocked take36 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior36) (tree:=tree36) (n:=root36)
    (by decide +kernel) empty

open private prior37 tree37 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe37 : ChosenSafe blocked take37 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior37) (tree:=tree37) (n:=root37)
    (by decide +kernel) (push empty safe36)

open private prior38 tree38 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe38 : ChosenSafe blocked take38 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior38) (tree:=tree38) (n:=root38)
    (by decide +kernel) (push empty safe32)

open private prior39 tree39 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe39 : ChosenSafe blocked take39 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior39) (tree:=tree39) (n:=root39)
    (by decide +kernel) empty

open private prior40 tree40 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe40 : ChosenSafe blocked take40 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior40) (tree:=tree40) (n:=root40)
    (by decide +kernel) empty

open private prior41 tree41 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe41 : ChosenSafe blocked take41 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior41) (tree:=tree41) (n:=root41)
    (by decide +kernel) (push empty safe39)

open private prior42 tree42 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe42 : ChosenSafe blocked take42 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior42) (tree:=tree42) (n:=root42)
    (by decide +kernel) (push (push empty safe41) safe40)

open private prior43 tree43 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe43 : ChosenSafe blocked take43 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior43) (tree:=tree43) (n:=root43)
    (by decide +kernel) (push (push (push (push empty safe30) safe31) safe28) safe29)

open private prior44 tree44 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe44 : ChosenSafe blocked take44 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior44) (tree:=tree44) (n:=root44)
    (by decide +kernel) (push (push (push empty safe2) safe1) safe3)

open private prior45 tree45 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe45 : ChosenSafe blocked take45 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior45) (tree:=tree45) (n:=root45)
    (by decide +kernel) (push (push (push (push (push (push (push empty safe43) safe38) safe33) safe35) safe34) safe37) safe42)

open private prior46 tree46 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

theorem safe46 : ChosenSafe blocked take46 :=
  locate_safe (header:=Row314CompFiveData.header) (prior:=prior46) (tree:=tree46) (n:=root46)
    (by decide +kernel) (push (push (push (push (push (push (push (push empty safe44) safe26) safe25) safe24) safe21) safe20) safe23) safe45)

/-- Every contact chosen by the genuine selector is on the enumerated leaf list. -/
theorem picked {t : ℕ} {z : Row314EnvelopeLocate.Contact}
    (h : Row314CompFiveLocate.pick t = some z) : visible z.index = true := by
  by_cases v : visible z.index = true
  · exact v
  · have impossible := safe46 t z h (0,1) (by simp [blocked,v])
    exact (impossible (by change z.parameter % 1 = 0; exact Nat.mod_one _)).elim

#print axioms picked

end CollatzConjecture.Row314BoardIssuerVisibility
