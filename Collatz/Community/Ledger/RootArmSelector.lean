import Collatz.Community.Ledger.Row314EnvelopeLocateAvoid
import Collatz.Community.Ledger.Row314CompFiveLocate

/-!
# The native root46 selector on the exceptional arm charts

The header and price in pick_spec are insufficient. Check each of the
47 actual selector trees and each earlier directory. Nine indices are
absent, and four others have genuinely restricted local parameters.
-/
namespace CollatzConjecture.RootArmLines
open Row314CompFiveLocate Row314CompFiveSelector
open Row314GraphModularAvoid (Ray Safe)
open Row314EnvelopeLocateAvoid (ChosenSafe DirectorySafe locate_safe)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

def barred (i : ℕ) : List Ray :=
  if i=24 then [(0,1)] else
  if i=1106 then [(0,9),(1,9),(3,9),(4,9),(6,9),(8,9)] else
  if i=1953 then [(0,1)] else
  if i=1955 then [(0,1)] else
  if i=1956 then [(0,1)] else
  if i=1958 then [(0,3),(2,3)] else
  if i=1959 then [(0,1)] else
  if i=1960 then [(0,1)] else
  if i=1972 then [(0,1)] else
  if i=1974 then [(0,1)] else
  if i=1987 then [(0,1)] else
  if i=2008 then [(1,2)] else
  if i=2018 then [(0,2)] else
  []

open private prior0 tree0 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices0 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok0 : ChosenSafe barred take0 :=
  locate_safe (bad:=barred) (prior:=prior0) (early:=choices0) (tree:=tree0) (n:=root0)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior1 tree1 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices1 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok1 : ChosenSafe barred take1 :=
  locate_safe (bad:=barred) (prior:=prior1) (early:=choices1) (tree:=tree1) (n:=root1)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior2 tree2 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices2 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok2 : ChosenSafe barred take2 :=
  locate_safe (bad:=barred) (prior:=prior2) (early:=choices2) (tree:=tree2) (n:=root2)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok0)

open private prior3 tree3 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices3 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok3 : ChosenSafe barred take3 :=
  locate_safe (bad:=barred) (prior:=prior3) (early:=choices3) (tree:=tree3) (n:=root3)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior4 tree4 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices4 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok4 : ChosenSafe barred take4 :=
  locate_safe (bad:=barred) (prior:=prior4) (early:=choices4) (tree:=tree4) (n:=root4)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior5 tree5 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices5 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok5 : ChosenSafe barred take5 :=
  locate_safe (bad:=barred) (prior:=prior5) (early:=choices5) (tree:=tree5) (n:=root5)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior6 tree6 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices6 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok6 : ChosenSafe barred take6 :=
  locate_safe (bad:=barred) (prior:=prior6) (early:=choices6) (tree:=tree6) (n:=root6)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior7 tree7 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices7 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok7 : ChosenSafe barred take7 :=
  locate_safe (bad:=barred) (prior:=prior7) (early:=choices7) (tree:=tree7) (n:=root7)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior8 tree8 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices8 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok8 : ChosenSafe barred take8 :=
  locate_safe (bad:=barred) (prior:=prior8) (early:=choices8) (tree:=tree8) (n:=root8)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok7)

open private prior9 tree9 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices9 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok9 : ChosenSafe barred take9 :=
  locate_safe (bad:=barred) (prior:=prior9) (early:=choices9) (tree:=tree9) (n:=root9)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok4)

open private prior10 tree10 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices10 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok10 : ChosenSafe barred take10 :=
  locate_safe (bad:=barred) (prior:=prior10) (early:=choices10) (tree:=tree10) (n:=root10)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok8)

open private prior11 tree11 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices11 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok11 : ChosenSafe barred take11 :=
  locate_safe (bad:=barred) (prior:=prior11) (early:=choices11) (tree:=tree11) (n:=root11)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior12 tree12 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices12 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok12 : ChosenSafe barred take12 :=
  locate_safe (bad:=barred) (prior:=prior12) (early:=choices12) (tree:=tree12) (n:=root12)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior13 tree13 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices13 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok13 : ChosenSafe barred take13 :=
  locate_safe (bad:=barred) (prior:=prior13) (early:=choices13) (tree:=tree13) (n:=root13)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior14 tree14 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices14 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok14 : ChosenSafe barred take14 :=
  locate_safe (bad:=barred) (prior:=prior14) (early:=choices14) (tree:=tree14) (n:=root14)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior15 tree15 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices15 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok15 : ChosenSafe barred take15 :=
  locate_safe (bad:=barred) (prior:=prior15) (early:=choices15) (tree:=tree15) (n:=root15)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok13)

open private prior16 tree16 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices16 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok16 : ChosenSafe barred take16 :=
  locate_safe (bad:=barred) (prior:=prior16) (early:=choices16) (tree:=tree16) (n:=root16)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior17 tree17 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices17 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok17 : ChosenSafe barred take17 :=
  locate_safe (bad:=barred) (prior:=prior17) (early:=choices17) (tree:=tree17) (n:=root17)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior18 tree18 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices18 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok18 : ChosenSafe barred take18 :=
  locate_safe (bad:=barred) (prior:=prior18) (early:=choices18) (tree:=tree18) (n:=root18)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok17)

open private prior19 tree19 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices19 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok19 : ChosenSafe barred take19 :=
  locate_safe (bad:=barred) (prior:=prior19) (early:=choices19) (tree:=tree19) (n:=root19)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior20 tree20 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices20 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok20 : ChosenSafe barred take20 :=
  locate_safe (bad:=barred) (prior:=prior20) (early:=choices20) (tree:=tree20) (n:=root20)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior21 tree21 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices21 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok21 : ChosenSafe barred take21 :=
  locate_safe (bad:=barred) (prior:=prior21) (early:=choices21) (tree:=tree21) (n:=root21)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior22 tree22 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices22 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok22 : ChosenSafe barred take22 :=
  locate_safe (bad:=barred) (prior:=prior22) (early:=choices22) (tree:=tree22) (n:=root22)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior23 tree23 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices23 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok23 : ChosenSafe barred take23 :=
  locate_safe (bad:=barred) (prior:=prior23) (early:=choices23) (tree:=tree23) (n:=root23)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok22)

open private prior24 tree24 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices24 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok24 : ChosenSafe barred take24 :=
  locate_safe (bad:=barred) (prior:=prior24) (early:=choices24) (tree:=tree24) (n:=root24)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok16) ok18) ok19)

open private prior25 tree25 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices25 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok25 : ChosenSafe barred take25 :=
  locate_safe (bad:=barred) (prior:=prior25) (early:=choices25) (tree:=tree25) (n:=root25)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok11) ok12) ok15) ok14)

open private prior26 tree26 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices26 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok26 : ChosenSafe barred take26 :=
  locate_safe (bad:=barred) (prior:=prior26) (early:=choices26) (tree:=tree26) (n:=root26)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok9) ok6) ok5) ok10)

open private prior27 tree27 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices27 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
private theorem ok27 : ChosenSafe barred take27 :=
  locate_safe (bad:=barred) (prior:=prior27) (early:=choices27) (tree:=tree27) (n:=root27)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior28 tree28 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices28 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok28 : ChosenSafe barred take28 :=
  locate_safe (bad:=barred) (prior:=prior28) (early:=choices28) (tree:=tree28) (n:=root28)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior29 tree29 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices29 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok29 : ChosenSafe barred take29 :=
  locate_safe (bad:=barred) (prior:=prior29) (early:=choices29) (tree:=tree29) (n:=root29)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior30 tree30 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices30 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok30 : ChosenSafe barred take30 :=
  locate_safe (bad:=barred) (prior:=prior30) (early:=choices30) (tree:=tree30) (n:=root30)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok27)

open private prior31 tree31 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices31 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok31 : ChosenSafe barred take31 :=
  locate_safe (bad:=barred) (prior:=prior31) (early:=choices31) (tree:=tree31) (n:=root31)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior32 tree32 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices32 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok32 : ChosenSafe barred take32 :=
  locate_safe (bad:=barred) (prior:=prior32) (early:=choices32) (tree:=tree32) (n:=root32)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior33 tree33 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices33 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok33 : ChosenSafe barred take33 :=
  locate_safe (bad:=barred) (prior:=prior33) (early:=choices33) (tree:=tree33) (n:=root33)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior34 tree34 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices34 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok34 : ChosenSafe barred take34 :=
  locate_safe (bad:=barred) (prior:=prior34) (early:=choices34) (tree:=tree34) (n:=root34)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior35 tree35 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices35 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok35 : ChosenSafe barred take35 :=
  locate_safe (bad:=barred) (prior:=prior35) (early:=choices35) (tree:=tree35) (n:=root35)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior36 tree36 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices36 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok36 : ChosenSafe barred take36 :=
  locate_safe (bad:=barred) (prior:=prior36) (early:=choices36) (tree:=tree36) (n:=root36)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior37 tree37 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices37 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok37 : ChosenSafe barred take37 :=
  locate_safe (bad:=barred) (prior:=prior37) (early:=choices37) (tree:=tree37) (n:=root37)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok36)

open private prior38 tree38 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices38 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok38 : ChosenSafe barred take38 :=
  locate_safe (bad:=barred) (prior:=prior38) (early:=choices38) (tree:=tree38) (n:=root38)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok32)

open private prior39 tree39 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices39 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok39 : ChosenSafe barred take39 :=
  locate_safe (bad:=barred) (prior:=prior39) (early:=choices39) (tree:=tree39) (n:=root39)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior40 tree40 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices40 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok40 : ChosenSafe barred take40 :=
  locate_safe (bad:=barred) (prior:=prior40) (early:=choices40) (tree:=tree40) (n:=root40)
    (header:=Row314CompFiveData.header) (by decide +kernel) Row314EnvelopeLocateAvoid.empty

open private prior41 tree41 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices41 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok41 : ChosenSafe barred take41 :=
  locate_safe (bad:=barred) (prior:=prior41) (early:=choices41) (tree:=tree41) (n:=root41)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok39)

open private prior42 tree42 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices42 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok42 : ChosenSafe barred take42 :=
  locate_safe (bad:=barred) (prior:=prior42) (early:=choices42) (tree:=tree42) (n:=root42)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok41) ok40)

open private prior43 tree43 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices43 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok43 : ChosenSafe barred take43 :=
  locate_safe (bad:=barred) (prior:=prior43) (early:=choices43) (tree:=tree43) (n:=root43)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok30) ok31) ok28) ok29)

open private prior44 tree44 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices44 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok44 : ChosenSafe barred take44 :=
  locate_safe (bad:=barred) (prior:=prior44) (early:=choices44) (tree:=tree44) (n:=root44)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok2) ok1) ok3)

open private prior45 tree45 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices45 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok45 : ChosenSafe barred take45 :=
  locate_safe (bad:=barred) (prior:=prior45) (early:=choices45) (tree:=tree45) (n:=root45)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok43) ok38) ok33) ok35) ok34) ok37) ok42)

open private prior46 tree46 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private choices46 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
private theorem ok46 : ChosenSafe barred take46 :=
  locate_safe (bad:=barred) (prior:=prior46) (early:=choices46) (tree:=tree46) (n:=root46)
    (header:=Row314CompFiveData.header) (by decide +kernel) (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push (Row314EnvelopeLocateAvoid.push Row314EnvelopeLocateAvoid.empty ok44) ok26) ok25) ok24) ok21) ok20) ok23) ok45)

theorem selected : ChosenSafe barred pick := ok46

#print axioms selected
end CollatzConjecture.RootArmLines
