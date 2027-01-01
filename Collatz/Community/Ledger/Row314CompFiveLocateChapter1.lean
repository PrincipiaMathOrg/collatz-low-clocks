import Collatz.Community.Ledger.Row314EnvelopeLocate
import Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
import Collatz.Community.Ledger.Row314CompFiveLocateChapter0

namespace CollatzConjecture.Row314CompFiveLocate
open Row314EnvelopeLocate (Contact Directory Exact locate)
open Row314CompFiveSelector

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

open private prior28 tree28 checked28 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices28 : Directory := #[]
def take28 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior28 choices28 tree28 root28

theorem spec28 (t : ℕ) : ∃ z, take28 t = some z ∧
    Exact Row314CompFiveData.header root28 t z :=
  Row314EnvelopeLocate.locate_spec checked28 Row314EnvelopeLocate.empty t

open private prior29 tree29 checked29 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices29 : Directory := #[]
def take29 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior29 choices29 tree29 root29

theorem spec29 (t : ℕ) : ∃ z, take29 t = some z ∧
    Exact Row314CompFiveData.header root29 t z :=
  Row314EnvelopeLocate.locate_spec checked29 Row314EnvelopeLocate.empty t

open private prior30 tree30 checked30 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices30 : Directory := (#[].push take27)
def take30 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior30 choices30 tree30 root30

theorem spec30 (t : ℕ) : ∃ z, take30 t = some z ∧
    Exact Row314CompFiveData.header root30 t z :=
  Row314EnvelopeLocate.locate_spec checked30 (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec27) t

open private prior31 tree31 checked31 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices31 : Directory := #[]
def take31 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior31 choices31 tree31 root31

theorem spec31 (t : ℕ) : ∃ z, take31 t = some z ∧
    Exact Row314CompFiveData.header root31 t z :=
  Row314EnvelopeLocate.locate_spec checked31 Row314EnvelopeLocate.empty t

open private prior32 tree32 checked32 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices32 : Directory := #[]
def take32 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior32 choices32 tree32 root32

theorem spec32 (t : ℕ) : ∃ z, take32 t = some z ∧
    Exact Row314CompFiveData.header root32 t z :=
  Row314EnvelopeLocate.locate_spec checked32 Row314EnvelopeLocate.empty t

open private prior33 tree33 checked33 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices33 : Directory := #[]
def take33 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior33 choices33 tree33 root33

theorem spec33 (t : ℕ) : ∃ z, take33 t = some z ∧
    Exact Row314CompFiveData.header root33 t z :=
  Row314EnvelopeLocate.locate_spec checked33 Row314EnvelopeLocate.empty t

open private prior34 tree34 checked34 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices34 : Directory := #[]
def take34 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior34 choices34 tree34 root34

theorem spec34 (t : ℕ) : ∃ z, take34 t = some z ∧
    Exact Row314CompFiveData.header root34 t z :=
  Row314EnvelopeLocate.locate_spec checked34 Row314EnvelopeLocate.empty t

open private prior35 tree35 checked35 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices35 : Directory := #[]
def take35 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior35 choices35 tree35 root35

theorem spec35 (t : ℕ) : ∃ z, take35 t = some z ∧
    Exact Row314CompFiveData.header root35 t z :=
  Row314EnvelopeLocate.locate_spec checked35 Row314EnvelopeLocate.empty t

open private prior36 tree36 checked36 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices36 : Directory := #[]
def take36 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior36 choices36 tree36 root36

theorem spec36 (t : ℕ) : ∃ z, take36 t = some z ∧
    Exact Row314CompFiveData.header root36 t z :=
  Row314EnvelopeLocate.locate_spec checked36 Row314EnvelopeLocate.empty t

open private prior37 tree37 checked37 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices37 : Directory := (#[].push take36)
def take37 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior37 choices37 tree37 root37

theorem spec37 (t : ℕ) : ∃ z, take37 t = some z ∧
    Exact Row314CompFiveData.header root37 t z :=
  Row314EnvelopeLocate.locate_spec checked37 (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec36) t

open private prior38 tree38 checked38 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices38 : Directory := (#[].push take32)
def take38 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior38 choices38 tree38 root38

theorem spec38 (t : ℕ) : ∃ z, take38 t = some z ∧
    Exact Row314CompFiveData.header root38 t z :=
  Row314EnvelopeLocate.locate_spec checked38 (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec32) t

open private prior39 tree39 checked39 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices39 : Directory := #[]
def take39 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior39 choices39 tree39 root39

theorem spec39 (t : ℕ) : ∃ z, take39 t = some z ∧
    Exact Row314CompFiveData.header root39 t z :=
  Row314EnvelopeLocate.locate_spec checked39 Row314EnvelopeLocate.empty t

open private prior40 tree40 checked40 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices40 : Directory := #[]
def take40 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior40 choices40 tree40 root40

theorem spec40 (t : ℕ) : ∃ z, take40 t = some z ∧
    Exact Row314CompFiveData.header root40 t z :=
  Row314EnvelopeLocate.locate_spec checked40 Row314EnvelopeLocate.empty t

open private prior41 tree41 checked41 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices41 : Directory := (#[].push take39)
def take41 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior41 choices41 tree41 root41

theorem spec41 (t : ℕ) : ∃ z, take41 t = some z ∧
    Exact Row314CompFiveData.header root41 t z :=
  Row314EnvelopeLocate.locate_spec checked41 (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec39) t

open private prior42 tree42 checked42 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices42 : Directory := ((#[].push take41).push take40)
def take42 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior42 choices42 tree42 root42

theorem spec42 (t : ℕ) : ∃ z, take42 t = some z ∧
    Exact Row314CompFiveData.header root42 t z :=
  Row314EnvelopeLocate.locate_spec checked42 (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec41) rfl spec40) t

open private prior43 tree43 checked43 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices43 : Directory := ((((#[].push take30).push take31).push take28).push take29)
def take43 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior43 choices43 tree43 root43

theorem spec43 (t : ℕ) : ∃ z, take43 t = some z ∧
    Exact Row314CompFiveData.header root43 t z :=
  Row314EnvelopeLocate.locate_spec checked43 (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec30) rfl spec31) rfl spec28) rfl spec29) t

open private prior44 tree44 checked44 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices44 : Directory := (((#[].push take2).push take1).push take3)
def take44 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior44 choices44 tree44 root44

theorem spec44 (t : ℕ) : ∃ z, take44 t = some z ∧
    Exact Row314CompFiveData.header root44 t z :=
  Row314EnvelopeLocate.locate_spec checked44 (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec2) rfl spec1) rfl spec3) t

open private prior45 tree45 checked45 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices45 : Directory := (((((((#[].push take43).push take38).push take33).push take35).push take34).push take37).push take42)
def take45 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior45 choices45 tree45 root45

theorem spec45 (t : ℕ) : ∃ z, take45 t = some z ∧
    Exact Row314CompFiveData.header root45 t z :=
  Row314EnvelopeLocate.locate_spec checked45 (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec43) rfl spec38) rfl spec33) rfl spec35) rfl spec34) rfl spec37) rfl spec42) t

open private prior46 tree46 checked46 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1

private def choices46 : Directory := ((((((((#[].push take44).push take26).push take25).push take24).push take21).push take20).push take23).push take45)
def take46 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior46 choices46 tree46 root46

theorem spec46 (t : ℕ) : ∃ z, take46 t = some z ∧
    Exact Row314CompFiveData.header root46 t z :=
  Row314EnvelopeLocate.locate_spec checked46 (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec44) rfl spec26) rfl spec25) rfl spec24) rfl spec21) rfl spec20) rfl spec23) rfl spec45) t

end CollatzConjecture.Row314CompFiveLocate
