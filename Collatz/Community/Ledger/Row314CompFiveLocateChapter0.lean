import Collatz.Community.Ledger.Row314EnvelopeLocate
import Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

namespace CollatzConjecture.Row314CompFiveLocate
open Row314EnvelopeLocate (Contact Directory Exact locate)
open Row314CompFiveSelector

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

open private prior0 tree0 checked0 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices0 : Directory := #[]
def take0 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior0 choices0 tree0 root0

theorem spec0 (t : ℕ) : ∃ z, take0 t = some z ∧
    Exact Row314CompFiveData.header root0 t z :=
  Row314EnvelopeLocate.locate_spec checked0 Row314EnvelopeLocate.empty t

open private prior1 tree1 checked1 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices1 : Directory := #[]
def take1 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior1 choices1 tree1 root1

theorem spec1 (t : ℕ) : ∃ z, take1 t = some z ∧
    Exact Row314CompFiveData.header root1 t z :=
  Row314EnvelopeLocate.locate_spec checked1 Row314EnvelopeLocate.empty t

open private prior2 tree2 checked2 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices2 : Directory := (#[].push take0)
def take2 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior2 choices2 tree2 root2

theorem spec2 (t : ℕ) : ∃ z, take2 t = some z ∧
    Exact Row314CompFiveData.header root2 t z :=
  Row314EnvelopeLocate.locate_spec checked2 (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec0) t

open private prior3 tree3 checked3 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices3 : Directory := #[]
def take3 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior3 choices3 tree3 root3

theorem spec3 (t : ℕ) : ∃ z, take3 t = some z ∧
    Exact Row314CompFiveData.header root3 t z :=
  Row314EnvelopeLocate.locate_spec checked3 Row314EnvelopeLocate.empty t

open private prior4 tree4 checked4 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices4 : Directory := #[]
def take4 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior4 choices4 tree4 root4

theorem spec4 (t : ℕ) : ∃ z, take4 t = some z ∧
    Exact Row314CompFiveData.header root4 t z :=
  Row314EnvelopeLocate.locate_spec checked4 Row314EnvelopeLocate.empty t

open private prior5 tree5 checked5 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices5 : Directory := #[]
def take5 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior5 choices5 tree5 root5

theorem spec5 (t : ℕ) : ∃ z, take5 t = some z ∧
    Exact Row314CompFiveData.header root5 t z :=
  Row314EnvelopeLocate.locate_spec checked5 Row314EnvelopeLocate.empty t

open private prior6 tree6 checked6 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices6 : Directory := #[]
def take6 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior6 choices6 tree6 root6

theorem spec6 (t : ℕ) : ∃ z, take6 t = some z ∧
    Exact Row314CompFiveData.header root6 t z :=
  Row314EnvelopeLocate.locate_spec checked6 Row314EnvelopeLocate.empty t

open private prior7 tree7 checked7 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices7 : Directory := #[]
def take7 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior7 choices7 tree7 root7

theorem spec7 (t : ℕ) : ∃ z, take7 t = some z ∧
    Exact Row314CompFiveData.header root7 t z :=
  Row314EnvelopeLocate.locate_spec checked7 Row314EnvelopeLocate.empty t

open private prior8 tree8 checked8 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices8 : Directory := (#[].push take7)
def take8 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior8 choices8 tree8 root8

theorem spec8 (t : ℕ) : ∃ z, take8 t = some z ∧
    Exact Row314CompFiveData.header root8 t z :=
  Row314EnvelopeLocate.locate_spec checked8 (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec7) t

open private prior9 tree9 checked9 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices9 : Directory := (#[].push take4)
def take9 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior9 choices9 tree9 root9

theorem spec9 (t : ℕ) : ∃ z, take9 t = some z ∧
    Exact Row314CompFiveData.header root9 t z :=
  Row314EnvelopeLocate.locate_spec checked9 (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec4) t

open private prior10 tree10 checked10 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices10 : Directory := (#[].push take8)
def take10 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior10 choices10 tree10 root10

theorem spec10 (t : ℕ) : ∃ z, take10 t = some z ∧
    Exact Row314CompFiveData.header root10 t z :=
  Row314EnvelopeLocate.locate_spec checked10 (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec8) t

open private prior11 tree11 checked11 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices11 : Directory := #[]
def take11 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior11 choices11 tree11 root11

theorem spec11 (t : ℕ) : ∃ z, take11 t = some z ∧
    Exact Row314CompFiveData.header root11 t z :=
  Row314EnvelopeLocate.locate_spec checked11 Row314EnvelopeLocate.empty t

open private prior12 tree12 checked12 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices12 : Directory := #[]
def take12 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior12 choices12 tree12 root12

theorem spec12 (t : ℕ) : ∃ z, take12 t = some z ∧
    Exact Row314CompFiveData.header root12 t z :=
  Row314EnvelopeLocate.locate_spec checked12 Row314EnvelopeLocate.empty t

open private prior13 tree13 checked13 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices13 : Directory := #[]
def take13 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior13 choices13 tree13 root13

theorem spec13 (t : ℕ) : ∃ z, take13 t = some z ∧
    Exact Row314CompFiveData.header root13 t z :=
  Row314EnvelopeLocate.locate_spec checked13 Row314EnvelopeLocate.empty t

open private prior14 tree14 checked14 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices14 : Directory := #[]
def take14 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior14 choices14 tree14 root14

theorem spec14 (t : ℕ) : ∃ z, take14 t = some z ∧
    Exact Row314CompFiveData.header root14 t z :=
  Row314EnvelopeLocate.locate_spec checked14 Row314EnvelopeLocate.empty t

open private prior15 tree15 checked15 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices15 : Directory := (#[].push take13)
def take15 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior15 choices15 tree15 root15

theorem spec15 (t : ℕ) : ∃ z, take15 t = some z ∧
    Exact Row314CompFiveData.header root15 t z :=
  Row314EnvelopeLocate.locate_spec checked15 (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec13) t

open private prior16 tree16 checked16 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices16 : Directory := #[]
def take16 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior16 choices16 tree16 root16

theorem spec16 (t : ℕ) : ∃ z, take16 t = some z ∧
    Exact Row314CompFiveData.header root16 t z :=
  Row314EnvelopeLocate.locate_spec checked16 Row314EnvelopeLocate.empty t

open private prior17 tree17 checked17 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices17 : Directory := #[]
def take17 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior17 choices17 tree17 root17

theorem spec17 (t : ℕ) : ∃ z, take17 t = some z ∧
    Exact Row314CompFiveData.header root17 t z :=
  Row314EnvelopeLocate.locate_spec checked17 Row314EnvelopeLocate.empty t

open private prior18 tree18 checked18 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices18 : Directory := (#[].push take17)
def take18 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior18 choices18 tree18 root18

theorem spec18 (t : ℕ) : ∃ z, take18 t = some z ∧
    Exact Row314CompFiveData.header root18 t z :=
  Row314EnvelopeLocate.locate_spec checked18 (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec17) t

open private prior19 tree19 checked19 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices19 : Directory := #[]
def take19 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior19 choices19 tree19 root19

theorem spec19 (t : ℕ) : ∃ z, take19 t = some z ∧
    Exact Row314CompFiveData.header root19 t z :=
  Row314EnvelopeLocate.locate_spec checked19 Row314EnvelopeLocate.empty t

open private prior20 tree20 checked20 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices20 : Directory := #[]
def take20 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior20 choices20 tree20 root20

theorem spec20 (t : ℕ) : ∃ z, take20 t = some z ∧
    Exact Row314CompFiveData.header root20 t z :=
  Row314EnvelopeLocate.locate_spec checked20 Row314EnvelopeLocate.empty t

open private prior21 tree21 checked21 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices21 : Directory := #[]
def take21 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior21 choices21 tree21 root21

theorem spec21 (t : ℕ) : ∃ z, take21 t = some z ∧
    Exact Row314CompFiveData.header root21 t z :=
  Row314EnvelopeLocate.locate_spec checked21 Row314EnvelopeLocate.empty t

open private prior22 tree22 checked22 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices22 : Directory := #[]
def take22 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior22 choices22 tree22 root22

theorem spec22 (t : ℕ) : ∃ z, take22 t = some z ∧
    Exact Row314CompFiveData.header root22 t z :=
  Row314EnvelopeLocate.locate_spec checked22 Row314EnvelopeLocate.empty t

open private prior23 tree23 checked23 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices23 : Directory := (#[].push take22)
def take23 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior23 choices23 tree23 root23

theorem spec23 (t : ℕ) : ∃ z, take23 t = some z ∧
    Exact Row314CompFiveData.header root23 t z :=
  Row314EnvelopeLocate.locate_spec checked23 (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec22) t

open private prior24 tree24 checked24 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices24 : Directory := (((#[].push take16).push take18).push take19)
def take24 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior24 choices24 tree24 root24

theorem spec24 (t : ℕ) : ∃ z, take24 t = some z ∧
    Exact Row314CompFiveData.header root24 t z :=
  Row314EnvelopeLocate.locate_spec checked24 (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec16) rfl spec18) rfl spec19) t

open private prior25 tree25 checked25 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices25 : Directory := ((((#[].push take11).push take12).push take15).push take14)
def take25 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior25 choices25 tree25 root25

theorem spec25 (t : ℕ) : ∃ z, take25 t = some z ∧
    Exact Row314CompFiveData.header root25 t z :=
  Row314EnvelopeLocate.locate_spec checked25 (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec11) rfl spec12) rfl spec15) rfl spec14) t

open private prior26 tree26 checked26 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices26 : Directory := ((((#[].push take9).push take6).push take5).push take10)
def take26 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior26 choices26 tree26 root26

theorem spec26 (t : ℕ) : ∃ z, take26 t = some z ∧
    Exact Row314CompFiveData.header root26 t z :=
  Row314EnvelopeLocate.locate_spec checked26 (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push (Row314EnvelopeLocate.push Row314EnvelopeLocate.empty rfl spec9) rfl spec6) rfl spec5) rfl spec10) t

open private prior27 tree27 checked27 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0

private def choices27 : Directory := #[]
def take27 : ℕ → Option Contact :=
  locate Row314CompFiveData.header prior27 choices27 tree27 root27

theorem spec27 (t : ℕ) : ∃ z, take27 t = some z ∧
    Exact Row314CompFiveData.header root27 t z :=
  Row314EnvelopeLocate.locate_spec checked27 Row314EnvelopeLocate.empty t

end CollatzConjecture.Row314CompFiveLocate
