import Collatz.Community.Ledger.Row314CommonRawCountedSource
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio060
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio129
import Collatz.Community.Ledger.Row314Raw24CarryPortfolio130

namespace CollatzConjecture.Row314CommonRawVolume011
open Row314CommonRawCountedSource (Book)
open Row314CommonRawOriginal (Paid)
open Row314Common13Original (sourceIndex)
open Row314CommonTernaryCounting (shape volume)
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def book : Book 11 81 :=
(.fork (.fork (.fork (.fork (.fork .gap (.fork (.fork .gap (.fork .gap .gap (.fork (.fork .gap (.fork .gap .gap (.full (Row314CommonRawCountedSource.slot Row314Raw24CarryPortfolio130.rows Row314Raw24CarryPortfolio130.verified ⟨18, by decide +kernel⟩ 11580176 14348907 4763402 52890 rfl (by decide +kernel)))) .gap) .gap .gap)) .gap) .gap .gap) .gap) .gap .gap) .gap .gap) .gap .gap) (.fork .gap (.fork .gap (.fork (.fork .gap (.fork .gap .gap (.fork .gap (.fork .gap (.fork .gap (.fork .gap (.full (Row314CommonRawCountedSource.slot Row314Raw24CarryPortfolio060.rows Row314Raw24CarryPortfolio060.verified ⟨7, by decide +kernel⟩ 2408951 4782969 1595249 33007 rfl (by decide +kernel))) .gap) .gap) .gap) .gap)) .gap) .gap .gap) .gap) .gap) (.fork .gap (.fork .gap (.fork .gap (.fork (.fork .gap .gap (.fork (.fork (.fork .gap (.fork (.fork .gap (.full (Row314CommonRawCountedSource.slot Row314Raw24CarryPortfolio129.rows Row314Raw24CarryPortfolio129.verified ⟨57, by decide +kernel⟩ 5357108 14348907 8762615 24467 rfl (by decide +kernel))) .gap) .gap .gap) .gap) .gap .gap) .gap .gap)) .gap .gap) (.fork .gap .gap (.fork (.fork .gap .gap (.fork .gap .gap (.fork (.fork .gap .gap (.full (Row314CommonRawCountedSource.slot Row314Raw24CarryPortfolio060.rows Row314Raw24CarryPortfolio060.verified ⟨6, by decide +kernel⟩ 3679679 4782969 3752198 50418 rfl (by decide +kernel)))) .gap .gap))) .gap .gap))) .gap) .gap))

theorem size : volume 11 (shape book) = 8 := by decide +kernel

end CollatzConjecture.Row314CommonRawVolume011
#print axioms CollatzConjecture.Row314CommonRawVolume011.size
