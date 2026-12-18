import Collatz.Community.Ledger.PureMixedReturns01
import Collatz.Community.Ledger.PureMixedReturns02
import Collatz.Community.Ledger.PureMixedReturns03
import Collatz.Community.Ledger.PureMixedReturns04
import Collatz.Community.Ledger.PureMixedReturns05
import Collatz.Community.Ledger.PureMixedReturns06
import Collatz.Community.Ledger.PureMixedReturns07
import Collatz.Community.Ledger.PureMixedReturns08
import Collatz.Community.Ledger.PureMixedReturns09
import Collatz.Community.Ledger.PureMixedReturns10
import Collatz.Community.Ledger.PureMixedReturns11
import Collatz.Community.Ledger.PureMixedReturns12
import Collatz.Community.Ledger.PureMixedReturns13
import Collatz.Community.Ledger.PureMixedReturns14
import Collatz.Community.Ledger.PureMixedReturns15
import Collatz.Community.Ledger.PureMixedReturns16
import Collatz.Community.Ledger.PureMixedReturns17
import Collatz.Community.Ledger.PureMixedReturns18
import Collatz.Community.Ledger.PureMixedReturns19
import Collatz.Community.Ledger.PureMixedReturns20
import Collatz.Community.Ledger.PureMixedReturns21
import Collatz.Community.Ledger.PureMixedReturns22
import Collatz.Community.Ledger.PureMixedReturns23
import Collatz.Community.Ledger.PureMixedReturns24
namespace CollatzConjecture.PureExitBook
open PureExitCertificates
set_option maxHeartbeats 5000000
theorem all (t : ℕ) (limit : t<192) : Certified t := by
  interval_cases t
  · exact PureMixedReturns01.verified ⟨0,by decide⟩
  · exact PureMixedReturns01.verified ⟨1,by decide⟩
  · exact PureMixedReturns01.verified ⟨2,by decide⟩
  · exact PureMixedReturns01.verified ⟨3,by decide⟩
  · exact PureMixedReturns01.verified ⟨4,by decide⟩
  · exact PureMixedReturns01.verified ⟨5,by decide⟩
  · exact PureMixedReturns01.verified ⟨6,by decide⟩
  · exact PureMixedReturns01.verified ⟨7,by decide⟩
  · exact PureMixedReturns02.verified ⟨0,by decide⟩
  · exact PureMixedReturns02.verified ⟨1,by decide⟩
  · exact PureMixedReturns02.verified ⟨2,by decide⟩
  · exact PureMixedReturns02.verified ⟨3,by decide⟩
  · exact PureMixedReturns02.verified ⟨4,by decide⟩
  · exact PureMixedReturns02.verified ⟨5,by decide⟩
  · exact PureMixedReturns02.verified ⟨6,by decide⟩
  · exact PureMixedReturns02.verified ⟨7,by decide⟩
  · exact PureMixedReturns03.verified ⟨0,by decide⟩
  · exact PureMixedReturns03.verified ⟨1,by decide⟩
  · exact PureMixedReturns03.verified ⟨2,by decide⟩
  · exact PureMixedReturns03.verified ⟨3,by decide⟩
  · exact PureMixedReturns03.verified ⟨4,by decide⟩
  · exact PureMixedReturns03.verified ⟨5,by decide⟩
  · exact PureMixedReturns03.verified ⟨6,by decide⟩
  · exact PureMixedReturns03.verified ⟨7,by decide⟩
  · exact PureMixedReturns04.verified ⟨0,by decide⟩
  · exact PureMixedReturns04.verified ⟨1,by decide⟩
  · exact PureMixedReturns04.verified ⟨2,by decide⟩
  · exact PureMixedReturns04.verified ⟨3,by decide⟩
  · exact PureMixedReturns04.verified ⟨4,by decide⟩
  · exact PureMixedReturns04.verified ⟨5,by decide⟩
  · exact PureMixedReturns04.verified ⟨6,by decide⟩
  · exact PureMixedReturns04.verified ⟨7,by decide⟩
  · exact PureMixedReturns05.verified ⟨0,by decide⟩
  · exact PureMixedReturns05.verified ⟨1,by decide⟩
  · exact PureMixedReturns05.verified ⟨2,by decide⟩
  · exact PureMixedReturns05.verified ⟨3,by decide⟩
  · exact PureMixedReturns05.verified ⟨4,by decide⟩
  · exact PureMixedReturns05.verified ⟨5,by decide⟩
  · exact PureMixedReturns05.verified ⟨6,by decide⟩
  · exact PureMixedReturns05.verified ⟨7,by decide⟩
  · exact PureMixedReturns06.verified ⟨0,by decide⟩
  · exact PureMixedReturns06.verified ⟨1,by decide⟩
  · exact PureMixedReturns06.verified ⟨2,by decide⟩
  · exact PureMixedReturns06.verified ⟨3,by decide⟩
  · exact PureMixedReturns06.verified ⟨4,by decide⟩
  · exact PureMixedReturns06.verified ⟨5,by decide⟩
  · exact PureMixedReturns06.verified ⟨6,by decide⟩
  · exact PureMixedReturns06.verified ⟨7,by decide⟩
  · exact PureMixedReturns07.verified ⟨0,by decide⟩
  · exact PureMixedReturns07.verified ⟨1,by decide⟩
  · exact PureMixedReturns07.verified ⟨2,by decide⟩
  · exact PureMixedReturns07.verified ⟨3,by decide⟩
  · exact PureMixedReturns07.verified ⟨4,by decide⟩
  · exact PureMixedReturns07.verified ⟨5,by decide⟩
  · exact PureMixedReturns07.verified ⟨6,by decide⟩
  · exact PureMixedReturns07.verified ⟨7,by decide⟩
  · exact PureMixedReturns08.verified ⟨0,by decide⟩
  · exact PureMixedReturns08.verified ⟨1,by decide⟩
  · exact PureMixedReturns08.verified ⟨2,by decide⟩
  · exact PureMixedReturns08.verified ⟨3,by decide⟩
  · exact PureMixedReturns08.verified ⟨4,by decide⟩
  · exact PureMixedReturns08.verified ⟨5,by decide⟩
  · exact PureMixedReturns08.verified ⟨6,by decide⟩
  · exact PureMixedReturns08.verified ⟨7,by decide⟩
  · exact PureMixedReturns09.verified ⟨0,by decide⟩
  · exact PureMixedReturns09.verified ⟨1,by decide⟩
  · exact PureMixedReturns09.verified ⟨2,by decide⟩
  · exact PureMixedReturns09.verified ⟨3,by decide⟩
  · exact PureMixedReturns09.verified ⟨4,by decide⟩
  · exact PureMixedReturns09.verified ⟨5,by decide⟩
  · exact PureMixedReturns09.verified ⟨6,by decide⟩
  · exact PureMixedReturns09.verified ⟨7,by decide⟩
  · exact PureMixedReturns10.verified ⟨0,by decide⟩
  · exact PureMixedReturns10.verified ⟨1,by decide⟩
  · exact PureMixedReturns10.verified ⟨2,by decide⟩
  · exact PureMixedReturns10.verified ⟨3,by decide⟩
  · exact PureMixedReturns10.verified ⟨4,by decide⟩
  · exact PureMixedReturns10.verified ⟨5,by decide⟩
  · exact PureMixedReturns10.verified ⟨6,by decide⟩
  · exact PureMixedReturns10.verified ⟨7,by decide⟩
  · exact PureMixedReturns11.verified ⟨0,by decide⟩
  · exact PureMixedReturns11.verified ⟨1,by decide⟩
  · exact PureMixedReturns11.verified ⟨2,by decide⟩
  · exact PureMixedReturns11.verified ⟨3,by decide⟩
  · exact PureMixedReturns11.verified ⟨4,by decide⟩
  · exact PureMixedReturns11.verified ⟨5,by decide⟩
  · exact PureMixedReturns11.verified ⟨6,by decide⟩
  · exact PureMixedReturns11.verified ⟨7,by decide⟩
  · exact PureMixedReturns12.verified ⟨0,by decide⟩
  · exact PureMixedReturns12.verified ⟨1,by decide⟩
  · exact PureMixedReturns12.verified ⟨2,by decide⟩
  · exact PureMixedReturns12.verified ⟨3,by decide⟩
  · exact PureMixedReturns12.verified ⟨4,by decide⟩
  · exact PureMixedReturns12.verified ⟨5,by decide⟩
  · exact PureMixedReturns12.verified ⟨6,by decide⟩
  · exact PureMixedReturns12.verified ⟨7,by decide⟩
  · exact PureMixedReturns13.verified ⟨0,by decide⟩
  · exact PureMixedReturns13.verified ⟨1,by decide⟩
  · exact PureMixedReturns13.verified ⟨2,by decide⟩
  · exact PureMixedReturns13.verified ⟨3,by decide⟩
  · exact PureMixedReturns13.verified ⟨4,by decide⟩
  · exact PureMixedReturns13.verified ⟨5,by decide⟩
  · exact PureMixedReturns13.verified ⟨6,by decide⟩
  · exact PureMixedReturns13.verified ⟨7,by decide⟩
  · exact PureMixedReturns14.verified ⟨0,by decide⟩
  · exact PureMixedReturns14.verified ⟨1,by decide⟩
  · exact PureMixedReturns14.verified ⟨2,by decide⟩
  · exact PureMixedReturns14.verified ⟨3,by decide⟩
  · exact PureMixedReturns14.verified ⟨4,by decide⟩
  · exact PureMixedReturns14.verified ⟨5,by decide⟩
  · exact PureMixedReturns14.verified ⟨6,by decide⟩
  · exact PureMixedReturns14.verified ⟨7,by decide⟩
  · exact PureMixedReturns15.verified ⟨0,by decide⟩
  · exact PureMixedReturns15.verified ⟨1,by decide⟩
  · exact PureMixedReturns15.verified ⟨2,by decide⟩
  · exact PureMixedReturns15.verified ⟨3,by decide⟩
  · exact PureMixedReturns15.verified ⟨4,by decide⟩
  · exact PureMixedReturns15.verified ⟨5,by decide⟩
  · exact PureMixedReturns15.verified ⟨6,by decide⟩
  · exact PureMixedReturns15.verified ⟨7,by decide⟩
  · exact PureMixedReturns16.verified ⟨0,by decide⟩
  · exact PureMixedReturns16.verified ⟨1,by decide⟩
  · exact PureMixedReturns16.verified ⟨2,by decide⟩
  · exact PureMixedReturns16.verified ⟨3,by decide⟩
  · exact PureMixedReturns16.verified ⟨4,by decide⟩
  · exact PureMixedReturns16.verified ⟨5,by decide⟩
  · exact PureMixedReturns16.verified ⟨6,by decide⟩
  · exact PureMixedReturns16.verified ⟨7,by decide⟩
  · exact PureMixedReturns17.verified ⟨0,by decide⟩
  · exact PureMixedReturns17.verified ⟨1,by decide⟩
  · exact PureMixedReturns17.verified ⟨2,by decide⟩
  · exact PureMixedReturns17.verified ⟨3,by decide⟩
  · exact PureMixedReturns17.verified ⟨4,by decide⟩
  · exact PureMixedReturns17.verified ⟨5,by decide⟩
  · exact PureMixedReturns17.verified ⟨6,by decide⟩
  · exact PureMixedReturns17.verified ⟨7,by decide⟩
  · exact PureMixedReturns18.verified ⟨0,by decide⟩
  · exact PureMixedReturns18.verified ⟨1,by decide⟩
  · exact PureMixedReturns18.verified ⟨2,by decide⟩
  · exact PureMixedReturns18.verified ⟨3,by decide⟩
  · exact PureMixedReturns18.verified ⟨4,by decide⟩
  · exact PureMixedReturns18.verified ⟨5,by decide⟩
  · exact PureMixedReturns18.verified ⟨6,by decide⟩
  · exact PureMixedReturns18.verified ⟨7,by decide⟩
  · exact PureMixedReturns19.verified ⟨0,by decide⟩
  · exact PureMixedReturns19.verified ⟨1,by decide⟩
  · exact PureMixedReturns19.verified ⟨2,by decide⟩
  · exact PureMixedReturns19.verified ⟨3,by decide⟩
  · exact PureMixedReturns19.verified ⟨4,by decide⟩
  · exact PureMixedReturns19.verified ⟨5,by decide⟩
  · exact PureMixedReturns19.verified ⟨6,by decide⟩
  · exact PureMixedReturns19.verified ⟨7,by decide⟩
  · exact PureMixedReturns20.verified ⟨0,by decide⟩
  · exact PureMixedReturns20.verified ⟨1,by decide⟩
  · exact PureMixedReturns20.verified ⟨2,by decide⟩
  · exact PureMixedReturns20.verified ⟨3,by decide⟩
  · exact PureMixedReturns20.verified ⟨4,by decide⟩
  · exact PureMixedReturns20.verified ⟨5,by decide⟩
  · exact PureMixedReturns20.verified ⟨6,by decide⟩
  · exact PureMixedReturns20.verified ⟨7,by decide⟩
  · exact PureMixedReturns21.verified ⟨0,by decide⟩
  · exact PureMixedReturns21.verified ⟨1,by decide⟩
  · exact PureMixedReturns21.verified ⟨2,by decide⟩
  · exact PureMixedReturns21.verified ⟨3,by decide⟩
  · exact PureMixedReturns21.verified ⟨4,by decide⟩
  · exact PureMixedReturns21.verified ⟨5,by decide⟩
  · exact PureMixedReturns21.verified ⟨6,by decide⟩
  · exact PureMixedReturns21.verified ⟨7,by decide⟩
  · exact PureMixedReturns22.verified ⟨0,by decide⟩
  · exact PureMixedReturns22.verified ⟨1,by decide⟩
  · exact PureMixedReturns22.verified ⟨2,by decide⟩
  · exact PureMixedReturns22.verified ⟨3,by decide⟩
  · exact PureMixedReturns22.verified ⟨4,by decide⟩
  · exact PureMixedReturns22.verified ⟨5,by decide⟩
  · exact PureMixedReturns22.verified ⟨6,by decide⟩
  · exact PureMixedReturns22.verified ⟨7,by decide⟩
  · exact PureMixedReturns23.verified ⟨0,by decide⟩
  · exact PureMixedReturns23.verified ⟨1,by decide⟩
  · exact PureMixedReturns23.verified ⟨2,by decide⟩
  · exact PureMixedReturns23.verified ⟨3,by decide⟩
  · exact PureMixedReturns23.verified ⟨4,by decide⟩
  · exact PureMixedReturns23.verified ⟨5,by decide⟩
  · exact PureMixedReturns23.verified ⟨6,by decide⟩
  · exact PureMixedReturns23.verified ⟨7,by decide⟩
  · exact PureMixedReturns24.verified ⟨0,by decide⟩
  · exact PureMixedReturns24.verified ⟨1,by decide⟩
  · exact PureMixedReturns24.verified ⟨2,by decide⟩
  · exact PureMixedReturns24.verified ⟨3,by decide⟩
  · exact PureMixedReturns24.verified ⟨4,by decide⟩
  · exact PureMixedReturns24.verified ⟨5,by decide⟩
  · exact PureMixedReturns24.verified ⟨6,by decide⟩
  · exact PureMixedReturns24.verified ⟨7,by decide⟩
#print axioms all
end CollatzConjecture.PureExitBook
