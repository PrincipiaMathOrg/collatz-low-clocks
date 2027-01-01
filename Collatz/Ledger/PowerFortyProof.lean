import Collatz.Ledger.PowerFortyCases.R40Part000
import Collatz.Ledger.PowerFortyCases.R40Part001
import Collatz.Ledger.PowerFortyCases.R40Part002
import Collatz.Ledger.PowerFortyCases.R40Part003
import Collatz.Ledger.PowerFortyCases.R40Part004
import Collatz.Ledger.PowerFortyCases.R40Part005
import Collatz.Ledger.PowerFortyCases.R40Part006
import Collatz.Ledger.PowerFortyCases.R40Part007
import Collatz.Ledger.PowerFortyCases.R40Part008
import Collatz.Ledger.PowerFortyCases.R40Part009
import Collatz.Ledger.PowerFortyCases.R40Part010
import Collatz.Ledger.PowerFortyCases.R40Part011
import Collatz.Ledger.PowerFortyCases.R40Part012
import Collatz.Ledger.PowerFortyCases.R40Part013
import Collatz.Ledger.PowerFortyCases.R40Part014
import Collatz.Ledger.PowerFortyCases.R40Part015
import Collatz.Ledger.PowerFortyCases.R40Part016
import Collatz.Ledger.PowerFortyCases.R40Part017
import Collatz.Ledger.PowerFortyCases.R40Part018
import Collatz.Ledger.PowerFortyCases.R40Part019
import Collatz.Ledger.PowerFortyCases.R40Part020
import Collatz.Ledger.PowerFortyCases.R40Part021
import Collatz.Ledger.PowerFortyCases.R40Part022
import Collatz.Ledger.PowerFortyCases.R40Part023
import Collatz.Ledger.PowerFortyCases.R40Part024
import Collatz.Ledger.PowerFortyCases.R40Part025
import Collatz.Ledger.PowerFortyCases.R40Part026
import Collatz.Ledger.PowerFortyCases.R40Part027
import Collatz.Ledger.PowerFortyCases.R40Part028
import Collatz.Ledger.PowerFortyCases.R40Part029
import Collatz.Ledger.PowerFortyCases.R40Part030

/-! Complete ternary partitions of the physical progression of ray 40. -/
namespace CollatzConjecture.PowerFortyProof
open PowerThreadNeighbours (Holds split)
set_option maxRecDepth 80000
set_option maxHeartbeats 180000000

theorem line40 : Holds PowerFortyBase.R40.line 0 1 :=
  (split (r:=0) (m:=1) (split (r:=0) (m:=3) (split (r:=0) (m:=9) (split (r:=0) (m:=27) PowerFortyCases.R40Part003.tile0 PowerFortyCases.R40Part017.tile1 PowerFortyCases.R40Part009.tile0) (split (r:=9) (m:=27) PowerFortyCases.R40Part030.tile0 PowerFortyCases.R40Part002.tile0 PowerFortyCases.R40Part009.tile1) (split (r:=18) (m:=27) PowerFortyCases.R40Part023.tile0 PowerFortyCases.R40Part015.tile0 PowerFortyCases.R40Part004.tile0)) (split (r:=3) (m:=9) (split (r:=3) (m:=27) PowerFortyCases.R40Part028.tile1 PowerFortyCases.R40Part028.tile0 PowerFortyCases.R40Part021.tile0) PowerFortyCases.R40Part014.tile0 PowerFortyCases.R40Part024.tile0) (split (r:=6) (m:=9) (split (r:=6) (m:=27) PowerFortyCases.R40Part011.tile0 PowerFortyCases.R40Part000.tile0 PowerFortyCases.R40Part022.tile0) (split (r:=15) (m:=27) PowerFortyCases.R40Part004.tile1 PowerFortyCases.R40Part026.tile0 PowerFortyCases.R40Part018.tile0) (split (r:=24) (m:=27) PowerFortyCases.R40Part027.tile1 PowerFortyCases.R40Part015.tile1 PowerFortyCases.R40Part011.tile1))) (split (r:=1) (m:=3) (split (r:=1) (m:=9) PowerFortyCases.R40Part019.tile0 (split (r:=10) (m:=27) PowerFortyCases.R40Part026.tile1 PowerFortyCases.R40Part001.tile0 PowerFortyCases.R40Part007.tile2) (split (r:=19) (m:=27) PowerFortyCases.R40Part021.tile1 PowerFortyCases.R40Part027.tile0 PowerFortyCases.R40Part018.tile1)) (split (r:=4) (m:=9) PowerFortyCases.R40Part008.tile0 (split (r:=13) (m:=27) PowerFortyCases.R40Part030.tile1 PowerFortyCases.R40Part029.tile0 PowerFortyCases.R40Part029.tile1) (split (r:=22) (m:=27) PowerFortyCases.R40Part006.tile1 PowerFortyCases.R40Part000.tile1 PowerFortyCases.R40Part012.tile2)) (split (r:=7) (m:=9) PowerFortyCases.R40Part013.tile0 (split (r:=16) (m:=27) PowerFortyCases.R40Part005.tile0 PowerFortyCases.R40Part011.tile2 PowerFortyCases.R40Part002.tile1) (split (r:=25) (m:=27) PowerFortyCases.R40Part012.tile1 PowerFortyCases.R40Part007.tile1 PowerFortyCases.R40Part007.tile0))) (split (r:=2) (m:=3) (split (r:=2) (m:=9) (split (r:=2) (m:=27) PowerFortyCases.R40Part001.tile1 PowerFortyCases.R40Part014.tile1 PowerFortyCases.R40Part016.tile2) (split (r:=11) (m:=27) PowerFortyCases.R40Part008.tile1 PowerFortyCases.R40Part012.tile0 PowerFortyCases.R40Part005.tile1) PowerFortyCases.R40Part006.tile0) (split (r:=5) (m:=9) PowerFortyCases.R40Part025.tile0 PowerFortyCases.R40Part010.tile0 PowerFortyCases.R40Part017.tile0) (split (r:=8) (m:=9) PowerFortyCases.R40Part020.tile0 (split (r:=17) (m:=27) PowerFortyCases.R40Part003.tile1 PowerFortyCases.R40Part023.tile1 PowerFortyCases.R40Part010.tile1) (split (r:=26) (m:=27) PowerFortyCases.R40Part016.tile1 PowerFortyCases.R40Part016.tile0 PowerFortyCases.R40Part022.tile1))))
#print axioms line40

end CollatzConjecture.PowerFortyProof
