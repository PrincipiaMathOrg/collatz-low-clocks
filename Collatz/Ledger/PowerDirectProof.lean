import Collatz.Ledger.PowerDirectCases.R43Part000
import Collatz.Ledger.PowerDirectCases.R43Part001
import Collatz.Ledger.PowerDirectCases.R43Part002
import Collatz.Ledger.PowerDirectCases.R41Part000
import Collatz.Ledger.PowerDirectCases.R41Part001
import Collatz.Ledger.PowerDirectCases.R41Part002
import Collatz.Ledger.PowerDirectCases.R41Part003
import Collatz.Ledger.PowerDirectCases.R41Part004
import Collatz.Ledger.PowerDirectCases.R41Part005
import Collatz.Ledger.PowerDirectCases.R41Part006
import Collatz.Ledger.PowerDirectCases.R41Part007
import Collatz.Ledger.PowerDirectCases.R41Part008
import Collatz.Ledger.PowerDirectCases.R41Part009
import Collatz.Ledger.PowerDirectCases.R41Part010
import Collatz.Ledger.PowerDirectCases.R42Part000
import Collatz.Ledger.PowerDirectCases.R42Part001
import Collatz.Ledger.PowerDirectCases.R42Part002
import Collatz.Ledger.PowerDirectCases.R42Part003
import Collatz.Ledger.PowerDirectCases.R42Part004
import Collatz.Ledger.PowerDirectCases.R42Part005
import Collatz.Ledger.PowerDirectCases.R42Part006
import Collatz.Ledger.PowerDirectCases.R42Part007
import Collatz.Ledger.PowerDirectCases.R42Part008
import Collatz.Ledger.PowerDirectCases.R42Part009
import Collatz.Ledger.PowerDirectCases.R42Part010
import Collatz.Ledger.PowerDirectCases.R42Part011
import Collatz.Ledger.PowerDirectCases.R42Part012
import Collatz.Ledger.PowerDirectCases.R42Part013
import Collatz.Ledger.PowerDirectCases.R42Part014
import Collatz.Ledger.PowerDirectCases.R42Part015
import Collatz.Ledger.PowerDirectCases.R42Part016
import Collatz.Ledger.PowerDirectCases.R42Part017
import Collatz.Ledger.PowerDirectCases.R42Part018
import Collatz.Ledger.PowerDirectCases.R42Part019
import Collatz.Ledger.PowerDirectCases.R42Part020
import Collatz.Ledger.PowerDirectCases.R42Part021
import Collatz.Ledger.PowerDirectCases.R42Part022
import Collatz.Ledger.PowerDirectCases.R42Part023
import Collatz.Ledger.PowerDirectCases.R42Part024
import Collatz.Ledger.PowerDirectCases.R42Part025
import Collatz.Ledger.PowerDirectCases.R42Part026
import Collatz.Ledger.PowerDirectCases.R42Part027
import Collatz.Ledger.PowerDirectCases.R42Part028
import Collatz.Ledger.PowerDirectCases.R42Part029
import Collatz.Ledger.PowerDirectCases.R42Part030
import Collatz.Ledger.PowerDirectCases.R42Part031
import Collatz.Ledger.PowerDirectCases.R42Part032
import Collatz.Ledger.PowerDirectCases.R42Part033
import Collatz.Ledger.PowerDirectCases.R42Part034
import Collatz.Ledger.PowerDirectCases.R42Part035
import Collatz.Ledger.PowerDirectCases.R42Part036
import Collatz.Ledger.PowerDirectCases.R42Part037
import Collatz.Ledger.PowerDirectCases.R42Part038
import Collatz.Ledger.PowerDirectCases.R42Part039
import Collatz.Ledger.PowerDirectCases.R42Part040
import Collatz.Ledger.PowerDirectCases.R42Part041
import Collatz.Ledger.PowerDirectCases.R42Part042
import Collatz.Ledger.PowerDirectCases.R42Part043
import Collatz.Ledger.PowerDirectCases.R42Part044
import Collatz.Ledger.PowerDirectCases.R42Part045
import Collatz.Ledger.PowerDirectCases.R42Part046
import Collatz.Ledger.PowerDirectCases.R42Part047
import Collatz.Ledger.PowerDirectCases.R42Part048
import Collatz.Ledger.PowerDirectCases.R42Part049
import Collatz.Ledger.PowerDirectCases.R42Part050
import Collatz.Ledger.PowerDirectCases.R42Part051
import Collatz.Ledger.PowerDirectCases.R42Part052
import Collatz.Ledger.PowerDirectCases.R42Part053
import Collatz.Ledger.PowerDirectCases.R42Part054
import Collatz.Ledger.PowerDirectCases.R42Part055
import Collatz.Ledger.PowerDirectCases.R42Part056
import Collatz.Ledger.PowerDirectCases.R42Part057
import Collatz.Ledger.PowerDirectCases.R42Part058
import Collatz.Ledger.PowerDirectCases.R42Part059
import Collatz.Ledger.PowerDirectCases.R42Part060
import Collatz.Ledger.PowerDirectCases.R42Part061
import Collatz.Ledger.PowerDirectCases.R42Part062
import Collatz.Ledger.PowerDirectCases.R42Part063
import Collatz.Ledger.PowerDirectCases.R42Part064
import Collatz.Ledger.PowerDirectCases.R42Part065
import Collatz.Ledger.PowerDirectCases.R42Part066
import Collatz.Ledger.PowerDirectCases.R42Part067
import Collatz.Ledger.PowerDirectCases.R42Part068
import Collatz.Ledger.PowerDirectCases.R42Part069
import Collatz.Ledger.PowerDirectCases.R42Part070
import Collatz.Ledger.PowerDirectCases.R42Part071
import Collatz.Ledger.PowerDirectCases.R42Part072
import Collatz.Ledger.PowerDirectCases.R42Part073
import Collatz.Ledger.PowerDirectCases.R42Part074
import Collatz.Ledger.PowerDirectCases.R42Part075

/-! Complete ternary partitions of the three largest physical direct rays. -/
namespace CollatzConjecture.PowerDirectProof
open PowerThreadNeighbours (Holds split)
set_option maxRecDepth 80000
set_option maxHeartbeats 180000000

theorem line43 : Holds PowerDirectBase.R43.line 0 1 :=
  (split (r:=0) (m:=1) PowerDirectCases.R43Part001.tile0 PowerDirectCases.R43Part002.tile0 PowerDirectCases.R43Part000.tile0)
#print axioms line43

theorem line41 : Holds PowerDirectBase.R41.line 0 1 :=
  (split (r:=0) (m:=1) (split (r:=0) (m:=3) PowerDirectCases.R41Part005.tile0 PowerDirectCases.R41Part009.tile0 (split (r:=6) (m:=9) PowerDirectCases.R41Part009.tile1 PowerDirectCases.R41Part003.tile0 PowerDirectCases.R41Part007.tile0)) (split (r:=1) (m:=3) (split (r:=1) (m:=9) PowerDirectCases.R41Part002.tile1 PowerDirectCases.R41Part001.tile1 PowerDirectCases.R41Part006.tile0) (split (r:=4) (m:=9) PowerDirectCases.R41Part010.tile1 PowerDirectCases.R41Part002.tile0 PowerDirectCases.R41Part003.tile1) (split (r:=7) (m:=9) PowerDirectCases.R41Part008.tile1 PowerDirectCases.R41Part008.tile0 PowerDirectCases.R41Part000.tile1)) (split (r:=2) (m:=3) (split (r:=2) (m:=9) PowerDirectCases.R41Part000.tile0 PowerDirectCases.R41Part010.tile0 PowerDirectCases.R41Part001.tile0) PowerDirectCases.R41Part004.tile0 (split (r:=8) (m:=9) PowerDirectCases.R41Part006.tile1 PowerDirectCases.R41Part007.tile1 PowerDirectCases.R41Part005.tile1)))
#print axioms line41

theorem line42 : Holds PowerDirectBase.R42.line 0 1 :=
  (split (r:=0) (m:=1) (split (r:=0) (m:=3) (split (r:=0) (m:=9) (split (r:=0) (m:=27) (split (r:=0) (m:=81) PowerDirectCases.R42Part046.tile1 PowerDirectCases.R42Part021.tile1 PowerDirectCases.R42Part069.tile1) (split (r:=27) (m:=81) PowerDirectCases.R42Part072.tile0 PowerDirectCases.R42Part024.tile0 PowerDirectCases.R42Part046.tile0) (split (r:=54) (m:=81) PowerDirectCases.R42Part068.tile0 PowerDirectCases.R42Part034.tile0 PowerDirectCases.R42Part032.tile1)) (split (r:=9) (m:=27) (split (r:=9) (m:=81) PowerDirectCases.R42Part054.tile0 PowerDirectCases.R42Part005.tile0 PowerDirectCases.R42Part049.tile0) (split (r:=36) (m:=81) PowerDirectCases.R42Part032.tile0 PowerDirectCases.R42Part006.tile0 PowerDirectCases.R42Part051.tile0) (split (r:=63) (m:=81) PowerDirectCases.R42Part049.tile2 PowerDirectCases.R42Part000.tile0 PowerDirectCases.R42Part071.tile0)) (split (r:=18) (m:=27) (split (r:=18) (m:=81) PowerDirectCases.R42Part057.tile0 PowerDirectCases.R42Part009.tile1 PowerDirectCases.R42Part030.tile0) PowerDirectCases.R42Part061.tile0 PowerDirectCases.R42Part048.tile0)) (split (r:=3) (m:=9) (split (r:=3) (m:=27) (split (r:=3) (m:=81) PowerDirectCases.R42Part018.tile0 PowerDirectCases.R42Part067.tile1 PowerDirectCases.R42Part041.tile1) PowerDirectCases.R42Part027.tile1 (split (r:=57) (m:=81) PowerDirectCases.R42Part058.tile0 PowerDirectCases.R42Part062.tile0 PowerDirectCases.R42Part042.tile1)) (split (r:=12) (m:=27) (split (r:=12) (m:=81) PowerDirectCases.R42Part072.tile1 PowerDirectCases.R42Part024.tile1 PowerDirectCases.R42Part023.tile1) (split (r:=39) (m:=81) PowerDirectCases.R42Part047.tile0 PowerDirectCases.R42Part058.tile1 PowerDirectCases.R42Part066.tile1) (split (r:=66) (m:=81) PowerDirectCases.R42Part026.tile1 PowerDirectCases.R42Part025.tile0 PowerDirectCases.R42Part068.tile2)) (split (r:=21) (m:=27) PowerDirectCases.R42Part004.tile0 (split (r:=48) (m:=81) PowerDirectCases.R42Part007.tile1 PowerDirectCases.R42Part043.tile0 PowerDirectCases.R42Part066.tile0) PowerDirectCases.R42Part053.tile0)) (split (r:=6) (m:=9) (split (r:=6) (m:=27) (split (r:=6) (m:=81) PowerDirectCases.R42Part018.tile1 PowerDirectCases.R42Part057.tile1 PowerDirectCases.R42Part048.tile1) PowerDirectCases.R42Part004.tile1 (split (r:=60) (m:=81) PowerDirectCases.R42Part060.tile1 PowerDirectCases.R42Part071.tile1 PowerDirectCases.R42Part010.tile1)) (split (r:=15) (m:=27) (split (r:=15) (m:=81) PowerDirectCases.R42Part016.tile0 PowerDirectCases.R42Part001.tile1 PowerDirectCases.R42Part006.tile1) PowerDirectCases.R42Part033.tile0 PowerDirectCases.R42Part037.tile0) (split (r:=24) (m:=27) PowerDirectCases.R42Part002.tile0 PowerDirectCases.R42Part040.tile1 PowerDirectCases.R42Part066.tile2))) (split (r:=1) (m:=3) (split (r:=1) (m:=9) (split (r:=1) (m:=27) (split (r:=1) (m:=81) PowerDirectCases.R42Part020.tile0 PowerDirectCases.R42Part047.tile1 PowerDirectCases.R42Part061.tile1) (split (r:=28) (m:=81) PowerDirectCases.R42Part010.tile0 PowerDirectCases.R42Part027.tile0 PowerDirectCases.R42Part075.tile2) (split (r:=55) (m:=81) PowerDirectCases.R42Part019.tile0 PowerDirectCases.R42Part069.tile0 PowerDirectCases.R42Part059.tile1)) (split (r:=10) (m:=27) (split (r:=10) (m:=81) PowerDirectCases.R42Part070.tile1 PowerDirectCases.R42Part002.tile1 PowerDirectCases.R42Part030.tile1) (split (r:=37) (m:=81) PowerDirectCases.R42Part075.tile0 PowerDirectCases.R42Part055.tile0 PowerDirectCases.R42Part012.tile1) (split (r:=64) (m:=81) PowerDirectCases.R42Part064.tile1 PowerDirectCases.R42Part050.tile1 PowerDirectCases.R42Part043.tile1)) (split (r:=19) (m:=27) PowerDirectCases.R42Part073.tile1 (split (r:=46) (m:=81) PowerDirectCases.R42Part038.tile1 PowerDirectCases.R42Part070.tile0 PowerDirectCases.R42Part056.tile1) PowerDirectCases.R42Part021.tile0)) (split (r:=4) (m:=9) (split (r:=4) (m:=27) PowerDirectCases.R42Part029.tile1 PowerDirectCases.R42Part012.tile0 PowerDirectCases.R42Part020.tile1) (split (r:=13) (m:=27) PowerDirectCases.R42Part028.tile0 (split (r:=40) (m:=81) PowerDirectCases.R42Part022.tile0 PowerDirectCases.R42Part044.tile1 PowerDirectCases.R42Part037.tile1) (split (r:=67) (m:=81) PowerDirectCases.R42Part054.tile1 PowerDirectCases.R42Part029.tile0 PowerDirectCases.R42Part064.tile0)) PowerDirectCases.R42Part040.tile0) (split (r:=7) (m:=9) (split (r:=7) (m:=27) PowerDirectCases.R42Part015.tile1 (split (r:=34) (m:=81) PowerDirectCases.R42Part051.tile1 PowerDirectCases.R42Part073.tile0 PowerDirectCases.R42Part034.tile1) PowerDirectCases.R42Part036.tile1) (split (r:=16) (m:=27) PowerDirectCases.R42Part045.tile0 PowerDirectCases.R42Part065.tile0 PowerDirectCases.R42Part056.tile0) (split (r:=25) (m:=27) PowerDirectCases.R42Part060.tile0 PowerDirectCases.R42Part042.tile0 PowerDirectCases.R42Part008.tile1))) (split (r:=2) (m:=3) (split (r:=2) (m:=9) (split (r:=2) (m:=27) (split (r:=2) (m:=81) PowerDirectCases.R42Part009.tile0 PowerDirectCases.R42Part044.tile0 PowerDirectCases.R42Part014.tile1) (split (r:=29) (m:=81) PowerDirectCases.R42Part063.tile1 PowerDirectCases.R42Part005.tile1 PowerDirectCases.R42Part013.tile1) PowerDirectCases.R42Part007.tile0) (split (r:=11) (m:=27) (split (r:=11) (m:=81) PowerDirectCases.R42Part035.tile1 PowerDirectCases.R42Part067.tile0 PowerDirectCases.R42Part027.tile2) (split (r:=38) (m:=81) PowerDirectCases.R42Part025.tile1 PowerDirectCases.R42Part020.tile2 PowerDirectCases.R42Part017.tile1) PowerDirectCases.R42Part003.tile0) (split (r:=20) (m:=27) (split (r:=20) (m:=81) PowerDirectCases.R42Part068.tile1 PowerDirectCases.R42Part064.tile2 PowerDirectCases.R42Part003.tile1) (split (r:=47) (m:=81) PowerDirectCases.R42Part022.tile1 PowerDirectCases.R42Part055.tile1 PowerDirectCases.R42Part023.tile0) PowerDirectCases.R42Part075.tile1)) (split (r:=5) (m:=9) (split (r:=5) (m:=27) PowerDirectCases.R42Part000.tile1 PowerDirectCases.R42Part059.tile0 PowerDirectCases.R42Part011.tile0) (split (r:=14) (m:=27) (split (r:=14) (m:=81) PowerDirectCases.R42Part014.tile0 PowerDirectCases.R42Part038.tile0 PowerDirectCases.R42Part053.tile1) (split (r:=41) (m:=81) PowerDirectCases.R42Part050.tile2 PowerDirectCases.R42Part031.tile0 PowerDirectCases.R42Part063.tile0) PowerDirectCases.R42Part015.tile0) (split (r:=23) (m:=27) PowerDirectCases.R42Part052.tile0 (split (r:=50) (m:=81) PowerDirectCases.R42Part074.tile1 PowerDirectCases.R42Part039.tile1 PowerDirectCases.R42Part031.tile1) (split (r:=77) (m:=81) PowerDirectCases.R42Part049.tile1 PowerDirectCases.R42Part028.tile1 PowerDirectCases.R42Part036.tile0))) (split (r:=8) (m:=9) (split (r:=8) (m:=27) PowerDirectCases.R42Part011.tile1 PowerDirectCases.R42Part017.tile0 PowerDirectCases.R42Part001.tile0) (split (r:=17) (m:=27) (split (r:=17) (m:=81) PowerDirectCases.R42Part013.tile0 PowerDirectCases.R42Part045.tile1 PowerDirectCases.R42Part074.tile0) PowerDirectCases.R42Part041.tile0 (split (r:=71) (m:=81) PowerDirectCases.R42Part033.tile1 PowerDirectCases.R42Part008.tile0 PowerDirectCases.R42Part026.tile0)) (split (r:=26) (m:=27) (split (r:=26) (m:=81) PowerDirectCases.R42Part052.tile1 PowerDirectCases.R42Part016.tile1 PowerDirectCases.R42Part062.tile1) (split (r:=53) (m:=81) PowerDirectCases.R42Part050.tile0 PowerDirectCases.R42Part019.tile1 PowerDirectCases.R42Part035.tile0) PowerDirectCases.R42Part039.tile0))))
#print axioms line42

end CollatzConjecture.PowerDirectProof
