import Collatz.Ledger.PowerGate504ACases.Lane000
import Collatz.Ledger.PowerGate504ACases.Lane001
import Collatz.Ledger.PowerGate504ACases.Lane002
import Collatz.Ledger.PowerGate504ACases.Lane003
import Collatz.Ledger.PowerGate504ACases.Lane004
import Collatz.Ledger.PowerGate504ACases.Lane005
import Collatz.Ledger.PowerGate504ACases.Lane006
import Collatz.Ledger.PowerGate504ACases.Lane007
import Collatz.Ledger.PowerGate504ACases.Lane008
import Collatz.Ledger.PowerGate504ACases.Lane009
import Collatz.Ledger.PowerGate504ACases.Lane010
import Collatz.Ledger.PowerGate504ACases.Lane011
import Collatz.Ledger.PowerGate504ACases.Lane012
import Collatz.Ledger.PowerGate504ACases.Lane013
import Collatz.Ledger.PowerGate504ACases.Lane014
import Collatz.Ledger.PowerGate504ACases.Lane015
import Collatz.Ledger.PowerGate504ACases.Lane016
import Collatz.Ledger.PowerGate504ACases.Lane017
import Collatz.Ledger.PowerGate504ACases.Lane018
import Collatz.Ledger.PowerGate504ACases.Lane019
import Collatz.Ledger.PowerGate504ACases.Lane020
import Collatz.Ledger.PowerGate504ACases.Lane021
import Collatz.Ledger.PowerGate504ACases.Lane022
import Collatz.Ledger.PowerGate504ACases.Lane023
import Collatz.Ledger.PowerGate504ACases.Lane024
import Collatz.Ledger.PowerGate504ACases.Lane025
import Collatz.Ledger.PowerGate504ACases.Lane026
import Collatz.Ledger.PowerGate504ACases.Lane027
import Collatz.Ledger.PowerGate504ACases.Lane028
import Collatz.Ledger.PowerGate504ACases.Lane029
import Collatz.Ledger.PowerGate504ACases.Lane030
import Collatz.Ledger.PowerGate504ACases.Lane031
import Collatz.Ledger.PowerGate504ACases.Lane032
import Collatz.Ledger.PowerGate504ACases.Lane033
import Collatz.Ledger.PowerGate504ACases.Lane034
import Collatz.Ledger.PowerGate504ACases.Lane035
import Collatz.Ledger.PowerGate504ACases.Lane036
import Collatz.Ledger.PowerGate504ACases.Lane037
import Collatz.Ledger.PowerGate504ACases.Lane038
import Collatz.Ledger.PowerGate504ACases.Lane039
import Collatz.Ledger.PowerGate504ACases.Lane040
import Collatz.Ledger.PowerGate504ACases.Lane041
import Collatz.Ledger.PowerGate504ACases.Lane042
import Collatz.Ledger.PowerGate504ACases.Lane043
import Collatz.Ledger.PowerGate504ACases.Lane044
import Collatz.Ledger.PowerGate504ACases.Lane045
import Collatz.Ledger.PowerGate504ACases.Lane046
import Collatz.Ledger.PowerGate504ACases.Lane047
import Collatz.Ledger.PowerGate504ACases.Lane048
import Collatz.Ledger.PowerGate504ACases.Lane049
import Collatz.Ledger.PowerGate504ACases.Lane050
import Collatz.Ledger.PowerGate504ACases.Lane051
import Collatz.Ledger.PowerGate504ACases.Lane052
import Collatz.Ledger.PowerGate504ACases.Lane053
import Collatz.Ledger.PowerGate504ACases.Lane054
import Collatz.Ledger.PowerGate504ACases.Lane055
import Collatz.Ledger.PowerGate504ACases.Lane056
import Collatz.Ledger.PowerGate504ACases.Lane057
import Collatz.Ledger.PowerGate504ACases.Lane058
import Collatz.Ledger.PowerGate504ACases.Lane059
import Collatz.Ledger.PowerGate504ACases.Lane060
import Collatz.Ledger.PowerGate504ACases.Lane061
import Collatz.Ledger.PowerGate504ACases.Lane062
import Collatz.Ledger.PowerGate504ACases.Lane063
import Collatz.Ledger.PowerGate504ACases.Lane064
import Collatz.Ledger.PowerGate504ACases.Lane065
import Collatz.Ledger.PowerGate504ACases.Lane066
import Collatz.Ledger.PowerGate504ACases.Lane067
import Collatz.Ledger.PowerGate504ACases.Lane068
import Collatz.Ledger.PowerGate504ACases.Lane069
import Collatz.Ledger.PowerGate504ACases.Lane070
import Collatz.Ledger.PowerGate504ACases.Lane071
import Collatz.Ledger.PowerGate504ACases.Lane072
import Collatz.Ledger.PowerGate504ACases.Lane073
import Collatz.Ledger.PowerGate504ACases.Lane074
import Collatz.Ledger.PowerGate504ACases.Lane075
import Collatz.Ledger.PowerGate504ACases.Lane076
import Collatz.Ledger.PowerGate504ACases.Lane077
import Collatz.Ledger.PowerGate504ACases.Lane078
import Collatz.Ledger.PowerGate504ACases.Lane079
import Collatz.Ledger.PowerGate504ACases.Lane080
import Collatz.Ledger.PowerGate504ACases.Lane081
import Collatz.Ledger.PowerGate504ACases.Lane082
import Collatz.Ledger.PowerGate504ACases.Lane083
import Collatz.Ledger.PowerGate504ACases.Lane084
import Collatz.Ledger.PowerGate504ACases.Lane085
import Collatz.Ledger.PowerGate504ACases.Lane086
import Collatz.Ledger.PowerGate504ACases.Lane087
import Collatz.Ledger.PowerGate504ACases.Lane088
import Collatz.Ledger.PowerGate504ACases.Lane089
import Collatz.Ledger.PowerGate504ACases.Lane090
import Collatz.Ledger.PowerGate504ACases.Lane091
import Collatz.Ledger.PowerGate504ACases.Lane092

/-! The checked ternary partition of the A line of the 504 chart. -/
namespace CollatzConjecture.PowerGate504AProof
open PowerThreadNeighbours (Holds split)
open PowerGate504Binary (line)
set_option maxRecDepth 80000
set_option maxHeartbeats 180000000

theorem entire : Holds line 0 1 :=
  (split (r:=0) (m:=1) (split (r:=0) (m:=3) (split (r:=0) (m:=9) (split (r:=0) (m:=27) (split (r:=0) (m:=81) PowerGate504ACases.Lane054.tile0 PowerGate504ACases.Lane079.tile2 PowerGate504ACases.Lane002.tile1) (split (r:=27) (m:=81) PowerGate504ACases.Lane014.tile1 PowerGate504ACases.Lane038.tile1 PowerGate504ACases.Lane021.tile1) (split (r:=54) (m:=81) PowerGate504ACases.Lane044.tile1 PowerGate504ACases.Lane027.tile1 PowerGate504ACases.Lane085.tile0)) (split (r:=9) (m:=27) (split (r:=9) (m:=81) PowerGate504ACases.Lane011.tile0 PowerGate504ACases.Lane035.tile1 PowerGate504ACases.Lane050.tile0) (split (r:=36) (m:=81) PowerGate504ACases.Lane023.tile1 PowerGate504ACases.Lane060.tile0 PowerGate504ACases.Lane013.tile0) PowerGate504ACases.Lane042.tile1) (split (r:=18) (m:=27) (split (r:=18) (m:=81) PowerGate504ACases.Lane014.tile0 PowerGate504ACases.Lane036.tile1 PowerGate504ACases.Lane068.tile1) PowerGate504ACases.Lane040.tile1 (split (r:=72) (m:=81) PowerGate504ACases.Lane031.tile1 PowerGate504ACases.Lane037.tile1 PowerGate504ACases.Lane090.tile0))) (split (r:=3) (m:=9) (split (r:=3) (m:=27) (split (r:=3) (m:=81) PowerGate504ACases.Lane025.tile0 PowerGate504ACases.Lane087.tile0 PowerGate504ACases.Lane056.tile0) (split (r:=30) (m:=81) PowerGate504ACases.Lane024.tile3 PowerGate504ACases.Lane015.tile1 PowerGate504ACases.Lane015.tile0) (split (r:=57) (m:=81) PowerGate504ACases.Lane020.tile1 PowerGate504ACases.Lane071.tile0 PowerGate504ACases.Lane004.tile1)) (split (r:=12) (m:=27) PowerGate504ACases.Lane000.tile0 (split (r:=39) (m:=81) PowerGate504ACases.Lane080.tile0 PowerGate504ACases.Lane031.tile0 PowerGate504ACases.Lane027.tile0) (split (r:=66) (m:=81) PowerGate504ACases.Lane000.tile1 PowerGate504ACases.Lane051.tile0 PowerGate504ACases.Lane029.tile1)) (split (r:=21) (m:=27) (split (r:=21) (m:=81) (split (r:=21) (m:=243) PowerGate504ACases.Lane090.tile1 PowerGate504ACases.Lane010.tile1 PowerGate504ACases.Lane084.tile1) PowerGate504ACases.Lane045.tile1 (split (r:=183) (m:=243) PowerGate504ACases.Lane078.tile0 PowerGate504ACases.Lane052.tile1 PowerGate504ACases.Lane018.tile1)) (split (r:=48) (m:=81) PowerGate504ACases.Lane017.tile0 PowerGate504ACases.Lane045.tile0 PowerGate504ACases.Lane048.tile0) (split (r:=75) (m:=81) PowerGate504ACases.Lane010.tile2 PowerGate504ACases.Lane075.tile0 PowerGate504ACases.Lane037.tile0))) (split (r:=6) (m:=9) (split (r:=6) (m:=27) (split (r:=6) (m:=81) PowerGate504ACases.Lane049.tile1 PowerGate504ACases.Lane083.tile0 PowerGate504ACases.Lane067.tile0) PowerGate504ACases.Lane086.tile0 (split (r:=60) (m:=81) PowerGate504ACases.Lane071.tile1 PowerGate504ACases.Lane016.tile0 PowerGate504ACases.Lane077.tile0)) (split (r:=15) (m:=27) (split (r:=15) (m:=81) PowerGate504ACases.Lane041.tile0 PowerGate504ACases.Lane025.tile2 PowerGate504ACases.Lane088.tile0) (split (r:=42) (m:=81) PowerGate504ACases.Lane016.tile1 PowerGate504ACases.Lane064.tile1 PowerGate504ACases.Lane018.tile0) (split (r:=69) (m:=81) PowerGate504ACases.Lane012.tile0 PowerGate504ACases.Lane069.tile0 PowerGate504ACases.Lane074.tile1)) (split (r:=24) (m:=27) (split (r:=24) (m:=81) PowerGate504ACases.Lane022.tile0 PowerGate504ACases.Lane030.tile0 (split (r:=186) (m:=243) PowerGate504ACases.Lane092.tile0 PowerGate504ACases.Lane069.tile1 PowerGate504ACases.Lane039.tile1)) (split (r:=51) (m:=81) PowerGate504ACases.Lane024.tile0 PowerGate504ACases.Lane089.tile0 PowerGate504ACases.Lane040.tile0) (split (r:=78) (m:=81) PowerGate504ACases.Lane076.tile0 PowerGate504ACases.Lane049.tile0 (split (r:=240) (m:=243) PowerGate504ACases.Lane019.tile1 PowerGate504ACases.Lane079.tile0 PowerGate504ACases.Lane063.tile0))))) (split (r:=1) (m:=3) (split (r:=1) (m:=9) PowerGate504ACases.Lane008.tile0 (split (r:=10) (m:=27) (split (r:=10) (m:=81) PowerGate504ACases.Lane073.tile1 PowerGate504ACases.Lane009.tile1 PowerGate504ACases.Lane009.tile0) (split (r:=37) (m:=81) PowerGate504ACases.Lane005.tile1 PowerGate504ACases.Lane004.tile0 (split (r:=199) (m:=243) PowerGate504ACases.Lane038.tile0 PowerGate504ACases.Lane077.tile1 PowerGate504ACases.Lane061.tile0)) PowerGate504ACases.Lane073.tile0) (split (r:=19) (m:=27) (split (r:=19) (m:=81) PowerGate504ACases.Lane059.tile1 PowerGate504ACases.Lane067.tile1 PowerGate504ACases.Lane028.tile0) PowerGate504ACases.Lane024.tile1 PowerGate504ACases.Lane030.tile1)) (split (r:=4) (m:=9) (split (r:=4) (m:=27) PowerGate504ACases.Lane072.tile1 PowerGate504ACases.Lane024.tile2 (split (r:=58) (m:=81) PowerGate504ACases.Lane033.tile0 PowerGate504ACases.Lane012.tile1 PowerGate504ACases.Lane032.tile1)) (split (r:=13) (m:=27) (split (r:=13) (m:=81) PowerGate504ACases.Lane068.tile0 PowerGate504ACases.Lane075.tile1 PowerGate504ACases.Lane039.tile0) (split (r:=40) (m:=81) PowerGate504ACases.Lane036.tile0 PowerGate504ACases.Lane043.tile0 PowerGate504ACases.Lane048.tile1) (split (r:=67) (m:=81) PowerGate504ACases.Lane066.tile1 PowerGate504ACases.Lane013.tile1 PowerGate504ACases.Lane047.tile1)) (split (r:=22) (m:=27) (split (r:=22) (m:=81) PowerGate504ACases.Lane028.tile1 PowerGate504ACases.Lane065.tile1 PowerGate504ACases.Lane055.tile0) (split (r:=49) (m:=81) PowerGate504ACases.Lane076.tile1 PowerGate504ACases.Lane046.tile0 PowerGate504ACases.Lane066.tile0) PowerGate504ACases.Lane049.tile2)) (split (r:=7) (m:=9) (split (r:=7) (m:=27) (split (r:=7) (m:=81) PowerGate504ACases.Lane017.tile1 PowerGate504ACases.Lane034.tile0 PowerGate504ACases.Lane020.tile0) PowerGate504ACases.Lane029.tile0 PowerGate504ACases.Lane064.tile0) (split (r:=16) (m:=27) PowerGate504ACases.Lane005.tile0 (split (r:=43) (m:=81) PowerGate504ACases.Lane074.tile0 PowerGate504ACases.Lane078.tile1 PowerGate504ACases.Lane002.tile0) PowerGate504ACases.Lane026.tile0) (split (r:=25) (m:=27) PowerGate504ACases.Lane058.tile1 (split (r:=52) (m:=81) PowerGate504ACases.Lane070.tile0 PowerGate504ACases.Lane056.tile1 PowerGate504ACases.Lane022.tile1) (split (r:=79) (m:=81) PowerGate504ACases.Lane047.tile0 PowerGate504ACases.Lane010.tile0 PowerGate504ACases.Lane008.tile1)))) (split (r:=2) (m:=3) (split (r:=2) (m:=9) PowerGate504ACases.Lane072.tile0 PowerGate504ACases.Lane035.tile0 (split (r:=20) (m:=27) PowerGate504ACases.Lane006.tile1 PowerGate504ACases.Lane007.tile0 PowerGate504ACases.Lane001.tile0)) (split (r:=5) (m:=9) (split (r:=5) (m:=27) (split (r:=5) (m:=81) PowerGate504ACases.Lane023.tile0 (split (r:=86) (m:=243) PowerGate504ACases.Lane054.tile1 PowerGate504ACases.Lane057.tile0 PowerGate504ACases.Lane063.tile1) PowerGate504ACases.Lane053.tile0) (split (r:=32) (m:=81) PowerGate504ACases.Lane057.tile1 PowerGate504ACases.Lane058.tile0 PowerGate504ACases.Lane021.tile0) (split (r:=59) (m:=81) PowerGate504ACases.Lane051.tile1 PowerGate504ACases.Lane055.tile1 PowerGate504ACases.Lane070.tile1)) (split (r:=14) (m:=27) (split (r:=14) (m:=81) PowerGate504ACases.Lane032.tile0 PowerGate504ACases.Lane082.tile0 PowerGate504ACases.Lane006.tile0) PowerGate504ACases.Lane019.tile0 (split (r:=68) (m:=81) PowerGate504ACases.Lane041.tile1 PowerGate504ACases.Lane050.tile1 PowerGate504ACases.Lane033.tile1)) PowerGate504ACases.Lane025.tile3) (split (r:=8) (m:=9) (split (r:=8) (m:=27) (split (r:=8) (m:=81) PowerGate504ACases.Lane081.tile0 PowerGate504ACases.Lane007.tile1 (split (r:=170) (m:=243) PowerGate504ACases.Lane046.tile1 PowerGate504ACases.Lane034.tile1 PowerGate504ACases.Lane060.tile1)) (split (r:=35) (m:=81) (split (r:=35) (m:=243) PowerGate504ACases.Lane062.tile0 PowerGate504ACases.Lane025.tile1 PowerGate504ACases.Lane053.tile1) PowerGate504ACases.Lane061.tile1 PowerGate504ACases.Lane026.tile1) (split (r:=62) (m:=81) PowerGate504ACases.Lane043.tile1 PowerGate504ACases.Lane011.tile1 PowerGate504ACases.Lane084.tile0)) (split (r:=17) (m:=27) PowerGate504ACases.Lane003.tile1 (split (r:=44) (m:=81) PowerGate504ACases.Lane059.tile0 PowerGate504ACases.Lane079.tile1 PowerGate504ACases.Lane042.tile0) (split (r:=71) (m:=81) PowerGate504ACases.Lane091.tile1 PowerGate504ACases.Lane062.tile1 PowerGate504ACases.Lane044.tile0)) (split (r:=26) (m:=27) PowerGate504ACases.Lane003.tile0 PowerGate504ACases.Lane091.tile0 (split (r:=80) (m:=81) PowerGate504ACases.Lane065.tile0 PowerGate504ACases.Lane052.tile0 PowerGate504ACases.Lane001.tile1)))))
#print axioms entire
end CollatzConjecture.PowerGate504AProof
