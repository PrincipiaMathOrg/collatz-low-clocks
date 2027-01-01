import Collatz.Ledger.PowerNarrow12Cases.R00M000
import Collatz.Ledger.PowerNarrow12Cases.R01M001
import Collatz.Ledger.PowerNarrow12Cases.R01M002
import Collatz.Ledger.PowerNarrow12Cases.R01M003
import Collatz.Ledger.PowerNarrow12Cases.R01M004
import Collatz.Ledger.PowerNarrow12Cases.R01M005
import Collatz.Ledger.PowerNarrow12Cases.R01M006
import Collatz.Ledger.PowerNarrow12Cases.R01M007
import Collatz.Ledger.PowerNarrow12Cases.R01M008
import Collatz.Ledger.PowerNarrow12Cases.R01M009
import Collatz.Ledger.PowerNarrow12Cases.R01M010
import Collatz.Ledger.PowerNarrow12Cases.R01M011
import Collatz.Ledger.PowerNarrow12Cases.R01M012
import Collatz.Ledger.PowerNarrow12Cases.R01M013
import Collatz.Ledger.PowerNarrow12Cases.R02M014
import Collatz.Ledger.PowerNarrow12Cases.R02M015
import Collatz.Ledger.PowerNarrow12Cases.R02M016
import Collatz.Ledger.PowerNarrow12Cases.R02M017
import Collatz.Ledger.PowerNarrow12Cases.R02M018
import Collatz.Ledger.PowerNarrow12Cases.R03M019
import Collatz.Ledger.PowerNarrow12Cases.R04M020
import Collatz.Ledger.PowerNarrow12Cases.R05M021
import Collatz.Ledger.PowerNarrow12Cases.R06M022
import Collatz.Ledger.PowerNarrow12Cases.R06M023
import Collatz.Ledger.PowerNarrow12Cases.R06M024
import Collatz.Ledger.PowerNarrow12Cases.R06M025
import Collatz.Ledger.PowerNarrow12Cases.R06M026
import Collatz.Ledger.PowerNarrow12Cases.R06M027
import Collatz.Ledger.PowerNarrow12Cases.R06M028
import Collatz.Ledger.PowerNarrow12Cases.R07M029
import Collatz.Ledger.PowerNarrow12Cases.R07M030
import Collatz.Ledger.PowerNarrow12Cases.R07M031
import Collatz.Ledger.PowerNarrow12Cases.R07M032
import Collatz.Ledger.PowerNarrow12Cases.R07M033
import Collatz.Ledger.PowerNarrow12Cases.R07M034
import Collatz.Ledger.PowerNarrow12Cases.R07M035
import Collatz.Ledger.PowerNarrow12Cases.R08M036
import Collatz.Ledger.PowerNarrow12Cases.R09M037
import Collatz.Ledger.PowerNarrow12Cases.R10M038
import Collatz.Ledger.PowerNarrow12Cases.R11M039
import Collatz.Ledger.PowerNarrow12Cases.R11M040
import Collatz.Ledger.PowerNarrow12Cases.R11M041
import Collatz.Ledger.PowerNarrow12Cases.R11M042
import Collatz.Ledger.PowerNarrow12Cases.R11M043
import Collatz.Ledger.PowerNarrow12Cases.R11M044
import Collatz.Ledger.PowerNarrow12Cases.R11M045
import Collatz.Ledger.PowerNarrow12Cases.R11M046
import Collatz.Ledger.PowerNarrow12Cases.R11M047
import Collatz.Ledger.PowerNarrow12Cases.R11M048
import Collatz.Ledger.PowerNarrow12Cases.R11M049
import Collatz.Ledger.PowerNarrow12Cases.R12M050
import Collatz.Ledger.PowerNarrow12Cases.R13M051
import Collatz.Ledger.PowerNarrow12Cases.R14M052
import Collatz.Ledger.PowerNarrow12Cases.R15M053
import Collatz.Ledger.PowerNarrow12Cases.R16M054
import Collatz.Ledger.PowerNarrow12Cases.R17M055
import Collatz.Ledger.PowerNarrow12Cases.R18M056
import Collatz.Ledger.PowerNarrow12Cases.R19M057
import Collatz.Ledger.PowerNarrow12Cases.R20M058

namespace CollatzConjecture.PowerDepth12Narrow
open ThreeHeightSixGateCertificates (Form value)
open PowerTariffPaths (Holds split Funded)
set_option maxRecDepth 66000
set_option maxHeartbeats 200000000

theorem paid0 (n : ℕ) : Funded (12495493373755474+17332899271409664*n) := by
  have cov : Holds ⟨12495493373755474,17332899271409664⟩ 0 1 :=
    PowerNarrow12Cases.R00M000.paid
  change Funded (value ⟨12495493373755474,17332899271409664⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid0

theorem paid1 (n : ℕ) : Funded (4090176755859538+4333224817852416*n) := by
  have cov : Holds ⟨4090176755859538,4333224817852416⟩ 0 1 :=
    (split (r:=0) (m:=1) (split (r:=0) (m:=3) PowerNarrow12Cases.R01M001.paid PowerNarrow12Cases.R01M002.paid PowerNarrow12Cases.R01M003.paid) (split (r:=1) (m:=3) PowerNarrow12Cases.R01M004.paid (split (r:=4) (m:=9) PowerNarrow12Cases.R01M005.paid PowerNarrow12Cases.R01M006.paid PowerNarrow12Cases.R01M007.paid) PowerNarrow12Cases.R01M008.paid) (split (r:=2) (m:=3) PowerNarrow12Cases.R01M009.paid PowerNarrow12Cases.R01M010.paid (split (r:=8) (m:=9) PowerNarrow12Cases.R01M011.paid PowerNarrow12Cases.R01M012.paid PowerNarrow12Cases.R01M013.paid)))
  change Funded (value ⟨4090176755859538,4333224817852416⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid1

theorem paid2 (n : ℕ) : Funded (5918255975891026+8666449635704832*n) := by
  have cov : Holds ⟨5918255975891026,8666449635704832⟩ 0 1 :=
    (split (r:=0) (m:=1) PowerNarrow12Cases.R02M014.paid (split (r:=1) (m:=3) PowerNarrow12Cases.R02M015.paid PowerNarrow12Cases.R02M016.paid PowerNarrow12Cases.R02M017.paid) PowerNarrow12Cases.R02M018.paid)
  change Funded (value ⟨5918255975891026,8666449635704832⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid2

theorem paid3 (n : ℕ) : Funded (388697732659150930+554652776685109248*n) := by
  have cov : Holds ⟨388697732659150930,554652776685109248⟩ 0 1 :=
    PowerNarrow12Cases.R03M019.paid
  change Funded (value ⟨388697732659150930,554652776685109248⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid3

theorem paid4 (n : ℕ) : Funded (645745982986911826+1109305553370218496*n) := by
  have cov : Holds ⟨645745982986911826,1109305553370218496⟩ 0 1 :=
    PowerNarrow12Cases.R04M020.paid
  change Funded (value ⟨645745982986911826,1109305553370218496⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid4

theorem paid5 (n : ℕ) : Funded (634032734651154514+2218611106740436992*n) := by
  have cov : Holds ⟨634032734651154514,2218611106740436992⟩ 0 1 :=
    PowerNarrow12Cases.R05M021.paid
  change Funded (value ⟨634032734651154514,2218611106740436992⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid5

theorem paid6 (n : ℕ) : Funded (2645768483242066+4333224817852416*n) := by
  have cov : Holds ⟨2645768483242066,4333224817852416⟩ 0 1 :=
    (split (r:=0) (m:=1) (split (r:=0) (m:=3) PowerNarrow12Cases.R06M022.paid PowerNarrow12Cases.R06M023.paid PowerNarrow12Cases.R06M024.paid) PowerNarrow12Cases.R06M025.paid (split (r:=2) (m:=3) PowerNarrow12Cases.R06M026.paid PowerNarrow12Cases.R06M027.paid PowerNarrow12Cases.R06M028.paid))
  change Funded (value ⟨2645768483242066,4333224817852416⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid6

theorem paid7 (n : ℕ) : Funded (140622885421138+8666449635704832*n) := by
  have cov : Holds ⟨140622885421138,8666449635704832⟩ 0 1 :=
    (split (r:=0) (m:=1) (split (r:=0) (m:=3) PowerNarrow12Cases.R07M029.paid PowerNarrow12Cases.R07M030.paid PowerNarrow12Cases.R07M031.paid) (split (r:=1) (m:=3) PowerNarrow12Cases.R07M032.paid PowerNarrow12Cases.R07M033.paid PowerNarrow12Cases.R07M034.paid) PowerNarrow12Cases.R07M035.paid)
  change Funded (value ⟨140622885421138,8666449635704832⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid7

theorem paid8 (n : ℕ) : Funded (18929214869078098+554652776685109248*n) := by
  have cov : Holds ⟨18929214869078098,554652776685109248⟩ 0 1 :=
    PowerNarrow12Cases.R08M036.paid
  change Funded (value ⟨18929214869078098,554652776685109248⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid8

theorem paid9 (n : ℕ) : Funded (275977465196838994+1109305553370218496*n) := by
  have cov : Holds ⟨275977465196838994,1109305553370218496⟩ 0 1 :=
    PowerNarrow12Cases.R09M037.paid
  change Funded (value ⟨275977465196838994,1109305553370218496⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid9

theorem paid10 (n : ℕ) : Funded (1373569770231300178+2218611106740436992*n) := by
  have cov : Holds ⟨1373569770231300178,2218611106740436992⟩ 0 1 :=
    PowerNarrow12Cases.R10M038.paid
  change Funded (value ⟨1373569770231300178,2218611106740436992⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid10

theorem paid11 (n : ℕ) : Funded (1130251557666898+1444408272617472*n) := by
  have cov : Holds ⟨1130251557666898,1444408272617472⟩ 0 1 :=
    (split (r:=0) (m:=1) (split (r:=0) (m:=3) (split (r:=0) (m:=9) PowerNarrow12Cases.R11M039.paid PowerNarrow12Cases.R11M040.paid PowerNarrow12Cases.R11M041.paid) (split (r:=3) (m:=9) PowerNarrow12Cases.R11M042.paid PowerNarrow12Cases.R11M043.paid PowerNarrow12Cases.R11M044.paid) (split (r:=6) (m:=9) PowerNarrow12Cases.R11M045.paid PowerNarrow12Cases.R11M046.paid PowerNarrow12Cases.R11M047.paid)) PowerNarrow12Cases.R11M048.paid PowerNarrow12Cases.R11M049.paid)
  change Funded (value ⟨1130251557666898,1444408272617472⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid11

theorem paid12 (n : ℕ) : Funded (1513922505080914+2888816545234944*n) := by
  have cov : Holds ⟨1513922505080914,2888816545234944⟩ 0 1 :=
    PowerNarrow12Cases.R12M050.paid
  change Funded (value ⟨1513922505080914,2888816545234944⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid12

theorem paid13 (n : ℕ) : Funded (161854525205250130+184884258895036416*n) := by
  have cov : Holds ⟨161854525205250130,184884258895036416⟩ 0 1 :=
    PowerNarrow12Cases.R13M051.paid
  change Funded (value ⟨161854525205250130,184884258895036416⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid13

theorem paid14 (n : ℕ) : Funded (49134257742938194+369768517790072832*n) := by
  have cov : Holds ⟨49134257742938194,369768517790072832⟩ 0 1 :=
    PowerNarrow12Cases.R14M052.paid
  change Funded (value ⟨49134257742938194,369768517790072832⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid14

theorem paid15 (n : ℕ) : Funded (37421009407180882+739537035580145664*n) := by
  have cov : Holds ⟨37421009407180882,739537035580145664⟩ 0 1 :=
    PowerNarrow12Cases.R15M053.paid
  change Funded (value ⟨37421009407180882,739537035580145664⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid15

theorem paid16 (n : ℕ) : Funded (1843319442899026+4333224817852416*n) := by
  have cov : Holds ⟨1843319442899026,4333224817852416⟩ 0 1 :=
    PowerNarrow12Cases.R16M054.paid
  change Funded (value ⟨1843319442899026,4333224817852416⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid16

theorem paid17 (n : ℕ) : Funded (3671398662930514+8666449635704832*n) := by
  have cov : Holds ⟨3671398662930514,8666449635704832⟩ 0 1 :=
    PowerNarrow12Cases.R17M055.paid
  change Funded (value ⟨3671398662930514,8666449635704832⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid17

theorem paid18 (n : ℕ) : Funded (429783123524714578+554652776685109248*n) := by
  have cov : Holds ⟨429783123524714578,554652776685109248⟩ 0 1 :=
    PowerNarrow12Cases.R18M056.paid
  change Funded (value ⟨429783123524714578,554652776685109248⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid18

theorem paid19 (n : ℕ) : Funded (686831373852475474+1109305553370218496*n) := by
  have cov : Holds ⟨686831373852475474,1109305553370218496⟩ 0 1 :=
    PowerNarrow12Cases.R19M057.paid
  change Funded (value ⟨686831373852475474,1109305553370218496⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid19

theorem paid20 (n : ℕ) : Funded (1784423678886936658+2218611106740436992*n) := by
  have cov : Holds ⟨1784423678886936658,2218611106740436992⟩ 0 1 :=
    PowerNarrow12Cases.R20M058.paid
  change Funded (value ⟨1784423678886936658,2218611106740436992⟩ n)
  simpa only [zero_add, one_mul] using cov n

#print axioms paid20

end CollatzConjecture.PowerDepth12Narrow
