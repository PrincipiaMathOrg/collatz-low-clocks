import Collatz.Community.Ledger.SuffixSafeConeOriginalValidator
namespace CollatzConjecture.CofactorShareRegistry
open TriplingOneFamilySparseRequests TriplingMersenneSupport RegistryHistogramComposition
open SuffixSafeWallet.ConePhysicalRows
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
def parentRows : List RequestRay := [⟨615,576,154,144⟩,
⟨12799,6912,136522,73728⟩]
def failedRows : List RequestRay := [⟨615,576,154,144⟩,
⟨699387,497664,207226,147456⟩,
⟨860763,497664,1452538,839808⟩,
⟨805467,497664,1359226,839808⟩,
⟨676443,497664,1141498,839808⟩,
⟨731739,497664,1234810,839808⟩,
⟨510555,497664,861562,839808⟩,
⟨897627,497664,1514746,839808⟩,
⟨621147,497664,1048186,839808⟩,
⟨787035,497664,1328122,839808⟩]

def addrMatch (a d : ℕ) (r : RequestRay) := r.parentBase % (Nat.gcd r.parentStride d) == a % (Nat.gcd r.parentStride d)
def check (r : RequestRay) := (!addrMatch 7951690 573308928 r || parentRows.contains r) &&
    (!addrMatch 24767359354 32614907904 r || failedRows.contains r)
private theorem table : paperRequests=⟨615,576,154,144⟩ :: mersenneRay :: (List.range 295).flatMap rowsAt := by
  calc
    _ = ⟨615,576,154,144⟩ :: paperRequests.tail := rfl
    _ = _ := congrArg _ physical_tail
attribute [local irreducible] paperRequests
private theorem c000 : (rowsAt 0).all check=true := by decide +kernel
private theorem c001 : (rowsAt 1).all check=true := by decide +kernel
private theorem c002 : (rowsAt 2).all check=true := by decide +kernel
private theorem c003 : (rowsAt 3).all check=true := by decide +kernel
private theorem c004 : (rowsAt 4).all check=true := by decide +kernel
private theorem c005 : (rowsAt 5).all check=true := by decide +kernel
private theorem range000 (i : ℕ) (lo : 0 ≤ i) (hi : i < 6) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c000
  · exact c001
  · exact c002
  · exact c003
  · exact c004
  · exact c005
private theorem c006 : (rowsAt 6).all check=true := by decide +kernel
private theorem c007 : (rowsAt 7).all check=true := by decide +kernel
private theorem c008 : (rowsAt 8).all check=true := by decide +kernel
private theorem c009 : (rowsAt 9).all check=true := by decide +kernel
private theorem c010 : (rowsAt 10).all check=true := by decide +kernel
private theorem c011 : (rowsAt 11).all check=true := by decide +kernel
private theorem c012 : (rowsAt 12).all check=true := by decide +kernel
private theorem c013 : (rowsAt 13).all check=true := by decide +kernel
private theorem c014 : (rowsAt 14).all check=true := by decide +kernel
private theorem c015 : (rowsAt 15).all check=true := by decide +kernel
private theorem c016 : (rowsAt 16).all check=true := by decide +kernel
private theorem c017 : (rowsAt 17).all check=true := by decide +kernel
private theorem c018 : (rowsAt 18).all check=true := by decide +kernel
private theorem c019 : (rowsAt 19).all check=true := by decide +kernel
private theorem c020 : (rowsAt 20).all check=true := by decide +kernel
private theorem c021 : (rowsAt 21).all check=true := by decide +kernel
private theorem c022 : (rowsAt 22).all check=true := by decide +kernel
private theorem c023 : (rowsAt 23).all check=true := by decide +kernel
private theorem c024 : (rowsAt 24).all check=true := by decide +kernel
private theorem c025 : (rowsAt 25).all check=true := by decide +kernel
private theorem c026 : (rowsAt 26).all check=true := by decide +kernel
private theorem c027 : (rowsAt 27).all check=true := by decide +kernel
private theorem c028 : (rowsAt 28).all check=true := by decide +kernel
private theorem c029 : (rowsAt 29).all check=true := by decide +kernel
private theorem range006 (i : ℕ) (lo : 6 ≤ i) (hi : i < 30) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c006
  · exact c007
  · exact c008
  · exact c009
  · exact c010
  · exact c011
  · exact c012
  · exact c013
  · exact c014
  · exact c015
  · exact c016
  · exact c017
  · exact c018
  · exact c019
  · exact c020
  · exact c021
  · exact c022
  · exact c023
  · exact c024
  · exact c025
  · exact c026
  · exact c027
  · exact c028
  · exact c029
private theorem c030 : (rowsAt 30).all check=true := by decide +kernel
private theorem c031 : (rowsAt 31).all check=true := by decide +kernel
private theorem c032 : (rowsAt 32).all check=true := by decide +kernel
private theorem c033 : (rowsAt 33).all check=true := by decide +kernel
private theorem c034 : (rowsAt 34).all check=true := by decide +kernel
private theorem c035 : (rowsAt 35).all check=true := by decide +kernel
private theorem c036 : (rowsAt 36).all check=true := by decide +kernel
private theorem c037 : (rowsAt 37).all check=true := by decide +kernel
private theorem c038 : (rowsAt 38).all check=true := by decide +kernel
private theorem c039 : (rowsAt 39).all check=true := by decide +kernel
private theorem c040 : (rowsAt 40).all check=true := by decide +kernel
private theorem c041 : (rowsAt 41).all check=true := by decide +kernel
private theorem c042 : (rowsAt 42).all check=true := by decide +kernel
private theorem c043 : (rowsAt 43).all check=true := by decide +kernel
private theorem c044 : (rowsAt 44).all check=true := by decide +kernel
private theorem c045 : (rowsAt 45).all check=true := by decide +kernel
private theorem c046 : (rowsAt 46).all check=true := by decide +kernel
private theorem c047 : (rowsAt 47).all check=true := by decide +kernel
private theorem c048 : (rowsAt 48).all check=true := by decide +kernel
private theorem c049 : (rowsAt 49).all check=true := by decide +kernel
private theorem c050 : (rowsAt 50).all check=true := by decide +kernel
private theorem c051 : (rowsAt 51).all check=true := by decide +kernel
private theorem c052 : (rowsAt 52).all check=true := by decide +kernel
private theorem c053 : (rowsAt 53).all check=true := by decide +kernel
private theorem range030 (i : ℕ) (lo : 30 ≤ i) (hi : i < 54) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c030
  · exact c031
  · exact c032
  · exact c033
  · exact c034
  · exact c035
  · exact c036
  · exact c037
  · exact c038
  · exact c039
  · exact c040
  · exact c041
  · exact c042
  · exact c043
  · exact c044
  · exact c045
  · exact c046
  · exact c047
  · exact c048
  · exact c049
  · exact c050
  · exact c051
  · exact c052
  · exact c053
private theorem c054 : (rowsAt 54).all check=true := by decide +kernel
private theorem c055 : (rowsAt 55).all check=true := by decide +kernel
private theorem c056 : (rowsAt 56).all check=true := by decide +kernel
private theorem c057 : (rowsAt 57).all check=true := by decide +kernel
private theorem c058 : (rowsAt 58).all check=true := by decide +kernel
private theorem c059 : (rowsAt 59).all check=true := by decide +kernel
private theorem c060 : (rowsAt 60).all check=true := by decide +kernel
private theorem c061 : (rowsAt 61).all check=true := by decide +kernel
private theorem c062 : (rowsAt 62).all check=true := by decide +kernel
private theorem c063 : (rowsAt 63).all check=true := by decide +kernel
private theorem c064 : (rowsAt 64).all check=true := by decide +kernel
private theorem c065 : (rowsAt 65).all check=true := by decide +kernel
private theorem c066 : (rowsAt 66).all check=true := by decide +kernel
private theorem c067 : (rowsAt 67).all check=true := by decide +kernel
private theorem c068 : (rowsAt 68).all check=true := by decide +kernel
private theorem c069 : (rowsAt 69).all check=true := by decide +kernel
private theorem c070 : (rowsAt 70).all check=true := by decide +kernel
private theorem c071 : (rowsAt 71).all check=true := by decide +kernel
private theorem c072 : (rowsAt 72).all check=true := by decide +kernel
private theorem c073 : (rowsAt 73).all check=true := by decide +kernel
private theorem c074 : (rowsAt 74).all check=true := by decide +kernel
private theorem c075 : (rowsAt 75).all check=true := by decide +kernel
private theorem c076 : (rowsAt 76).all check=true := by decide +kernel
private theorem c077 : (rowsAt 77).all check=true := by decide +kernel
private theorem range054 (i : ℕ) (lo : 54 ≤ i) (hi : i < 78) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c054
  · exact c055
  · exact c056
  · exact c057
  · exact c058
  · exact c059
  · exact c060
  · exact c061
  · exact c062
  · exact c063
  · exact c064
  · exact c065
  · exact c066
  · exact c067
  · exact c068
  · exact c069
  · exact c070
  · exact c071
  · exact c072
  · exact c073
  · exact c074
  · exact c075
  · exact c076
  · exact c077
open private decode078 rows078 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c078 : (rowsAt 78).all check=true := by
  rw [decode078]
  decide +kernel
open private decode079 rows079 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c079 : (rowsAt 79).all check=true := by
  rw [decode079]
  decide +kernel
open private decode080 rows080 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c080 : (rowsAt 80).all check=true := by
  rw [decode080]
  decide +kernel
open private decode081 rows081 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c081 : (rowsAt 81).all check=true := by
  rw [decode081]
  decide +kernel
open private decode082 rows082 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c082 : (rowsAt 82).all check=true := by
  rw [decode082]
  decide +kernel
open private decode083 rows083 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c083 : (rowsAt 83).all check=true := by
  rw [decode083]
  decide +kernel
open private decode084 rows084 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c084 : (rowsAt 84).all check=true := by
  rw [decode084]
  decide +kernel
open private decode085 rows085 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c085 : (rowsAt 85).all check=true := by
  rw [decode085]
  decide +kernel
open private decode086 rows086 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c086 : (rowsAt 86).all check=true := by
  rw [decode086]
  decide +kernel
open private decode087 rows087 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c087 : (rowsAt 87).all check=true := by
  rw [decode087]
  decide +kernel
open private decode088 rows088 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c088 : (rowsAt 88).all check=true := by
  rw [decode088]
  decide +kernel
open private decode089 rows089 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c089 : (rowsAt 89).all check=true := by
  rw [decode089]
  decide +kernel
open private decode090 rows090 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c090 : (rowsAt 90).all check=true := by
  rw [decode090]
  decide +kernel
open private decode091 rows091 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c091 : (rowsAt 91).all check=true := by
  rw [decode091]
  decide +kernel
open private decode092 rows092 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c092 : (rowsAt 92).all check=true := by
  rw [decode092]
  decide +kernel
open private decode093 rows093 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c093 : (rowsAt 93).all check=true := by
  rw [decode093]
  decide +kernel
open private decode094 rows094 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c094 : (rowsAt 94).all check=true := by
  rw [decode094]
  decide +kernel
open private decode095 rows095 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c095 : (rowsAt 95).all check=true := by
  rw [decode095]
  decide +kernel
open private decode096 rows096 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c096 : (rowsAt 96).all check=true := by
  rw [decode096]
  decide +kernel
open private decode097 rows097 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c097 : (rowsAt 97).all check=true := by
  rw [decode097]
  decide +kernel
open private decode098 rows098 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c098 : (rowsAt 98).all check=true := by
  rw [decode098]
  decide +kernel
open private decode099 rows099 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c099 : (rowsAt 99).all check=true := by
  rw [decode099]
  decide +kernel
open private decode100 rows100 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c100 : (rowsAt 100).all check=true := by
  rw [decode100]
  decide +kernel
open private decode101 rows101 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows078
private theorem c101 : (rowsAt 101).all check=true := by
  rw [decode101]
  decide +kernel
private theorem range078 (i : ℕ) (lo : 78 ≤ i) (hi : i < 102) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c078
  · exact c079
  · exact c080
  · exact c081
  · exact c082
  · exact c083
  · exact c084
  · exact c085
  · exact c086
  · exact c087
  · exact c088
  · exact c089
  · exact c090
  · exact c091
  · exact c092
  · exact c093
  · exact c094
  · exact c095
  · exact c096
  · exact c097
  · exact c098
  · exact c099
  · exact c100
  · exact c101
open private decode102 rows102 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c102 : (rowsAt 102).all check=true := by
  rw [decode102]
  decide +kernel
open private decode103 rows103 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c103 : (rowsAt 103).all check=true := by
  rw [decode103]
  decide +kernel
open private decode104 rows104 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c104 : (rowsAt 104).all check=true := by
  rw [decode104]
  decide +kernel
open private decode105 rows105 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c105 : (rowsAt 105).all check=true := by
  rw [decode105]
  decide +kernel
open private decode106 rows106 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c106 : (rowsAt 106).all check=true := by
  rw [decode106]
  decide +kernel
open private decode107 rows107 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c107 : (rowsAt 107).all check=true := by
  rw [decode107]
  decide +kernel
open private decode108 rows108 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c108 : (rowsAt 108).all check=true := by
  rw [decode108]
  decide +kernel
open private decode109 rows109 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c109 : (rowsAt 109).all check=true := by
  rw [decode109]
  decide +kernel
open private decode110 rows110 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c110 : (rowsAt 110).all check=true := by
  rw [decode110]
  decide +kernel
open private decode111 rows111 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c111 : (rowsAt 111).all check=true := by
  rw [decode111]
  decide +kernel
open private decode112 rows112 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c112 : (rowsAt 112).all check=true := by
  rw [decode112]
  decide +kernel
open private decode113 rows113 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c113 : (rowsAt 113).all check=true := by
  rw [decode113]
  decide +kernel
open private decode114 rows114 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c114 : (rowsAt 114).all check=true := by
  rw [decode114]
  decide +kernel
open private decode115 rows115 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c115 : (rowsAt 115).all check=true := by
  rw [decode115]
  decide +kernel
open private decode116 rows116 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c116 : (rowsAt 116).all check=true := by
  rw [decode116]
  decide +kernel
open private decode117 rows117 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c117 : (rowsAt 117).all check=true := by
  rw [decode117]
  decide +kernel
open private decode118 rows118 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c118 : (rowsAt 118).all check=true := by
  rw [decode118]
  decide +kernel
open private decode119 rows119 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c119 : (rowsAt 119).all check=true := by
  rw [decode119]
  decide +kernel
open private decode120 rows120 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c120 : (rowsAt 120).all check=true := by
  rw [decode120]
  decide +kernel
open private decode121 rows121 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c121 : (rowsAt 121).all check=true := by
  rw [decode121]
  decide +kernel
open private decode122 rows122 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c122 : (rowsAt 122).all check=true := by
  rw [decode122]
  decide +kernel
open private decode123 rows123 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c123 : (rowsAt 123).all check=true := by
  rw [decode123]
  decide +kernel
open private decode124 rows124 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c124 : (rowsAt 124).all check=true := by
  rw [decode124]
  decide +kernel
open private decode125 rows125 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows102
private theorem c125 : (rowsAt 125).all check=true := by
  rw [decode125]
  decide +kernel
private theorem range102 (i : ℕ) (lo : 102 ≤ i) (hi : i < 126) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c102
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111
  · exact c112
  · exact c113
  · exact c114
  · exact c115
  · exact c116
  · exact c117
  · exact c118
  · exact c119
  · exact c120
  · exact c121
  · exact c122
  · exact c123
  · exact c124
  · exact c125
open private decode126 rows126 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c126 : (rowsAt 126).all check=true := by
  rw [decode126]
  decide +kernel
open private decode127 rows127 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c127 : (rowsAt 127).all check=true := by
  rw [decode127]
  decide +kernel
open private decode128 rows128 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c128 : (rowsAt 128).all check=true := by
  rw [decode128]
  decide +kernel
open private decode129 rows129 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c129 : (rowsAt 129).all check=true := by
  rw [decode129]
  decide +kernel
open private decode130 rows130 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c130 : (rowsAt 130).all check=true := by
  rw [decode130]
  decide +kernel
open private decode131 rows131 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c131 : (rowsAt 131).all check=true := by
  rw [decode131]
  decide +kernel
open private decode132 rows132 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c132 : (rowsAt 132).all check=true := by
  rw [decode132]
  decide +kernel
open private decode133 rows133 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c133 : (rowsAt 133).all check=true := by
  rw [decode133]
  decide +kernel
open private decode134 rows134 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c134 : (rowsAt 134).all check=true := by
  rw [decode134]
  decide +kernel
open private decode135 rows135 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c135 : (rowsAt 135).all check=true := by
  rw [decode135]
  decide +kernel
open private decode136 rows136 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c136 : (rowsAt 136).all check=true := by
  rw [decode136]
  decide +kernel
open private decode137 rows137 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c137 : (rowsAt 137).all check=true := by
  rw [decode137]
  decide +kernel
open private decode138 rows138 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c138 : (rowsAt 138).all check=true := by
  rw [decode138]
  decide +kernel
open private decode139 rows139 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c139 : (rowsAt 139).all check=true := by
  rw [decode139]
  decide +kernel
open private decode140 rows140 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c140 : (rowsAt 140).all check=true := by
  rw [decode140]
  decide +kernel
open private decode141 rows141 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c141 : (rowsAt 141).all check=true := by
  rw [decode141]
  decide +kernel
open private decode142 rows142 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c142 : (rowsAt 142).all check=true := by
  rw [decode142]
  decide +kernel
open private decode143 rows143 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c143 : (rowsAt 143).all check=true := by
  rw [decode143]
  decide +kernel
open private decode144 rows144 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c144 : (rowsAt 144).all check=true := by
  rw [decode144]
  decide +kernel
open private decode145 rows145 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c145 : (rowsAt 145).all check=true := by
  rw [decode145]
  decide +kernel
open private decode146 rows146 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c146 : (rowsAt 146).all check=true := by
  rw [decode146]
  decide +kernel
open private decode147 rows147 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c147 : (rowsAt 147).all check=true := by
  rw [decode147]
  decide +kernel
open private decode148 rows148 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c148 : (rowsAt 148).all check=true := by
  rw [decode148]
  decide +kernel
open private decode149 rows149 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows126
private theorem c149 : (rowsAt 149).all check=true := by
  rw [decode149]
  decide +kernel
private theorem range126 (i : ℕ) (lo : 126 ≤ i) (hi : i < 150) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c126
  · exact c127
  · exact c128
  · exact c129
  · exact c130
  · exact c131
  · exact c132
  · exact c133
  · exact c134
  · exact c135
  · exact c136
  · exact c137
  · exact c138
  · exact c139
  · exact c140
  · exact c141
  · exact c142
  · exact c143
  · exact c144
  · exact c145
  · exact c146
  · exact c147
  · exact c148
  · exact c149
open private decode150 rows150 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c150 : (rowsAt 150).all check=true := by
  rw [decode150]
  decide +kernel
open private decode151 rows151 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c151 : (rowsAt 151).all check=true := by
  rw [decode151]
  decide +kernel
open private decode152 rows152 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c152 : (rowsAt 152).all check=true := by
  rw [decode152]
  decide +kernel
open private decode153 rows153 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c153 : (rowsAt 153).all check=true := by
  rw [decode153]
  decide +kernel
open private decode154 rows154 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c154 : (rowsAt 154).all check=true := by
  rw [decode154]
  decide +kernel
open private decode155 rows155 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c155 : (rowsAt 155).all check=true := by
  rw [decode155]
  decide +kernel
open private decode156 rows156 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c156 : (rowsAt 156).all check=true := by
  rw [decode156]
  decide +kernel
open private decode157 rows157 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c157 : (rowsAt 157).all check=true := by
  rw [decode157]
  decide +kernel
open private decode158 rows158 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c158 : (rowsAt 158).all check=true := by
  rw [decode158]
  decide +kernel
open private decode159 rows159 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c159 : (rowsAt 159).all check=true := by
  rw [decode159]
  decide +kernel
open private decode160 rows160 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c160 : (rowsAt 160).all check=true := by
  rw [decode160]
  decide +kernel
open private decode161 rows161 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c161 : (rowsAt 161).all check=true := by
  rw [decode161]
  decide +kernel
open private decode162 rows162 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c162 : (rowsAt 162).all check=true := by
  rw [decode162]
  decide +kernel
open private decode163 rows163 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c163 : (rowsAt 163).all check=true := by
  rw [decode163]
  decide +kernel
open private decode164 rows164 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c164 : (rowsAt 164).all check=true := by
  rw [decode164]
  decide +kernel
open private decode165 rows165 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c165 : (rowsAt 165).all check=true := by
  rw [decode165]
  decide +kernel
open private decode166 rows166 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c166 : (rowsAt 166).all check=true := by
  rw [decode166]
  decide +kernel
open private decode167 rows167 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c167 : (rowsAt 167).all check=true := by
  rw [decode167]
  decide +kernel
open private decode168 rows168 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c168 : (rowsAt 168).all check=true := by
  rw [decode168]
  decide +kernel
open private decode169 rows169 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c169 : (rowsAt 169).all check=true := by
  rw [decode169]
  decide +kernel
open private decode170 rows170 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c170 : (rowsAt 170).all check=true := by
  rw [decode170]
  decide +kernel
open private decode171 rows171 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c171 : (rowsAt 171).all check=true := by
  rw [decode171]
  decide +kernel
open private decode172 rows172 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c172 : (rowsAt 172).all check=true := by
  rw [decode172]
  decide +kernel
open private decode173 rows173 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows150
private theorem c173 : (rowsAt 173).all check=true := by
  rw [decode173]
  decide +kernel
private theorem range150 (i : ℕ) (lo : 150 ≤ i) (hi : i < 174) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c150
  · exact c151
  · exact c152
  · exact c153
  · exact c154
  · exact c155
  · exact c156
  · exact c157
  · exact c158
  · exact c159
  · exact c160
  · exact c161
  · exact c162
  · exact c163
  · exact c164
  · exact c165
  · exact c166
  · exact c167
  · exact c168
  · exact c169
  · exact c170
  · exact c171
  · exact c172
  · exact c173
open private decode174 rows174 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c174 : (rowsAt 174).all check=true := by
  rw [decode174]
  decide +kernel
open private decode175 rows175 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c175 : (rowsAt 175).all check=true := by
  rw [decode175]
  decide +kernel
open private decode176 rows176 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c176 : (rowsAt 176).all check=true := by
  rw [decode176]
  decide +kernel
open private decode177 rows177 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c177 : (rowsAt 177).all check=true := by
  rw [decode177]
  decide +kernel
open private decode178 rows178 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c178 : (rowsAt 178).all check=true := by
  rw [decode178]
  decide +kernel
open private decode179 rows179 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c179 : (rowsAt 179).all check=true := by
  rw [decode179]
  decide +kernel
open private decode180 rows180 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c180 : (rowsAt 180).all check=true := by
  rw [decode180]
  decide +kernel
open private decode181 rows181 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c181 : (rowsAt 181).all check=true := by
  rw [decode181]
  decide +kernel
open private decode182 rows182 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c182 : (rowsAt 182).all check=true := by
  rw [decode182]
  decide +kernel
open private decode183 rows183 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c183 : (rowsAt 183).all check=true := by
  rw [decode183]
  decide +kernel
open private decode184 rows184 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c184 : (rowsAt 184).all check=true := by
  rw [decode184]
  decide +kernel
open private decode185 rows185 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c185 : (rowsAt 185).all check=true := by
  rw [decode185]
  decide +kernel
open private decode186 rows186 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c186 : (rowsAt 186).all check=true := by
  rw [decode186]
  decide +kernel
open private decode187 rows187 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c187 : (rowsAt 187).all check=true := by
  rw [decode187]
  decide +kernel
open private decode188 rows188 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c188 : (rowsAt 188).all check=true := by
  rw [decode188]
  decide +kernel
open private decode189 rows189 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c189 : (rowsAt 189).all check=true := by
  rw [decode189]
  decide +kernel
open private decode190 rows190 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c190 : (rowsAt 190).all check=true := by
  rw [decode190]
  decide +kernel
open private decode191 rows191 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c191 : (rowsAt 191).all check=true := by
  rw [decode191]
  decide +kernel
open private decode192 rows192 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c192 : (rowsAt 192).all check=true := by
  rw [decode192]
  decide +kernel
open private decode193 rows193 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c193 : (rowsAt 193).all check=true := by
  rw [decode193]
  decide +kernel
open private decode194 rows194 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c194 : (rowsAt 194).all check=true := by
  rw [decode194]
  decide +kernel
open private decode195 rows195 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c195 : (rowsAt 195).all check=true := by
  rw [decode195]
  decide +kernel
open private decode196 rows196 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c196 : (rowsAt 196).all check=true := by
  rw [decode196]
  decide +kernel
open private decode197 rows197 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows174
private theorem c197 : (rowsAt 197).all check=true := by
  rw [decode197]
  decide +kernel
private theorem range174 (i : ℕ) (lo : 174 ≤ i) (hi : i < 198) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c174
  · exact c175
  · exact c176
  · exact c177
  · exact c178
  · exact c179
  · exact c180
  · exact c181
  · exact c182
  · exact c183
  · exact c184
  · exact c185
  · exact c186
  · exact c187
  · exact c188
  · exact c189
  · exact c190
  · exact c191
  · exact c192
  · exact c193
  · exact c194
  · exact c195
  · exact c196
  · exact c197
open private decode198 rows198 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c198 : (rowsAt 198).all check=true := by
  rw [decode198]
  decide +kernel
open private decode199 rows199 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c199 : (rowsAt 199).all check=true := by
  rw [decode199]
  decide +kernel
open private decode200 rows200 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c200 : (rowsAt 200).all check=true := by
  rw [decode200]
  decide +kernel
open private decode201 rows201 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c201 : (rowsAt 201).all check=true := by
  rw [decode201]
  decide +kernel
open private decode202 rows202 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c202 : (rowsAt 202).all check=true := by
  rw [decode202]
  decide +kernel
open private decode203 rows203 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c203 : (rowsAt 203).all check=true := by
  rw [decode203]
  decide +kernel
open private decode204 rows204 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c204 : (rowsAt 204).all check=true := by
  rw [decode204]
  decide +kernel
open private decode205 rows205 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c205 : (rowsAt 205).all check=true := by
  rw [decode205]
  decide +kernel
open private decode206 rows206 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c206 : (rowsAt 206).all check=true := by
  rw [decode206]
  decide +kernel
open private decode207 rows207 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c207 : (rowsAt 207).all check=true := by
  rw [decode207]
  decide +kernel
open private decode208 rows208 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c208 : (rowsAt 208).all check=true := by
  rw [decode208]
  decide +kernel
open private decode209 rows209 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c209 : (rowsAt 209).all check=true := by
  rw [decode209]
  decide +kernel
open private decode210 rows210 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c210 : (rowsAt 210).all check=true := by
  rw [decode210]
  decide +kernel
open private decode211 rows211 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c211 : (rowsAt 211).all check=true := by
  rw [decode211]
  decide +kernel
open private decode212 rows212 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c212 : (rowsAt 212).all check=true := by
  rw [decode212]
  decide +kernel
open private decode213 rows213 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c213 : (rowsAt 213).all check=true := by
  rw [decode213]
  decide +kernel
open private decode214 rows214 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c214 : (rowsAt 214).all check=true := by
  rw [decode214]
  decide +kernel
open private decode215 rows215 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c215 : (rowsAt 215).all check=true := by
  rw [decode215]
  decide +kernel
open private decode216 rows216 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c216 : (rowsAt 216).all check=true := by
  rw [decode216]
  decide +kernel
open private decode217 rows217 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c217 : (rowsAt 217).all check=true := by
  rw [decode217]
  decide +kernel
open private decode218 rows218 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c218 : (rowsAt 218).all check=true := by
  rw [decode218]
  decide +kernel
open private decode219 rows219 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c219 : (rowsAt 219).all check=true := by
  rw [decode219]
  decide +kernel
open private decode220 rows220 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c220 : (rowsAt 220).all check=true := by
  rw [decode220]
  decide +kernel
open private decode221 rows221 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows198
private theorem c221 : (rowsAt 221).all check=true := by
  rw [decode221]
  decide +kernel
private theorem range198 (i : ℕ) (lo : 198 ≤ i) (hi : i < 222) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c198
  · exact c199
  · exact c200
  · exact c201
  · exact c202
  · exact c203
  · exact c204
  · exact c205
  · exact c206
  · exact c207
  · exact c208
  · exact c209
  · exact c210
  · exact c211
  · exact c212
  · exact c213
  · exact c214
  · exact c215
  · exact c216
  · exact c217
  · exact c218
  · exact c219
  · exact c220
  · exact c221
open private decode222 rows222 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c222 : (rowsAt 222).all check=true := by
  rw [decode222]
  decide +kernel
open private decode223 rows223 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c223 : (rowsAt 223).all check=true := by
  rw [decode223]
  decide +kernel
open private decode224 rows224 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c224 : (rowsAt 224).all check=true := by
  rw [decode224]
  decide +kernel
open private decode225 rows225 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c225 : (rowsAt 225).all check=true := by
  rw [decode225]
  decide +kernel
open private decode226 rows226 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c226 : (rowsAt 226).all check=true := by
  rw [decode226]
  decide +kernel
open private decode227 rows227 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c227 : (rowsAt 227).all check=true := by
  rw [decode227]
  decide +kernel
open private decode228 rows228 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c228 : (rowsAt 228).all check=true := by
  rw [decode228]
  decide +kernel
open private decode229 rows229 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c229 : (rowsAt 229).all check=true := by
  rw [decode229]
  decide +kernel
open private decode230 rows230 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c230 : (rowsAt 230).all check=true := by
  rw [decode230]
  decide +kernel
open private decode231 rows231 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c231 : (rowsAt 231).all check=true := by
  rw [decode231]
  decide +kernel
open private decode232 rows232 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c232 : (rowsAt 232).all check=true := by
  rw [decode232]
  decide +kernel
open private decode233 rows233 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c233 : (rowsAt 233).all check=true := by
  rw [decode233]
  decide +kernel
open private decode234 rows234 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c234 : (rowsAt 234).all check=true := by
  rw [decode234]
  decide +kernel
open private decode235 rows235 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c235 : (rowsAt 235).all check=true := by
  rw [decode235]
  decide +kernel
open private decode236 rows236 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c236 : (rowsAt 236).all check=true := by
  rw [decode236]
  decide +kernel
open private decode237 rows237 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c237 : (rowsAt 237).all check=true := by
  rw [decode237]
  decide +kernel
open private decode238 rows238 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c238 : (rowsAt 238).all check=true := by
  rw [decode238]
  decide +kernel
open private decode239 rows239 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c239 : (rowsAt 239).all check=true := by
  rw [decode239]
  decide +kernel
open private decode240 rows240 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c240 : (rowsAt 240).all check=true := by
  rw [decode240]
  decide +kernel
open private decode241 rows241 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c241 : (rowsAt 241).all check=true := by
  rw [decode241]
  decide +kernel
open private decode242 rows242 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c242 : (rowsAt 242).all check=true := by
  rw [decode242]
  decide +kernel
open private decode243 rows243 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c243 : (rowsAt 243).all check=true := by
  rw [decode243]
  decide +kernel
open private decode244 rows244 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c244 : (rowsAt 244).all check=true := by
  rw [decode244]
  decide +kernel
open private decode245 rows245 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows222
private theorem c245 : (rowsAt 245).all check=true := by
  rw [decode245]
  decide +kernel
private theorem range222 (i : ℕ) (lo : 222 ≤ i) (hi : i < 246) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c222
  · exact c223
  · exact c224
  · exact c225
  · exact c226
  · exact c227
  · exact c228
  · exact c229
  · exact c230
  · exact c231
  · exact c232
  · exact c233
  · exact c234
  · exact c235
  · exact c236
  · exact c237
  · exact c238
  · exact c239
  · exact c240
  · exact c241
  · exact c242
  · exact c243
  · exact c244
  · exact c245
open private decode246 rows246 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c246 : (rowsAt 246).all check=true := by
  rw [decode246]
  decide +kernel
open private decode247 rows247 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c247 : (rowsAt 247).all check=true := by
  rw [decode247]
  decide +kernel
open private decode248 rows248 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c248 : (rowsAt 248).all check=true := by
  rw [decode248]
  decide +kernel
open private decode249 rows249 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c249 : (rowsAt 249).all check=true := by
  rw [decode249]
  decide +kernel
open private decode250 rows250 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c250 : (rowsAt 250).all check=true := by
  rw [decode250]
  decide +kernel
open private decode251 rows251 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c251 : (rowsAt 251).all check=true := by
  rw [decode251]
  decide +kernel
open private decode252 rows252 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c252 : (rowsAt 252).all check=true := by
  rw [decode252]
  decide +kernel
open private decode253 rows253 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c253 : (rowsAt 253).all check=true := by
  rw [decode253]
  decide +kernel
open private decode254 rows254 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c254 : (rowsAt 254).all check=true := by
  rw [decode254]
  decide +kernel
open private decode255 rows255 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c255 : (rowsAt 255).all check=true := by
  rw [decode255]
  decide +kernel
open private decode256 rows256 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c256 : (rowsAt 256).all check=true := by
  rw [decode256]
  decide +kernel
open private decode257 rows257 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c257 : (rowsAt 257).all check=true := by
  rw [decode257]
  decide +kernel
open private decode258 rows258 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c258 : (rowsAt 258).all check=true := by
  rw [decode258]
  decide +kernel
open private decode259 rows259 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c259 : (rowsAt 259).all check=true := by
  rw [decode259]
  decide +kernel
open private decode260 rows260 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c260 : (rowsAt 260).all check=true := by
  rw [decode260]
  decide +kernel
open private decode261 rows261 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c261 : (rowsAt 261).all check=true := by
  rw [decode261]
  decide +kernel
open private decode262 rows262 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c262 : (rowsAt 262).all check=true := by
  rw [decode262]
  decide +kernel
open private decode263 rows263 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c263 : (rowsAt 263).all check=true := by
  rw [decode263]
  decide +kernel
open private decode264 rows264 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c264 : (rowsAt 264).all check=true := by
  rw [decode264]
  decide +kernel
open private decode265 rows265 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c265 : (rowsAt 265).all check=true := by
  rw [decode265]
  decide +kernel
open private decode266 rows266 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c266 : (rowsAt 266).all check=true := by
  rw [decode266]
  decide +kernel
open private decode267 rows267 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c267 : (rowsAt 267).all check=true := by
  rw [decode267]
  decide +kernel
open private decode268 rows268 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c268 : (rowsAt 268).all check=true := by
  rw [decode268]
  decide +kernel
open private decode269 rows269 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows246
private theorem c269 : (rowsAt 269).all check=true := by
  rw [decode269]
  decide +kernel
private theorem range246 (i : ℕ) (lo : 246 ≤ i) (hi : i < 270) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c246
  · exact c247
  · exact c248
  · exact c249
  · exact c250
  · exact c251
  · exact c252
  · exact c253
  · exact c254
  · exact c255
  · exact c256
  · exact c257
  · exact c258
  · exact c259
  · exact c260
  · exact c261
  · exact c262
  · exact c263
  · exact c264
  · exact c265
  · exact c266
  · exact c267
  · exact c268
  · exact c269
open private decode270 rows270 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c270 : (rowsAt 270).all check=true := by
  rw [decode270]
  decide +kernel
open private decode271 rows271 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c271 : (rowsAt 271).all check=true := by
  rw [decode271]
  decide +kernel
open private decode272 rows272 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c272 : (rowsAt 272).all check=true := by
  rw [decode272]
  decide +kernel
open private decode273 rows273 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c273 : (rowsAt 273).all check=true := by
  rw [decode273]
  decide +kernel
open private decode274 rows274 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c274 : (rowsAt 274).all check=true := by
  rw [decode274]
  decide +kernel
open private decode275 rows275 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c275 : (rowsAt 275).all check=true := by
  rw [decode275]
  decide +kernel
open private decode276 rows276 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c276 : (rowsAt 276).all check=true := by
  rw [decode276]
  decide +kernel
open private decode277 rows277 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c277 : (rowsAt 277).all check=true := by
  rw [decode277]
  decide +kernel
open private decode278 rows278 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c278 : (rowsAt 278).all check=true := by
  rw [decode278]
  decide +kernel
open private decode279 rows279 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c279 : (rowsAt 279).all check=true := by
  rw [decode279]
  decide +kernel
open private decode280 rows280 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c280 : (rowsAt 280).all check=true := by
  rw [decode280]
  decide +kernel
open private decode281 rows281 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c281 : (rowsAt 281).all check=true := by
  rw [decode281]
  decide +kernel
open private decode282 rows282 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c282 : (rowsAt 282).all check=true := by
  rw [decode282]
  decide +kernel
open private decode283 rows283 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c283 : (rowsAt 283).all check=true := by
  rw [decode283]
  decide +kernel
open private decode284 rows284 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c284 : (rowsAt 284).all check=true := by
  rw [decode284]
  decide +kernel
open private decode285 rows285 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c285 : (rowsAt 285).all check=true := by
  rw [decode285]
  decide +kernel
open private decode286 rows286 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c286 : (rowsAt 286).all check=true := by
  rw [decode286]
  decide +kernel
open private decode287 rows287 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c287 : (rowsAt 287).all check=true := by
  rw [decode287]
  decide +kernel
open private decode288 rows288 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c288 : (rowsAt 288).all check=true := by
  rw [decode288]
  decide +kernel
open private decode289 rows289 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c289 : (rowsAt 289).all check=true := by
  rw [decode289]
  decide +kernel
open private decode290 rows290 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c290 : (rowsAt 290).all check=true := by
  rw [decode290]
  decide +kernel
open private decode291 rows291 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c291 : (rowsAt 291).all check=true := by
  rw [decode291]
  decide +kernel
open private decode292 rows292 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c292 : (rowsAt 292).all check=true := by
  rw [decode292]
  decide +kernel
open private decode293 rows293 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows270
private theorem c293 : (rowsAt 293).all check=true := by
  rw [decode293]
  decide +kernel
private theorem range270 (i : ℕ) (lo : 270 ≤ i) (hi : i < 294) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c270
  · exact c271
  · exact c272
  · exact c273
  · exact c274
  · exact c275
  · exact c276
  · exact c277
  · exact c278
  · exact c279
  · exact c280
  · exact c281
  · exact c282
  · exact c283
  · exact c284
  · exact c285
  · exact c286
  · exact c287
  · exact c288
  · exact c289
  · exact c290
  · exact c291
  · exact c292
  · exact c293
open private decode294 rows294 from Collatz.Community.Ledger.SuffixSafeConePhysicalRows294
private theorem c294 : (rowsAt 294).all check=true := by
  rw [decode294]
  decide +kernel
private theorem range294 (i : ℕ) (lo : 294 ≤ i) (hi : i < 295) : (rowsAt i).all check=true := by
  interval_cases i
  · exact c294
private theorem allChunks (i : ℕ) (hi : i < 295) : (rowsAt i).all check=true := by
  by_cases h6 : i < 6
  · exact range000 i (by omega) h6
  by_cases h30 : i < 30
  · exact range006 i (by omega) h30
  by_cases h54 : i < 54
  · exact range030 i (by omega) h54
  by_cases h78 : i < 78
  · exact range054 i (by omega) h78
  by_cases h102 : i < 102
  · exact range078 i (by omega) h102
  by_cases h126 : i < 126
  · exact range102 i (by omega) h126
  by_cases h150 : i < 150
  · exact range126 i (by omega) h150
  by_cases h174 : i < 174
  · exact range150 i (by omega) h174
  by_cases h198 : i < 198
  · exact range174 i (by omega) h198
  by_cases h222 : i < 222
  · exact range198 i (by omega) h222
  by_cases h246 : i < 246
  · exact range222 i (by omega) h246
  by_cases h270 : i < 270
  · exact range246 i (by omega) h270
  by_cases h294 : i < 294
  · exact range270 i (by omega) h294
  exact range294 i (by omega) hi

theorem registry {r : RequestRay} (mem : r ∈ paperRequests) : check r = true := by
  rw [table] at mem
  rcases List.mem_cons.mp mem with h | mem
  · subst r; decide +kernel
  rcases List.mem_cons.mp mem with h | mem
  · subst r; decide +kernel
  obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp mem
  exact List.all_eq_true.mp (allChunks i (List.mem_range.mp hi)) r hr
#print axioms registry
end CollatzConjecture.CofactorShareRegistry
