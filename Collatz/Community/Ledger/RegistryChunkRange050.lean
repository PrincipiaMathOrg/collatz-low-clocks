import Collatz.Community.Ledger.RegistryPermutationChecks

/-! Individually kernel-checked canonical registry chunks. Each computation proves the original check through the verified dyadic-witness implementation. -/
namespace CollatzConjecture.RegistryChunkCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_050 : RegistryChunkData.chunkOK 50=true := RegistryPermutationChecks.cert_sound (i:=50) (by decide +kernel)
private theorem checked_051 : RegistryChunkData.chunkOK 51=true := RegistryPermutationChecks.cert_sound (i:=51) (by decide +kernel)
private theorem checked_052 : RegistryChunkData.chunkOK 52=true := RegistryPermutationChecks.cert_sound (i:=52) (by decide +kernel)
private theorem checked_053 : RegistryChunkData.chunkOK 53=true := RegistryPermutationChecks.cert_sound (i:=53) (by decide +kernel)
private theorem checked_054 : RegistryChunkData.chunkOK 54=true := RegistryPermutationChecks.cert_sound (i:=54) (by decide +kernel)
private theorem checked_055 : RegistryChunkData.chunkOK 55=true := RegistryPermutationChecks.cert_sound (i:=55) (by decide +kernel)
private theorem checked_056 : RegistryChunkData.chunkOK 56=true := RegistryPermutationChecks.cert_sound (i:=56) (by decide +kernel)
private theorem checked_057 : RegistryChunkData.chunkOK 57=true := RegistryPermutationChecks.cert_sound (i:=57) (by decide +kernel)
private theorem checked_058 : RegistryChunkData.chunkOK 58=true := RegistryPermutationChecks.cert_sound (i:=58) (by decide +kernel)
private theorem checked_059 : RegistryChunkData.chunkOK 59=true := RegistryPermutationChecks.cert_sound (i:=59) (by decide +kernel)
private theorem checked_060 : RegistryChunkData.chunkOK 60=true := RegistryPermutationChecks.cert_sound (i:=60) (by decide +kernel)
private theorem checked_061 : RegistryChunkData.chunkOK 61=true := RegistryPermutationChecks.cert_sound (i:=61) (by decide +kernel)
private theorem checked_062 : RegistryChunkData.chunkOK 62=true := RegistryPermutationChecks.cert_sound (i:=62) (by decide +kernel)
private theorem checked_063 : RegistryChunkData.chunkOK 63=true := RegistryPermutationChecks.cert_sound (i:=63) (by decide +kernel)
private theorem checked_064 : RegistryChunkData.chunkOK 64=true := RegistryPermutationChecks.cert_sound (i:=64) (by decide +kernel)
private theorem checked_065 : RegistryChunkData.chunkOK 65=true := RegistryPermutationChecks.cert_sound (i:=65) (by decide +kernel)
private theorem checked_066 : RegistryChunkData.chunkOK 66=true := RegistryPermutationChecks.cert_sound (i:=66) (by decide +kernel)
private theorem checked_067 : RegistryChunkData.chunkOK 67=true := RegistryPermutationChecks.cert_sound (i:=67) (by decide +kernel)
private theorem checked_068 : RegistryChunkData.chunkOK 68=true := RegistryPermutationChecks.cert_sound (i:=68) (by decide +kernel)
private theorem checked_069 : RegistryChunkData.chunkOK 69=true := RegistryPermutationChecks.cert_sound (i:=69) (by decide +kernel)
private theorem checked_070 : RegistryChunkData.chunkOK 70=true := RegistryPermutationChecks.cert_sound (i:=70) (by decide +kernel)
private theorem checked_071 : RegistryChunkData.chunkOK 71=true := RegistryPermutationChecks.cert_sound (i:=71) (by decide +kernel)
private theorem checked_072 : RegistryChunkData.chunkOK 72=true := RegistryPermutationChecks.cert_sound (i:=72) (by decide +kernel)
private theorem checked_073 : RegistryChunkData.chunkOK 73=true := RegistryPermutationChecks.cert_sound (i:=73) (by decide +kernel)
private theorem checked_074 : RegistryChunkData.chunkOK 74=true := RegistryPermutationChecks.cert_sound (i:=74) (by decide +kernel)
private theorem checked_075 : RegistryChunkData.chunkOK 75=true := RegistryPermutationChecks.cert_sound (i:=75) (by decide +kernel)
private theorem checked_076 : RegistryChunkData.chunkOK 76=true := RegistryPermutationChecks.cert_sound (i:=76) (by decide +kernel)
private theorem checked_077 : RegistryChunkData.chunkOK 77=true := RegistryPermutationChecks.cert_sound (i:=77) (by decide +kernel)
private theorem checked_078 : RegistryChunkData.chunkOK 78=true := RegistryPermutationChecks.cert_sound (i:=78) (by decide +kernel)
private theorem checked_079 : RegistryChunkData.chunkOK 79=true := RegistryPermutationChecks.cert_sound (i:=79) (by decide +kernel)
private theorem checked_080 : RegistryChunkData.chunkOK 80=true := RegistryPermutationChecks.cert_sound (i:=80) (by decide +kernel)
private theorem checked_081 : RegistryChunkData.chunkOK 81=true := RegistryPermutationChecks.cert_sound (i:=81) (by decide +kernel)
private theorem checked_082 : RegistryChunkData.chunkOK 82=true := RegistryPermutationChecks.cert_sound (i:=82) (by decide +kernel)
private theorem checked_083 : RegistryChunkData.chunkOK 83=true := RegistryPermutationChecks.cert_sound (i:=83) (by decide +kernel)
private theorem checked_084 : RegistryChunkData.chunkOK 84=true := RegistryPermutationChecks.cert_sound (i:=84) (by decide +kernel)
private theorem checked_085 : RegistryChunkData.chunkOK 85=true := RegistryPermutationChecks.cert_sound (i:=85) (by decide +kernel)
private theorem checked_086 : RegistryChunkData.chunkOK 86=true := RegistryPermutationChecks.cert_sound (i:=86) (by decide +kernel)
private theorem checked_087 : RegistryChunkData.chunkOK 87=true := RegistryPermutationChecks.cert_sound (i:=87) (by decide +kernel)
private theorem checked_088 : RegistryChunkData.chunkOK 88=true := RegistryPermutationChecks.cert_sound (i:=88) (by decide +kernel)
private theorem checked_089 : RegistryChunkData.chunkOK 89=true := RegistryPermutationChecks.cert_sound (i:=89) (by decide +kernel)
private theorem checked_090 : RegistryChunkData.chunkOK 90=true := RegistryPermutationChecks.cert_sound (i:=90) (by decide +kernel)
private theorem checked_091 : RegistryChunkData.chunkOK 91=true := RegistryPermutationChecks.cert_sound (i:=91) (by decide +kernel)
private theorem checked_092 : RegistryChunkData.chunkOK 92=true := RegistryPermutationChecks.cert_sound (i:=92) (by decide +kernel)
private theorem checked_093 : RegistryChunkData.chunkOK 93=true := RegistryPermutationChecks.cert_sound (i:=93) (by decide +kernel)
private theorem checked_094 : RegistryChunkData.chunkOK 94=true := RegistryPermutationChecks.cert_sound (i:=94) (by decide +kernel)
private theorem checked_095 : RegistryChunkData.chunkOK 95=true := RegistryPermutationChecks.cert_sound (i:=95) (by decide +kernel)
private theorem checked_096 : RegistryChunkData.chunkOK 96=true := RegistryPermutationChecks.cert_sound (i:=96) (by decide +kernel)
private theorem checked_097 : RegistryChunkData.chunkOK 97=true := RegistryPermutationChecks.cert_sound (i:=97) (by decide +kernel)
private theorem checked_098 : RegistryChunkData.chunkOK 98=true := RegistryPermutationChecks.cert_sound (i:=98) (by decide +kernel)
private theorem checked_099 : RegistryChunkData.chunkOK 99=true := RegistryPermutationChecks.cert_sound (i:=99) (by decide +kernel)

theorem range_050_100 (i : ℕ) (lo : 50 ≤ i) (hi : i < 100) : RegistryChunkData.chunkOK i=true := by
  interval_cases i
  · exact checked_050
  · exact checked_051
  · exact checked_052
  · exact checked_053
  · exact checked_054
  · exact checked_055
  · exact checked_056
  · exact checked_057
  · exact checked_058
  · exact checked_059
  · exact checked_060
  · exact checked_061
  · exact checked_062
  · exact checked_063
  · exact checked_064
  · exact checked_065
  · exact checked_066
  · exact checked_067
  · exact checked_068
  · exact checked_069
  · exact checked_070
  · exact checked_071
  · exact checked_072
  · exact checked_073
  · exact checked_074
  · exact checked_075
  · exact checked_076
  · exact checked_077
  · exact checked_078
  · exact checked_079
  · exact checked_080
  · exact checked_081
  · exact checked_082
  · exact checked_083
  · exact checked_084
  · exact checked_085
  · exact checked_086
  · exact checked_087
  · exact checked_088
  · exact checked_089
  · exact checked_090
  · exact checked_091
  · exact checked_092
  · exact checked_093
  · exact checked_094
  · exact checked_095
  · exact checked_096
  · exact checked_097
  · exact checked_098
  · exact checked_099

end CollatzConjecture.RegistryChunkCertificates
