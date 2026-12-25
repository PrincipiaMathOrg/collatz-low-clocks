import Collatz.Community.Ledger.RegistryFastChunkChecks
import Collatz.Community.Ledger.RegistryHistogramComposition

/-! Individually kernel-checked canonical registry chunks. Each computation proves the original check through the verified dyadic-witness implementation. -/
namespace CollatzConjecture.RegistryChunkCertificates
set_option cbv.warning false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_000 : RegistryChunkData.chunkOK 0=true := RegistryFastChunkChecks.sound (i:=0) (by decide_cbv)
private theorem checked_001 : RegistryChunkData.chunkOK 1=true := RegistryFastChunkChecks.sound (i:=1) (by decide_cbv)
private theorem checked_002 : RegistryChunkData.chunkOK 2=true := RegistryFastChunkChecks.sound (i:=2) (by decide_cbv)
private theorem checked_003 : RegistryChunkData.chunkOK 3=true := RegistryFastChunkChecks.sound (i:=3) (by decide_cbv)
private theorem checked_004 : RegistryChunkData.chunkOK 4=true := RegistryFastChunkChecks.sound (i:=4) (by decide_cbv)
private theorem checked_005 : RegistryChunkData.chunkOK 5=true := RegistryFastChunkChecks.sound (i:=5) (by decide_cbv)
private theorem checked_006 : RegistryChunkData.chunkOK 6=true := RegistryFastChunkChecks.sound (i:=6) (by decide_cbv)
private theorem checked_007 : RegistryChunkData.chunkOK 7=true := RegistryFastChunkChecks.sound (i:=7) (by decide_cbv)
private theorem checked_008 : RegistryChunkData.chunkOK 8=true := RegistryFastChunkChecks.sound (i:=8) (by decide_cbv)
private theorem checked_009 : RegistryChunkData.chunkOK 9=true := RegistryFastChunkChecks.sound (i:=9) (by decide_cbv)
private theorem checked_010 : RegistryChunkData.chunkOK 10=true := RegistryFastChunkChecks.sound (i:=10) (by decide_cbv)
private theorem checked_011 : RegistryChunkData.chunkOK 11=true := RegistryFastChunkChecks.sound (i:=11) (by decide_cbv)
private theorem checked_012 : RegistryChunkData.chunkOK 12=true := RegistryFastChunkChecks.sound (i:=12) (by decide_cbv)
private theorem checked_013 : RegistryChunkData.chunkOK 13=true := RegistryFastChunkChecks.sound (i:=13) (by decide_cbv)
private theorem checked_014 : RegistryChunkData.chunkOK 14=true := RegistryFastChunkChecks.sound (i:=14) (by decide_cbv)
private theorem checked_015 : RegistryChunkData.chunkOK 15=true := RegistryFastChunkChecks.sound (i:=15) (by decide_cbv)
private theorem checked_016 : RegistryChunkData.chunkOK 16=true := RegistryFastChunkChecks.sound (i:=16) (by decide_cbv)
private theorem checked_017 : RegistryChunkData.chunkOK 17=true := RegistryFastChunkChecks.sound (i:=17) (by decide_cbv)
private theorem checked_018 : RegistryChunkData.chunkOK 18=true := RegistryFastChunkChecks.sound (i:=18) (by decide_cbv)
private theorem checked_019 : RegistryChunkData.chunkOK 19=true := RegistryFastChunkChecks.sound (i:=19) (by decide_cbv)
private theorem checked_020 : RegistryChunkData.chunkOK 20=true := RegistryFastChunkChecks.sound (i:=20) (by decide_cbv)
private theorem checked_021 : RegistryChunkData.chunkOK 21=true := RegistryFastChunkChecks.sound (i:=21) (by decide_cbv)
private theorem checked_022 : RegistryChunkData.chunkOK 22=true := RegistryFastChunkChecks.sound (i:=22) (by decide_cbv)
private theorem checked_023 : RegistryChunkData.chunkOK 23=true := RegistryFastChunkChecks.sound (i:=23) (by decide_cbv)
private theorem checked_024 : RegistryChunkData.chunkOK 24=true := RegistryFastChunkChecks.sound (i:=24) (by decide_cbv)
private theorem checked_025 : RegistryChunkData.chunkOK 25=true := RegistryFastChunkChecks.sound (i:=25) (by decide_cbv)
private theorem checked_026 : RegistryChunkData.chunkOK 26=true := RegistryFastChunkChecks.sound (i:=26) (by decide_cbv)
private theorem checked_027 : RegistryChunkData.chunkOK 27=true := RegistryFastChunkChecks.sound (i:=27) (by decide_cbv)
private theorem checked_028 : RegistryChunkData.chunkOK 28=true := RegistryFastChunkChecks.sound (i:=28) (by decide_cbv)
private theorem checked_029 : RegistryChunkData.chunkOK 29=true := RegistryFastChunkChecks.sound (i:=29) (by decide_cbv)
private theorem checked_030 : RegistryChunkData.chunkOK 30=true := RegistryFastChunkChecks.sound (i:=30) (by decide_cbv)
private theorem checked_031 : RegistryChunkData.chunkOK 31=true := RegistryFastChunkChecks.sound (i:=31) (by decide_cbv)
private theorem checked_032 : RegistryChunkData.chunkOK 32=true := RegistryFastChunkChecks.sound (i:=32) (by decide_cbv)
private theorem checked_033 : RegistryChunkData.chunkOK 33=true := RegistryFastChunkChecks.sound (i:=33) (by decide_cbv)
private theorem checked_034 : RegistryChunkData.chunkOK 34=true := RegistryFastChunkChecks.sound (i:=34) (by decide_cbv)
private theorem checked_035 : RegistryChunkData.chunkOK 35=true := RegistryFastChunkChecks.sound (i:=35) (by decide_cbv)
private theorem checked_036 : RegistryChunkData.chunkOK 36=true := RegistryFastChunkChecks.sound (i:=36) (by decide_cbv)
private theorem checked_037 : RegistryChunkData.chunkOK 37=true := RegistryFastChunkChecks.sound (i:=37) (by decide_cbv)
private theorem checked_038 : RegistryChunkData.chunkOK 38=true := RegistryFastChunkChecks.sound (i:=38) (by decide_cbv)
private theorem checked_039 : RegistryChunkData.chunkOK 39=true := RegistryFastChunkChecks.sound (i:=39) (by decide_cbv)
private theorem checked_040 : RegistryChunkData.chunkOK 40=true := RegistryFastChunkChecks.sound (i:=40) (by decide_cbv)
private theorem checked_041 : RegistryChunkData.chunkOK 41=true := RegistryFastChunkChecks.sound (i:=41) (by decide_cbv)
private theorem checked_042 : RegistryChunkData.chunkOK 42=true := RegistryFastChunkChecks.sound (i:=42) (by decide_cbv)
private theorem checked_043 : RegistryChunkData.chunkOK 43=true := RegistryFastChunkChecks.sound (i:=43) (by decide_cbv)
private theorem checked_044 : RegistryChunkData.chunkOK 44=true := RegistryFastChunkChecks.sound (i:=44) (by decide_cbv)
private theorem checked_045 : RegistryChunkData.chunkOK 45=true := RegistryFastChunkChecks.sound (i:=45) (by decide_cbv)
private theorem checked_046 : RegistryChunkData.chunkOK 46=true := RegistryFastChunkChecks.sound (i:=46) (by decide_cbv)
private theorem checked_047 : RegistryChunkData.chunkOK 47=true := RegistryFastChunkChecks.sound (i:=47) (by decide_cbv)
private theorem checked_048 : RegistryChunkData.chunkOK 48=true := RegistryFastChunkChecks.sound (i:=48) (by decide_cbv)
private theorem checked_049 : RegistryChunkData.chunkOK 49=true := RegistryFastChunkChecks.sound (i:=49) (by decide_cbv)

theorem range_000_050 (i : ℕ) (lo : 0 ≤ i) (hi : i < 50) : RegistryChunkData.chunkOK i=true := by
  interval_cases i
  · exact checked_000
  · exact checked_001
  · exact checked_002
  · exact checked_003
  · exact checked_004
  · exact checked_005
  · exact checked_006
  · exact checked_007
  · exact checked_008
  · exact checked_009
  · exact checked_010
  · exact checked_011
  · exact checked_012
  · exact checked_013
  · exact checked_014
  · exact checked_015
  · exact checked_016
  · exact checked_017
  · exact checked_018
  · exact checked_019
  · exact checked_020
  · exact checked_021
  · exact checked_022
  · exact checked_023
  · exact checked_024
  · exact checked_025
  · exact checked_026
  · exact checked_027
  · exact checked_028
  · exact checked_029
  · exact checked_030
  · exact checked_031
  · exact checked_032
  · exact checked_033
  · exact checked_034
  · exact checked_035
  · exact checked_036
  · exact checked_037
  · exact checked_038
  · exact checked_039
  · exact checked_040
  · exact checked_041
  · exact checked_042
  · exact checked_043
  · exact checked_044
  · exact checked_045
  · exact checked_046
  · exact checked_047
  · exact checked_048
  · exact checked_049

end CollatzConjecture.RegistryChunkCertificates
