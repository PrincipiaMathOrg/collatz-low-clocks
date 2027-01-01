import Collatz.Community.Ledger.RegistryUntiedSignatureKernel

namespace CollatzConjecture.RegistryUntiedSignatureCertificate
open RegistryUntiedSignatureKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private theorem row_000 : test 0=true := by decide +kernel
private theorem row_001 : test 1=true := by decide +kernel
private theorem row_002 : test 2=true := by decide +kernel
private theorem row_003 : test 3=true := by decide +kernel
private theorem row_004 : test 4=true := by decide +kernel
private theorem row_005 : test 5=true := by decide +kernel
private theorem row_006 : test 6=true := by decide +kernel
private theorem row_007 : test 7=true := by decide +kernel
private theorem row_008 : test 8=true := by decide +kernel
private theorem row_009 : test 9=true := by decide +kernel
private theorem row_010 : test 10=true := by decide +kernel
private theorem row_011 : test 11=true := by decide +kernel
private theorem row_012 : test 12=true := by decide +kernel
private theorem row_013 : test 13=true := by decide +kernel
private theorem row_014 : test 14=true := by decide +kernel
private theorem row_015 : test 15=true := by decide +kernel
private theorem row_016 : test 16=true := by decide +kernel
private theorem row_017 : test 17=true := by decide +kernel
private theorem row_018 : test 18=true := by decide +kernel
private theorem row_019 : test 19=true := by decide +kernel
private theorem row_020 : test 20=true := by decide +kernel
private theorem row_021 : test 21=true := by decide +kernel
private theorem row_022 : test 22=true := by decide +kernel
private theorem row_023 : test 23=true := by decide +kernel
private theorem row_024 : test 24=true := by decide +kernel
private theorem row_025 : test 25=true := by decide +kernel
private theorem row_026 : test 26=true := by decide +kernel
private theorem row_027 : test 27=true := by decide +kernel
private theorem row_028 : test 28=true := by decide +kernel
private theorem row_029 : test 29=true := by decide +kernel
private theorem row_030 : test 30=true := by decide +kernel
private theorem row_031 : test 31=true := by decide +kernel
private theorem row_032 : test 32=true := by decide +kernel
private theorem row_033 : test 33=true := by decide +kernel
private theorem row_034 : test 34=true := by decide +kernel
private theorem row_035 : test 35=true := by decide +kernel
private theorem row_036 : test 36=true := by decide +kernel
private theorem row_037 : test 37=true := by decide +kernel
private theorem row_038 : test 38=true := by decide +kernel
private theorem row_039 : test 39=true := by decide +kernel
private theorem row_040 : test 40=true := by decide +kernel
private theorem row_041 : test 41=true := by decide +kernel
private theorem row_042 : test 42=true := by decide +kernel
private theorem row_043 : test 43=true := by decide +kernel
private theorem row_044 : test 44=true := by decide +kernel
private theorem row_045 : test 45=true := by decide +kernel
private theorem row_046 : test 46=true := by decide +kernel
private theorem row_047 : test 47=true := by decide +kernel
private theorem row_048 : test 48=true := by decide +kernel
private theorem row_049 : test 49=true := by decide +kernel

theorem range_000 (i : ℕ) (lo : 0 ≤ i) (hi : i < 50) : test i=true := by
  interval_cases i
  · exact row_000
  · exact row_001
  · exact row_002
  · exact row_003
  · exact row_004
  · exact row_005
  · exact row_006
  · exact row_007
  · exact row_008
  · exact row_009
  · exact row_010
  · exact row_011
  · exact row_012
  · exact row_013
  · exact row_014
  · exact row_015
  · exact row_016
  · exact row_017
  · exact row_018
  · exact row_019
  · exact row_020
  · exact row_021
  · exact row_022
  · exact row_023
  · exact row_024
  · exact row_025
  · exact row_026
  · exact row_027
  · exact row_028
  · exact row_029
  · exact row_030
  · exact row_031
  · exact row_032
  · exact row_033
  · exact row_034
  · exact row_035
  · exact row_036
  · exact row_037
  · exact row_038
  · exact row_039
  · exact row_040
  · exact row_041
  · exact row_042
  · exact row_043
  · exact row_044
  · exact row_045
  · exact row_046
  · exact row_047
  · exact row_048
  · exact row_049

end CollatzConjecture.RegistryUntiedSignatureCertificate
