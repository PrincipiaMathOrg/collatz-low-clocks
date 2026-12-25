import Collatz.Community.Ledger.HeightOneInverseWordPrefix

namespace CollatzConjecture.HeightOneInverseWordPrefix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lower_minus_prefix :
    cover true 6561 5300 21 31 (2*(107049618/3)-1) 17 [false] = true := by decide +kernel

theorem lower_direct_prefix :
    cover false 2187 2800 22 31 (2*107049618-1) 18 [false] = true := by decide +kernel

theorem lower_plus_prefix :
    cover false 729 2800 23 31 (2*(107049618*3)-1) 19 [false] = true := by decide +kernel

theorem upper_minus_prefix :
    cover false 3 500 28 32 (234117510858/3) 24 [] = true := by decide +kernel

theorem upper_direct_prefix :
    cover false 1 500 29 32 234117510858 25 [] = true := by decide +kernel

theorem upper_plus_prefix :
    cover false (1/3) 500 30 32 (234117510858*3) 26 [] = true := by decide +kernel

#print axioms lower_minus_prefix
#print axioms lower_direct_prefix
#print axioms lower_plus_prefix
#print axioms upper_minus_prefix
#print axioms upper_direct_prefix
#print axioms upper_plus_prefix

end CollatzConjecture.HeightOneInverseWordPrefix
