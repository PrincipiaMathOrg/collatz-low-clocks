import Collatz.Community.Ledger.Row314Common34S134B0

namespace CollatzConjecture.Row314Common34Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem part2321_6561 : Span 2321 6561 := trits (r:=2321) (m:=6561) grant50192 grant50191 grant50193

theorem part134_2187 : Span 134 2187 := trits (r:=134) (m:=2187) grant50194 part2321_6561 grant50195

theorem part1592_6561 : Span 1592 6561 := trits (r:=1592) (m:=6561) grant50210 grant50209 grant50211

theorem part3779_19683 : Span 3779 19683 := trits (r:=3779) (m:=19683) grant50196 grant50198 grant50197

theorem part69389_531441 : Span 69389 531441 := trits (r:=69389) (m:=531441) grant50207 grant50206 grant50205

theorem part69389_177147 : Span 69389 177147 := trits (r:=69389) (m:=177147) part69389_531441 grant50204 grant50203

theorem part10340_59049 : Span 10340 59049 := trits (r:=10340) (m:=59049) grant50201 part69389_177147 grant50202

theorem part10340_19683 : Span 10340 19683 := trits (r:=10340) (m:=19683) part10340_59049 grant50200 grant50208

theorem part3779_6561 : Span 3779 6561 := trits (r:=3779) (m:=6561) part3779_19683 part10340_19683 grant50199

theorem part5966_6561 : Span 5966 6561 := trits (r:=5966) (m:=6561) grant50213 grant50212 grant50214

theorem part1592_2187 : Span 1592 2187 := trits (r:=1592) (m:=2187) part1592_6561 part3779_6561 part5966_6561

theorem part134_729 : Span 134 729 := trits (r:=134) (m:=729) part134_2187 grant50190 part1592_2187
end CollatzConjecture.Row314Common34Coupons
