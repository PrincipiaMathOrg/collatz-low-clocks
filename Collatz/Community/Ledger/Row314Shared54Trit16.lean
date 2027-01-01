import Collatz.Community.Ledger.Row314Shared54Grants16B00
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_1069_2187 : Span 1069 2187 := trits (r:=1069) (m:=2187) grant4270 grant4268 grant4269

theorem part_1798_6561 : Span 1798 6561 := trits (r:=1798) (m:=6561) grant4273 grant4271 grant4272

theorem part_3985_6561 : Span 3985 6561 := trits (r:=3985) (m:=6561) grant4274 grant5998 grant4275

theorem part_1798_2187 : Span 1798 2187 := trits (r:=1798) (m:=2187) part_1798_6561 part_3985_6561 grant4276

theorem part_340_729 : Span 340 729 := trits (r:=340) (m:=729) grant4267 part_1069_2187 part_1798_2187

theorem part_583_2187 : Span 583 2187 := trits (r:=583) (m:=2187) grant4265 grant4263 grant4264

theorem part_583_729 : Span 583 729 := trits (r:=583) (m:=729) part_583_2187 grant4261 grant4262

theorem part_97_243 : Span 97 243 := trits (r:=97) (m:=243) grant4266 part_340_729 part_583_729

theorem part_16_81 : Span 16 81 := trits (r:=16) (m:=81) grant4278 part_97_243 grant4277

theorem part_70_81 : Span 70 81 := trits (r:=70) (m:=81) grant4281 grant4282 grant4280

theorem part_16_27 : Span 16 27 := trits (r:=16) (m:=27) part_16_81 grant4279 part_70_81

end CollatzConjecture.Row314Shared54Coupons
