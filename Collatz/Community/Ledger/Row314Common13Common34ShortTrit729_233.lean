import Collatz.Community.Ledger.Row314Common13Common34ShortS233B0
import Collatz.Community.Ledger.Row314Common13Common34ShortS233B1

namespace CollatzConjecture.Row314Common13Common34Short
open Row314Common34Coupons

open Row314DirectAffineCoupons
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem part13355_19683 : Span 13355 19683 := trits (r:=13355) (m:=19683) grant52487 grant52486 grant52485

theorem part233_6561 : Span 233 6561 := trits (r:=233) (m:=6561) grant52489 grant52488 part13355_19683

theorem part233_2187 : Span 233 2187 := trits (r:=233) (m:=2187) part233_6561 grant52484 grant52490

theorem part3149_19683 : Span 3149 19683 := trits (r:=3149) (m:=19683) grant52479 grant52481 grant52480

theorem part3149_6561 : Span 3149 6561 := trits (r:=3149) (m:=6561) part3149_19683 grant52483 grant52482

theorem part962_2187 : Span 962 2187 := trits (r:=962) (m:=2187) grant52477 part3149_6561 grant52478

theorem part67301_177147 : Span 67301 177147 := trits (r:=67301) (m:=177147) grant52505 grant52507 grant52506

theorem part8252_59049 : Span 8252 59049 := trits (r:=8252) (m:=59049) grant52503 part67301_177147 grant52504

theorem part27935_59049 : Span 27935 59049 := trits (r:=27935) (m:=59049) grant52502 grant52501 grant52500

theorem part106667_177147 : Span 106667 177147 := trits (r:=106667) (m:=177147) grant52520 grant52519 grant52518

theorem part165716_531441 : Span 165716 531441 := trits (r:=165716) (m:=531441) grant52513 grant52512 grant52514

theorem part342863_531441 : Span 342863 531441 := trits (r:=342863) (m:=531441) grant52509 grant52511 grant52510

theorem part520010_531441 : Span 520010 531441 := trits (r:=520010) (m:=531441) grant52516 grant52515 grant52517

theorem part165716_177147 : Span 165716 177147 := trits (r:=165716) (m:=177147) part165716_531441 part342863_531441 part520010_531441

theorem part47618_59049 : Span 47618 59049 := trits (r:=47618) (m:=59049) grant52508 part106667_177147 part165716_177147

theorem part8252_19683 : Span 8252 19683 := trits (r:=8252) (m:=19683) part8252_59049 part27935_59049 part47618_59049

theorem part1691_6561 : Span 1691 6561 := trits (r:=1691) (m:=6561) grant52521 part8252_19683 grant52522

theorem part174464_177147 : Span 174464 177147 := trits (r:=174464) (m:=177147) grant52494 grant52493 grant52492

theorem part56366_59049 : Span 56366 59049 := trits (r:=56366) (m:=59049) grant52496 grant52495 part174464_177147

theorem part17000_19683 : Span 17000 19683 := trits (r:=17000) (m:=19683) grant52498 grant52497 part56366_59049

theorem part3878_6561 : Span 3878 6561 := trits (r:=3878) (m:=6561) grant52491 grant52499 part17000_19683

theorem part25748_59049 : Span 25748 59049 := trits (r:=25748) (m:=59049) grant52534 grant52536 grant52535

theorem part45431_59049 : Span 45431 59049 := trits (r:=45431) (m:=59049) grant52539 grant52538 grant52540

theorem part6065_19683 : Span 6065 19683 := trits (r:=6065) (m:=19683) grant52537 part25748_59049 part45431_59049

theorem part91358_177147 : Span 91358 177147 := trits (r:=91358) (m:=177147) grant52530 grant52532 grant52531

theorem part150407_177147 : Span 150407 177147 := trits (r:=150407) (m:=177147) grant52529 grant52528 grant52527

theorem part32309_59049 : Span 32309 59049 := trits (r:=32309) (m:=59049) grant52533 part91358_177147 part150407_177147

theorem part51992_59049 : Span 51992 59049 := trits (r:=51992) (m:=59049) grant52525 grant52524 grant52526

theorem part12626_19683 : Span 12626 19683 := trits (r:=12626) (m:=19683) grant52523 part32309_59049 part51992_59049

theorem part6065_6561 : Span 6065 6561 := trits (r:=6065) (m:=6561) part6065_19683 part12626_19683 grant52541

theorem part1691_2187 : Span 1691 2187 := trits (r:=1691) (m:=2187) part1691_6561 part3878_6561 part6065_6561

theorem part233_729 : Span 233 729 := trits (r:=233) (m:=729) part233_2187 part962_2187 part1691_2187
end CollatzConjecture.Row314Common13Common34Short
