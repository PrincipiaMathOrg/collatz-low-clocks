import Collatz.Community.Ledger.Row314Shared54Grants26B00
import Collatz.Community.Ledger.Row314Shared54Grants26B01
import Collatz.Community.Ledger.Row314Shared54Grants26B02
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_2942_6561 : Span 2942 6561 := trits (r:=2942) (m:=6561) grant38 grant36 grant37

theorem part_5129_6561 : Span 5129 6561 := trits (r:=5129) (m:=6561) grant33 grant34 grant32

theorem part_755_2187 : Span 755 2187 := trits (r:=755) (m:=2187) grant35 part_2942_6561 part_5129_6561

theorem part_26_729 : Span 26 729 := trits (r:=26) (m:=729) grant31 part_755_2187 grant30

theorem part_998_6561 : Span 998 6561 := trits (r:=998) (m:=6561) grant40 grant41 grant39

theorem part_998_2187 : Span 998 2187 := trits (r:=998) (m:=2187) part_998_6561 grant42 grant43

theorem part_1727_2187 : Span 1727 2187 := trits (r:=1727) (m:=2187) grant45 grant46 grant44

theorem part_269_729 : Span 269 729 := trits (r:=269) (m:=729) grant47 part_998_2187 part_1727_2187

theorem part_68309_177147 : Span 68309 177147 := trits (r:=68309) (m:=177147) grant23 grant24 grant22

theorem part_9260_59049 : Span 9260 59049 := trits (r:=9260) (m:=59049) grant21 part_68309_177147 grant20

theorem part_9260_19683 : Span 9260 19683 := trits (r:=9260) (m:=19683) part_9260_59049 grant25 grant19

theorem part_2699_6561 : Span 2699 6561 := trits (r:=2699) (m:=6561) grant18 part_9260_19683 grant26

theorem part_512_2187 : Span 512 2187 := trits (r:=512) (m:=2187) grant17 part_2699_6561 grant5718

theorem part_1241_2187 : Span 1241 2187 := trits (r:=1241) (m:=2187) grant28 grant29 grant27

theorem part_512_729 : Span 512 729 := trits (r:=512) (m:=729) part_512_2187 part_1241_2187 grant16

theorem part_26_243 : Span 26 243 := trits (r:=26) (m:=243) part_26_729 part_269_729 part_512_729

theorem part_1646_2187 : Span 1646 2187 := trits (r:=1646) (m:=2187) grant50 grant49 grant5570

theorem part_188_729 : Span 188 729 := trits (r:=188) (m:=729) grant51 grant52 part_1646_2187

theorem part_431_2187 : Span 431 2187 := trits (r:=431) (m:=2187) grant55 grant56 grant57

theorem part_431_729 : Span 431 729 := trits (r:=431) (m:=729) part_431_2187 grant53 grant54

theorem part_188_243 : Span 188 243 := trits (r:=188) (m:=243) part_188_729 part_431_729 grant58

theorem part_26_81 : Span 26 81 := trits (r:=26) (m:=81) part_26_243 grant48 part_188_243

theorem part_53_6561 : Span 53 6561 := trits (r:=53) (m:=6561) grant84 grant82 grant83

theorem part_2240_6561 : Span 2240 6561 := trits (r:=2240) (m:=6561) grant85 grant86 grant87

theorem part_53_2187 : Span 53 2187 := trits (r:=53) (m:=2187) part_53_6561 part_2240_6561 grant5674

theorem part_9530_19683 : Span 9530 19683 := trits (r:=9530) (m:=19683) grant92 grant93 grant91

theorem part_2969_6561 : Span 2969 6561 := trits (r:=2969) (m:=6561) grant90 part_9530_19683 grant5781

theorem part_782_2187 : Span 782 2187 := trits (r:=782) (m:=2187) grant89 part_2969_6561 grant88

theorem part_53_729 : Span 53 729 := trits (r:=53) (m:=729) part_53_2187 part_782_2187 grant94

theorem part_296_2187 : Span 296 2187 := trits (r:=296) (m:=2187) grant65 grant66 grant64

theorem part_1754_2187 : Span 1754 2187 := trits (r:=1754) (m:=2187) grant62 grant63 grant61

theorem part_296_729 : Span 296 729 := trits (r:=296) (m:=729) part_296_2187 grant60 part_1754_2187

theorem part_1268_2187 : Span 1268 2187 := trits (r:=1268) (m:=2187) grant69 grant70 grant68

theorem part_1997_19683 : Span 1997 19683 := trits (r:=1997) (m:=19683) grant76 grant77 grant75

theorem part_8558_19683 : Span 8558 19683 := trits (r:=8558) (m:=19683) grant80 grant78 grant79

theorem part_1997_6561 : Span 1997 6561 := trits (r:=1997) (m:=6561) part_1997_19683 part_8558_19683 grant81

theorem part_6371_6561 : Span 6371 6561 := trits (r:=6371) (m:=6561) grant72 grant73 grant74

theorem part_1997_2187 : Span 1997 2187 := trits (r:=1997) (m:=2187) part_1997_6561 grant71 part_6371_6561

theorem part_539_729 : Span 539 729 := trits (r:=539) (m:=729) grant67 part_1268_2187 part_1997_2187

theorem part_53_243 : Span 53 243 := trits (r:=53) (m:=243) part_53_729 part_296_729 part_539_729

theorem part_1349_6561 : Span 1349 6561 := trits (r:=1349) (m:=6561) grant106 grant104 grant105

theorem part_1349_2187 : Span 1349 2187 := trits (r:=1349) (m:=2187) part_1349_6561 grant107 grant108

theorem part_4265_6561 : Span 4265 6561 := trits (r:=4265) (m:=6561) grant98 grant96 grant97

theorem part_6452_6561 : Span 6452 6561 := trits (r:=6452) (m:=6561) grant99 grant100 grant101

theorem part_2078_2187 : Span 2078 2187 := trits (r:=2078) (m:=2187) grant102 part_4265_6561 part_6452_6561

theorem part_620_729 : Span 620 729 := trits (r:=620) (m:=729) grant103 part_1349_2187 part_2078_2187

theorem part_134_243 : Span 134 243 := trits (r:=134) (m:=243) grant5455 grant95 part_620_729

theorem part_53_81 : Span 53 81 := trits (r:=53) (m:=81) part_53_243 part_134_243 grant59

theorem part_10124_19683 : Span 10124 19683 := trits (r:=10124) (m:=19683) grant7 grant8 grant6

theorem part_3563_6561 : Span 3563 6561 := trits (r:=3563) (m:=6561) grant10 part_10124_19683 grant9

theorem part_5750_6561 : Span 5750 6561 := trits (r:=5750) (m:=6561) grant11 grant12 grant13

theorem part_1376_2187 : Span 1376 2187 := trits (r:=1376) (m:=2187) grant5620 part_3563_6561 part_5750_6561

theorem part_2105_2187 : Span 2105 2187 := trits (r:=2105) (m:=2187) grant4 grant2 grant3

theorem part_647_729 : Span 647 729 := trits (r:=647) (m:=729) grant5 part_1376_2187 part_2105_2187

theorem part_161_243 : Span 161 243 := trits (r:=161) (m:=243) grant14 grant1 part_647_729

theorem part_80_81 : Span 80 81 := trits (r:=80) (m:=81) grant0 part_161_243 grant15

theorem part_26_27 : Span 26 27 := trits (r:=26) (m:=27) part_26_81 part_53_81 part_80_81

end CollatzConjecture.Row314Shared54Coupons
