import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace CollatzConjecture.OneFamilySparse2828PoleCoordinates

private theorem square (a k e m r s : ℕ) (hm : m=e+e) (h : Nat.ModEq k (a^e) r)
    (reduce : Nat.ModEq k (r*r) s) : Nat.ModEq k (a^m) s := by
  rw [hm,pow_add]
  exact (h.mul h).trans reduce

private theorem squareNext (a k e m r s : ℕ) (hm : m=e+e+1) (ha : Nat.ModEq k a 2) (h : Nat.ModEq k (a^e) r)
    (reduce : Nat.ModEq k (r*r*2) s) : Nat.ModEq k (a^m) s := by
  rw [hm,pow_succ, pow_add]
  exact ((h.mul h).mul ha).trans reduce

private theorem raw2828_seedGeneral (a : ℕ) (ha : Nat.ModEq 14348907 a 2) : Nat.ModEq 14348907 (a^929362) 7322362 := by
  have b1 : Nat.ModEq 14348907 (a^1) 2 := by simpa only [pow_one] using ha
  have b3 : Nat.ModEq 14348907 (a^3) 8 :=
    squareNext a 14348907 1 3 2 _ (by decide) ha b1 (by decide +kernel)
  have b7 : Nat.ModEq 14348907 (a^7) 128 :=
    squareNext a 14348907 3 7 8 _ (by decide) ha b3 (by decide +kernel)
  have b14 : Nat.ModEq 14348907 (a^14) 16384 :=
    square a 14348907 7 14 128 _ (by decide) b7 (by decide +kernel)
  have b28 : Nat.ModEq 14348907 (a^28) 10155130 :=
    square a 14348907 14 28 16384 _ (by decide) b14 (by decide +kernel)
  have b56 : Nat.ModEq 14348907 (a^56) 8888782 :=
    square a 14348907 28 56 10155130 _ (by decide) b28 (by decide +kernel)
  have b113 : Nat.ModEq 14348907 (a^113) 8369519 :=
    squareNext a 14348907 56 113 8888782 _ (by decide) ha b56 (by decide +kernel)
  have b226 : Nat.ModEq 14348907 (a^226) 9724993 :=
    square a 14348907 113 226 8369519 _ (by decide) b113 (by decide +kernel)
  have b453 : Nat.ModEq 14348907 (a^453) 12305906 :=
    squareNext a 14348907 226 453 9724993 _ (by decide) ha b226 (by decide +kernel)
  have b907 : Nat.ModEq 14348907 (a^907) 14291147 :=
    squareNext a 14348907 453 907 12305906 _ (by decide) ha b453 (by decide +kernel)
  have b1815 : Nat.ModEq 14348907 (a^1815) 193445 :=
    squareNext a 14348907 907 1815 14291147 _ (by decide) ha b907 (by decide +kernel)
  have b3630 : Nat.ModEq 14348907 (a^3630) 13367476 :=
    square a 14348907 1815 3630 193445 _ (by decide) b1815 (by decide +kernel)
  have b7260 : Nat.ModEq 14348907 (a^7260) 7727572 :=
    square a 14348907 3630 7260 13367476 _ (by decide) b3630 (by decide +kernel)
  have b14521 : Nat.ModEq 14348907 (a^14521) 6883337 :=
    squareNext a 14348907 7260 14521 7727572 _ (by decide) ha b7260 (by decide +kernel)
  have b29042 : Nat.ModEq 14348907 (a^29042) 7759057 :=
    square a 14348907 14521 29042 6883337 _ (by decide) b14521 (by decide +kernel)
  have b58085 : Nat.ModEq 14348907 (a^58085) 5145026 :=
    squareNext a 14348907 29042 58085 7759057 _ (by decide) ha b29042 (by decide +kernel)
  have b116170 : Nat.ModEq 14348907 (a^116170) 12788773 :=
    square a 14348907 58085 116170 5145026 _ (by decide) b58085 (by decide +kernel)
  have b232340 : Nat.ModEq 14348907 (a^232340) 13003546 :=
    square a 14348907 116170 232340 12788773 _ (by decide) b116170 (by decide +kernel)
  have b464681 : Nat.ModEq 14348907 (a^464681) 7135961 :=
    squareNext a 14348907 232340 464681 13003546 _ (by decide) ha b232340 (by decide +kernel)
  have b929362 : Nat.ModEq 14348907 (a^929362) 7322362 :=
    square a 14348907 464681 929362 7135961 _ (by decide) b464681 (by decide +kernel)
  exact b929362

private theorem raw2828_seed : Nat.ModEq 14348907 (2^929362) 7322362 :=
  raw2828_seedGeneral 2 (Nat.ModEq.refl 2)

private theorem raw2828_turnGeneral (a : ℕ) (ha : Nat.ModEq 14348907 a 2) : Nat.ModEq 14348907 (a^9565938) 1 := by
  have b1 : Nat.ModEq 14348907 (a^1) 2 := by simpa only [pow_one] using ha
  have b2 : Nat.ModEq 14348907 (a^2) 4 :=
    square a 14348907 1 2 2 _ (by decide) b1 (by decide +kernel)
  have b4 : Nat.ModEq 14348907 (a^4) 16 :=
    square a 14348907 2 4 4 _ (by decide) b2 (by decide +kernel)
  have b9 : Nat.ModEq 14348907 (a^9) 512 :=
    squareNext a 14348907 4 9 16 _ (by decide) ha b4 (by decide +kernel)
  have b18 : Nat.ModEq 14348907 (a^18) 262144 :=
    square a 14348907 9 18 512 _ (by decide) b9 (by decide +kernel)
  have b36 : Nat.ModEq 14348907 (a^36) 2561113 :=
    square a 14348907 18 36 262144 _ (by decide) b18 (by decide +kernel)
  have b72 : Nat.ModEq 14348907 (a^72) 12639673 :=
    square a 14348907 36 72 2561113 _ (by decide) b36 (by decide +kernel)
  have b145 : Nat.ModEq 14348907 (a^145) 709670 :=
    squareNext a 14348907 72 145 12639673 _ (by decide) ha b72 (by decide +kernel)
  have b291 : Nat.ModEq 14348907 (a^291) 12793121 :=
    squareNext a 14348907 145 291 709670 _ (by decide) ha b145 (by decide +kernel)
  have b583 : Nat.ModEq 14348907 (a^583) 6354281 :=
    squareNext a 14348907 291 583 12793121 _ (by decide) ha b291 (by decide +kernel)
  have b1167 : Nat.ModEq 14348907 (a^1167) 5164739 :=
    squareNext a 14348907 583 1167 6354281 _ (by decide) ha b583 (by decide +kernel)
  have b2335 : Nat.ModEq 14348907 (a^2335) 8186033 :=
    squareNext a 14348907 1167 2335 5164739 _ (by decide) ha b1167 (by decide +kernel)
  have b4670 : Nat.ModEq 14348907 (a^4670) 4369342 :=
    square a 14348907 2335 4670 8186033 _ (by decide) b2335 (by decide +kernel)
  have b9341 : Nat.ModEq 14348907 (a^9341) 987998 :=
    squareNext a 14348907 4670 9341 4369342 _ (by decide) ha b4670 (by decide +kernel)
  have b18683 : Nat.ModEq 14348907 (a^18683) 10856309 :=
    squareNext a 14348907 9341 18683 987998 _ (by decide) ha b9341 (by decide +kernel)
  have b37366 : Nat.ModEq 14348907 (a^37366) 5366392 :=
    square a 14348907 18683 37366 10856309 _ (by decide) b18683 (by decide +kernel)
  have b74733 : Nat.ModEq 14348907 (a^74733) 33119 :=
    squareNext a 14348907 37366 74733 5366392 _ (by decide) ha b37366 (by decide +kernel)
  have b149467 : Nat.ModEq 14348907 (a^149467) 12702458 :=
    squareNext a 14348907 74733 149467 33119 _ (by decide) ha b74733 (by decide +kernel)
  have b298935 : Nat.ModEq 14348907 (a^298935) 11947229 :=
    squareNext a 14348907 149467 298935 12702458 _ (by decide) ha b149467 (by decide +kernel)
  have b597871 : Nat.ModEq 14348907 (a^597871) 9321671 :=
    squareNext a 14348907 298935 597871 11947229 _ (by decide) ha b298935 (by decide +kernel)
  have b1195742 : Nat.ModEq 14348907 (a^1195742) 13177921 :=
    square a 14348907 597871 1195742 9321671 _ (by decide) b597871 (by decide +kernel)
  have b2391484 : Nat.ModEq 14348907 (a^2391484) 12310369 :=
    square a 14348907 1195742 2391484 13177921 _ (by decide) b1195742 (by decide +kernel)
  have b4782969 : Nat.ModEq 14348907 (a^4782969) 14348906 :=
    squareNext a 14348907 2391484 4782969 12310369 _ (by decide) ha b2391484 (by decide +kernel)
  have b9565938 : Nat.ModEq 14348907 (a^9565938) 1 :=
    square a 14348907 4782969 9565938 14348906 _ (by decide) b4782969 (by decide +kernel)
  exact b9565938

private theorem raw2828_turn : Nat.ModEq 14348907 (2^9565938) 1 :=
  raw2828_turnGeneral 2 (Nat.ModEq.refl 2)

def raw2828Exponent (j : ℕ) := 929391+9565938*j
def raw2828Index (j : ℕ) := (2^(929362+9565938*j))/14348907

theorem raw2828_coordinates (j : ℕ) :
    2^(raw2828Exponent j) = 15968411+14348907*(273969519+536870912*raw2828Index j) := by
  have loop := raw2828_turn.pow j
  rw [one_pow, ←pow_mul] at loop
  have congr := raw2828_seed.mul loop
  rw [mul_one, ←pow_add] at congr
  have rem : 2^(929362+9565938*j)%14348907 = 7322362 := congr
  have div := Nat.mod_add_div (2^(929362+9565938*j)) 14348907
  rw [rem] at div
  unfold raw2828Exponent raw2828Index
  rw [show 929391+9565938*j=29+(929362+9565938*j) by omega, pow_add]
  omega

#print axioms raw2828_coordinates

private theorem issuer12217_seedGeneral (a : ℕ) (ha : Nat.ModEq 94143178827 a 2) : Nat.ModEq 94143178827 (a^26795121700) 44517631876 := by
  have b1 : Nat.ModEq 94143178827 (a^1) 2 := by simpa only [pow_one] using ha
  have b3 : Nat.ModEq 94143178827 (a^3) 8 :=
    squareNext a 94143178827 1 3 2 _ (by decide) ha b1 (by decide +kernel)
  have b6 : Nat.ModEq 94143178827 (a^6) 64 :=
    square a 94143178827 3 6 8 _ (by decide) b3 (by decide +kernel)
  have b12 : Nat.ModEq 94143178827 (a^12) 4096 :=
    square a 94143178827 6 12 64 _ (by decide) b6 (by decide +kernel)
  have b24 : Nat.ModEq 94143178827 (a^24) 16777216 :=
    square a 94143178827 12 24 4096 _ (by decide) b12 (by decide +kernel)
  have b49 : Nat.ModEq 94143178827 (a^49) 67887214679 :=
    squareNext a 94143178827 24 49 16777216 _ (by decide) ha b24 (by decide +kernel)
  have b99 : Nat.ModEq 94143178827 (a^99) 11439206828 :=
    squareNext a 94143178827 49 99 67887214679 _ (by decide) ha b49 (by decide +kernel)
  have b199 : Nat.ModEq 94143178827 (a^199) 8402967245 :=
    squareNext a 94143178827 99 199 11439206828 _ (by decide) ha b99 (by decide +kernel)
  have b399 : Nat.ModEq 94143178827 (a^399) 70247559968 :=
    squareNext a 94143178827 199 399 8402967245 _ (by decide) ha b199 (by decide +kernel)
  have b798 : Nat.ModEq 94143178827 (a^798) 77770209763 :=
    square a 94143178827 399 798 70247559968 _ (by decide) b399 (by decide +kernel)
  have b1597 : Nat.ModEq 94143178827 (a^1597) 83972393804 :=
    squareNext a 94143178827 798 1597 77770209763 _ (by decide) ha b798 (by decide +kernel)
  have b3194 : Nat.ModEq 94143178827 (a^3194) 31229864941 :=
    square a 94143178827 1597 3194 83972393804 _ (by decide) b1597 (by decide +kernel)
  have b6388 : Nat.ModEq 94143178827 (a^6388) 43710977302 :=
    square a 94143178827 3194 6388 31229864941 _ (by decide) b3194 (by decide +kernel)
  have b12776 : Nat.ModEq 94143178827 (a^12776) 92248375684 :=
    square a 94143178827 6388 12776 43710977302 _ (by decide) b6388 (by decide +kernel)
  have b25553 : Nat.ModEq 94143178827 (a^25553) 76572796226 :=
    squareNext a 94143178827 12776 25553 92248375684 _ (by decide) ha b12776 (by decide +kernel)
  have b51107 : Nat.ModEq 94143178827 (a^51107) 37633783658 :=
    squareNext a 94143178827 25553 51107 76572796226 _ (by decide) ha b25553 (by decide +kernel)
  have b102215 : Nat.ModEq 94143178827 (a^102215) 17344394132 :=
    squareNext a 94143178827 51107 102215 37633783658 _ (by decide) ha b51107 (by decide +kernel)
  have b204430 : Nat.ModEq 94143178827 (a^204430) 32756733790 :=
    square a 94143178827 102215 204430 17344394132 _ (by decide) b102215 (by decide +kernel)
  have b408861 : Nat.ModEq 94143178827 (a^408861) 25983963917 :=
    squareNext a 94143178827 204430 408861 32756733790 _ (by decide) ha b204430 (by decide +kernel)
  have b817722 : Nat.ModEq 94143178827 (a^817722) 91947167578 :=
    square a 94143178827 408861 817722 25983963917 _ (by decide) b408861 (by decide +kernel)
  have b1635444 : Nat.ModEq 94143178827 (a^1635444) 87243588055 :=
    square a 94143178827 817722 1635444 91947167578 _ (by decide) b817722 (by decide +kernel)
  have b3270888 : Nat.ModEq 94143178827 (a^3270888) 3703972132 :=
    square a 94143178827 1635444 3270888 87243588055 _ (by decide) b1635444 (by decide +kernel)
  have b6541777 : Nat.ModEq 94143178827 (a^6541777) 61295278799 :=
    squareNext a 94143178827 3270888 6541777 3703972132 _ (by decide) ha b3270888 (by decide +kernel)
  have b13083555 : Nat.ModEq 94143178827 (a^13083555) 74398983497 :=
    squareNext a 94143178827 6541777 13083555 61295278799 _ (by decide) ha b6541777 (by decide +kernel)
  have b26167111 : Nat.ModEq 94143178827 (a^26167111) 89915038652 :=
    squareNext a 94143178827 13083555 26167111 74398983497 _ (by decide) ha b13083555 (by decide +kernel)
  have b52334222 : Nat.ModEq 94143178827 (a^52334222) 83750200555 :=
    square a 94143178827 26167111 52334222 89915038652 _ (by decide) b26167111 (by decide +kernel)
  have b104668444 : Nat.ModEq 94143178827 (a^104668444) 90134106505 :=
    square a 94143178827 52334222 104668444 83750200555 _ (by decide) b52334222 (by decide +kernel)
  have b209336888 : Nat.ModEq 94143178827 (a^209336888) 24416287168 :=
    square a 94143178827 104668444 209336888 90134106505 _ (by decide) b104668444 (by decide +kernel)
  have b418673776 : Nat.ModEq 94143178827 (a^418673776) 91390594156 :=
    square a 94143178827 209336888 418673776 24416287168 _ (by decide) b209336888 (by decide +kernel)
  have b837347553 : Nat.ModEq 94143178827 (a^837347553) 46798112987 :=
    squareNext a 94143178827 418673776 837347553 91390594156 _ (by decide) ha b418673776 (by decide +kernel)
  have b1674695106 : Nat.ModEq 94143178827 (a^1674695106) 61120080442 :=
    square a 94143178827 837347553 1674695106 46798112987 _ (by decide) b837347553 (by decide +kernel)
  have b3349390212 : Nat.ModEq 94143178827 (a^3349390212) 40987060183 :=
    square a 94143178827 1674695106 3349390212 61120080442 _ (by decide) b1674695106 (by decide +kernel)
  have b6698780425 : Nat.ModEq 94143178827 (a^6698780425) 51509290583 :=
    squareNext a 94143178827 3349390212 6698780425 40987060183 _ (by decide) ha b3349390212 (by decide +kernel)
  have b13397560850 : Nat.ModEq 94143178827 (a^13397560850) 47329908232 :=
    square a 94143178827 6698780425 13397560850 51509290583 _ (by decide) b6698780425 (by decide +kernel)
  have b26795121700 : Nat.ModEq 94143178827 (a^26795121700) 44517631876 :=
    square a 94143178827 13397560850 26795121700 47329908232 _ (by decide) b13397560850 (by decide +kernel)
  exact b26795121700

private theorem issuer12217_seed : Nat.ModEq 94143178827 (2^26795121700) 44517631876 :=
  issuer12217_seedGeneral 2 (Nat.ModEq.refl 2)

private theorem issuer12217_turnGeneral (a : ℕ) (ha : Nat.ModEq 94143178827 a 2) : Nat.ModEq 94143178827 (a^62762119218) 1 := by
  have b1 : Nat.ModEq 94143178827 (a^1) 2 := by simpa only [pow_one] using ha
  have b3 : Nat.ModEq 94143178827 (a^3) 8 :=
    squareNext a 94143178827 1 3 2 _ (by decide) ha b1 (by decide +kernel)
  have b7 : Nat.ModEq 94143178827 (a^7) 128 :=
    squareNext a 94143178827 3 7 8 _ (by decide) ha b3 (by decide +kernel)
  have b14 : Nat.ModEq 94143178827 (a^14) 16384 :=
    square a 94143178827 7 14 128 _ (by decide) b7 (by decide +kernel)
  have b29 : Nat.ModEq 94143178827 (a^29) 536870912 :=
    squareNext a 94143178827 14 29 16384 _ (by decide) ha b14 (by decide +kernel)
  have b58 : Nat.ModEq 94143178827 (a^58) 19420928485 :=
    square a 94143178827 29 58 536870912 _ (by decide) b29 (by decide +kernel)
  have b116 : Nat.ModEq 94143178827 (a^116) 35451360814 :=
    square a 94143178827 58 116 19420928485 _ (by decide) b58 (by decide +kernel)
  have b233 : Nat.ModEq 94143178827 (a^233) 2894923409 :=
    squareNext a 94143178827 116 233 35451360814 _ (by decide) ha b116 (by decide +kernel)
  have b467 : Nat.ModEq 94143178827 (a^467) 24181379942 :=
    squareNext a 94143178827 233 467 2894923409 _ (by decide) ha b233 (by decide +kernel)
  have b935 : Nat.ModEq 94143178827 (a^935) 93821814419 :=
    squareNext a 94143178827 467 935 24181379942 _ (by decide) ha b467 (by decide +kernel)
  have b1870 : Nat.ModEq 94143178827 (a^1870) 15555971464 :=
    square a 94143178827 935 1870 93821814419 _ (by decide) b935 (by decide +kernel)
  have b3740 : Nat.ModEq 94143178827 (a^3740) 9190244308 :=
    square a 94143178827 1870 3740 15555971464 _ (by decide) b1870 (by decide +kernel)
  have b7481 : Nat.ModEq 94143178827 (a^7481) 80053172609 :=
    squareNext a 94143178827 3740 7481 9190244308 _ (by decide) ha b3740 (by decide +kernel)
  have b14963 : Nat.ModEq 94143178827 (a^14963) 80681548127 :=
    squareNext a 94143178827 7481 14963 80053172609 _ (by decide) ha b7481 (by decide +kernel)
  have b29927 : Nat.ModEq 94143178827 (a^29927) 81133380131 :=
    squareNext a 94143178827 14963 29927 80681548127 _ (by decide) ha b14963 (by decide +kernel)
  have b59854 : Nat.ModEq 94143178827 (a^59854) 37722898843 :=
    square a 94143178827 29927 59854 81133380131 _ (by decide) b29927 (by decide +kernel)
  have b119709 : Nat.ModEq 94143178827 (a^119709) 84842967131 :=
    squareNext a 94143178827 59854 119709 37722898843 _ (by decide) ha b59854 (by decide +kernel)
  have b239418 : Nat.ModEq 94143178827 (a^239418) 25335060985 :=
    square a 94143178827 119709 239418 84842967131 _ (by decide) b119709 (by decide +kernel)
  have b478836 : Nat.ModEq 94143178827 (a^478836) 16446269269 :=
    square a 94143178827 239418 478836 25335060985 _ (by decide) b239418 (by decide +kernel)
  have b957673 : Nat.ModEq 94143178827 (a^957673) 8805374192 :=
    squareNext a 94143178827 478836 957673 16446269269 _ (by decide) ha b478836 (by decide +kernel)
  have b1915347 : Nat.ModEq 94143178827 (a^1915347) 13970497499 :=
    squareNext a 94143178827 957673 1915347 8805374192 _ (by decide) ha b957673 (by decide +kernel)
  have b3830695 : Nat.ModEq 94143178827 (a^3830695) 37252368659 :=
    squareNext a 94143178827 1915347 3830695 13970497499 _ (by decide) ha b1915347 (by decide +kernel)
  have b7661391 : Nat.ModEq 94143178827 (a^7661391) 53048349674 :=
    squareNext a 94143178827 3830695 7661391 37252368659 _ (by decide) ha b3830695 (by decide +kernel)
  have b15322783 : Nat.ModEq 94143178827 (a^15322783) 64561232828 :=
    squareNext a 94143178827 7661391 15322783 53048349674 _ (by decide) ha b7661391 (by decide +kernel)
  have b30645566 : Nat.ModEq 94143178827 (a^30645566) 63948315739 :=
    square a 94143178827 15322783 30645566 64561232828 _ (by decide) b15322783 (by decide +kernel)
  have b61291132 : Nat.ModEq 94143178827 (a^61291132) 55785618763 :=
    square a 94143178827 30645566 61291132 63948315739 _ (by decide) b30645566 (by decide +kernel)
  have b122582264 : Nat.ModEq 94143178827 (a^122582264) 55454314360 :=
    square a 94143178827 61291132 122582264 55785618763 _ (by decide) b61291132 (by decide +kernel)
  have b245164528 : Nat.ModEq 94143178827 (a^245164528) 62953447966 :=
    square a 94143178827 122582264 245164528 55454314360 _ (by decide) b122582264 (by decide +kernel)
  have b490329056 : Nat.ModEq 94143178827 (a^490329056) 87537216433 :=
    square a 94143178827 245164528 490329056 62953447966 _ (by decide) b245164528 (by decide +kernel)
  have b980658112 : Nat.ModEq 94143178827 (a^980658112) 72664511497 :=
    square a 94143178827 490329056 980658112 87537216433 _ (by decide) b490329056 (by decide +kernel)
  have b1961316225 : Nat.ModEq 94143178827 (a^1961316225) 91672765145 :=
    squareNext a 94143178827 980658112 1961316225 72664511497 _ (by decide) ha b980658112 (by decide +kernel)
  have b3922632451 : Nat.ModEq 94143178827 (a^3922632451) 42309899507 :=
    squareNext a 94143178827 1961316225 3922632451 91672765145 _ (by decide) ha b1961316225 (by decide +kernel)
  have b7845264902 : Nat.ModEq 94143178827 (a^7845264902) 3944778439 :=
    square a 94143178827 3922632451 7845264902 42309899507 _ (by decide) b3922632451 (by decide +kernel)
  have b15690529804 : Nat.ModEq 94143178827 (a^15690529804) 32856958492 :=
    square a 94143178827 7845264902 15690529804 3944778439 _ (by decide) b7845264902 (by decide +kernel)
  have b31381059609 : Nat.ModEq 94143178827 (a^31381059609) 94143178826 :=
    squareNext a 94143178827 15690529804 31381059609 32856958492 _ (by decide) ha b15690529804 (by decide +kernel)
  have b62762119218 : Nat.ModEq 94143178827 (a^62762119218) 1 :=
    square a 94143178827 31381059609 62762119218 94143178826 _ (by decide) b31381059609 (by decide +kernel)
  exact b62762119218

private theorem issuer12217_turn : Nat.ModEq 94143178827 (2^62762119218) 1 :=
  issuer12217_turnGeneral 2 (Nat.ModEq.refl 2)

def issuer12217Exponent (j : ℕ) := 26795121729+62762119218*j
def issuer12217Index (j : ℕ) := (2^(26795121700+62762119218*j))/94143178827

theorem issuer12217_coordinates (j : ℕ) :
    2^(issuer12217Exponent j) = 85506756317+94143178827*(253870985+536870912*issuer12217Index j) := by
  have loop := issuer12217_turn.pow j
  rw [one_pow, ←pow_mul] at loop
  have congr := issuer12217_seed.mul loop
  rw [mul_one, ←pow_add] at congr
  have rem : 2^(26795121700+62762119218*j)%94143178827 = 44517631876 := congr
  have div := Nat.mod_add_div (2^(26795121700+62762119218*j)) 94143178827
  rw [rem] at div
  unfold issuer12217Exponent issuer12217Index
  rw [show 26795121729+62762119218*j=29+(26795121700+62762119218*j) by omega, pow_add]
  omega

#print axioms issuer12217_coordinates
end CollatzConjecture.OneFamilySparse2828PoleCoordinates
