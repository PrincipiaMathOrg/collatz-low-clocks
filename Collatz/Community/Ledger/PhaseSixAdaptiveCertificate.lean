import Collatz.Community.Ledger.PhaseSixDirectReplay

namespace CollatzConjecture.PhaseSixAdaptiveCertificate

open PhaseSixDirectReplay (replay)

inductive PrefixTree where
  | leaf (directClock representative : ℕ)
  | split (low high : PrefixTree)

/-- The running ratio is evaluated modulo 2^17. A leaf uses only its
required lower bits and checks both actual affine pairs. -/
def verifyLeaf (r width ratio directClock w : ℕ) : Bool :=
  let z := (3*w*ratio) % 2^width
  let v := 2^r*(z+2^width)
  decide (5 ≤ width ∧ width ≤ 17 ∧ directClock ≤ 23 ∧
    w < 2^(max width directClock) ∧ w%2=1) &&
    decide (replay directClock (243*w-1) 243 = replay directClock (w-1) 1) &&
    decide (replay (r+width+4) (16*v-17) 1 = replay (r+width) (27*v-17) 27)

def verify (r width ratio stride : ℕ) : PrefixTree → Bool
  | .leaf k w => verifyLeaf r width ratio k w
  | .split low high =>
    let next := (stride*stride) % 2^17
    verify r (width+1) ratio next low &&
      verify r (width+1) ((ratio*stride)%2^17) next high

def row0 : PrefixTree :=
  (.split
    (.split
      (.split
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.leaf 20 54383)
                    (.leaf 23 7137935))
                  (.leaf 23 1031533))
                (.split
                  (.leaf 23 7137935)
                  (.split
                    (.split
                      (.leaf 22 2329407)
                      (.split
                        (.leaf 20 1043263)
                        (.leaf 22 2059071)))
                    (.split
                      (.leaf 20 700415)
                      (.leaf 20 1043263)))))
              (.split
                (.leaf 23 7137935)
                (.split
                  (.leaf 21 598381)
                  (.leaf 23 2871661))))
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 19 263023)
                      (.leaf 21 344943))
                    (.split
                      (.leaf 20 435055)
                      (.leaf 22 635391)))
                  (.split
                    (.split
                      (.leaf 20 924991)
                      (.leaf 21 1662271))
                    (.split
                      (.leaf 22 2014527)
                      (.split
                        (.leaf 22 2336083)
                        (.leaf 20 924991)))))
                (.split
                  (.split
                    (.split
                      (.leaf 22 1010543)
                      (.leaf 21 1616751))
                    (.split
                      (.leaf 21 415039)
                      (.leaf 22 3409519)))
                  (.split
                    (.leaf 23 1939783)
                    (.leaf 22 3409519))))
              (.leaf 23 7137935)))
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.leaf 23 2602895)
                    (.split
                      (.split
                        (.leaf 23 2086143)
                        (.leaf 22 4084991))
                      (.split
                        (.leaf 22 2317395)
                        (.split
                          (.leaf 20 743507)
                          (.leaf 21 650751)))))
                  (.split
                    (.leaf 23 3835407)
                    (.split
                      (.leaf 21 525567)
                      (.leaf 20 967935))))
                (.split
                  (.leaf 23 2602895)
                  (.split
                    (.leaf 23 847375)
                    (.split
                      (.leaf 21 1050991)
                      (.leaf 20 765183)))))
              (.split
                (.leaf 23 2602895)
                (.split
                  (.leaf 23 3442797)
                  (.split
                    (.leaf 22 3154447)
                    (.leaf 22 1469807)))))
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 22 1839215)
                      (.leaf 21 1593087))
                    (.split
                      (.leaf 22 1010543)
                      (.leaf 21 1616751)))
                  (.split
                    (.split
                      (.split
                        (.leaf 21 1605375)
                        (.leaf 22 2227967))
                      (.leaf 22 2258037))
                    (.leaf 21 1616751)))
                (.split
                  (.split
                    (.leaf 20 435055)
                    (.leaf 19 263023))
                  (.split
                    (.split
                      (.leaf 19 263023)
                      (.leaf 21 344943))
                    (.leaf 23 5985135))))
              (.leaf 23 2602895))))
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.leaf 19 478539)
                        (.leaf 22 2870603))
                      (.split
                        (.leaf 22 2002251)
                        (.leaf 21 1243615)))
                    (.split
                      (.split
                        (.split
                          (.leaf 23 1044351)
                          (.leaf 22 61311))
                        (.leaf 22 2747723))
                      (.split
                        (.leaf 22 523391)
                        (.leaf 23 5198965))))
                  (.split
                    (.split
                      (.split
                        (.leaf 17 23883)
                        (.leaf 18 187723))
                      (.leaf 23 237551))
                    (.split
                      (.split
                        (.leaf 20 163147)
                        (.leaf 22 1965387))
                      (.leaf 22 319935))))
                (.split
                  (.split
                    (.leaf 23 1031533)
                    (.split
                      (.leaf 23 1183951)
                      (.leaf 22 4094399)))
                  (.split
                    (.split
                      (.leaf 22 2744521)
                      (.leaf 23 1461887))
                    (.leaf 23 2602895))))
              (.split
                (.split
                  (.split
                    (.leaf 21 598381)
                    (.leaf 21 983405))
                  (.split
                    (.leaf 23 2871661)
                    (.split
                      (.leaf 21 598381)
                      (.leaf 22 4186477))))
                (.split
                  (.split
                    (.leaf 22 350573)
                    (.split
                      (.leaf 21 1888895)
                      (.leaf 20 103039)))
                  (.leaf 23 1183951))))
            (.split
              (.split
                (.split
                  (.leaf 22 4092197)
                  (.leaf 21 727019))
                (.split
                  (.split
                    (.leaf 23 2941221)
                    (.leaf 22 1923599))
                  (.leaf 23 106475)))
              (.split
                (.split
                  (.split
                    (.leaf 23 3835407)
                    (.split
                      (.leaf 22 4092197)
                      (.leaf 23 8070271)))
                  (.split
                    (.split
                      (.leaf 22 2490661)
                      (.leaf 22 634815))
                    (.split
                      (.leaf 23 106475)
                      (.leaf 23 1445359))))
                (.split
                  (.split
                    (.leaf 23 847375)
                    (.split
                      (.leaf 21 727019)
                      (.leaf 23 101503)))
                  (.split
                    (.split
                      (.leaf 22 523391)
                      (.leaf 23 3151807))
                    (.split
                      (.leaf 21 728191)
                      (.leaf 23 847375)))))))
          (.split
            (.split
              (.split
                (.leaf 20 322063)
                (.leaf 22 3154447))
              (.split
                (.leaf 23 847375)
                (.leaf 23 3835407)))
            (.split
              (.leaf 20 322063)
              (.leaf 23 847375)))))
      (.split
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.leaf 21 1240855)
                        (.leaf 22 3108631))
                      (.split
                        (.leaf 22 278521)
                        (.leaf 19 42303)))
                    (.leaf 22 1514959))
                  (.split
                    (.split
                      (.leaf 23 1095083)
                      (.split
                        (.leaf 22 1968799)
                        (.split
                          (.leaf 21 783595)
                          (.leaf 22 1514959))))
                    (.split
                      (.leaf 22 1514959)
                      (.leaf 23 6863487))))
                (.split
                  (.leaf 22 1514959)
                  (.leaf 23 1095083)))
              (.leaf 21 361423))
            (.split
              (.split
                (.leaf 21 361423)
                (.split
                  (.split
                    (.split
                      (.leaf 21 622911)
                      (.leaf 20 311615))
                    (.split
                      (.leaf 18 74047)
                      (.leaf 23 2602895)))
                  (.leaf 22 358315)))
              (.leaf 22 1514959)))
          (.split
            (.split
              (.leaf 23 1914021)
              (.leaf 23 1183951))
            (.split
              (.split
                (.leaf 23 1183951)
                (.split
                  (.split
                    (.leaf 21 361423)
                    (.leaf 23 730063))
                  (.split
                    (.leaf 23 4346831)
                    (.split
                      (.leaf 21 1677695)
                      (.leaf 15 22911)))))
              (.split
                (.split
                  (.leaf 23 1183951)
                  (.split
                    (.leaf 23 1914021)
                    (.split
                      (.leaf 21 1451391)
                      (.leaf 21 615807))))
                (.split
                  (.leaf 23 1914021)
                  (.split
                    (.leaf 22 327559)
                    (.leaf 23 1183951)))))))
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 17 116991)
                      (.leaf 19 297215))
                    (.split
                      (.leaf 21 452863)
                      (.leaf 20 141567)))
                  (.split
                    (.split
                      (.leaf 22 1808639)
                      (.leaf 23 2414847))
                    (.split
                      (.leaf 21 899327)
                      (.leaf 21 1734911))))
                (.split
                  (.split
                    (.split
                      (.leaf 22 1913087)
                      (.split
                        (.leaf 19 495871)
                        (.leaf 21 1076159)))
                    (.leaf 23 1031533))
                  (.split
                    (.split
                      (.leaf 20 131327)
                      (.leaf 21 868607))
                    (.split
                      (.leaf 18 205055)
                      (.leaf 21 450815)))))
              (.leaf 22 2490661))
            (.split
              (.split
                (.split
                  (.leaf 22 3154447)
                  (.leaf 22 1945643))
                (.split
                  (.leaf 20 322063)
                  (.leaf 22 1923599)))
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 21 1076159)
                      (.leaf 18 240575))
                    (.leaf 23 847375))
                  (.leaf 23 3835407))
                (.leaf 22 2490661))))
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 22 1410559)
                      (.leaf 23 5457407))
                    (.split
                      (.leaf 20 599551)
                      (.leaf 21 1205759)))
                  (.leaf 23 7556907))
                (.split
                  (.split
                    (.leaf 22 4092197)
                    (.split
                      (.leaf 20 396799)
                      (.leaf 21 1756671)))
                  (.split
                    (.leaf 23 2941221)
                    (.leaf 22 2490661))))
              (.split
                (.split
                  (.split
                    (.leaf 23 3442797)
                    (.leaf 23 4346831))
                  (.split
                    (.leaf 21 361423)
                    (.leaf 23 730063)))
                (.split
                  (.split
                    (.leaf 23 1914021)
                    (.split
                      (.leaf 23 1183951)
                      (.leaf 23 1200335)))
                  (.split
                    (.split
                      (.leaf 22 635391)
                      (.leaf 23 1914021))
                    (.split
                      (.split
                        (.leaf 20 869015)
                        (.leaf 22 2409111))
                      (.split
                        (.leaf 22 635391)
                        (.leaf 23 6095511)))))))
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.leaf 21 1562839)
                        (.split
                          (.leaf 20 399575)
                          (.leaf 23 1382615)))
                      (.split
                        (.leaf 20 399575)
                        (.leaf 22 104663)))
                    (.split
                      (.leaf 23 2859007)
                      (.split
                        (.leaf 19 47319)
                        (.leaf 22 145623))))
                  (.split
                    (.split
                      (.split
                        (.leaf 23 3698687)
                        (.split
                          (.leaf 20 322063)
                          (.leaf 20 700415)))
                      (.leaf 23 5935103))
                    (.split
                      (.leaf 23 3698687)
                      (.leaf 20 700415))))
                (.split
                  (.split
                    (.split
                      (.split
                        (.leaf 22 3866839)
                        (.split
                          (.leaf 22 2982055)
                          (.leaf 21 334075)))
                      (.leaf 22 2762751))
                    (.split
                      (.split
                        (.leaf 22 1351895)
                        (.leaf 20 598231))
                      (.split
                        (.leaf 21 712919)
                        (.split
                          (.leaf 21 344943)
                          (.leaf 20 598231)))))
                  (.split
                    (.split
                      (.split
                        (.leaf 23 6055929)
                        (.leaf 22 2197779))
                      (.split
                        (.leaf 22 2199767)
                        (.leaf 23 397527)))
                    (.split
                      (.split
                        (.leaf 23 6080505)
                        (.split
                          (.leaf 20 1042707)
                          (.leaf 23 5433619)))
                      (.split
                        (.leaf 22 3966969)
                        (.leaf 20 1042707))))))
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.leaf 22 3484527)
                        (.leaf 21 1616751))
                      (.leaf 22 1514959))
                    (.split
                      (.split
                        (.leaf 23 1167535)
                        (.leaf 22 2643095))
                      (.split
                        (.leaf 22 3656919)
                        (.leaf 21 1789143))))
                  (.split
                    (.leaf 22 1514959)
                    (.split
                      (.leaf 22 3400703)
                      (.leaf 23 7447551))))
                (.split
                  (.split
                    (.split
                      (.leaf 23 318463)
                      (.leaf 22 465919))
                    (.split
                      (.leaf 21 261119)
                      (.leaf 20 703487)))
                  (.split
                    (.split
                      (.split
                        (.leaf 22 3820543)
                        (.leaf 23 6015999))
                      (.split
                        (.leaf 20 435055)
                        (.leaf 23 730063)))
                    (.split
                      (.leaf 22 3820543)
                      (.split
                        (.leaf 19 150803)
                        (.leaf 22 574319)))))))))))
    (.split
      (.split
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.leaf 22 1225529)
                  (.leaf 20 435001))
                (.split
                  (.leaf 18 142137)
                  (.leaf 20 56121)))
              (.split
                (.split
                  (.leaf 23 3866425)
                  (.leaf 22 1806137))
                (.split
                  (.leaf 20 237039)
                  (.leaf 19 452409))))
            (.split
              (.split
                (.split
                  (.leaf 22 1026361)
                  (.leaf 22 2124783))
                (.split
                  (.split
                    (.split
                      (.leaf 22 2124783)
                      (.leaf 23 712653))
                    (.leaf 22 1026361))
                  (.split
                    (.leaf 22 2124783)
                    (.leaf 23 3835407))))
              (.split
                (.split
                  (.split
                    (.leaf 22 3154447)
                    (.leaf 21 1867065))
                  (.leaf 23 237551))
                (.split
                  (.split
                    (.leaf 22 3590671)
                    (.leaf 20 322063))
                  (.leaf 21 1867065)))))
          (.split
            (.split
              (.split
                (.split
                  (.leaf 22 1236537)
                  (.split
                    (.split
                      (.leaf 22 404959)
                      (.split
                        (.leaf 21 1923641)
                        (.leaf 21 2042227)))
                    (.split
                      (.split
                        (.leaf 19 142439)
                        (.leaf 22 1485927))
                      (.leaf 21 1923641))))
                (.split
                  (.split
                    (.leaf 22 1236537)
                    (.leaf 20 111847))
                  (.split
                    (.leaf 23 9447)
                    (.split
                      (.leaf 23 3186233)
                      (.leaf 22 1236537)))))
              (.split
                (.split
                  (.leaf 20 461369)
                  (.leaf 21 1923641))
                (.split
                  (.leaf 23 5907001)
                  (.split
                    (.split
                      (.leaf 22 3154447)
                      (.leaf 22 2490661))
                    (.leaf 21 1923641)))))
            (.split
              (.split
                (.split
                  (.leaf 23 789837)
                  (.split
                    (.leaf 21 972109)
                    (.leaf 22 4044109)))
                (.split
                  (.leaf 23 5326157)
                  (.leaf 21 972109)))
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 22 2197305)
                      (.leaf 22 466919))
                    (.split
                      (.leaf 19 452409)
                      (.leaf 21 1032167)))
                  (.split
                    (.leaf 23 1732941)
                    (.split
                      (.leaf 21 1429479)
                      (.leaf 23 5869543))))
                (.split
                  (.split
                    (.leaf 23 67503)
                    (.split
                      (.leaf 21 103391)
                      (.leaf 23 387047)))
                  (.leaf 23 1732941))))))
        (.split
          (.split
            (.split
              (.leaf 23 4103855)
              (.split
                (.split
                  (.leaf 22 4144239)
                  (.split
                    (.leaf 23 5198965)
                    (.leaf 22 538543)))
                (.split
                  (.leaf 23 712653)
                  (.leaf 20 54383))))
            (.split
              (.leaf 23 1167535)
              (.split
                (.split
                  (.split
                    (.leaf 20 233575)
                    (.leaf 19 225383))
                  (.leaf 22 2046649))
                (.leaf 23 4103855))))
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.leaf 21 1492235)
                    (.leaf 22 1469807))
                  (.split
                    (.leaf 23 1056111)
                    (.leaf 23 1167535)))
                (.split
                  (.leaf 23 1056111)
                  (.leaf 21 1492235)))
              (.leaf 22 538543))
            (.split
              (.split
                (.split
                  (.leaf 22 3485451)
                  (.split
                    (.leaf 22 4044109)
                    (.leaf 21 972109)))
                (.leaf 22 538543))
              (.split
                (.split
                  (.leaf 19 263023)
                  (.leaf 23 5985135))
                (.split
                  (.leaf 21 1616751)
                  (.leaf 23 67503)))))))
      (.split
        (.split
          (.split
            (.split
              (.leaf 19 263023)
              (.split
                (.split
                  (.leaf 22 1469807)
                  (.leaf 22 2490661))
                (.leaf 21 1050991)))
            (.split
              (.leaf 22 1469807)
              (.leaf 21 1050991)))
          (.split
            (.split
              (.leaf 19 211055)
              (.leaf 20 54383))
            (.split
              (.leaf 22 3619439)
              (.leaf 22 3409519))))
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.leaf 21 261195)
                  (.leaf 23 5131339))
                (.leaf 22 2124783))
              (.leaf 20 237039))
            (.split
              (.leaf 22 2124783)
              (.leaf 23 237551)))
          (.split
            (.split
              (.split
                (.split
                  (.leaf 17 23883)
                  (.leaf 19 478539))
                (.split
                  (.leaf 22 1549643)
                  (.leaf 20 759115)))
              (.split
                (.split
                  (.leaf 22 2130251)
                  (.leaf 22 2093387))
                (.split
                  (.leaf 21 207179)
                  (.leaf 21 317771))))
            (.split
              (.split
                (.split
                  (.leaf 22 1564491)
                  (.leaf 21 94027))
                (.split
                  (.split
                    (.split
                      (.leaf 22 3619439)
                      (.split
                        (.leaf 20 237039)
                        (.leaf 20 435055)))
                    (.leaf 21 151207))
                  (.split
                    (.leaf 23 789837)
                    (.leaf 20 237039))))
              (.split
                (.split
                  (.leaf 22 934731)
                  (.leaf 23 1356619))
                (.split
                  (.split
                    (.leaf 22 934731)
                    (.leaf 22 156327))
                  (.leaf 20 826187)))))))))

def row1 : PrefixTree :=
  (.split
    (.split
      (.split
        (.split
          (.split
            (.split
              (.leaf 18 169149)
              (.leaf 21 1038525))
            (.leaf 22 2490661))
          (.split
            (.split
              (.leaf 22 489083)
              (.leaf 20 1010299))
            (.split
              (.leaf 21 1755581)
              (.leaf 20 273531))))
        (.split
          (.split
            (.split
              (.leaf 16 9723)
              (.leaf 17 12795))
            (.leaf 21 727019))
          (.split
            (.leaf 22 1095403)
            (.leaf 21 783595))))
      (.leaf 22 3158993))
    (.split
      (.split
        (.split
          (.split
            (.leaf 22 906745)
            (.leaf 21 1640441))
          (.split
            (.leaf 22 226553)
            (.leaf 21 336633)))
        (.leaf 22 3158993))
      (.split
        (.split
          (.split
            (.split
              (.leaf 23 2518969)
              (.leaf 22 192103))
            (.leaf 22 2046649))
          (.split
            (.leaf 23 2518969)
            (.leaf 22 3158993)))
        (.split
          (.split
            (.leaf 20 461369)
            (.split
              (.leaf 17 23883)
              (.leaf 18 245981)))
          (.leaf 22 3158993)))))

def row2 : PrefixTree :=
  (.split
    (.split
      (.split
        (.split
          (.split
            (.leaf 21 1522281)
            (.leaf 19 491485))
          (.split
            (.leaf 18 23913)
            (.leaf 20 5993)))
        (.split
          (.split
            (.leaf 20 969705)
            (.leaf 23 2022889))
          (.split
            (.leaf 23 677981)
            (.split
              (.leaf 20 969705)
              (.leaf 22 454633)))))
      (.split
        (.split
          (.split
            (.leaf 22 2575261)
            (.leaf 20 97693))
          (.split
            (.leaf 21 45725)
            (.leaf 21 18589)))
        (.split
          (.split
            (.leaf 22 975645)
            (.leaf 23 414889))
          (.split
            (.leaf 23 2602895)
            (.split
              (.split
                (.leaf 19 42303)
                (.leaf 20 924991))
              (.split
                (.leaf 17 47423)
                (.leaf 18 74047)))))))
    (.split
      (.split
        (.split
          (.leaf 22 2490661)
          (.split
            (.leaf 21 1050991)
            (.leaf 19 263023)))
        (.split
          (.leaf 23 1914021)
          (.split
            (.leaf 22 2124783)
            (.leaf 20 237039))))
      (.split
        (.split
          (.split
            (.leaf 22 538543)
            (.leaf 23 1073789))
          (.split
            (.leaf 23 1167535)
            (.leaf 23 4103855)))
        (.split
          (.split
            (.leaf 20 208893)
            (.leaf 19 156157))
          (.split
            (.leaf 20 374537)
            (.leaf 22 162057))))))

def row3 : PrefixTree :=
  (.split
    (.split
      (.split
        (.split
          (.leaf 18 71699)
          (.leaf 19 150803))
        (.split
          (.leaf 16 51347)
          (.leaf 21 124819)))
      (.split
        (.split
          (.leaf 17 45139)
          (.leaf 18 189779))
        (.split
          (.leaf 22 2968275)
          (.leaf 23 2811347))))
    (.split
      (.split
        (.split
          (.leaf 21 1966899)
          (.leaf 19 287795))
        (.split
          (.split
            (.leaf 19 287795)
            (.leaf 20 346675))
          (.leaf 23 55475)))
      (.split
        (.split
          (.leaf 20 564083)
          (.leaf 19 55923))
        (.split
          (.leaf 17 2547)
          (.leaf 14 3315)))))

def row4 : PrefixTree :=
  (.split
    (.split
      (.split
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.leaf 17 37107)
                    (.leaf 20 162419))
                  (.leaf 21 1499763))
                (.split
                  (.leaf 19 55923)
                  (.leaf 21 1084019)))
              (.split
                (.split
                  (.leaf 23 6493811)
                  (.leaf 23 7333491))
                (.split
                  (.leaf 23 6913651)
                  (.leaf 21 1248883))))
            (.split
              (.split
                (.split
                  (.leaf 20 828531)
                  (.leaf 23 3478643))
                (.split
                  (.split
                    (.leaf 20 248563)
                    (.leaf 22 1633011))
                  (.split
                    (.leaf 20 828531)
                    (.leaf 22 3308275))))
              (.split
                (.split
                  (.split
                    (.leaf 21 42739)
                    (.leaf 22 673523))
                  (.split
                    (.leaf 20 915187)
                    (.leaf 17 55027)))
                (.split
                  (.split
                    (.leaf 19 405235)
                    (.leaf 22 986867))
                  (.split
                    (.leaf 20 884467)
                    (.leaf 18 57075))))))
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.leaf 20 846323)
                    (.leaf 17 2547))
                  (.leaf 20 564083))
                (.split
                  (.split
                    (.leaf 23 4338163)
                    (.leaf 20 564083))
                  (.leaf 23 2024307)))
              (.split
                (.split
                  (.split
                    (.leaf 21 792435)
                    (.split
                      (.leaf 20 317587)
                      (.leaf 21 71999)))
                  (.split
                    (.leaf 21 681843)
                    (.split
                      (.leaf 19 141631)
                      (.leaf 18 141459))))
                (.split
                  (.leaf 21 792435)
                  (.leaf 21 681843))))
            (.split
              (.split
                (.split
                  (.leaf 22 4136307)
                  (.split
                    (.split
                      (.leaf 22 1685243)
                      (.leaf 23 2694131))
                    (.leaf 23 5213171)))
                (.split
                  (.split
                    (.split
                      (.leaf 22 1712093)
                      (.leaf 23 2811711))
                    (.split
                      (.leaf 19 491485)
                      (.leaf 21 1966899)))
                  (.split
                    (.split
                      (.leaf 21 336633)
                      (.split
                        (.leaf 23 1049939)
                        (.leaf 20 629235)))
                    (.leaf 22 4136307))))
              (.split
                (.split
                  (.leaf 22 229747)
                  (.split
                    (.leaf 20 940403)
                    (.leaf 22 2486259)))
                (.split
                  (.leaf 21 2042227)
                  (.leaf 20 940403))))))
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.leaf 18 57075)
                  (.leaf 19 405235))
                (.split
                  (.leaf 21 42739)
                  (.leaf 17 55027)))
              (.split
                (.split
                  (.leaf 18 238323)
                  (.leaf 20 471795))
                (.split
                  (.leaf 20 248563)
                  (.leaf 22 3308275))))
            (.split
              (.split
                (.split
                  (.leaf 17 37107)
                  (.leaf 21 155891))
                (.split
                  (.leaf 18 170227)
                  (.leaf 19 518387)))
              (.split
                (.split
                  (.leaf 16 38131)
                  (.leaf 19 328947))
                (.split
                  (.leaf 15 15603)
                  (.leaf 14 3315)))))
          (.split
            (.split
              (.split
                (.split
                  (.leaf 20 956403)
                  (.leaf 19 362483))
                (.split
                  (.leaf 23 2072563)
                  (.leaf 22 2486259)))
              (.split
                (.split
                  (.leaf 23 2694131)
                  (.leaf 23 5213171))
                (.split
                  (.split
                    (.leaf 23 5213171)
                    (.leaf 21 1499763))
                  (.split
                    (.leaf 23 2694131)
                    (.split
                      (.leaf 21 1499763)
                      (.leaf 19 150803))))))
            (.split
              (.split
                (.split
                  (.leaf 17 2547)
                  (.leaf 19 457203))
                (.split
                  (.leaf 21 1135091)
                  (.leaf 18 499)))
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 23 3924859)
                      (.leaf 22 1845275))
                    (.leaf 23 7001587))
                  (.leaf 23 5742067))
                (.split
                  (.leaf 23 7001587)
                  (.leaf 21 493043)))))))
      (.split
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.leaf 23 55475)
                    (.split
                      (.leaf 20 628795)
                      (.leaf 21 1660987)))
                  (.split
                    (.leaf 23 5925043)
                    (.split
                      (.leaf 16 43067)
                      (.leaf 17 59451))))
                (.split
                  (.leaf 23 55475)
                  (.leaf 23 5925043)))
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 20 996223)
                      (.leaf 21 1602431))
                    (.split
                      (.leaf 20 810043)
                      (.leaf 21 1499763)))
                  (.leaf 23 4981939))
                (.split
                  (.split
                    (.leaf 23 924467)
                    (.split
                      (.leaf 22 420467)
                      (.leaf 18 31615)))
                  (.split
                    (.split
                      (.leaf 19 55923)
                      (.leaf 20 70715))
                    (.split
                      (.leaf 17 29755)
                      (.leaf 19 46139))))))
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 16 47487)
                      (.leaf 17 129407))
                    (.split
                      (.leaf 15 22911)
                      (.leaf 17 47675)))
                  (.split
                    (.split
                      (.leaf 14 2431)
                      (.leaf 14 18815))
                    (.split
                      (.leaf 19 175415)
                      (.leaf 21 552247))))
                (.split
                  (.split
                    (.split
                      (.leaf 16 8575)
                      (.leaf 17 123263))
                    (.split
                      (.leaf 18 147839)
                      (.leaf 21 393599)))
                  (.split
                    (.split
                      (.leaf 19 323967)
                      (.leaf 20 45627))
                    (.split
                      (.split
                        (.leaf 14 19699)
                        (.leaf 14 52467))
                      (.leaf 22 1429887)))))
              (.split
                (.split
                  (.leaf 23 712653)
                  (.split
                    (.split
                      (.leaf 18 77371)
                      (.leaf 19 212351))
                    (.split
                      (.leaf 21 1068603)
                      (.leaf 20 724539))))
                (.split
                  (.split
                    (.leaf 23 712653)
                    (.leaf 22 2780467))
                  (.split
                    (.leaf 23 3988787)
                    (.split
                      (.leaf 21 1955387)
                      (.leaf 19 136763)))))))
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.leaf 22 3573811)
                    (.leaf 22 3500083))
                  (.split
                    (.leaf 23 563251)
                    (.leaf 23 587827)))
                (.split
                  (.split
                    (.split
                      (.leaf 22 1409075)
                      (.leaf 21 1753143))
                    (.leaf 23 143411))
                  (.split
                    (.leaf 21 2023475)
                    (.leaf 22 1409075))))
              (.split
                (.split
                  (.split
                    (.leaf 22 437299)
                    (.split
                      (.leaf 21 1969207)
                      (.leaf 19 19511)))
                  (.split
                    (.split
                      (.leaf 22 437299)
                      (.leaf 22 1408055))
                    (.leaf 20 875571)))
                (.split
                  (.split
                    (.split
                      (.leaf 19 287795)
                      (.leaf 19 366719))
                    (.leaf 21 1528883))
                  (.split
                    (.leaf 22 803891)
                    (.leaf 19 287795)))))
            (.split
              (.split
                (.split
                  (.split
                    (.leaf 23 1948211)
                    (.split
                      (.leaf 21 1032759)
                      (.leaf 20 346675)))
                  (.split
                    (.leaf 20 346675)
                    (.leaf 23 6171187)))
                (.split
                  (.split
                    (.leaf 22 3686963)
                    (.leaf 20 401971))
                  (.split
                    (.leaf 23 1732941)
                    (.leaf 23 3338803))))
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 17 3899)
                      (.leaf 16 53051))
                    (.leaf 23 5326157))
                  (.split
                    (.leaf 21 241203)
                    (.leaf 22 4044109)))
                (.split
                  (.split
                    (.leaf 23 6743603)
                    (.split
                      (.leaf 19 160383)
                      (.leaf 18 161595)))
                  (.split
                    (.leaf 21 259635)
                    (.leaf 23 4281907)))))))
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.leaf 23 3988787)
                  (.leaf 22 2780467))
                (.split
                  (.split
                    (.leaf 22 2780467)
                    (.leaf 23 712653))
                  (.leaf 23 1732941)))
              (.split
                (.split
                  (.leaf 23 5326157)
                  (.leaf 21 972109))
                (.split
                  (.split
                    (.leaf 23 5326157)
                    (.split
                      (.leaf 19 333555)
                      (.leaf 17 55027)))
                  (.leaf 23 789837))))
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 21 254035)
                      (.leaf 15 15603))
                    (.split
                      (.leaf 17 7411)
                      (.leaf 16 23795)))
                  (.split
                    (.split
                      (.leaf 14 3315)
                      (.leaf 14 19699))
                    (.split
                      (.leaf 20 503027)
                      (.leaf 20 774227))))
                (.split
                  (.split
                    (.split
                      (.leaf 21 1983731)
                      (.leaf 19 328947))
                    (.split
                      (.leaf 22 1296467)
                      (.leaf 22 2598131)))
                  (.split
                    (.split
                      (.leaf 17 120051)
                      (.leaf 16 38131))
                    (.split
                      (.leaf 18 62707)
                      (.leaf 21 1586419)))))
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 21 17491)
                      (.leaf 20 132179))
                    (.leaf 23 924467))
                  (.leaf 21 1966899))
                (.split
                  (.leaf 23 924467)
                  (.split
                    (.split
                      (.leaf 20 997619)
                      (.leaf 21 63731))
                    (.leaf 23 1412565))))))
          (.split
            (.split
              (.split
                (.split
                  (.leaf 21 259635)
                  (.leaf 23 6743603))
                (.split
                  (.leaf 23 6323763)
                  (.leaf 21 241203)))
              (.split
                (.split
                  (.leaf 23 1948211)
                  (.leaf 20 346675))
                (.split
                  (.leaf 20 401971)
                  (.leaf 23 3338803))))
            (.split
              (.split
                (.split
                  (.leaf 22 3500083)
                  (.leaf 23 563251))
                (.split
                  (.leaf 23 143411)
                  (.leaf 21 2023475)))
              (.split
                (.split
                  (.leaf 22 437299)
                  (.leaf 20 875571))
                (.split
                  (.leaf 21 1528883)
                  (.leaf 19 287795))))))))
    (.split
      (.split
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.leaf 23 965523)
                  (.split
                    (.leaf 22 3717651)
                    (.leaf 22 350573)))
                (.split
                  (.split
                    (.leaf 21 983405)
                    (.leaf 21 598381))
                  (.split
                    (.leaf 20 885267)
                    (.leaf 23 965523))))
              (.split
                (.split
                  (.leaf 23 7053203)
                  (.leaf 22 1601427))
                (.split
                  (.leaf 21 124819)
                  (.leaf 23 6633363))))
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 23 8216215)
                      (.split
                        (.leaf 18 124475)
                        (.leaf 18 141459)))
                    (.split
                      (.leaf 23 1305619)
                      (.leaf 22 2077523)))
                  (.split
                    (.leaf 23 1305619)
                    (.split
                      (.leaf 23 5276499)
                      (.leaf 22 2103709))))
                (.split
                  (.split
                    (.split
                      (.leaf 18 63455)
                      (.leaf 21 1161183))
                    (.split
                      (.leaf 22 3610591)
                      (.leaf 21 317407)))
                  (.split
                    (.leaf 22 2258037)
                    (.leaf 23 5198965))))
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 19 225943)
                      (.leaf 21 2044567))
                    (.split
                      (.leaf 23 6853271)
                      (.leaf 20 217751)))
                  (.split
                    (.split
                      (.leaf 20 869015)
                      (.leaf 21 103391))
                    (.leaf 23 7417875)))
                (.split
                  (.split
                    (.leaf 23 7030803)
                    (.leaf 21 1730579))
                  (.split
                    (.leaf 18 71699)
                    (.leaf 21 1357843))))))
          (.split
            (.split
              (.split
                (.split
                  (.leaf 23 4592787)
                  (.leaf 19 443539))
                (.split
                  (.split
                    (.leaf 19 443539)
                    (.leaf 20 91283))
                  (.leaf 21 224403)))
              (.split
                (.split
                  (.leaf 19 489619)
                  (.leaf 16 51347))
                (.split
                  (.leaf 19 163987)
                  (.leaf 20 757907))))
            (.split
              (.split
                (.split
                  (.leaf 22 493203)
                  (.leaf 23 7640723))
                (.split
                  (.leaf 22 994963)
                  (.split
                    (.leaf 22 493203)
                    (.leaf 19 150803))))
              (.split
                (.split
                  (.leaf 23 2804371)
                  (.leaf 21 514707))
                (.split
                  (.leaf 22 3642003)
                  (.split
                    (.split
                      (.leaf 22 1296467)
                      (.leaf 21 514707))
                    (.leaf 23 2804371)))))))
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.leaf 18 71699)
                  (.leaf 21 1730579))
                (.split
                  (.split
                    (.leaf 21 1730579)
                    (.leaf 22 994963))
                  (.leaf 23 7417875)))
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 21 514707)
                      (.leaf 22 975645))
                    (.leaf 23 2804371))
                  (.leaf 23 1305619))
                (.split
                  (.split
                    (.split
                      (.leaf 23 2176315)
                      (.split
                        (.leaf 20 317587)
                        (.leaf 22 1071251)))
                    (.leaf 22 3642003))
                  (.split
                    (.split
                      (.leaf 23 4736315)
                      (.leaf 21 1213755))
                    (.split
                      (.leaf 20 25915)
                      (.leaf 21 730427))))))
            (.split
              (.split
                (.split
                  (.leaf 23 6654483)
                  (.leaf 22 3717651))
                (.split
                  (.split
                    (.leaf 19 163987)
                    (.leaf 20 516243))
                  (.leaf 20 885267)))
              (.split
                (.split
                  (.leaf 22 3927571)
                  (.leaf 21 2039315))
                (.split
                  (.split
                    (.leaf 20 91283)
                    (.leaf 19 443539))
                  (.split
                    (.split
                      (.leaf 20 337723)
                      (.leaf 20 91283))
                    (.leaf 22 3927571))))))
          (.split
            (.split
              (.split
                (.split
                  (.leaf 23 1914021)
                  (.split
                    (.leaf 20 1042707)
                    (.leaf 22 1601427)))
                (.split
                  (.leaf 23 1031533)
                  (.leaf 20 1042707)))
              (.split
                (.split
                  (.leaf 21 598381)
                  (.leaf 22 2000147))
                (.split
                  (.leaf 22 350573)
                  (.leaf 19 150803))))
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 21 359363)
                      (.split
                        (.leaf 19 251835)
                        (.leaf 19 333555)))
                    (.split
                      (.leaf 20 810043)
                      (.leaf 21 1842235)))
                  (.split
                    (.split
                      (.leaf 22 3283155)
                      (.split
                        (.leaf 20 884467)
                        (.leaf 21 42739)))
                    (.split
                      (.leaf 23 1553943)
                      (.leaf 23 587827))))
                (.split
                  (.split
                    (.split
                      (.leaf 19 476219)
                      (.leaf 21 197691))
                    (.split
                      (.leaf 23 812091)
                      (.leaf 20 468027)))
                  (.split
                    (.split
                      (.leaf 21 2023475)
                      (.leaf 20 70715))
                    (.split
                      (.leaf 17 29755)
                      (.leaf 19 46139)))))
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 22 2719803)
                      (.leaf 21 1826755))
                    (.split
                      (.leaf 19 106555)
                      (.leaf 21 876603)))
                  (.split
                    (.split
                      (.leaf 17 4155)
                      (.leaf 16 20539))
                    (.split
                      (.leaf 21 171059)
                      (.leaf 18 94267))))
                (.split
                  (.split
                    (.split
                      (.leaf 21 755771)
                      (.leaf 15 18491))
                    (.split
                      (.leaf 16 43067)
                      (.leaf 17 59451)))
                  (.split
                    (.split
                      (.leaf 20 628795)
                      (.leaf 21 1660987))
                    (.split
                      (.leaf 14 14395)
                      (.leaf 14 30779)))))))))
      (.split
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.leaf 23 3125715)
                  (.leaf 23 3965395))
                (.split
                  (.split
                    (.split
                      (.leaf 20 456151)
                      (.leaf 21 42739))
                    (.leaf 22 1296467))
                  (.leaf 22 2258037)))
              (.split
                (.split
                  (.split
                    (.leaf 20 132179)
                    (.leaf 21 877651))
                  (.leaf 23 2811347))
                (.split
                  (.split
                    (.leaf 23 1346643)
                    (.leaf 23 1338451))
                  (.split
                    (.leaf 22 2317395)
                    (.leaf 21 1293395)))))
            (.split
              (.split
                (.split
                  (.split
                    (.leaf 22 3887699)
                    (.split
                      (.leaf 21 882647)
                      (.leaf 20 767959)))
                  (.split
                    (.split
                      (.leaf 21 155891)
                      (.leaf 19 288727))
                    (.split
                      (.leaf 22 786675)
                      (.leaf 21 202491))))
                (.split
                  (.leaf 23 6900691)
                  (.split
                    (.split
                      (.leaf 20 645715)
                      (.leaf 19 518387))
                    (.leaf 22 2656851))))
              (.split
                (.split
                  (.split
                    (.leaf 21 112211)
                    (.split
                      (.leaf 17 120051)
                      (.leaf 16 38131)))
                  (.split
                    (.split
                      (.leaf 21 1983731)
                      (.leaf 19 328947))
                    (.split
                      (.leaf 19 39675)
                      (.leaf 21 1334011))))
                (.split
                  (.split
                    (.split
                      (.leaf 21 1244403)
                      (.leaf 15 15603))
                    (.split
                      (.leaf 17 7411)
                      (.leaf 16 23795)))
                  (.split
                    (.split
                      (.leaf 14 3315)
                      (.leaf 14 19699))
                    (.split
                      (.leaf 20 503027)
                      (.leaf 21 847091)))))))
          (.split
            (.split
              (.split
                (.split
                  (.leaf 22 2968275)
                  (.split
                    (.leaf 22 1108307)
                    (.leaf 23 969043)))
                (.split
                  (.split
                    (.leaf 23 8531)
                    (.leaf 21 1737043))
                  (.split
                    (.leaf 23 1388883)
                    (.leaf 22 2968275))))
              (.split
                (.split
                  (.split
                    (.leaf 23 638291)
                    (.leaf 20 793939))
                  (.split
                    (.leaf 23 2018643)
                    (.leaf 23 714451)))
                (.split
                  (.split
                    (.leaf 21 279891)
                    (.leaf 18 189779))
                  (.leaf 23 714451))))
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 17 22523)
                      (.leaf 20 661499))
                    (.split
                      (.leaf 17 2547)
                      (.leaf 19 313843)))
                  (.leaf 23 1395923))
                (.split
                  (.split
                    (.leaf 23 1395923)
                    (.leaf 22 2077523))
                  (.split
                    (.split
                      (.leaf 21 1196531)
                      (.leaf 18 499))
                    (.leaf 23 5276499))))
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 21 302075)
                      (.leaf 22 1793019))
                    (.split
                      (.leaf 22 3854551)
                      (.leaf 22 2199767)))
                  (.split
                    (.split
                      (.leaf 22 3866839)
                      (.leaf 23 5742067))
                    (.leaf 22 3283155)))
                (.split
                  (.split
                    (.split
                      (.leaf 21 1562839)
                      (.leaf 20 399575))
                    (.split
                      (.leaf 21 1983483)
                      (.leaf 19 47319)))
                  (.leaf 22 3283155))))))
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.leaf 23 7238877)
                      (.leaf 23 1395923))
                    (.leaf 21 112211))
                  (.split
                    (.split
                      (.leaf 20 564083)
                      (.leaf 21 547699))
                    (.leaf 23 1395923)))
                (.split
                  (.leaf 21 112211)
                  (.split
                    (.split
                      (.leaf 23 2024307)
                      (.leaf 21 285917))
                    (.split
                      (.leaf 22 3865821)
                      (.leaf 22 3159419)))))
              (.split
                (.split
                  (.leaf 22 3887699)
                  (.split
                    (.leaf 22 2656851)
                    (.split
                      (.leaf 21 367187)
                      (.leaf 20 645715))))
                (.split
                  (.leaf 20 645715)
                  (.leaf 22 2656851))))
            (.split
              (.split
                (.split
                  (.leaf 20 557139)
                  (.leaf 17 45139))
                (.split
                  (.leaf 22 1296467)
                  (.leaf 20 743507)))
              (.split
                (.split
                  (.leaf 20 132179)
                  (.leaf 23 3994707))
                (.split
                  (.leaf 23 1338451)
                  (.leaf 21 1293395)))))
          (.split
            (.split
              (.split
                (.split
                  (.leaf 23 6874963)
                  (.split
                    (.leaf 23 2811347)
                    (.leaf 22 2258037)))
                (.split
                  (.split
                    (.split
                      (.leaf 21 851287)
                      (.leaf 23 2535399))
                    (.split
                      (.leaf 23 5869543)
                      (.leaf 21 1429479)))
                  (.leaf 23 4218707)))
              (.split
                (.split
                  (.split
                    (.leaf 22 2077523)
                    (.split
                      (.leaf 22 3803101)
                      (.leaf 22 1118843)))
                  (.split
                    (.leaf 23 5276499)
                    (.split
                      (.split
                        (.leaf 15 48371)
                        (.leaf 15 15603))
                      (.split
                        (.leaf 18 218355)
                        (.leaf 17 120051)))))
                (.split
                  (.leaf 22 2077523)
                  (.leaf 23 5276499))))
            (.split
              (.split
                (.split
                  (.split
                    (.leaf 21 1737043)
                    (.leaf 23 8531))
                  (.leaf 22 1108307))
                (.split
                  (.leaf 21 1737043)
                  (.leaf 23 1388883)))
              (.split
                (.split
                  (.leaf 20 793939)
                  (.leaf 23 2018643))
                (.split
                  (.leaf 18 189779)
                  (.leaf 23 3790163)))))))))

def row5 : PrefixTree :=
  (.split
    (.split
      (.split
        (.split
          (.split
            (.split
              (.leaf 23 3470499)
              (.split
                (.leaf 20 474371)
                (.leaf 20 826187)))
            (.split
              (.leaf 20 323235)
              (.leaf 22 2947747)))
          (.split
            (.split
              (.leaf 22 2926935)
              (.leaf 21 851287))
            (.split
              (.leaf 19 463703)
              (.leaf 23 5812055))))
        (.split
          (.split
            (.split
              (.leaf 23 5699875)
              (.leaf 21 1645271))
            (.split
              (.leaf 19 47319)
              (.leaf 21 1789143)))
          (.split
            (.split
              (.leaf 20 355287)
              (.leaf 18 202711))
            (.split
              (.leaf 19 103895)
              (.leaf 17 51671)))))
      (.split
        (.split
          (.split
            (.split
              (.leaf 20 720279)
              (.leaf 21 1216919))
            (.split
              (.leaf 21 688023)
              (.leaf 21 1440663)))
          (.split
            (.split
              (.leaf 17 41623)
              (.leaf 21 857751))
            (.split
              (.leaf 22 2643095)
              (.leaf 23 7461015))))
        (.split
          (.split
            (.split
              (.leaf 21 1028119)
              (.leaf 23 193559))
            (.split
              (.leaf 22 3021335)
              (.leaf 23 1553943)))
          (.split
            (.split
              (.leaf 21 363799)
              (.leaf 18 258327))
            (.split
              (.leaf 18 216855)
              (.leaf 21 1418007))))))
    (.split
      (.split
        (.split
          (.split
            (.split
              (.leaf 21 678647)
              (.leaf 21 359363))
            (.split
              (.leaf 19 334275)
              (.leaf 21 503235)))
          (.split
            (.split
              (.leaf 20 217079)
              (.leaf 21 1780727))
            (.split
              (.leaf 17 80579)
              (.leaf 17 9719))))
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.leaf 22 3418539)
                  (.leaf 22 1702007))
                (.leaf 23 3470499))
              (.leaf 23 7409731))
            (.split
              (.leaf 23 4794231)
              (.split
                (.leaf 23 106475)
                (.leaf 21 727019))))
          (.split
            (.split
              (.split
                (.split
                  (.leaf 22 442487)
                  (.leaf 22 2968275))
                (.leaf 23 4210499))
              (.split
                (.leaf 22 1702007)
                (.leaf 22 442487)))
            (.split
              (.leaf 23 4210499)
              (.leaf 22 442487)))))
      (.split
        (.split
          (.split
            (.split
              (.leaf 18 105527)
              (.leaf 19 118839))
            (.split
              (.leaf 17 22071)
              (.leaf 16 47671)))
          (.split
            (.split
              (.leaf 21 1585463)
              (.leaf 18 261431))
            (.split
              (.leaf 20 474371)
              (.leaf 22 851767))))
        (.split
          (.split
            (.split
              (.leaf 20 614071)
              (.leaf 22 3668663))
            (.split
              (.leaf 20 299191)
              (.leaf 23 2231427)))
          (.split
            (.split
              (.leaf 23 6068099)
              (.leaf 20 456631))
            (.split
              (.leaf 18 167351)
              (.leaf 21 250295)))))))

def row6 : PrefixTree :=
  (.split
    (.split
      (.split
        (.leaf 17 41623)
        (.leaf 18 216855))
      (.split
        (.leaf 17 51671)
        (.leaf 19 463703)))
    (.split
      (.split
        (.leaf 16 47671)
        (.leaf 18 167351))
      (.split
        (.leaf 22 442487)
        (.leaf 17 9719))))

def row7 : PrefixTree :=
  (.split
    (.split
      (.split
        (.leaf 22 538543)
        (.leaf 23 1939783))
      (.split
        (.leaf 20 237039)
        (.leaf 19 211055)))
    (.split
      (.split
        (.leaf 19 142439)
        (.leaf 20 111847))
      (.split
        (.leaf 20 45735)
        (.leaf 20 322063))))

def row8 : PrefixTree :=
  (.split
    (.split
      (.split
        (.split
          (.leaf 16 51347)
          (.leaf 21 124819))
        (.split
          (.leaf 19 150803)
          (.leaf 18 71699)))
      (.split
        (.split
          (.leaf 20 237039)
          (.leaf 23 2811347))
        (.split
          (.leaf 18 189779)
          (.leaf 17 45139))))
    (.split
      (.split
        (.split
          (.split
            (.leaf 21 1966899)
            (.leaf 22 2780467))
          (.leaf 23 55475))
        (.split
          (.leaf 19 287795)
          (.leaf 21 361423)))
      (.split
        (.split
          (.leaf 17 2547)
          (.leaf 14 3315))
        (.split
          (.leaf 19 55923)
          (.leaf 20 564083)))))

def row9 : PrefixTree :=
  (.split
    (.split
      (.split
        (.leaf 17 41623)
        (.leaf 18 216855))
      (.split
        (.leaf 17 51671)
        (.leaf 19 463703)))
    (.split
      (.split
        (.leaf 16 47671)
        (.leaf 18 167351))
      (.split
        (.leaf 22 442487)
        (.leaf 17 9719))))

def row10 : PrefixTree :=
  (.split
    (.split
      (.leaf 22 2490661)
      (.split
        (.split
          (.split
            (.split
              (.split
                (.leaf 19 362483)
                (.leaf 22 2486259))
              (.leaf 23 3442797))
            (.leaf 21 598381))
          (.split
            (.split
              (.split
                (.leaf 17 37107)
                (.leaf 18 170227))
              (.split
                (.leaf 16 38131)
                (.leaf 14 3315)))
            (.leaf 23 3442797)))
        (.split
          (.split
            (.split
              (.leaf 21 1755581)
              (.split
                (.split
                  (.leaf 17 51671)
                  (.leaf 21 1087959))
                (.leaf 22 2870205)))
            (.split
              (.leaf 22 2660285)
              (.leaf 22 2870205)))
          (.split
            (.split
              (.leaf 21 1038525)
              (.leaf 18 169149))
            (.split
              (.leaf 23 2504381)
              (.leaf 23 3447485))))))
    (.split
      (.split
        (.leaf 23 1914021)
        (.leaf 22 2490661))
      (.split
        (.split
          (.split
            (.split
              (.leaf 23 7896861)
              (.leaf 22 975645))
            (.leaf 22 3158993))
          (.leaf 22 2490661))
        (.split
          (.split
            (.split
              (.leaf 21 45725)
              (.leaf 22 2490661))
            (.leaf 23 712653))
          (.leaf 23 1914021)))))

def tree : ℕ → PrefixTree
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | 6 => row6
  | 7 => row7
  | 8 => row8
  | 9 => row9
  | _ => row10

def certificate (r : ℕ) : Bool :=
  verify r 5 (3^((6+3*r)%8)) 6561 (tree r)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem every_row (r : ℕ) (hr : r < 11) : certificate r = true := by
  have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨
      r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> decide +kernel

theorem joint_witness_checks :
    replay 21 (243*510099-1) 243 = replay 21 (510099-1) 1 ∧
    replay 30 (16*(2^5*(1707835+2^21))-17) 1 =
      replay 26 (27*(2^5*(1707835+2^21))-17) 27 ∧
    replay 26 (16*(2^5*((1707835%2^17)+2^17))-17) 1 ≠
      replay 22 (27*(2^5*((1707835%2^17)+2^17))-17) 27 := by decide +kernel

#print axioms every_row
#print axioms joint_witness_checks

end CollatzConjecture.PhaseSixAdaptiveCertificate
