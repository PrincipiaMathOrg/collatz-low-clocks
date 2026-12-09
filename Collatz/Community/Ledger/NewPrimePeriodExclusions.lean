import Collatz.Community.Ledger.PowerPackingNumerics

/-! # Twelve new all-word period exclusions at the proved million-state floor

Each mantissa step is checked with ordinary kernel arithmetic. The Python
proposer is not part of the proof. Original words need not be primitive.
The periods are isolated exclusions; no contiguous cutoff is asserted.
-/

set_option exponentiation.threshold 1000
set_option maxRecDepth 10000

namespace CollatzConjecture.NewPrimePeriodExclusions
open PackingIntervalCertificates

structure CertifiedShape (p s : ℕ) : Prop where
  prime : p.Prime
  firstSum_eq : CycleHeightGap.firstSum p = s
  ninth_gap : (999998 + 3 * p) * 3 ^ (9 * p) ≤ 999998 * 2 ^ (9 * s)
  sixth_allows : CyclePackingFrontier.PackingBound 1000000 p s

private theorem certify {p e L U : ℕ} (h : Bounds 64 p e L U)
    (hp : p.Prime) (hL : 2 ^ 64 ≤ L) (hU : U < 2 * 2 ^ 64)
    (h9 : (999998 + 3 * p) * U ^ 9 ≤ 999998 * 2 ^ (9 * (64 + 1)))
    (h6 : 1000000 * 2 ^ (6 * (64 + 1)) < (1000000 + 2 * p) * L ^ 6) :
    CertifiedShape p (e + 1) :=
  ⟨hp, firstSum_eq_of_bounds h hL hU,
    packing_gap_of_bounds h h9, sixth_allows_of_bounds h h6⟩

set_option maxHeartbeats 1000000 in
private theorem bounds_72461 : Bounds 64 72461 114847 36078289798261300935 36078289798261303053 := by
  have h0 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := by constructor <;> decide
  have h1 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := bounds_mul h0 h0 (d := 0) (by decide) (by decide)
  have h2 : Bounds 64 1 1 27670116110564327424 27670116110564327424 := bounds_succ h1 (d := 1) (by decide) (by decide)
  have h3 : Bounds 64 2 3 20752587082923245568 20752587082923245568 := bounds_mul h2 h2 (d := 1) (by decide) (by decide)
  have h4 : Bounds 64 4 6 23346660468288651264 23346660468288651264 := bounds_mul h3 h3 (d := 0) (by decide) (by decide)
  have h5 : Bounds 64 8 12 29548117155177824256 29548117155177824256 := bounds_mul h4 h4 (d := 0) (by decide) (by decide)
  have h6 : Bounds 64 16 25 23665185138564661248 23665185138564661248 := bounds_mul h5 h5 (d := 1) (by decide) (by decide)
  have h7 : Bounds 64 17 26 35497777707846991872 35497777707846991872 := bounds_succ h6 (d := 1) (by decide) (by decide)
  have h8 : Bounds 64 34 53 34154868120917133312 34154868120917133312 := bounds_mul h7 h7 (d := 1) (by decide) (by decide)
  have h9 : Bounds 64 35 55 25616151090687849984 25616151090687849984 := bounds_succ h8 (d := 2) (by decide) (by decide)
  have h10 : Bounds 64 70 110 35571979211017060170 35571979211017060171 := bounds_mul h9 h9 (d := 0) (by decide) (by decide)
  have h11 : Bounds 64 140 221 34297806158443953140 34297806158443953142 := bounds_mul h10 h10 (d := 1) (by decide) (by decide)
  have h12 : Bounds 64 141 223 25723354618832964855 25723354618832964857 := bounds_succ h11 (d := 2) (by decide) (by decide)
  have h13 : Bounds 64 282 446 35870339513696757799 35870339513696757805 := bounds_mul h12 h12 (d := 0) (by decide) (by decide)
  have h14 : Bounds 64 283 448 26902754635272568349 26902754635272568354 := bounds_succ h13 (d := 2) (by decide) (by decide)
  have h15 : Bounds 64 566 897 19617505508660080942 19617505508660080950 := bounds_mul h14 h14 (d := 1) (by decide) (by decide)
  have h16 : Bounds 64 1132 1794 20862571782019515719 20862571782019515737 := bounds_mul h15 h15 (d := 0) (by decide) (by decide)
  have h17 : Bounds 64 2264 3588 23594781801100300663 23594781801100300705 := bounds_mul h16 h16 (d := 0) (by decide) (by decide)
  have h18 : Bounds 64 4528 7176 30179511680598791534 30179511680598791643 := bounds_mul h17 h17 (d := 0) (by decide) (by decide)
  have h19 : Bounds 64 9056 14353 24687362757351921177 24687362757351921356 := bounds_mul h18 h18 (d := 1) (by decide) (by decide)
  have h20 : Bounds 64 9057 14355 18515522068013940882 18515522068013941017 := bounds_succ h19 (d := 2) (by decide) (by decide)
  have h21 : Bounds 64 18114 28710 18584556498493821758 18584556498493822030 := bounds_mul h20 h20 (d := 0) (by decide) (by decide)
  have h22 : Bounds 64 18115 28711 27876834747740732637 27876834747740733045 := bounds_succ h21 (d := 1) (by decide) (by decide)
  have h23 : Bounds 64 36230 57423 21063823307995036249 21063823307995036867 := bounds_mul h22 h22 (d := 1) (by decide) (by decide)
  have h24 : Bounds 64 72460 114846 24052193198840867290 24052193198840868702 := bounds_mul h23 h23 (d := 0) (by decide) (by decide)
  have h25 : Bounds 64 72461 114847 36078289798261300935 36078289798261303053 := bounds_succ h24 (d := 1) (by decide) (by decide)
  exact h25

set_option maxHeartbeats 1000000 in
private theorem bounds_76757 : Bounds 64 76757 121656 36050869377925446840 36050869377925450938 := by
  have h0 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := by constructor <;> decide
  have h1 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := bounds_mul h0 h0 (d := 0) (by decide) (by decide)
  have h2 : Bounds 64 1 1 27670116110564327424 27670116110564327424 := bounds_succ h1 (d := 1) (by decide) (by decide)
  have h3 : Bounds 64 2 3 20752587082923245568 20752587082923245568 := bounds_mul h2 h2 (d := 1) (by decide) (by decide)
  have h4 : Bounds 64 4 6 23346660468288651264 23346660468288651264 := bounds_mul h3 h3 (d := 0) (by decide) (by decide)
  have h5 : Bounds 64 8 12 29548117155177824256 29548117155177824256 := bounds_mul h4 h4 (d := 0) (by decide) (by decide)
  have h6 : Bounds 64 9 14 22161087866383368192 22161087866383368192 := bounds_succ h5 (d := 2) (by decide) (by decide)
  have h7 : Bounds 64 18 28 26623333280885243904 26623333280885243904 := bounds_mul h6 h6 (d := 0) (by decide) (by decide)
  have h8 : Bounds 64 36 57 19212113318015887488 19212113318015887488 := bounds_mul h7 h7 (d := 1) (by decide) (by decide)
  have h9 : Bounds 64 37 58 28818169977023831232 28818169977023831232 := bounds_succ h8 (d := 1) (by decide) (by decide)
  have h10 : Bounds 64 74 117 22510393094471733389 22510393094471733390 := bounds_mul h9 h9 (d := 1) (by decide) (by decide)
  have h11 : Bounds 64 148 234 27469226831732272528 27469226831732272532 := bounds_mul h10 h10 (d := 0) (by decide) (by decide)
  have h12 : Bounds 64 149 236 20601920123799204396 20601920123799204399 := bounds_succ h11 (d := 2) (by decide) (by decide)
  have h13 : Bounds 64 298 472 23008890408596098595 23008890408596098603 := bounds_mul h12 h12 (d := 0) (by decide) (by decide)
  have h14 : Bounds 64 299 473 34513335612894147892 34513335612894147905 := bounds_succ h13 (d := 1) (by decide) (by decide)
  have h15 : Bounds 64 598 947 32286736628658849145 32286736628658849170 := bounds_mul h14 h14 (d := 1) (by decide) (by decide)
  have h16 : Bounds 64 599 949 24215052471494136858 24215052471494136878 := bounds_succ h15 (d := 2) (by decide) (by decide)
  have h17 : Bounds 64 1198 1898 31787114509433228328 31787114509433228382 := bounds_mul h16 h16 (d := 0) (by decide) (by decide)
  have h18 : Bounds 64 1199 1900 23840335882074921246 23840335882074921287 := bounds_succ h17 (d := 2) (by decide) (by decide)
  have h19 : Bounds 64 2398 3800 30810944885400267976 30810944885400268083 := bounds_mul h18 h18 (d := 0) (by decide) (by decide)
  have h20 : Bounds 64 4796 7601 25731216331128683081 25731216331128683261 := bounds_mul h19 h19 (d := 1) (by decide) (by decide)
  have h21 : Bounds 64 4797 7603 19298412248346512310 19298412248346512446 := bounds_succ h20 (d := 2) (by decide) (by decide)
  have h22 : Bounds 64 9594 15206 20189401111598826599 20189401111598826885 := bounds_mul h21 h21 (d := 0) (by decide) (by decide)
  have h23 : Bounds 64 19188 30412 22096686310402046832 22096686310402047459 := bounds_mul h22 h22 (d := 0) (by decide) (by decide)
  have h24 : Bounds 64 19189 30413 33145029465603070248 33145029465603071189 := bounds_succ h23 (d := 1) (by decide) (by decide)
  have h25 : Bounds 64 38378 60827 29777422343095747686 29777422343095749378 := bounds_mul h24 h24 (d := 1) (by decide) (by decide)
  have h26 : Bounds 64 76756 121655 24033912918616964560 24033912918616967292 := bounds_mul h25 h25 (d := 1) (by decide) (by decide)
  have h27 : Bounds 64 76757 121656 36050869377925446840 36050869377925450938 := bounds_succ h26 (d := 1) (by decide) (by decide)
  exact h27

set_option maxHeartbeats 1000000 in
private theorem bounds_81359 : Bounds 64 81359 128950 35986664012675866773 35986664012675872448 := by
  have h0 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := by constructor <;> decide
  have h1 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := bounds_mul h0 h0 (d := 0) (by decide) (by decide)
  have h2 : Bounds 64 1 1 27670116110564327424 27670116110564327424 := bounds_succ h1 (d := 1) (by decide) (by decide)
  have h3 : Bounds 64 2 3 20752587082923245568 20752587082923245568 := bounds_mul h2 h2 (d := 1) (by decide) (by decide)
  have h4 : Bounds 64 4 6 23346660468288651264 23346660468288651264 := bounds_mul h3 h3 (d := 0) (by decide) (by decide)
  have h5 : Bounds 64 8 12 29548117155177824256 29548117155177824256 := bounds_mul h4 h4 (d := 0) (by decide) (by decide)
  have h6 : Bounds 64 9 14 22161087866383368192 22161087866383368192 := bounds_succ h5 (d := 2) (by decide) (by decide)
  have h7 : Bounds 64 18 28 26623333280885243904 26623333280885243904 := bounds_mul h6 h6 (d := 0) (by decide) (by decide)
  have h8 : Bounds 64 19 30 19967499960663932928 19967499960663932928 := bounds_succ h7 (d := 2) (by decide) (by decide)
  have h9 : Bounds 64 38 60 21613627482767873424 21613627482767873424 := bounds_mul h8 h8 (d := 0) (by decide) (by decide)
  have h10 : Bounds 64 39 61 32420441224151810136 32420441224151810136 := bounds_succ h9 (d := 1) (by decide) (by decide)
  have h11 : Bounds 64 78 123 28489716260190787570 28489716260190787571 := bounds_mul h10 h10 (d := 1) (by decide) (by decide)
  have h12 : Bounds 64 79 125 21367287195143090677 21367287195143090679 := bounds_succ h11 (d := 2) (by decide) (by decide)
  have h13 : Bounds 64 158 250 24750219347945540777 24750219347945540783 := bounds_mul h12 h12 (d := 0) (by decide) (by decide)
  have h14 : Bounds 64 316 500 33207668265125566421 33207668265125566438 := bounds_mul h13 h13 (d := 0) (by decide) (by decide)
  have h15 : Bounds 64 317 502 24905751198844174815 24905751198844174829 := bounds_succ h14 (d := 2) (by decide) (by decide)
  have h16 : Bounds 64 634 1004 33626337542286367084 33626337542286367123 := bounds_mul h15 h15 (d := 0) (by decide) (by decide)
  have h17 : Bounds 64 635 1006 25219753156714775313 25219753156714775343 := bounds_succ h16 (d := 2) (by decide) (by decide)
  have h18 : Bounds 64 1270 2012 34479577899717730530 34479577899717730613 := bounds_mul h17 h17 (d := 0) (by decide) (by decide)
  have h19 : Bounds 64 1271 2014 25859683424788297897 25859683424788297960 := bounds_succ h18 (d := 2) (by decide) (by decide)
  have h20 : Bounds 64 2542 4028 36251558766044809310 36251558766044809487 := bounds_mul h19 h19 (d := 0) (by decide) (by decide)
  have h21 : Bounds 64 5084 8057 35620798654678952105 35620798654678952454 := bounds_mul h20 h20 (d := 1) (by decide) (by decide)
  have h22 : Bounds 64 10168 16115 34392012263170623444 34392012263170624119 := bounds_mul h21 h21 (d := 1) (by decide) (by decide)
  have h23 : Bounds 64 10169 16117 25794009197377967583 25794009197377968090 := bounds_succ h22 (d := 2) (by decide) (by decide)
  have h24 : Bounds 64 20338 32234 36067660927906196811 36067660927906198230 := bounds_mul h23 h23 (d := 0) (by decide) (by decide)
  have h25 : Bounds 64 20339 32236 27050745695929647608 27050745695929648673 := bounds_succ h24 (d := 2) (by decide) (by decide)
  have h26 : Bounds 64 40678 64473 19833929494060205299 19833929494060206862 := bounds_mul h25 h25 (d := 1) (by decide) (by decide)
  have h27 : Bounds 64 40679 64474 29750894241090307948 29750894241090310293 := bounds_succ h26 (d := 1) (by decide) (by decide)
  have h28 : Bounds 64 81358 128949 23991109341783911182 23991109341783914965 := bounds_mul h27 h27 (d := 1) (by decide) (by decide)
  have h29 : Bounds 64 81359 128950 35986664012675866773 35986664012675872448 := bounds_succ h28 (d := 1) (by decide) (by decide)
  exact h29

set_option maxHeartbeats 1000000 in
private theorem bounds_98849 : Bounds 64 98849 156671 35840729015244429804 35840729015244436461 := by
  have h0 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := by constructor <;> decide
  have h1 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := bounds_mul h0 h0 (d := 0) (by decide) (by decide)
  have h2 : Bounds 64 1 1 27670116110564327424 27670116110564327424 := bounds_succ h1 (d := 1) (by decide) (by decide)
  have h3 : Bounds 64 2 3 20752587082923245568 20752587082923245568 := bounds_mul h2 h2 (d := 1) (by decide) (by decide)
  have h4 : Bounds 64 3 4 31128880624384868352 31128880624384868352 := bounds_succ h3 (d := 1) (by decide) (by decide)
  have h5 : Bounds 64 6 9 26264993026824732672 26264993026824732672 := bounds_mul h4 h4 (d := 1) (by decide) (by decide)
  have h6 : Bounds 64 12 19 18698417887260966912 18698417887260966912 := bounds_mul h5 h5 (d := 1) (by decide) (by decide)
  have h7 : Bounds 64 24 38 18953525353286467584 18953525353286467584 := bounds_mul h6 h6 (d := 0) (by decide) (by decide)
  have h8 : Bounds 64 48 76 19474229266814577603 19474229266814577604 := bounds_mul h7 h7 (d := 0) (by decide) (by decide)
  have h9 : Bounds 64 96 152 20558945471410390275 20558945471410390278 := bounds_mul h8 h8 (d := 0) (by decide) (by decide)
  have h10 : Bounds 64 192 304 22912999562823600222 22912999562823600229 := bounds_mul h9 h9 (d := 0) (by decide) (by decide)
  have h11 : Bounds 64 193 305 34369499344235400333 34369499344235400344 := bounds_succ h10 (d := 1) (by decide) (by decide)
  have h12 : Bounds 64 386 611 32018183817515591586 32018183817515591608 := bounds_mul h11 h11 (d := 1) (by decide) (by decide)
  have h13 : Bounds 64 772 1223 27787128473075349800 27787128473075349839 := bounds_mul h12 h12 (d := 1) (by decide) (by decide)
  have h14 : Bounds 64 1544 2447 20928476746192649145 20928476746192649205 := bounds_mul h13 h13 (d := 1) (by decide) (by decide)
  have h15 : Bounds 64 3088 4894 23744089318188634137 23744089318188634274 := bounds_mul h14 h14 (d := 0) (by decide) (by decide)
  have h16 : Bounds 64 3089 4895 35616133977282951205 35616133977282951411 := bounds_succ h15 (d := 1) (by decide) (by decide)
  have h17 : Bounds 64 6178 9791 34383005326551322036 34383005326551322434 := bounds_mul h16 h16 (d := 1) (by decide) (by decide)
  have h18 : Bounds 64 12356 19583 32043352760840998680 32043352760840999423 := bounds_mul h17 h17 (d := 1) (by decide) (by decide)
  have h19 : Bounds 64 24712 39167 27830831610524334650 27830831610524335941 := bounds_mul h18 h18 (d := 1) (by decide) (by decide)
  have h20 : Bounds 64 49424 78335 20994360442102702284 20994360442102704233 := bounds_mul h19 h19 (d := 1) (by decide) (by decide)
  have h21 : Bounds 64 98848 156670 23893819343496286536 23893819343496290974 := bounds_mul h20 h20 (d := 0) (by decide) (by decide)
  have h22 : Bounds 64 98849 156671 35840729015244429804 35840729015244436461 := bounds_succ h21 (d := 1) (by decide) (by decide)
  exact h22

set_option maxHeartbeats 1000000 in
private theorem bounds_102121 : Bounds 64 102121 161857 35773774421832610144 35773774421832619383 := by
  have h0 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := by constructor <;> decide
  have h1 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := bounds_mul h0 h0 (d := 0) (by decide) (by decide)
  have h2 : Bounds 64 1 1 27670116110564327424 27670116110564327424 := bounds_succ h1 (d := 1) (by decide) (by decide)
  have h3 : Bounds 64 2 3 20752587082923245568 20752587082923245568 := bounds_mul h2 h2 (d := 1) (by decide) (by decide)
  have h4 : Bounds 64 3 4 31128880624384868352 31128880624384868352 := bounds_succ h3 (d := 1) (by decide) (by decide)
  have h5 : Bounds 64 6 9 26264993026824732672 26264993026824732672 := bounds_mul h4 h4 (d := 1) (by decide) (by decide)
  have h6 : Bounds 64 12 19 18698417887260966912 18698417887260966912 := bounds_mul h5 h5 (d := 1) (by decide) (by decide)
  have h7 : Bounds 64 24 38 18953525353286467584 18953525353286467584 := bounds_mul h6 h6 (d := 0) (by decide) (by decide)
  have h8 : Bounds 64 48 76 19474229266814577603 19474229266814577604 := bounds_mul h7 h7 (d := 0) (by decide) (by decide)
  have h9 : Bounds 64 49 77 29211343900221866404 29211343900221866406 := bounds_succ h8 (d := 1) (by decide) (by decide)
  have h10 : Bounds 64 98 155 23128813655336689059 23128813655336689063 := bounds_mul h9 h9 (d := 1) (by decide) (by decide)
  have h11 : Bounds 64 99 156 34693220483005033588 34693220483005033595 := bounds_succ h10 (d := 1) (by decide) (by decide)
  have h12 : Bounds 64 198 313 32624173205660946408 32624173205660946422 := bounds_mul h11 h11 (d := 1) (by decide) (by decide)
  have h13 : Bounds 64 199 315 24468129904245709806 24468129904245709817 := bounds_succ h12 (d := 2) (by decide) (by decide)
  have h14 : Bounds 64 398 630 32455016376808745396 32455016376808745426 := bounds_mul h13 h13 (d := 0) (by decide) (by decide)
  have h15 : Bounds 64 796 1261 28550515034252997178 28550515034252997231 := bounds_mul h14 h14 (d := 1) (by decide) (by decide)
  have h16 : Bounds 64 797 1263 21412886275689747883 21412886275689747924 := bounds_succ h15 (d := 2) (by decide) (by decide)
  have h17 : Bounds 64 1594 2526 24855968989622235358 24855968989622235455 := bounds_mul h16 h16 (d := 0) (by decide) (by decide)
  have h18 : Bounds 64 1595 2528 18641976742216676518 18641976742216676592 := bounds_succ h17 (d := 2) (by decide) (by decide)
  have h19 : Bounds 64 3190 5056 18839275672103051314 18839275672103051465 := bounds_mul h18 h18 (d := 0) (by decide) (by decide)
  have h20 : Bounds 64 3191 5057 28258913508154576971 28258913508154577198 := bounds_succ h19 (d := 1) (by decide) (by decide)
  have h21 : Bounds 64 6382 10115 21645180023923143080 21645180023923143428 := bounds_mul h20 h20 (d := 1) (by decide) (by decide)
  have h22 : Bounds 64 12764 20230 25398184980284469176 25398184980284469994 := bounds_mul h21 h21 (d := 0) (by decide) (by decide)
  have h23 : Bounds 64 12765 20232 19048638735213351882 19048638735213352496 := bounds_succ h22 (d := 2) (by decide) (by decide)
  have h24 : Bounds 64 25530 40464 19670172482189319275 19670172482189320544 := bounds_mul h23 h23 (d := 0) (by decide) (by decide)
  have h25 : Bounds 64 51060 80928 20974741338256721435 20974741338256724143 := bounds_mul h24 h24 (d := 0) (by decide) (by decide)
  have h26 : Bounds 64 102120 161856 23849182947888406763 23849182947888412922 := bounds_mul h25 h25 (d := 0) (by decide) (by decide)
  have h27 : Bounds 64 102121 161857 35773774421832610144 35773774421832619383 := bounds_succ h26 (d := 1) (by decide) (by decide)
  exact h27

set_option maxHeartbeats 1000000 in
private theorem bounds_103451 : Bounds 64 103451 163965 35776897902792977136 35776897902792983919 := by
  have h0 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := by constructor <;> decide
  have h1 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := bounds_mul h0 h0 (d := 0) (by decide) (by decide)
  have h2 : Bounds 64 1 1 27670116110564327424 27670116110564327424 := bounds_succ h1 (d := 1) (by decide) (by decide)
  have h3 : Bounds 64 2 3 20752587082923245568 20752587082923245568 := bounds_mul h2 h2 (d := 1) (by decide) (by decide)
  have h4 : Bounds 64 3 4 31128880624384868352 31128880624384868352 := bounds_succ h3 (d := 1) (by decide) (by decide)
  have h5 : Bounds 64 6 9 26264993026824732672 26264993026824732672 := bounds_mul h4 h4 (d := 1) (by decide) (by decide)
  have h6 : Bounds 64 12 19 18698417887260966912 18698417887260966912 := bounds_mul h5 h5 (d := 1) (by decide) (by decide)
  have h7 : Bounds 64 24 38 18953525353286467584 18953525353286467584 := bounds_mul h6 h6 (d := 0) (by decide) (by decide)
  have h8 : Bounds 64 25 39 28430288029929701376 28430288029929701376 := bounds_succ h7 (d := 1) (by decide) (by decide)
  have h9 : Bounds 64 50 79 21908507925166399803 21908507925166399804 := bounds_mul h8 h8 (d := 1) (by decide) (by decide)
  have h10 : Bounds 64 100 158 26019915362253775191 26019915362253775194 := bounds_mul h9 h9 (d := 0) (by decide) (by decide)
  have h11 : Bounds 64 101 160 19514936521690331393 19514936521690331396 := bounds_succ h10 (d := 2) (by decide) (by decide)
  have h12 : Bounds 64 202 320 20644984606707317648 20644984606707317655 := bounds_mul h11 h11 (d := 0) (by decide) (by decide)
  have h13 : Bounds 64 404 640 23105182557317944719 23105182557317944735 := bounds_mul h12 h12 (d := 0) (by decide) (by decide)
  have h14 : Bounds 64 808 1280 28940037270199674742 28940037270199674783 := bounds_mul h13 h13 (d := 0) (by decide) (by decide)
  have h15 : Bounds 64 1616 2561 22701181136734983592 22701181136734983658 := bounds_mul h14 h14 (d := 1) (by decide) (by decide)
  have h16 : Bounds 64 3232 5122 27936833890232376086 27936833890232376250 := bounds_mul h15 h15 (d := 0) (by decide) (by decide)
  have h17 : Bounds 64 6464 10245 21154591961916023230 21154591961916023479 := bounds_mul h16 h16 (d := 1) (by decide) (by decide)
  have h18 : Bounds 64 6465 10246 31731887942874034845 31731887942874035219 := bounds_succ h17 (d := 1) (by decide) (by decide)
  have h19 : Bounds 64 12930 20493 27292423757701898814 27292423757701899458 := bounds_mul h18 h18 (d := 1) (by decide) (by decide)
  have h20 : Bounds 64 12931 20495 20469317818276424110 20469317818276424594 := bounds_succ h19 (d := 2) (by decide) (by decide)
  have h21 : Bounds 64 25862 40990 22713654521979348586 22713654521979349661 := bounds_mul h20 h20 (d := 0) (by decide) (by decide)
  have h22 : Bounds 64 51724 81980 27967542655894063545 27967542655894066194 := bounds_mul h21 h21 (d := 0) (by decide) (by decide)
  have h23 : Bounds 64 51725 81982 20975656991920547658 20975656991920549646 := bounds_succ h22 (d := 2) (by decide) (by decide)
  have h24 : Bounds 64 103450 163964 23851265268528651424 23851265268528655946 := bounds_mul h23 h23 (d := 0) (by decide) (by decide)
  have h25 : Bounds 64 103451 163965 35776897902792977136 35776897902792983919 := bounds_succ h24 (d := 1) (by decide) (by decide)
  exact h25

set_option maxHeartbeats 1000000 in
private theorem bounds_106417 : Bounds 64 106417 168666 35746585440948764820 35746585440948775665 := by
  have h0 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := by constructor <;> decide
  have h1 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := bounds_mul h0 h0 (d := 0) (by decide) (by decide)
  have h2 : Bounds 64 1 1 27670116110564327424 27670116110564327424 := bounds_succ h1 (d := 1) (by decide) (by decide)
  have h3 : Bounds 64 2 3 20752587082923245568 20752587082923245568 := bounds_mul h2 h2 (d := 1) (by decide) (by decide)
  have h4 : Bounds 64 3 4 31128880624384868352 31128880624384868352 := bounds_succ h3 (d := 1) (by decide) (by decide)
  have h5 : Bounds 64 6 9 26264993026824732672 26264993026824732672 := bounds_mul h4 h4 (d := 1) (by decide) (by decide)
  have h6 : Bounds 64 12 19 18698417887260966912 18698417887260966912 := bounds_mul h5 h5 (d := 1) (by decide) (by decide)
  have h7 : Bounds 64 24 38 18953525353286467584 18953525353286467584 := bounds_mul h6 h6 (d := 0) (by decide) (by decide)
  have h8 : Bounds 64 25 39 28430288029929701376 28430288029929701376 := bounds_succ h7 (d := 1) (by decide) (by decide)
  have h9 : Bounds 64 50 79 21908507925166399803 21908507925166399804 := bounds_mul h8 h8 (d := 1) (by decide) (by decide)
  have h10 : Bounds 64 51 80 32862761887749599704 32862761887749599706 := bounds_succ h9 (d := 1) (by decide) (by decide)
  have h11 : Bounds 64 102 161 29272404782535497089 29272404782535497094 := bounds_mul h10 h10 (d := 1) (by decide) (by decide)
  have h12 : Bounds 64 103 163 21954303586901622816 21954303586901622821 := bounds_succ h11 (d := 2) (by decide) (by decide)
  have h13 : Bounds 64 206 326 26128808642863948896 26128808642863948909 := bounds_mul h12 h12 (d := 0) (by decide) (by decide)
  have h14 : Bounds 64 207 328 19596606482147961672 19596606482147961682 := bounds_succ h13 (d := 2) (by decide) (by decide)
  have h15 : Bounds 64 414 656 20818144604905201987 20818144604905202010 := bounds_mul h14 h14 (d := 0) (by decide) (by decide)
  have h16 : Bounds 64 415 657 31227216907357802980 31227216907357803015 := bounds_succ h15 (d := 1) (by decide) (by decide)
  have h17 : Bounds 64 830 1315 26431197610882158391 26431197610882158451 := bounds_mul h16 h16 (d := 1) (by decide) (by decide)
  have h18 : Bounds 64 831 1317 19823398208161618793 19823398208161618839 := bounds_succ h17 (d := 2) (by decide) (by decide)
  have h19 : Bounds 64 1662 2634 21302790072281925430 21302790072281925530 := bounds_mul h18 h18 (d := 0) (by decide) (by decide)
  have h20 : Bounds 64 3324 5268 24601027858920936340 24601027858920936572 := bounds_mul h19 h19 (d := 0) (by decide) (by decide)
  have h21 : Bounds 64 3325 5270 18450770894190702255 18450770894190702429 := bounds_succ h20 (d := 2) (by decide) (by decide)
  have h22 : Bounds 64 6650 10540 18454798593704115857 18454798593704116206 := bounds_mul h21 h21 (d := 0) (by decide) (by decide)
  have h23 : Bounds 64 6651 10541 27682197890556173785 27682197890556174309 := bounds_succ h22 (d := 1) (by decide) (by decide)
  have h24 : Bounds 64 13302 21083 20770713709419740663 20770713709419741450 := bounds_mul h23 h23 (d := 1) (by decide) (by decide)
  have h25 : Bounds 64 26604 42166 23387463189969879660 23387463189969881433 := bounds_mul h24 h24 (d := 0) (by decide) (by decide)
  have h26 : Bounds 64 53208 84332 29651489296788534529 29651489296788539026 := bounds_mul h25 h25 (d := 0) (by decide) (by decide)
  have h27 : Bounds 64 106416 168665 23831056960632509880 23831056960632517110 := bounds_mul h26 h26 (d := 1) (by decide) (by decide)
  have h28 : Bounds 64 106417 168666 35746585440948764820 35746585440948775665 := bounds_succ h27 (d := 1) (by decide) (by decide)
  exact h28

set_option maxHeartbeats 1000000 in
private theorem bounds_107747 : Bounds 64 107747 170774 35749706547983950335 35749706547983955882 := by
  have h0 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := by constructor <;> decide
  have h1 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := bounds_mul h0 h0 (d := 0) (by decide) (by decide)
  have h2 : Bounds 64 1 1 27670116110564327424 27670116110564327424 := bounds_succ h1 (d := 1) (by decide) (by decide)
  have h3 : Bounds 64 2 3 20752587082923245568 20752587082923245568 := bounds_mul h2 h2 (d := 1) (by decide) (by decide)
  have h4 : Bounds 64 3 4 31128880624384868352 31128880624384868352 := bounds_succ h3 (d := 1) (by decide) (by decide)
  have h5 : Bounds 64 6 9 26264993026824732672 26264993026824732672 := bounds_mul h4 h4 (d := 1) (by decide) (by decide)
  have h6 : Bounds 64 12 19 18698417887260966912 18698417887260966912 := bounds_mul h5 h5 (d := 1) (by decide) (by decide)
  have h7 : Bounds 64 13 20 28047626830891450368 28047626830891450368 := bounds_succ h6 (d := 1) (by decide) (by decide)
  have h8 : Bounds 64 26 41 21322716022447276032 21322716022447276032 := bounds_mul h7 h7 (d := 1) (by decide) (by decide)
  have h9 : Bounds 64 52 82 24647071415812199779 24647071415812199780 := bounds_mul h8 h8 (d := 0) (by decide) (by decide)
  have h10 : Bounds 64 104 164 32931455380352434228 32931455380352434232 := bounds_mul h9 h9 (d := 0) (by decide) (by decide)
  have h11 : Bounds 64 105 166 24698591535264325671 24698591535264325674 := bounds_succ h10 (d := 2) (by decide) (by decide)
  have h12 : Bounds 64 210 332 33069273438624685329 33069273438624685338 := bounds_mul h11 h11 (d := 0) (by decide) (by decide)
  have h13 : Bounds 64 420 665 29641459798781039562 29641459798781039579 := bounds_mul h12 h12 (d := 1) (by decide) (by decide)
  have h14 : Bounds 64 840 1331 23814938167190255316 23814938167190255344 := bounds_mul h13 h13 (d := 1) (by decide) (by decide)
  have h15 : Bounds 64 841 1332 35722407250785382974 35722407250785383016 := bounds_succ h14 (d := 1) (by decide) (by decide)
  have h16 : Bounds 64 1682 2665 34588499051430393111 34588499051430393193 := bounds_mul h15 h15 (d := 1) (by decide) (by decide)
  have h17 : Bounds 64 1683 2667 25941374288572794833 25941374288572794895 := bounds_succ h16 (d := 2) (by decide) (by decide)
  have h18 : Bounds 64 3366 5334 36480958227144617164 36480958227144617339 := bounds_mul h17 h17 (d := 0) (by decide) (by decide)
  have h19 : Bounds 64 3367 5336 27360718670358462873 27360718670358463005 := bounds_succ h18 (d := 2) (by decide) (by decide)
  have h20 : Bounds 64 6734 10673 20291085602077215618 20291085602077215814 := bounds_mul h19 h19 (d := 1) (by decide) (by decide)
  have h21 : Bounds 64 13468 21346 22319828001388253976 22319828001388254408 := bounds_mul h20 h20 (d := 0) (by decide) (by decide)
  have h22 : Bounds 64 26936 42692 27006105794114518581 27006105794114519627 := bounds_mul h21 h21 (d := 0) (by decide) (by decide)
  have h23 : Bounds 64 53872 85385 19768522489623315491 19768522489623317024 := bounds_mul h22 h22 (d := 1) (by decide) (by decide)
  have h24 : Bounds 64 53873 85386 29652783734434973236 29652783734434975536 := bounds_succ h23 (d := 1) (by decide) (by decide)
  have h25 : Bounds 64 107746 170773 23833137698655966890 23833137698655970588 := bounds_mul h24 h24 (d := 1) (by decide) (by decide)
  have h26 : Bounds 64 107747 170774 35749706547983950335 35749706547983955882 := bounds_succ h25 (d := 1) (by decide) (by decide)
  exact h26

set_option maxHeartbeats 1000000 in
private theorem bounds_112349 : Bounds 64 112349 178068 35686037543433283011 35686037543433292470 := by
  have h0 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := by constructor <;> decide
  have h1 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := bounds_mul h0 h0 (d := 0) (by decide) (by decide)
  have h2 : Bounds 64 1 1 27670116110564327424 27670116110564327424 := bounds_succ h1 (d := 1) (by decide) (by decide)
  have h3 : Bounds 64 2 3 20752587082923245568 20752587082923245568 := bounds_mul h2 h2 (d := 1) (by decide) (by decide)
  have h4 : Bounds 64 3 4 31128880624384868352 31128880624384868352 := bounds_succ h3 (d := 1) (by decide) (by decide)
  have h5 : Bounds 64 6 9 26264993026824732672 26264993026824732672 := bounds_mul h4 h4 (d := 1) (by decide) (by decide)
  have h6 : Bounds 64 12 19 18698417887260966912 18698417887260966912 := bounds_mul h5 h5 (d := 1) (by decide) (by decide)
  have h7 : Bounds 64 13 20 28047626830891450368 28047626830891450368 := bounds_succ h6 (d := 1) (by decide) (by decide)
  have h8 : Bounds 64 26 41 21322716022447276032 21322716022447276032 := bounds_mul h7 h7 (d := 1) (by decide) (by decide)
  have h9 : Bounds 64 27 42 31984074033670914048 31984074033670914048 := bounds_succ h8 (d := 1) (by decide) (by decide)
  have h10 : Bounds 64 54 85 27727955342788724751 27727955342788724752 := bounds_mul h9 h9 (d := 1) (by decide) (by decide)
  have h11 : Bounds 64 108 171 20839436607879274784 20839436607879274787 := bounds_mul h10 h10 (d := 1) (by decide) (by decide)
  have h12 : Bounds 64 109 172 31259154911818912176 31259154911818912181 := bounds_succ h11 (d := 1) (by decide) (by decide)
  have h13 : Bounds 64 218 345 26485290897316474661 26485290897316474671 := bounds_mul h12 h12 (d := 1) (by decide) (by decide)
  have h14 : Bounds 64 219 347 19863968172987355995 19863968172987356004 := bounds_succ h13 (d := 2) (by decide) (by decide)
  have h15 : Bounds 64 438 694 21390074584479614995 21390074584479615016 := bounds_mul h14 h14 (d := 0) (by decide) (by decide)
  have h16 : Bounds 64 876 1388 24803037809891001816 24803037809891001865 := bounds_mul h15 h15 (d := 0) (by decide) (by decide)
  have h17 : Bounds 64 877 1390 18602278357418251362 18602278357418251399 := bounds_succ h16 (d := 2) (by decide) (by decide)
  have h18 : Bounds 64 1754 2780 18759124033170561415 18759124033170561491 := bounds_mul h17 h17 (d := 0) (by decide) (by decide)
  have h19 : Bounds 64 1755 2781 28138686049755842122 28138686049755842237 := bounds_succ h18 (d := 1) (by decide) (by decide)
  have h20 : Bounds 64 3510 5563 21461393117476577743 21461393117476577919 := bounds_mul h19 h19 (d := 1) (by decide) (by decide)
  have h21 : Bounds 64 7020 11126 24968709529575443580 24968709529575443991 := bounds_mul h20 h20 (d := 0) (by decide) (by decide)
  have h22 : Bounds 64 7021 11128 18726532147181582685 18726532147181582994 := bounds_succ h21 (d := 2) (by decide) (by decide)
  have h23 : Bounds 64 14042 22256 19010563862010830710 19010563862010831339 := bounds_mul h22 h22 (d := 0) (by decide) (by decide)
  have h24 : Bounds 64 14043 22257 28515845793016246065 28515845793016247009 := bounds_succ h23 (d := 1) (by decide) (by decide)
  have h25 : Bounds 64 28086 44515 22040568732397475190 22040568732397476650 := bounds_mul h24 h24 (d := 1) (by decide) (by decide)
  have h26 : Bounds 64 28087 44516 33060853098596212785 33060853098596214975 := bounds_succ h25 (d := 1) (by decide) (by decide)
  have h27 : Bounds 64 56174 89033 29626366670439682949 29626366670439686875 := bounds_mul h26 h26 (d := 1) (by decide) (by decide)
  have h28 : Bounds 64 112348 178067 23790691695622188674 23790691695622194980 := bounds_mul h27 h27 (d := 1) (by decide) (by decide)
  have h29 : Bounds 64 112349 178068 35686037543433283011 35686037543433292470 := bounds_succ h28 (d := 1) (by decide) (by decide)
  exact h29

set_option maxHeartbeats 1000000 in
private theorem bounds_119611 : Bounds 64 119611 189578 35628702745377020667 35628702745377025376 := by
  have h0 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := by constructor <;> decide
  have h1 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := bounds_mul h0 h0 (d := 0) (by decide) (by decide)
  have h2 : Bounds 64 1 1 27670116110564327424 27670116110564327424 := bounds_succ h1 (d := 1) (by decide) (by decide)
  have h3 : Bounds 64 2 3 20752587082923245568 20752587082923245568 := bounds_mul h2 h2 (d := 1) (by decide) (by decide)
  have h4 : Bounds 64 3 4 31128880624384868352 31128880624384868352 := bounds_succ h3 (d := 1) (by decide) (by decide)
  have h5 : Bounds 64 6 9 26264993026824732672 26264993026824732672 := bounds_mul h4 h4 (d := 1) (by decide) (by decide)
  have h6 : Bounds 64 7 11 19698744770118549504 19698744770118549504 := bounds_succ h5 (d := 2) (by decide) (by decide)
  have h7 : Bounds 64 14 22 21035720123168587776 21035720123168587776 := bounds_mul h6 h6 (d := 0) (by decide) (by decide)
  have h8 : Bounds 64 28 44 23988055525253185536 23988055525253185536 := bounds_mul h7 h7 (d := 0) (by decide) (by decide)
  have h9 : Bounds 64 29 45 35982083287879778304 35982083287879778304 := bounds_succ h8 (d := 1) (by decide) (by decide)
  have h10 : Bounds 64 58 91 35093193480716979763 35093193480716979764 := bounds_mul h9 h9 (d := 1) (by decide) (by decide)
  have h11 : Bounds 64 116 183 33380747945384746548 33380747945384746551 := bounds_mul h10 h10 (d := 1) (by decide) (by decide)
  have h12 : Bounds 64 232 367 30202466325246544242 30202466325246544248 := bounds_mul h11 h11 (d := 1) (by decide) (by decide)
  have h13 : Bounds 64 233 369 22651849743934908181 22651849743934908186 := bounds_succ h12 (d := 2) (by decide) (by decide)
  have h14 : Bounds 64 466 738 27815548086509596919 27815548086509596932 := bounds_mul h13 h13 (d := 0) (by decide) (by decide)
  have h15 : Bounds 64 467 740 20861661064882197689 20861661064882197699 := bounds_succ h14 (d := 2) (by decide) (by decide)
  have h16 : Bounds 64 934 1480 23592721872597835142 23592721872597835165 := bounds_mul h15 h15 (d := 0) (by decide) (by decide)
  have h17 : Bounds 64 1868 2960 30174242301710612476 30174242301710612536 := bounds_mul h16 h16 (d := 0) (by decide) (by decide)
  have h18 : Bounds 64 3736 5921 24678742623744983238 24678742623744983337 := bounds_mul h17 h17 (d := 1) (by decide) (by decide)
  have h19 : Bounds 64 3737 5923 18509056967808737428 18509056967808737503 := bounds_succ h18 (d := 2) (by decide) (by decide)
  have h20 : Bounds 64 7474 11846 18571580354163656883 18571580354163657035 := bounds_mul h19 h19 (d := 0) (by decide) (by decide)
  have h21 : Bounds 64 7475 11847 27857370531245485324 27857370531245485553 := bounds_succ h20 (d := 1) (by decide) (by decide)
  have h22 : Bounds 64 14950 23695 21034419131480037015 21034419131480037361 := bounds_mul h21 h21 (d := 1) (by decide) (by decide)
  have h23 : Bounds 64 14951 23696 31551628697220055522 31551628697220056042 := bounds_succ h22 (d := 1) (by decide) (by decide)
  have h24 : Bounds 64 29902 47393 26983224504806847735 26983224504806848625 := bounds_mul h23 h23 (d := 1) (by decide) (by decide)
  have h25 : Bounds 64 59804 94787 19735038383128401751 19735038383128403054 := bounds_mul h24 h24 (d := 1) (by decide) (by decide)
  have h26 : Bounds 64 59805 94788 29602557574692602626 29602557574692604581 := bounds_succ h25 (d := 1) (by decide) (by decide)
  have h27 : Bounds 64 119610 189577 23752468496918013778 23752468496918016917 := bounds_mul h26 h26 (d := 1) (by decide) (by decide)
  have h28 : Bounds 64 119611 189578 35628702745377020667 35628702745377025376 := bounds_succ h27 (d := 1) (by decide) (by decide)
  exact h28

set_option maxHeartbeats 1000000 in
private theorem bounds_120941 : Bounds 64 120941 191686 35631813559834436070 35631813559834441851 := by
  have h0 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := by constructor <;> decide
  have h1 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := bounds_mul h0 h0 (d := 0) (by decide) (by decide)
  have h2 : Bounds 64 1 1 27670116110564327424 27670116110564327424 := bounds_succ h1 (d := 1) (by decide) (by decide)
  have h3 : Bounds 64 2 3 20752587082923245568 20752587082923245568 := bounds_mul h2 h2 (d := 1) (by decide) (by decide)
  have h4 : Bounds 64 3 4 31128880624384868352 31128880624384868352 := bounds_succ h3 (d := 1) (by decide) (by decide)
  have h5 : Bounds 64 6 9 26264993026824732672 26264993026824732672 := bounds_mul h4 h4 (d := 1) (by decide) (by decide)
  have h6 : Bounds 64 7 11 19698744770118549504 19698744770118549504 := bounds_succ h5 (d := 2) (by decide) (by decide)
  have h7 : Bounds 64 14 22 21035720123168587776 21035720123168587776 := bounds_mul h6 h6 (d := 0) (by decide) (by decide)
  have h8 : Bounds 64 28 44 23988055525253185536 23988055525253185536 := bounds_mul h7 h7 (d := 0) (by decide) (by decide)
  have h9 : Bounds 64 29 45 35982083287879778304 35982083287879778304 := bounds_succ h8 (d := 1) (by decide) (by decide)
  have h10 : Bounds 64 58 91 35093193480716979763 35093193480716979764 := bounds_mul h9 h9 (d := 1) (by decide) (by decide)
  have h11 : Bounds 64 59 93 26319895110537734822 26319895110537734823 := bounds_succ h10 (d := 2) (by decide) (by decide)
  have h12 : Bounds 64 118 187 18776670719278919933 18776670719278919935 := bounds_mul h11 h11 (d := 1) (by decide) (by decide)
  have h13 : Bounds 64 236 374 19112498221445078777 19112498221445078782 := bounds_mul h12 h12 (d := 0) (by decide) (by decide)
  have h14 : Bounds 64 472 748 19802279838931148586 19802279838931148598 := bounds_mul h13 h13 (d := 0) (by decide) (by decide)
  have h15 : Bounds 64 944 1496 21257425443344567369 21257425443344567395 := bounds_mul h14 h14 (d := 0) (by decide) (by decide)
  have h16 : Bounds 64 1888 2992 24496362863480788461 24496362863480788522 := bounds_mul h15 h15 (d := 0) (by decide) (by decide)
  have h17 : Bounds 64 1889 2993 36744544295221182691 36744544295221182783 := bounds_succ h16 (d := 1) (by decide) (by decide)
  have h18 : Bounds 64 3778 5987 36596201748896507640 36596201748896507824 := bounds_mul h17 h17 (d := 1) (by decide) (by decide)
  have h19 : Bounds 64 3779 5989 27447151311672380730 27447151311672380868 := bounds_succ h18 (d := 2) (by decide) (by decide)
  have h20 : Bounds 64 7558 11979 20419487366323736427 20419487366323736633 := bounds_mul h19 h19 (d := 1) (by decide) (by decide)
  have h21 : Bounds 64 15116 23958 22603201011375387986 22603201011375388443 := bounds_mul h20 h20 (d := 0) (by decide) (by decide)
  have h22 : Bounds 64 15117 23959 33904801517063081979 33904801517063082665 := bounds_succ h21 (d := 1) (by decide) (by decide)
  have h23 : Bounds 64 30234 47919 31158223947763508632 31158223947763509894 := bounds_mul h22 h22 (d := 1) (by decide) (by decide)
  have h24 : Bounds 64 30235 47921 23368667960822631474 23368667960822632421 := bounds_succ h23 (d := 2) (by decide) (by decide)
  have h25 : Bounds 64 60470 95842 29603849876221606623 29603849876221609024 := bounds_mul h24 h24 (d := 0) (by decide) (by decide)
  have h26 : Bounds 64 120940 191685 23754542373222957380 23754542373222961234 := bounds_mul h25 h25 (d := 1) (by decide) (by decide)
  have h27 : Bounds 64 120941 191686 35631813559834436070 35631813559834441851 := bounds_succ h26 (d := 1) (by decide) (by decide)
  exact h27

set_option maxHeartbeats 1000000 in
private theorem bounds_124213 : Bounds 64 124213 196872 35565249244459888647 35565249244459896255 := by
  have h0 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := by constructor <;> decide
  have h1 : Bounds 64 0 0 18446744073709551616 18446744073709551616 := bounds_mul h0 h0 (d := 0) (by decide) (by decide)
  have h2 : Bounds 64 1 1 27670116110564327424 27670116110564327424 := bounds_succ h1 (d := 1) (by decide) (by decide)
  have h3 : Bounds 64 2 3 20752587082923245568 20752587082923245568 := bounds_mul h2 h2 (d := 1) (by decide) (by decide)
  have h4 : Bounds 64 3 4 31128880624384868352 31128880624384868352 := bounds_succ h3 (d := 1) (by decide) (by decide)
  have h5 : Bounds 64 6 9 26264993026824732672 26264993026824732672 := bounds_mul h4 h4 (d := 1) (by decide) (by decide)
  have h6 : Bounds 64 7 11 19698744770118549504 19698744770118549504 := bounds_succ h5 (d := 2) (by decide) (by decide)
  have h7 : Bounds 64 14 22 21035720123168587776 21035720123168587776 := bounds_mul h6 h6 (d := 0) (by decide) (by decide)
  have h8 : Bounds 64 15 23 31553580184752881664 31553580184752881664 := bounds_succ h7 (d := 1) (by decide) (by decide)
  have h9 : Bounds 64 30 47 26986562465909833728 26986562465909833728 := bounds_mul h8 h8 (d := 1) (by decide) (by decide)
  have h10 : Bounds 64 60 95 19739921332903301117 19739921332903301118 := bounds_mul h9 h9 (d := 1) (by decide) (by decide)
  have h11 : Bounds 64 120 190 21123754559188784925 21123754559188784928 := bounds_mul h10 h10 (d := 0) (by decide) (by decide)
  have h12 : Bounds 64 121 191 31685631838783177387 31685631838783177392 := bounds_succ h11 (d := 1) (by decide) (by decide)
  have h13 : Bounds 64 242 383 27212912506705981306 27212912506705981316 := bounds_mul h12 h12 (d := 1) (by decide) (by decide)
  have h14 : Bounds 64 484 767 20072447585833375046 20072447585833375062 := bounds_mul h13 h13 (d := 1) (by decide) (by decide)
  have h15 : Bounds 64 485 768 30108671378750062569 30108671378750062593 := bounds_succ h14 (d := 1) (by decide) (by decide)
  have h16 : Bounds 64 970 1537 24571601594602270233 24571601594602270273 := bounds_mul h15 h15 (d := 1) (by decide) (by decide)
  have h17 : Bounds 64 1940 3074 32730090606306485650 32730090606306485757 := bounds_mul h16 h16 (d := 0) (by decide) (by decide)
  have h18 : Bounds 64 3880 6149 29036528799242105188 29036528799242105379 := bounds_mul h17 h17 (d := 1) (by decide) (by decide)
  have h19 : Bounds 64 3881 6151 21777396599431578891 21777396599431579035 := bounds_succ h18 (d := 2) (by decide) (by decide)
  have h20 : Bounds 64 7762 12302 25709415209204650358 25709415209204650699 := bounds_mul h19 h19 (d := 0) (by decide) (by decide)
  have h21 : Bounds 64 7763 12304 19282061406903487768 19282061406903488025 := bounds_succ h20 (d := 2) (by decide) (by decide)
  have h22 : Bounds 64 15526 24608 20155204116995706770 20155204116995707308 := bounds_mul h21 h21 (d := 0) (by decide) (by decide)
  have h23 : Bounds 64 31052 49216 22021894561692660447 22021894561692661624 := bounds_mul h22 h22 (d := 0) (by decide) (by decide)
  have h24 : Bounds 64 31053 49217 33032841842538990670 33032841842538992436 := bounds_succ h23 (d := 1) (by decide) (by decide)
  have h25 : Bounds 64 62106 98435 29576185256164991301 29576185256164994464 := bounds_mul h24 h24 (d := 1) (by decide) (by decide)
  have h26 : Bounds 64 124212 196871 23710166162973259098 23710166162973264170 := bounds_mul h25 h25 (d := 1) (by decide) (by decide)
  have h27 : Bounds 64 124213 196872 35565249244459888647 35565249244459896255 := bounds_succ h26 (d := 1) (by decide) (by decide)
  exact h27

private theorem certified_72461 : CertifiedShape 72461 114848 :=
  certify (p := 72461) (e := 114847) bounds_72461
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem certified_76757 : CertifiedShape 76757 121657 :=
  certify (p := 76757) (e := 121656) bounds_76757
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem certified_81359 : CertifiedShape 81359 128951 :=
  certify (p := 81359) (e := 128950) bounds_81359
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem certified_98849 : CertifiedShape 98849 156672 :=
  certify (p := 98849) (e := 156671) bounds_98849
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem certified_102121 : CertifiedShape 102121 161858 :=
  certify (p := 102121) (e := 161857) bounds_102121
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem certified_103451 : CertifiedShape 103451 163966 :=
  certify (p := 103451) (e := 163965) bounds_103451
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem certified_106417 : CertifiedShape 106417 168667 :=
  certify (p := 106417) (e := 168666) bounds_106417
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem certified_107747 : CertifiedShape 107747 170775 :=
  certify (p := 107747) (e := 170774) bounds_107747
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem certified_112349 : CertifiedShape 112349 178069 :=
  certify (p := 112349) (e := 178068) bounds_112349
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem certified_119611 : CertifiedShape 119611 189579 :=
  certify (p := 119611) (e := 189578) bounds_119611
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem certified_120941 : CertifiedShape 120941 191687 :=
  certify (p := 120941) (e := 191686) bounds_120941
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

private theorem certified_124213 : CertifiedShape 124213 196873 :=
  certify (p := 124213) (e := 196872) bounds_124213
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- The complete new batch, with exact first-sum values. -/
def shapes : List (ℕ × ℕ) :=
  [(72461, 114848),
   (76757, 121657),
   (81359, 128951),
   (98849, 156672),
   (102121, 161858),
   (103451, 163966),
   (106417, 168667),
   (107747, 170775),
   (112349, 178069),
   (119611, 189579),
   (120941, 191687),
   (124213, 196873)]

def periods : List ℕ := shapes.map Prod.fst

theorem shapes_certified (p s : ℕ) (h : (p, s) ∈ shapes) : CertifiedShape p s := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    exact certified_72461
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact certified_76757
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact certified_81359
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    exact certified_98849
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
    exact certified_102121
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
    exact certified_103451
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
    exact certified_106417
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h7
    exact certified_107747
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h8
    exact certified_112349
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h9
    exact certified_119611
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
    exact certified_120941
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h11
    exact certified_124213

/-- Every listed period has an exact certified shape. -/
theorem exists_certified_of_mem (p : ℕ) (hp : p ∈ periods) :
    ∃ s : ℕ, CertifiedShape p s := by
  obtain ⟨⟨q, s⟩, hs, hq⟩ := List.mem_map.mp hp
  change q = p at hq
  subst q
  exact ⟨s, shapes_certified p s hs⟩

/-- Strict improvement is certified at the SAME finite-convergence floor. -/
theorem sixth_allows_ninth_rejects (p s : ℕ) (h : (p, s) ∈ shapes) :
    CycleHeightGap.firstSum p = s ∧
      CyclePackingFrontier.PackingBound 1000000 p s ∧
      ¬ UnitPackedCycleCounterexamples.PackingBound 999998 p s := by
  have hc := shapes_certified p s h
  refine ⟨hc.firstSum_eq, hc.sixth_allows, ?_⟩
  exact Nat.not_lt_of_ge hc.ninth_gap

/-- Prime-period divisor reduction removes primitivity from the original word. -/
theorem root_eq_one_of_mem (w : List ℕ) (hlen : w.length ∈ periods)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 := by
  obtain ⟨s, hs⟩ := exists_certified_of_mem w.length hlen
  apply DivisorPrimitiveReduction.root_eq_one_of_prime_primitive_exclusion
    w.length hs.prime ?_ w rfl hpos hd hi
  apply UnitPackedCycleCounterexamples.primitive_period_exclusion_of_low_converges
    (by decide : 2 < 1000000) CycleFrontierMillion.lowConverges
  rw [hs.firstSum_eq]
  exact hs.ninth_gap

/-- This necessary restriction applies to every original nontrivial integer word. -/
theorem nontrivial_length_not_mem (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : w.length ∉ periods :=
  fun hlen => hne (root_eq_one_of_mem w hlen hpos hd hi)

/-- In particular the surviving central counterexample class avoids the whole batch. -/
theorem million_counterexample_length_not_mem (w : List ℕ)
    (hw : CycleFrontierMillion.MillionCounterexample w) : w.length ∉ periods :=
  nontrivial_length_not_mem w hw.exponents_pos hw.denominator_pos hw.integral hw.nontrivial

end CollatzConjecture.NewPrimePeriodExclusions

#print axioms CollatzConjecture.NewPrimePeriodExclusions.shapes_certified
#print axioms CollatzConjecture.NewPrimePeriodExclusions.exists_certified_of_mem
#print axioms CollatzConjecture.NewPrimePeriodExclusions.sixth_allows_ninth_rejects
#print axioms CollatzConjecture.NewPrimePeriodExclusions.root_eq_one_of_mem
#print axioms CollatzConjecture.NewPrimePeriodExclusions.nontrivial_length_not_mem
#print axioms CollatzConjecture.NewPrimePeriodExclusions.million_counterexample_length_not_mem
