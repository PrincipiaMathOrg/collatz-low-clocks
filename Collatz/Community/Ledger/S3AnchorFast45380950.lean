import Collatz.Community.Ledger.S3AnchorCertificate

set_option maxHeartbeats 0

set_option maxRecDepth 100000

set_option Elab.async false

namespace CollatzConjecture.S3AnchorFast45380950

open Collatz.TwoRise CollatzConjecture.S3AnchorKernel S3AnchorAssembly S3AnchorBlocks S3AnchorEvaluator

/- Full finite row certificate. All cofactors and positive falls are unrestricted.

Alick/Marshall checker and C4 / Run / weighted-budget author credits retained.

This is not the universal S3 theorem or unconditional170. -/

theorem c0 : anchorCheck 45800950 45815475 40 72 8 3654656 700001 44680950 2 (powLo 3654656 64 ((p2 (3654656+1)+1)/3) 44680950 1)=true := by decide +kernel

theorem r0 : RangeCond 45380950 46515475 43980949 45380951 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=44680950) (h:=700000) (σ:=420000) (cnt:=2) (W:=3654656) c0 (by decide) (by decide) (by decide) (by decide)

theorem c1 : anchorCheck 45800950 45815475 40 72 8 6454660 700001 43280948 2 (powLo 6454660 64 ((p2 (6454660+1)+1)/3) 43280948 1)=true := by decide +kernel

theorem r1 : RangeCond 45380950 46515475 42580947 43980949 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=43280948) (h:=700000) (σ:=420000) (cnt:=2) (W:=6454660) c1 (by decide) (by decide) (by decide) (by decide)

theorem c2 : anchorCheck 45800950 45815475 40 72 8 9254664 700001 41880946 2 (powLo 9254664 64 ((p2 (9254664+1)+1)/3) 41880946 1)=true := by decide +kernel

theorem r2 : RangeCond 45380950 46515475 41180945 42580947 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=41880946) (h:=700000) (σ:=420000) (cnt:=2) (W:=9254664) c2 (by decide) (by decide) (by decide) (by decide)

theorem c3 : anchorCheck 45800950 45815475 40 72 8 12054668 700001 40480944 2 (powLo 12054668 64 ((p2 (12054668+1)+1)/3) 40480944 1)=true := by decide +kernel

theorem r3 : RangeCond 45380950 46515475 39780943 41180945 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=40480944) (h:=700000) (σ:=420000) (cnt:=2) (W:=12054668) c3 (by decide) (by decide) (by decide) (by decide)

theorem c4 : anchorCheck 45800950 45815475 40 72 8 14854672 700001 39080942 2 (powLo 14854672 64 ((p2 (14854672+1)+1)/3) 39080942 1)=true := by decide +kernel

theorem r4 : RangeCond 45380950 46515475 38380941 39780943 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=39080942) (h:=700000) (σ:=420000) (cnt:=2) (W:=14854672) c4 (by decide) (by decide) (by decide) (by decide)

theorem c5 : anchorCheck 45800950 45815475 40 72 8 17654676 700001 37680940 2 (powLo 17654676 64 ((p2 (17654676+1)+1)/3) 37680940 1)=true := by decide +kernel

theorem r5 : RangeCond 45380950 46515475 36980939 38380941 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=37680940) (h:=700000) (σ:=420000) (cnt:=2) (W:=17654676) c5 (by decide) (by decide) (by decide) (by decide)

theorem c6 : anchorCheck 45800950 45815475 40 72 8 20454680 700001 36280938 2 (powLo 20454680 64 ((p2 (20454680+1)+1)/3) 36280938 1)=true := by decide +kernel

theorem r6 : RangeCond 45380950 46515475 35580937 36980939 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=36280938) (h:=700000) (σ:=420000) (cnt:=2) (W:=20454680) c6 (by decide) (by decide) (by decide) (by decide)

theorem c7 : anchorCheck 45800950 45815475 40 72 8 23254684 700001 34880936 2 (powLo 23254684 64 ((p2 (23254684+1)+1)/3) 34880936 1)=true := by decide +kernel

theorem r7 : RangeCond 45380950 46515475 34180935 35580937 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=34880936) (h:=700000) (σ:=420000) (cnt:=2) (W:=23254684) c7 (by decide) (by decide) (by decide) (by decide)

theorem c8 : anchorCheck 45800950 45815475 40 72 8 26054688 700001 33480934 2 (powLo 26054688 64 ((p2 (26054688+1)+1)/3) 33480934 1)=true := by decide +kernel

theorem r8 : RangeCond 45380950 46515475 32780933 34180935 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=33480934) (h:=700000) (σ:=420000) (cnt:=2) (W:=26054688) c8 (by decide) (by decide) (by decide) (by decide)

theorem c9 : anchorCheck 45800950 45815475 40 72 8 28854692 700001 32080932 2 (powLo 28854692 64 ((p2 (28854692+1)+1)/3) 32080932 1)=true := by decide +kernel

theorem r9 : RangeCond 45380950 46515475 31380931 32780933 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=32080932) (h:=700000) (σ:=420000) (cnt:=2) (W:=28854692) c9 (by decide) (by decide) (by decide) (by decide)

theorem c10 : anchorCheck 45800950 45815475 40 72 8 31654696 700001 30680930 2 (powLo 31654696 64 ((p2 (31654696+1)+1)/3) 30680930 1)=true := by decide +kernel

theorem r10 : RangeCond 45380950 46515475 29980929 31380931 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=30680930) (h:=700000) (σ:=420000) (cnt:=2) (W:=31654696) c10 (by decide) (by decide) (by decide) (by decide)

theorem c11 : anchorCheck 45800950 45815475 40 72 8 34454700 700001 29280928 2 (powLo 34454700 64 ((p2 (34454700+1)+1)/3) 29280928 1)=true := by decide +kernel

theorem r11 : RangeCond 45380950 46515475 28580927 29980929 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=29280928) (h:=700000) (σ:=420000) (cnt:=2) (W:=34454700) c11 (by decide) (by decide) (by decide) (by decide)

theorem c12 : anchorCheck 45800950 45815475 40 72 8 37254704 700001 27880926 2 (powLo 37254704 64 ((p2 (37254704+1)+1)/3) 27880926 1)=true := by decide +kernel

theorem r12 : RangeCond 45380950 46515475 27180925 28580927 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=27880926) (h:=700000) (σ:=420000) (cnt:=2) (W:=37254704) c12 (by decide) (by decide) (by decide) (by decide)

theorem c13 : anchorCheck 45800950 45815475 40 72 8 40054708 700001 26480924 2 (powLo 40054708 64 ((p2 (40054708+1)+1)/3) 26480924 1)=true := by decide +kernel

theorem r13 : RangeCond 45380950 46515475 25780923 27180925 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=26480924) (h:=700000) (σ:=420000) (cnt:=2) (W:=40054708) c13 (by decide) (by decide) (by decide) (by decide)

theorem c14 : anchorCheck 45800950 45815475 40 72 8 42854712 700001 25080922 2 (powLo 42854712 64 ((p2 (42854712+1)+1)/3) 25080922 1)=true := by decide +kernel

theorem r14 : RangeCond 45380950 46515475 24380921 25780923 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=25080922) (h:=700000) (σ:=420000) (cnt:=2) (W:=42854712) c14 (by decide) (by decide) (by decide) (by decide)

theorem c15 : anchorCheck 45800950 45815475 40 72 8 45654716 700001 23680920 2 (powLo 45654716 64 ((p2 (45654716+1)+1)/3) 23680920 1)=true := by decide +kernel

theorem r15 : RangeCond 45380950 46515475 22980919 24380921 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=23680920) (h:=700000) (σ:=420000) (cnt:=2) (W:=45654716) c15 (by decide) (by decide) (by decide) (by decide)

theorem c16 : anchorCheck 45800950 45815475 40 72 8 48454720 700001 22280918 2 (powLo 48454720 64 ((p2 (48454720+1)+1)/3) 22280918 1)=true := by decide +kernel

theorem r16 : RangeCond 45380950 46515475 21580917 22980919 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=22280918) (h:=700000) (σ:=420000) (cnt:=2) (W:=48454720) c16 (by decide) (by decide) (by decide) (by decide)

theorem c17 : anchorCheck 45800950 45815475 40 72 8 51254724 700001 20880916 2 (powLo 51254724 64 ((p2 (51254724+1)+1)/3) 20880916 1)=true := by decide +kernel

theorem r17 : RangeCond 45380950 46515475 20180915 21580917 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=20880916) (h:=700000) (σ:=420000) (cnt:=2) (W:=51254724) c17 (by decide) (by decide) (by decide) (by decide)

theorem c18 : anchorCheck 45800950 45815475 40 72 8 54054728 700001 19480914 2 (powLo 54054728 64 ((p2 (54054728+1)+1)/3) 19480914 1)=true := by decide +kernel

theorem r18 : RangeCond 45380950 46515475 18780913 20180915 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=19480914) (h:=700000) (σ:=420000) (cnt:=2) (W:=54054728) c18 (by decide) (by decide) (by decide) (by decide)

theorem c19 : anchorCheck 45800950 45815475 40 72 8 56854732 700001 18080912 2 (powLo 56854732 64 ((p2 (56854732+1)+1)/3) 18080912 1)=true := by decide +kernel

theorem r19 : RangeCond 45380950 46515475 17380911 18780913 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=18080912) (h:=700000) (σ:=420000) (cnt:=2) (W:=56854732) c19 (by decide) (by decide) (by decide) (by decide)

theorem c20 : anchorCheck 45800950 45815475 40 72 8 59654736 700001 16680910 2 (powLo 59654736 64 ((p2 (59654736+1)+1)/3) 16680910 1)=true := by decide +kernel

theorem r20 : RangeCond 45380950 46515475 15980909 17380911 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=16680910) (h:=700000) (σ:=420000) (cnt:=2) (W:=59654736) c20 (by decide) (by decide) (by decide) (by decide)

theorem c21 : anchorCheck 45800950 45815475 40 72 8 62454740 700001 15280908 2 (powLo 62454740 64 ((p2 (62454740+1)+1)/3) 15280908 1)=true := by decide +kernel

theorem r21 : RangeCond 45380950 46515475 14580907 15980909 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=15280908) (h:=700000) (σ:=420000) (cnt:=2) (W:=62454740) c21 (by decide) (by decide) (by decide) (by decide)

theorem c22 : anchorCheck 45800950 45815475 40 72 8 65254744 700001 13880906 2 (powLo 65254744 64 ((p2 (65254744+1)+1)/3) 13880906 1)=true := by decide +kernel

theorem r22 : RangeCond 45380950 46515475 13180905 14580907 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=13880906) (h:=700000) (σ:=420000) (cnt:=2) (W:=65254744) c22 (by decide) (by decide) (by decide) (by decide)

theorem c23 : anchorCheck 45800950 45815475 40 72 8 68054748 700001 12480904 2 (powLo 68054748 64 ((p2 (68054748+1)+1)/3) 12480904 1)=true := by decide +kernel

theorem r23 : RangeCond 45380950 46515475 11780903 13180905 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=12480904) (h:=700000) (σ:=420000) (cnt:=2) (W:=68054748) c23 (by decide) (by decide) (by decide) (by decide)

theorem c24 : anchorCheck 45800950 45815475 40 72 8 70854752 700001 11080902 2 (powLo 70854752 64 ((p2 (70854752+1)+1)/3) 11080902 1)=true := by decide +kernel

theorem r24 : RangeCond 45380950 46515475 10380901 11780903 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=11080902) (h:=700000) (σ:=420000) (cnt:=2) (W:=70854752) c24 (by decide) (by decide) (by decide) (by decide)

theorem c25 : anchorCheck 45800950 45815475 40 72 8 73654756 700001 9680900 2 (powLo 73654756 64 ((p2 (73654756+1)+1)/3) 9680900 1)=true := by decide +kernel

theorem r25 : RangeCond 45380950 46515475 8980899 10380901 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=9680900) (h:=700000) (σ:=420000) (cnt:=2) (W:=73654756) c25 (by decide) (by decide) (by decide) (by decide)

theorem c26 : anchorCheck 45800950 45815475 40 72 8 76454760 700001 8280898 2 (powLo 76454760 64 ((p2 (76454760+1)+1)/3) 8280898 1)=true := by decide +kernel

theorem r26 : RangeCond 45380950 46515475 7580897 8980899 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=8280898) (h:=700000) (σ:=420000) (cnt:=2) (W:=76454760) c26 (by decide) (by decide) (by decide) (by decide)

theorem c27 : anchorCheck 45800950 45815475 40 72 8 79254764 700001 6880896 2 (powLo 79254764 64 ((p2 (79254764+1)+1)/3) 6880896 1)=true := by decide +kernel

theorem r27 : RangeCond 45380950 46515475 6180895 7580897 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=6880896) (h:=700000) (σ:=420000) (cnt:=2) (W:=79254764) c27 (by decide) (by decide) (by decide) (by decide)

theorem c28 : anchorCheck 45800950 45815475 40 72 8 82054768 700001 5480894 2 (powLo 82054768 64 ((p2 (82054768+1)+1)/3) 5480894 1)=true := by decide +kernel

theorem r28 : RangeCond 45380950 46515475 4780893 6180895 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=5480894) (h:=700000) (σ:=420000) (cnt:=2) (W:=82054768) c28 (by decide) (by decide) (by decide) (by decide)

theorem c29 : anchorCheck 45800950 45815475 40 72 8 84854772 700001 4080892 2 (powLo 84854772 64 ((p2 (84854772+1)+1)/3) 4080892 1)=true := by decide +kernel

theorem r29 : RangeCond 45380950 46515475 3380891 4780893 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=4080892) (h:=700000) (σ:=420000) (cnt:=2) (W:=84854772) c29 (by decide) (by decide) (by decide) (by decide)

theorem c30 : anchorCheck 45800950 45815475 40 72 8 87654776 700001 2680890 2 (powLo 87654776 64 ((p2 (87654776+1)+1)/3) 2680890 1)=true := by decide +kernel

theorem r30 : RangeCond 45380950 46515475 1980889 3380891 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=2680890) (h:=700000) (σ:=420000) (cnt:=2) (W:=87654776) c30 (by decide) (by decide) (by decide) (by decide)

theorem c31 : anchorCheck 45800950 45815475 40 72 8 90454780 700001 1280888 2 (powLo 90454780 64 ((p2 (90454780+1)+1)/3) 1280888 1)=true := by decide +kernel

theorem r31 : RangeCond 45380950 46515475 580887 1980889 := by

  exact checked_range (N:=45380950) (B:=46515475) (top:=1280888) (h:=700000) (σ:=420000) (cnt:=2) (W:=90454780) c31 (by decide) (by decide) (by decide) (by decide)

theorem suffix : RangeCond 45380950 46515475 580887 45380951 := (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans (RangeCond.trans r31 r30) r29) r28) r27) r26) r25) r24) r23) r22) r21) r20) r19) r18) r17) r16) r15) r14) r13) r12) r11) r10) r9) r8) r7) r6) r5) r4) r3) r2) r1) r0)

theorem allPairs : AllPairs 45380950 46515475 := by

  apply allPairs_of_suffix (N:=45380950) (K:=1134525) (M:=709078) (σ:=425447) (by decide) (by decide)

  intro a ha hb haN

  exact suffix a (by omega) hb haN

open ThreeRiseArithmetic

theorem actual {a b e f x y z : ℕ} (r1 : Run a e x y) (r2 : Run b f y z)

    (hx : x+1≤2^45380950) : a+b≤46515475 := S3AnchorActualClient.universal allPairs r1 r2 hx

end CollatzConjecture.S3AnchorFast45380950

#print axioms CollatzConjecture.S3AnchorFast45380950.allPairs

#print axioms CollatzConjecture.S3AnchorFast45380950.actual
