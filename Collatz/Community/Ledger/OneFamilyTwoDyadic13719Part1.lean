import Collatz.Community.Ledger.OneFamilyTwoDyadic13719Wallets

namespace CollatzConjecture.OneFamilyTwoDyadicRows
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilyOriginalIssuerSieve OneFamilySparseIssuerLabels
open OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem leaf13719_22_5 (k : ℕ) : AtRow ray13719 (22+32*k) := by
  unfold AtRow
  rw [show source ray13719 (22+32*k)=11833855+15925248*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (22+32*k)=18176801482+24461180928*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 18176801482+24461180928*k
  let N := 11833855+15925248*k
  have p0 := OneFamilyIssuerPayment.contact B N 18176801482 24461180928 25 287887385 387420489 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 5751253594 7739670528 17 287887385 387420489 k (by decide +kernel)
  have p2 : Evidence B N (5751253594+7739670528*k) (51761282345+69657034752*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (22+32*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (22+32*k)=5751253594+7739670528*k by dsimp [parent,ray13718]; ring,
      show 9*(5751253594+7739670528*k)-1=51761282345+69657034752*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 51761282345 69657034752 3 58231442639 78364164096 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 163591213337 220150628352 11 58231442639 78364164096 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=163591213337+220150628352*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13719_14_7 (k : ℕ) : AtRow ray13719 (14+128*k) := by
  unfold AtRow
  rw [show source ray13719 (14+128*k)=7852543+63700992*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (14+128*k)=12061506250+97844723712*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 12061506250+97844723712*k
  let N := 7852543+63700992*k
  have p0 := OneFamilyIssuerPayment.contact B N 12061506250 97844723712 17 67084031 544195584 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 1005125482 8153726976 15 67084031 544195584 k (by decide +kernel)
  have p2 : Evidence B N (1005125482+8153726976*k) (9046129337+73383542784*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13720 (14+128*k) member13720 (by decide)
      (by dsimp [parent,ray13720]; omega) (by dsimp [parent,ray13720]; omega)
      (by dsimp [source,ray13720,N]; omega) (by dsimp [parent,ray13720,B]; omega)
    rw [show parent ray13720 (14+128*k)=1005125482+8153726976*k by dsimp [parent,ray13720]; ring,
      show 9*(1005125482+8153726976*k)-1=9046129337+73383542784*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 9046129337 73383542784 25 143274197 1162261467 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 3816335962 30958682112 19 143274197 1162261467 k (by decide +kernel)
  have p5 : Evidence B N (3816335962+30958682112*k) (34347023657+278628139008*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (14+128*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (14+128*k)=3816335962+30958682112*k by dsimp [parent,ray13718]; ring,
      show 9*(3816335962+30958682112*k)-1=34347023657+278628139008*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 34347023657 278628139008 3 38640401615 313456656384 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 108553556249 880602513408 11 38640401615 313456656384 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=108553556249+880602513408*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

theorem leaf13719_78_7 (k : ℕ) : AtRow ray13719 (78+128*k) := by
  unfold AtRow
  rw [show source ray13719 (78+128*k)=39703039+63700992*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (78+128*k)=60983868106+97844723712*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 60983868106+97844723712*k
  let N := 39703039+63700992*k
  have p0 := OneFamilyIssuerPayment.contact B N 60983868106 97844723712 27 2173214792 3486784401 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 19295677018 30958682112 19 2173214792 3486784401 k (by decide +kernel)
  have p2 : Evidence B N (19295677018+30958682112*k) (173661093161+278628139008*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (78+128*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (78+128*k)=19295677018+30958682112*k by dsimp [parent,ray13718]; ring,
      show 9*(19295677018+30958682112*k)-1=173661093161+278628139008*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 173661093161 278628139008 3 195368729807 313456656384 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 548854812953 880602513408 11 195368729807 313456656384 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=548854812953+880602513408*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13719_46_11 (k : ℕ) : AtRow ray13719 (46+2048*k) := by
  unfold AtRow
  rw [show source ray13719 (46+2048*k)=23777791+1019215872*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (46+2048*k)=36522687178+1565515579392*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 36522687178+1565515579392*k
  let N := 23777791+1019215872*k
  have p0 := OneFamilyIssuerPayment.contact B N 36522687178 1565515579392 31 6588938378 282429536481 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 11556006490 495338913792 23 6588938378 282429536481 k (by decide +kernel)
  have p2 : Evidence B N (11556006490+495338913792*k) (104004058409+4458050224128*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (46+2048*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (46+2048*k)=11556006490+495338913792*k by dsimp [parent,ray13718]; ring,
      show 9*(11556006490+495338913792*k)-1=104004058409+4458050224128*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 104004058409 4458050224128 3 117004565711 5015306502144 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 328704184601 14089640214528 11 117004565711 5015306502144 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=328704184601+14089640214528*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13719_1070_11 (k : ℕ) : AtRow ray13719 (1070+2048*k) := by
  unfold AtRow
  rw [show source ray13719 (1070+2048*k)=533385727+1019215872*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (1070+2048*k)=819280476874+1565515579392*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 819280476874+1565515579392*k
  let N := 533385727+1019215872*k
  have p0 := OneFamilyIssuerPayment.contact B N 819280476874 1565515579392 17 4556697599 8707129344 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 68273373034 130459631616 15 4556697599 8707129344 k (by decide +kernel)
  have p2 : Evidence B N (68273373034+130459631616*k) (614460357305+1174136684544*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13720 (1070+2048*k) member13720 (by decide)
      (by dsimp [parent,ray13720]; omega) (by dsimp [parent,ray13720]; omega)
      (by dsimp [source,ray13720,N]; omega) (by dsimp [parent,ray13720,B]; omega)
    rw [show parent ray13720 (1070+2048*k)=68273373034+130459631616*k by dsimp [parent,ray13720]; ring,
      show 9*(68273373034+130459631616*k)-1=614460357305+1174136684544*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 614460357305 1174136684544 29 49267902206 94143178827 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 259225463386 495338913792 23 49267902206 94143178827 k (by decide +kernel)
  have p5 : Evidence B N (259225463386+495338913792*k) (2333029170473+4458050224128*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (1070+2048*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (1070+2048*k)=259225463386+495338913792*k by dsimp [parent,ray13718]; ring,
      show 9*(259225463386+495338913792*k)-1=2333029170473+4458050224128*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 2333029170473 4458050224128 3 2624657816783 5015306502144 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 7373524291865 14089640214528 11 2624657816783 5015306502144 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=7373524291865+14089640214528*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

end CollatzConjecture.OneFamilyTwoDyadicRows
