import Collatz.Community.Ledger.OneFamilyTwoDyadic13714Wallets

namespace CollatzConjecture.OneFamilyTwoDyadicRows
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilyOriginalIssuerSieve OneFamilySparseIssuerLabels
open OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem leaf13714_100_7 (k : ℕ) : AtRow ray13714 (100+128*k) := by
  unfold AtRow
  rw [show source ray13714 (100+128*k)=50319871+63700992*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (100+128*k)=77291322058+97844723712*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 77291322058+97844723712*k
  let N := 50319871+63700992*k
  have p0 := OneFamilyIssuerPayment.contact B N 77291322058 97844723712 17 429881087 544195584 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 6440943466 8153726976 15 429881087 544195584 k (by decide +kernel)
  have p2 : Evidence B N (6440943466+8153726976*k) (57968491193+73383542784*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13715 (100+128*k) member13715 (by decide)
      (by dsimp [parent,ray13715]; omega) (by dsimp [parent,ray13715]; omega)
      (by dsimp [source,ray13715,N]; omega) (by dsimp [parent,ray13715,B]; omega)
    rw [show parent ray13715 (100+128*k)=6440943466+8153726976*k by dsimp [parent,ray13715]; ring,
      show 9*(6440943466+8153726976*k)-1=57968491193+73383542784*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 57968491193 73383542784 25 918115175 1162261467 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 24455457370 30958682112 19 918115175 1162261467 k (by decide +kernel)
  have p5 : Evidence B N (24455457370+30958682112*k) (220099116329+278628139008*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (100+128*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (100+128*k)=24455457370+30958682112*k by dsimp [parent,ray13713]; ring,
      show 9*(24455457370+30958682112*k)-1=220099116329+278628139008*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 220099116329 278628139008 3 247611505871 313456656384 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 695621898521 880602513408 11 247611505871 313456656384 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=695621898521+880602513408*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

theorem leaf13714_20_6 (k : ℕ) : AtRow ray13714 (20+64*k) := by
  unfold AtRow
  rw [show source ray13714 (20+64*k)=10506751+31850496*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (20+64*k)=16138369738+48922361856*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 16138369738+48922361856*k
  let N := 10506751+31850496*k
  have p0 := OneFamilyIssuerPayment.contact B N 16138369738 48922361856 17 89758847 272097792 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 1344864106 4076863488 15 89758847 272097792 k (by decide +kernel)
  have p2 : Evidence B N (1344864106+4076863488*k) (12103776953+36691771392*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13715 (20+64*k) member13715 (by decide)
      (by dsimp [parent,ray13715]; omega) (by dsimp [parent,ray13715]; omega)
      (by dsimp [source,ray13715,N]; omega) (by dsimp [parent,ray13715,B]; omega)
    rw [show parent ray13715 (20+64*k)=1344864106+4076863488*k by dsimp [parent,ray13715]; ring,
      show 9*(1344864106+4076863488*k)-1=12103776953+36691771392*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 12103776953 36691771392 24 127801172 387420489 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 5106281050 15479341056 18 127801172 387420489 k (by decide +kernel)
  have p5 : Evidence B N (5106281050+15479341056*k) (45956529449+139314069504*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (20+64*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (20+64*k)=5106281050+15479341056*k by dsimp [parent,ray13713]; ring,
      show 9*(5106281050+15479341056*k)-1=45956529449+139314069504*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 45956529449 139314069504 3 51701095631 156728328192 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 145245327641 440301256704 11 51701095631 156728328192 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=145245327641+440301256704*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

theorem leaf13714_52_6 (k : ℕ) : AtRow ray13714 (52+64*k) := by
  unfold AtRow
  rw [show source ray13714 (52+64*k)=26431999+31850496*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (52+64*k)=40599550666+48922361856*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 40599550666+48922361856*k
  let N := 26431999+31850496*k
  have p0 := OneFamilyIssuerPayment.contact B N 40599550666 48922361856 26 964534250 1162261467 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 12845951578 15479341056 18 964534250 1162261467 k (by decide +kernel)
  have p2 : Evidence B N (12845951578+15479341056*k) (115613564201+139314069504*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (52+64*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (52+64*k)=12845951578+15479341056*k by dsimp [parent,ray13713]; ring,
      show 9*(12845951578+15479341056*k)-1=115613564201+139314069504*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 115613564201 139314069504 3 130065259727 156728328192 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 365395955993 440301256704 11 130065259727 156728328192 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=365395955993+440301256704*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13714_12_5 (k : ℕ) : AtRow ray13714 (12+32*k) := by
  unfold AtRow
  rw [show source ray13714 (12+32*k)=6525439+15925248*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (12+32*k)=10023074506+24461180928*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 10023074506+24461180928*k
  let N := 6525439+15925248*k
  have p0 := OneFamilyIssuerPayment.contact B N 10023074506 24461180928 25 158747222 387420489 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 3171363418 7739670528 17 158747222 387420489 k (by decide +kernel)
  have p2 : Evidence B N (3171363418+7739670528*k) (28542270761+69657034752*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (12+32*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (12+32*k)=3171363418+7739670528*k by dsimp [parent,ray13713]; ring,
      show 9*(3171363418+7739670528*k)-1=28542270761+69657034752*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 28542270761 69657034752 3 32110054607 78364164096 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 90207670553 220150628352 11 32110054607 78364164096 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=90207670553+220150628352*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13714_28_5 (k : ℕ) : AtRow ray13714 (28+32*k) := by
  unfold AtRow
  rw [show source ray13714 (28+32*k)=14488063+15925248*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (28+32*k)=22253664970+24461180928*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 22253664970+24461180928*k
  let N := 14488063+15925248*k
  have p0 := OneFamilyIssuerPayment.contact B N 22253664970 24461180928 17 123771071 136048896 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 1854472042 2038431744 15 123771071 136048896 k (by decide +kernel)
  have p2 : Evidence B N (1854472042+2038431744*k) (16690248377+18345885696*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13715 (28+32*k) member13715 (by decide)
      (by dsimp [parent,ray13715]; omega) (by dsimp [parent,ray13715]; omega)
      (by dsimp [source,ray13715,N]; omega) (by dsimp [parent,ray13715,B]; omega)
    rw [show parent ray13715 (28+32*k)=1854472042+2038431744*k by dsimp [parent,ray13715]; ring,
      show 9*(1854472042+2038431744*k)-1=16690248377+18345885696*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 16690248377 18345885696 23 117485822 129140163 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 7041198682 7739670528 17 117485822 129140163 k (by decide +kernel)
  have p5 : Evidence B N (7041198682+7739670528*k) (63370788137+69657034752*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (28+32*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (28+32*k)=7041198682+7739670528*k by dsimp [parent,ray13713]; ring,
      show 9*(7041198682+7739670528*k)-1=63370788137+69657034752*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 63370788137 69657034752 3 71292136655 78364164096 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 200282984729 220150628352 11 71292136655 78364164096 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=200282984729+220150628352*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

end CollatzConjecture.OneFamilyTwoDyadicRows
