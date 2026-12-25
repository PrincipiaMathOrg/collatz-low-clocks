import Collatz.Community.Ledger.OneFamilyTwoDyadic13719Wallets

namespace CollatzConjecture.OneFamilyTwoDyadicRows
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilyOriginalIssuerSieve OneFamilySparseIssuerLabels
open OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem leaf13719_0_3 (k : ℕ) : AtRow ray13719 (0+8*k) := by
  unfold AtRow
  rw [show source ray13719 (0+8*k)=885247+3981312*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (0+8*k)=1359739594+6115295232*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 1359739594+6115295232*k
  let N := 885247+3981312*k
  have p0 := OneFamilyIssuerPayment.contact B N 1359739594 6115295232 23 9571466 43046721 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 430230106 1934917632 15 9571466 43046721 k (by decide +kernel)
  have p2 : Evidence B N (430230106+1934917632*k) (3872070953+17414258688*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (0+8*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (0+8*k)=430230106+1934917632*k by dsimp [parent,ray13718]; ring,
      show 9*(430230106+1934917632*k)-1=3872070953+17414258688*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 3872070953 17414258688 3 4356079823 19591041024 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 12237656345 55037657088 11 4356079823 19591041024 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=12237656345+55037657088*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13719_4_3 (k : ℕ) : AtRow ray13719 (4+8*k) := by
  unfold AtRow
  rw [show source ray13719 (4+8*k)=2875903+3981312*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (4+8*k)=4417387210+6115295232*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 4417387210+6115295232*k
  let N := 2875903+3981312*k
  have p0 := OneFamilyIssuerPayment.contact B N 4417387210 6115295232 17 24568751 34012224 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 368115562 509607936 15 24568751 34012224 k (by decide +kernel)
  have p2 : Evidence B N (368115562+509607936*k) (3313040057+4586471424*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13720 (4+8*k) member13720 (by decide)
      (by dsimp [parent,ray13720]; omega) (by dsimp [parent,ray13720]; omega)
      (by dsimp [source,ray13720,N]; omega) (by dsimp [parent,ray13720,B]; omega)
    rw [show parent ray13720 (4+8*k)=368115562+509607936*k by dsimp [parent,ray13720]; ring,
      show 9*(368115562+509607936*k)-1=3313040057+4586471424*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 3313040057 4586471424 21 10364942 14348907 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 1397688922 1934917632 15 10364942 14348907 k (by decide +kernel)
  have p5 : Evidence B N (1397688922+1934917632*k) (12579200297+17414258688*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (4+8*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (4+8*k)=1397688922+1934917632*k by dsimp [parent,ray13718]; ring,
      show 9*(1397688922+1934917632*k)-1=12579200297+17414258688*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 12579200297 17414258688 3 14151600335 19591041024 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 39756484889 55037657088 11 14151600335 19591041024 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=39756484889+55037657088*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

theorem leaf13719_2_4 (k : ℕ) : AtRow ray13719 (2+16*k) := by
  unfold AtRow
  rw [show source ray13719 (2+16*k)=1880575+7962624*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (2+16*k)=2888563402+12230590464*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 2888563402+12230590464*k
  let N := 1880575+7962624*k
  have p0 := OneFamilyIssuerPayment.contact B N 2888563402 12230590464 17 16065695 68024448 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 240713578 1019215872 15 16065695 68024448 k (by decide +kernel)
  have p2 : Evidence B N (240713578+1019215872*k) (2166422201+9172942848*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13720 (2+16*k) member13720 (by decide)
      (by dsimp [parent,ray13720]; omega) (by dsimp [parent,ray13720]; omega)
      (by dsimp [source,ray13720,N]; omega) (by dsimp [parent,ray13720,B]; omega)
    rw [show parent ray13720 (2+16*k)=240713578+1019215872*k by dsimp [parent,ray13720]; ring,
      show 9*(240713578+1019215872*k)-1=2166422201+9172942848*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 2166422201 9172942848 22 10166573 43046721 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 913959514 3869835264 16 10166573 43046721 k (by decide +kernel)
  have p5 : Evidence B N (913959514+3869835264*k) (8225635625+34828517376*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (2+16*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (2+16*k)=913959514+3869835264*k by dsimp [parent,ray13718]; ring,
      show 9*(913959514+3869835264*k)-1=8225635625+34828517376*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 8225635625 34828517376 3 9253840079 39182082048 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 25997070617 110075314176 11 9253840079 39182082048 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=25997070617+110075314176*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

theorem leaf13719_10_4 (k : ℕ) : AtRow ray13719 (10+16*k) := by
  unfold AtRow
  rw [show source ray13719 (10+16*k)=5861887+7962624*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (10+16*k)=9003858634+12230590464*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 9003858634+12230590464*k
  let N := 5861887+7962624*k
  have p0 := OneFamilyIssuerPayment.contact B N 9003858634 12230590464 24 95069801 129140163 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 2848877146 3869835264 16 95069801 129140163 k (by decide +kernel)
  have p2 : Evidence B N (2848877146+3869835264*k) (25639894313+34828517376*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (10+16*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (10+16*k)=2848877146+3869835264*k by dsimp [parent,ray13718]; ring,
      show 9*(2848877146+3869835264*k)-1=25639894313+34828517376*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 25639894313 34828517376 3 28844881103 39182082048 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 81034727705 110075314176 11 28844881103 39182082048 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=81034727705+110075314176*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13719_6_5 (k : ℕ) : AtRow ray13719 (6+32*k) := by
  unfold AtRow
  rw [show source ray13719 (6+32*k)=3871231+15925248*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (6+32*k)=5946211018+24461180928*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 5946211018+24461180928*k
  let N := 3871231+15925248*k
  have p0 := OneFamilyIssuerPayment.contact B N 5946211018 24461180928 17 33071807 136048896 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 495517546 2038431744 15 33071807 136048896 k (by decide +kernel)
  have p2 : Evidence B N (495517546+2038431744*k) (4459657913+18345885696*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13720 (6+32*k) member13720 (by decide)
      (by dsimp [parent,ray13720]; omega) (by dsimp [parent,ray13720]; omega)
      (by dsimp [source,ray13720,N]; omega) (by dsimp [parent,ray13720,B]; omega)
    rw [show parent ray13720 (6+32*k)=495517546+2038431744*k by dsimp [parent,ray13720]; ring,
      show 9*(495517546+2038431744*k)-1=4459657913+18345885696*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 4459657913 18345885696 23 31392380 129140163 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 1881418330 7739670528 17 31392380 129140163 k (by decide +kernel)
  have p5 : Evidence B N (1881418330+7739670528*k) (16932764969+69657034752*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (6+32*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (6+32*k)=1881418330+7739670528*k by dsimp [parent,ray13718]; ring,
      show 9*(1881418330+7739670528*k)-1=16932764969+69657034752*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 16932764969 69657034752 3 19049360591 78364164096 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 53515899161 220150628352 11 19049360591 78364164096 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=53515899161+220150628352*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

end CollatzConjecture.OneFamilyTwoDyadicRows
