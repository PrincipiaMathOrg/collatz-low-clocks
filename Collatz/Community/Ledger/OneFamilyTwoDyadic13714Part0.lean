import Collatz.Community.Ledger.OneFamilyTwoDyadic13714Wallets

namespace CollatzConjecture.OneFamilyTwoDyadicRows
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilyOriginalIssuerSieve OneFamilySparseIssuerLabels
open OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem leaf13714_0_4 (k : ℕ) : AtRow ray13714 (0+16*k) := by
  unfold AtRow
  rw [show source ray13714 (0+16*k)=553471+7962624*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (0+16*k)=850131658+12230590464*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 850131658+12230590464*k
  let N := 553471+7962624*k
  have p0 := OneFamilyIssuerPayment.contact B N 850131658 12230590464 24 8976359 129140163 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 268986970 3869835264 16 8976359 129140163 k (by decide +kernel)
  have p2 : Evidence B N (268986970+3869835264*k) (2420882729+34828517376*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (0+16*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (0+16*k)=268986970+3869835264*k by dsimp [parent,ray13713]; ring,
      show 9*(268986970+3869835264*k)-1=2420882729+34828517376*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 2420882729 34828517376 3 2723493071 39182082048 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 7651184921 110075314176 11 2723493071 39182082048 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=7651184921+110075314176*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13714_8_4 (k : ℕ) : AtRow ray13714 (8+16*k) := by
  unfold AtRow
  rw [show source ray13714 (8+16*k)=4534783+7962624*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (8+16*k)=6965426890+12230590464*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 6965426890+12230590464*k
  let N := 4534783+7962624*k
  have p0 := OneFamilyIssuerPayment.contact B N 6965426890 12230590464 17 38740511 68024448 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 580452202 1019215872 15 38740511 68024448 k (by decide +kernel)
  have p2 : Evidence B N (580452202+1019215872*k) (5224069817+9172942848*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13715 (8+16*k) member13715 (by decide)
      (by dsimp [parent,ray13715]; omega) (by dsimp [parent,ray13715]; omega)
      (by dsimp [source,ray13715,N]; omega) (by dsimp [parent,ray13715,B]; omega)
    rw [show parent ray13715 (8+16*k)=580452202+1019215872*k by dsimp [parent,ray13715]; ring,
      show 9*(580452202+1019215872*k)-1=5224069817+9172942848*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 5224069817 9172942848 22 24515480 43046721 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 2203904602 3869835264 16 24515480 43046721 k (by decide +kernel)
  have p5 : Evidence B N (2203904602+3869835264*k) (19835141417+34828517376*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (8+16*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (8+16*k)=2203904602+3869835264*k by dsimp [parent,ray13713]; ring,
      show 9*(2203904602+3869835264*k)-1=19835141417+34828517376*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 19835141417 34828517376 3 22314534095 39182082048 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 62688842009 110075314176 11 22314534095 39182082048 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=62688842009+110075314176*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

theorem leaf13714_4_9 (k : ℕ) : AtRow ray13714 (4+512*k) := by
  unfold AtRow
  rw [show source ray13714 (4+512*k)=2544127+254803968*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (4+512*k)=3907779274+391378894848*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 3907779274+391378894848*k
  let N := 2544127+254803968*k
  have p0 := OneFamilyIssuerPayment.contact B N 3907779274 391378894848 29 313328756 31381059609 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 1236445786 123834728448 21 313328756 31381059609 k (by decide +kernel)
  have p2 : Evidence B N (1236445786+123834728448*k) (11128012073+1114512556032*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (4+512*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (4+512*k)=1236445786+123834728448*k by dsimp [parent,ray13713]; ring,
      show 9*(1236445786+123834728448*k)-1=11128012073+1114512556032*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 11128012073 1114512556032 3 12519013583 1253826625536 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 35170013465 3522410053632 11 12519013583 1253826625536 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=35170013465+3522410053632*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13714_260_9 (k : ℕ) : AtRow ray13714 (260+512*k) := by
  unfold AtRow
  rw [show source ray13714 (260+512*k)=129946111+254803968*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (260+512*k)=199597226698+391378894848*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 199597226698+391378894848*k
  let N := 129946111+254803968*k
  have p0 := OneFamilyIssuerPayment.contact B N 199597226698 391378894848 17 1110125567 2176782336 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 16633102186 32614907904 15 1110125567 2176782336 k (by decide +kernel)
  have p2 : Evidence B N (16633102186+32614907904*k) (149697919673+293534171136*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13715 (260+512*k) member13715 (by decide)
      (by dsimp [parent,ray13715]; omega) (by dsimp [parent,ray13715]; omega)
      (by dsimp [source,ray13715,N]; omega) (by dsimp [parent,ray13715,B]; omega)
    rw [show parent ray13715 (260+512*k)=16633102186+32614907904*k by dsimp [parent,ray13715]; ring,
      show 9*(16633102186+32614907904*k)-1=149697919673+293534171136*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 149697919673 293534171136 27 5334619520 10460353203 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 63153810010 123834728448 21 5334619520 10460353203 k (by decide +kernel)
  have p5 : Evidence B N (63153810010+123834728448*k) (568384290089+1114512556032*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (260+512*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (260+512*k)=63153810010+123834728448*k by dsimp [parent,ray13713]; ring,
      show 9*(63153810010+123834728448*k)-1=568384290089+1114512556032*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 568384290089 1114512556032 3 639432326351 1253826625536 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 1796375040281 3522410053632 11 639432326351 1253826625536 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=1796375040281+3522410053632*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

theorem leaf13714_132_9 (k : ℕ) : AtRow ray13714 (132+512*k) := by
  unfold AtRow
  rw [show source ray13714 (132+512*k)=66245119+254803968*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (132+512*k)=101752502986+391378894848*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  have dead := excluded 66245119 254803968 20 k (by decide) (by decide +kernel)
  rw [live] at dead
  contradiction

end CollatzConjecture.OneFamilyTwoDyadicRows
