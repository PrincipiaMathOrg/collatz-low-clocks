import Collatz.Community.Ledger.OneFamilyTwoDyadic13714Wallets

namespace CollatzConjecture.OneFamilyTwoDyadicRows
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilyOriginalIssuerSieve OneFamilySparseIssuerLabels
open OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem leaf13714_388_11 (k : ℕ) : AtRow ray13714 (388+2048*k) := by
  unfold AtRow
  rw [show source ray13714 (388+2048*k)=193647103+1019215872*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (388+2048*k)=297441950410+1565515579392*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 297441950410+1565515579392*k
  let N := 193647103+1019215872*k
  have p0 := OneFamilyIssuerPayment.contact B N 297441950410 1565515579392 17 1654321151 8707129344 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 24786829162 130459631616 15 1654321151 8707129344 k (by decide +kernel)
  have p2 : Evidence B N (24786829162+130459631616*k) (223081462457+1174136684544*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13715 (388+2048*k) member13715 (by decide)
      (by dsimp [parent,ray13715]; omega) (by dsimp [parent,ray13715]; omega)
      (by dsimp [source,ray13715,N]; omega) (by dsimp [parent,ray13715,B]; omega)
    rw [show parent ray13715 (388+2048*k)=24786829162+130459631616*k by dsimp [parent,ray13715]; ring,
      show 9*(24786829162+130459631616*k)-1=223081462457+1174136684544*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 223081462457 1174136684544 29 17886842597 94143178827 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 94112492122 495338913792 23 17886842597 94143178827 k (by decide +kernel)
  have p5 : Evidence B N (94112492122+495338913792*k) (847012429097+4458050224128*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (388+2048*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (388+2048*k)=94112492122+495338913792*k by dsimp [parent,ray13713]; ring,
      show 9*(94112492122+495338913792*k)-1=847012429097+4458050224128*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 847012429097 4458050224128 3 952888982735 5015306502144 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 2676977553689 14089640214528 11 952888982735 5015306502144 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=2676977553689+14089640214528*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

theorem leaf13714_1412_11 (k : ℕ) : AtRow ray13714 (1412+2048*k) := by
  unfold AtRow
  rw [show source ray13714 (1412+2048*k)=703255039+1019215872*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (1412+2048*k)=1080199740106+1565515579392*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 1080199740106+1565515579392*k
  let N := 703255039+1019215872*k
  have p0 := OneFamilyIssuerPayment.contact B N 1080199740106 1565515579392 31 194875296032 282429536481 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 341781949018 495338913792 23 194875296032 282429536481 k (by decide +kernel)
  have p2 : Evidence B N (341781949018+495338913792*k) (3076037541161+4458050224128*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (1412+2048*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (1412+2048*k)=341781949018+495338913792*k by dsimp [parent,ray13713]; ring,
      show 9*(341781949018+495338913792*k)-1=3076037541161+4458050224128*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 3076037541161 4458050224128 3 3460542233807 5015306502144 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 9721797660953 14089640214528 11 3460542233807 5015306502144 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=9721797660953+14089640214528*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13714_900_10 (k : ℕ) : AtRow ray13714 (900+1024*k) := by
  unfold AtRow
  rw [show source ray13714 (900+1024*k)=448451071+509607936*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (900+1024*k)=688820845258+782757789696*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  have dead := excluded 448451071 509607936 21 k (by decide) (by decide +kernel)
  rw [live] at dead
  contradiction

theorem leaf13714_68_7 (k : ℕ) : AtRow ray13714 (68+128*k) := by
  unfold AtRow
  rw [show source ray13714 (68+128*k)=34394623+63700992*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (68+128*k)=52830141130+97844723712*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  have dead := excluded 34394623 63700992 18 k (by decide) (by decide +kernel)
  rw [live] at dead
  contradiction

theorem leaf13714_36_7 (k : ℕ) : AtRow ray13714 (36+128*k) := by
  unfold AtRow
  rw [show source ray13714 (36+128*k)=18469375+63700992*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (36+128*k)=28368960202+97844723712*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 28368960202+97844723712*k
  let N := 18469375+63700992*k
  have p0 := OneFamilyIssuerPayment.contact B N 28368960202 97844723712 27 1010953325 3486784401 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 8976116314 30958682112 19 1010953325 3486784401 k (by decide +kernel)
  have p2 : Evidence B N (8976116314+30958682112*k) (80785046825+278628139008*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (36+128*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (36+128*k)=8976116314+30958682112*k by dsimp [parent,ray13713]; ring,
      show 9*(8976116314+30958682112*k)-1=80785046825+278628139008*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 80785046825 278628139008 3 90883177679 313456656384 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 255320641817 880602513408 11 90883177679 313456656384 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=255320641817+880602513408*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

end CollatzConjecture.OneFamilyTwoDyadicRows
