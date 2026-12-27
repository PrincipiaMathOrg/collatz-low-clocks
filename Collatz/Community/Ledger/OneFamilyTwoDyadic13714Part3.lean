import Collatz.Community.Ledger.OneFamilyTwoDyadic13714Wallets

namespace CollatzConjecture.OneFamilyTwoDyadicRows
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilyOriginalIssuerSieve OneFamilySparseIssuerLabels
open OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem leaf13714_2_3 (k : ℕ) : AtRow ray13714 (2+8*k) := by
  unfold AtRow
  rw [show source ray13714 (2+8*k)=1548799+3981312*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (2+8*k)=2378955466+6115295232*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 2378955466+6115295232*k
  let N := 1548799+3981312*k
  have p0 := OneFamilyIssuerPayment.contact B N 2378955466 6115295232 17 13231343 34012224 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 198246250 509607936 15 13231343 34012224 k (by decide +kernel)
  have p2 : Evidence B N (198246250+509607936*k) (1784216249+4586471424*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13715 (2+8*k) member13715 (by decide)
      (by dsimp [parent,ray13715]; omega) (by dsimp [parent,ray13715]; omega)
      (by dsimp [source,ray13715,N]; omega) (by dsimp [parent,ray13715,B]; omega)
    rw [show parent ray13715 (2+8*k)=198246250+509607936*k by dsimp [parent,ray13715]; ring,
      show 9*(198246250+509607936*k)-1=1784216249+4586471424*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 1784216249 4586471424 21 5581973 14348907 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 752716378 1934917632 15 5581973 14348907 k (by decide +kernel)
  have p5 : Evidence B N (752716378+1934917632*k) (6774447401+17414258688*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (2+8*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (2+8*k)=752716378+1934917632*k by dsimp [parent,ray13713]; ring,
      show 9*(752716378+1934917632*k)-1=6774447401+17414258688*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 6774447401 17414258688 3 7621253327 19591041024 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 21410599193 55037657088 11 7621253327 19591041024 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=21410599193+55037657088*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

theorem leaf13714_6_3 (k : ℕ) : AtRow ray13714 (6+8*k) := by
  unfold AtRow
  rw [show source ray13714 (6+8*k)=3539455+3981312*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (6+8*k)=5436603082+6115295232*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 5436603082+6115295232*k
  let N := 3539455+3981312*k
  have p0 := OneFamilyIssuerPayment.contact B N 5436603082 6115295232 23 38269280 43046721 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 1720175194 1934917632 15 38269280 43046721 k (by decide +kernel)
  have p2 : Evidence B N (1720175194+1934917632*k) (15481576745+17414258688*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (6+8*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (6+8*k)=1720175194+1934917632*k by dsimp [parent,ray13713]; ring,
      show 9*(1720175194+1934917632*k)-1=15481576745+17414258688*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 15481576745 17414258688 3 17416773839 19591041024 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 48929427737 55037657088 11 17416773839 19591041024 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=48929427737+55037657088*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13714_1_2 (k : ℕ) : AtRow ray13714 (1+4*k) := by
  unfold AtRow
  rw [show source ray13714 (1+4*k)=1051135+1990656*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (1+4*k)=1614543562+3057647616*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 1614543562+3057647616*k
  let N := 1051135+1990656*k
  have p0 := OneFamilyIssuerPayment.contact B N 1614543562 3057647616 17 8979815 17006112 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 134545258 254803968 15 8979815 17006112 k (by decide +kernel)
  have p2 : Evidence B N (134545258+254803968*k) (1210907321+2293235712*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13715 (1+4*k) member13715 (by decide)
      (by dsimp [parent,ray13715]; omega) (by dsimp [parent,ray13715]; omega)
      (by dsimp [source,ray13715,N]; omega) (by dsimp [parent,ray13715,B]; omega)
    rw [show parent ray13715 (1+4*k)=134545258+254803968*k by dsimp [parent,ray13715]; ring,
      show 9*(134545258+254803968*k)-1=1210907321+2293235712*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 1210907321 2293235712 20 2525573 4782969 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 510851674 967458816 14 2525573 4782969 k (by decide +kernel)
  have p5 : Evidence B N (510851674+967458816*k) (4597665065+8707129344*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (1+4*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (1+4*k)=510851674+967458816*k by dsimp [parent,ray13713]; ring,
      show 9*(510851674+967458816*k)-1=4597665065+8707129344*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 4597665065 8707129344 3 5172373199 9795520512 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 14530892057 27518828544 11 5172373199 9795520512 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=14530892057+27518828544*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

theorem leaf13714_3_2 (k : ℕ) : AtRow ray13714 (3+4*k) := by
  unfold AtRow
  rw [show source ray13714 (3+4*k)=2046463+1990656*k by dsimp [source,ray13714]; ring,
    show parent ray13714 (3+4*k)=3143367370+3057647616*k by dsimp [parent,ray13714]; ring]
  intro P inv live below
  let B := 3143367370+3057647616*k
  let N := 2046463+1990656*k
  have p0 := OneFamilyIssuerPayment.contact B N 3143367370 3057647616 22 14751173 14348907 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 994581082 967458816 14 14751173 14348907 k (by decide +kernel)
  have p2 : Evidence B N (994581082+967458816*k) (8951229737+8707129344*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13713 (3+4*k) member13713 (by decide)
      (by dsimp [parent,ray13713]; omega) (by dsimp [parent,ray13713]; omega)
      (by dsimp [source,ray13713,N]; omega) (by dsimp [parent,ray13713,B]; omega)
    rw [show parent ray13713 (3+4*k)=994581082+967458816*k by dsimp [parent,ray13713]; ring,
      show 9*(994581082+967458816*k)-1=8951229737+8707129344*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 8951229737 8707129344 3 10070133455 9795520512 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 28290306329 27518828544 11 10070133455 9795520512 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=28290306329+27518828544*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

end CollatzConjecture.OneFamilyTwoDyadicRows
