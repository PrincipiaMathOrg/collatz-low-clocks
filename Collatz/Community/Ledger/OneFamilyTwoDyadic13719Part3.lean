import Collatz.Community.Ledger.OneFamilyTwoDyadic13719Wallets

namespace CollatzConjecture.OneFamilyTwoDyadicRows
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilyOriginalIssuerSieve OneFamilySparseIssuerLabels
open OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem leaf13719_30_6 (k : ℕ) : AtRow ray13719 (30+64*k) := by
  unfold AtRow
  rw [show source ray13719 (30+64*k)=15815167+31850496*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (30+64*k)=24292096714+48922361856*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 24292096714+48922361856*k
  let N := 15815167+31850496*k
  have p0 := OneFamilyIssuerPayment.contact B N 24292096714 48922361856 26 577113761 1162261467 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 7686171226 15479341056 18 577113761 1162261467 k (by decide +kernel)
  have p2 : Evidence B N (7686171226+15479341056*k) (69175541033+139314069504*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (30+64*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (30+64*k)=7686171226+15479341056*k by dsimp [parent,ray13718]; ring,
      show 9*(7686171226+15479341056*k)-1=69175541033+139314069504*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 69175541033 139314069504 3 77822483663 156728328192 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 218628870425 440301256704 11 77822483663 156728328192 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=218628870425+440301256704*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13719_62_6 (k : ℕ) : AtRow ray13719 (62+64*k) := by
  unfold AtRow
  rw [show source ray13719 (62+64*k)=31740415+31850496*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (62+64*k)=48753277642+48922361856*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 48753277642+48922361856*k
  let N := 31740415+31850496*k
  have p0 := OneFamilyIssuerPayment.contact B N 48753277642 48922361856 17 271157375 272097792 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 4062773098 4076863488 15 271157375 272097792 k (by decide +kernel)
  have p2 : Evidence B N (4062773098+4076863488*k) (36564957881+36691771392*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13720 (62+64*k) member13720 (by decide)
      (by dsimp [parent,ray13720]; omega) (by dsimp [parent,ray13720]; omega)
      (by dsimp [source,ray13720,N]; omega) (by dsimp [parent,ray13720,B]; omega)
    rw [show parent ray13720 (62+64*k)=4062773098+4076863488*k by dsimp [parent,ray13720]; ring,
      show 9*(4062773098+4076863488*k)-1=36564957881+36691771392*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 36564957881 36691771392 24 386081498 387420489 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 15425841754 15479341056 18 386081498 387420489 k (by decide +kernel)
  have p5 : Evidence B N (15425841754+15479341056*k) (138832575785+139314069504*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (62+64*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (62+64*k)=15425841754+15479341056*k by dsimp [parent,ray13718]; ring,
      show 9*(15425841754+15479341056*k)-1=138832575785+139314069504*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 138832575785 139314069504 3 156186647759 156728328192 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 438779498777 440301256704 11 156186647759 156728328192 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=438779498777+440301256704*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

theorem leaf13719_1_2 (k : ℕ) : AtRow ray13719 (1+4*k) := by
  unfold AtRow
  rw [show source ray13719 (1+4*k)=1382911+1990656*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (1+4*k)=2124151498+3057647616*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 2124151498+3057647616*k
  let N := 1382911+1990656*k
  have p0 := OneFamilyIssuerPayment.contact B N 2124151498 3057647616 22 9968204 14348907 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 672094810 967458816 14 9968204 14348907 k (by decide +kernel)
  have p2 : Evidence B N (672094810+967458816*k) (6048853289+8707129344*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (1+4*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (1+4*k)=672094810+967458816*k by dsimp [parent,ray13718]; ring,
      show 9*(672094810+967458816*k)-1=6048853289+8707129344*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 6048853289 8707129344 3 6804959951 9795520512 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 19117363481 27518828544 11 6804959951 9795520512 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=19117363481+27518828544*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13719_3_2 (k : ℕ) : AtRow ray13719 (3+4*k) := by
  unfold AtRow
  rw [show source ray13719 (3+4*k)=2378239+1990656*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (3+4*k)=3652975306+3057647616*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 3652975306+3057647616*k
  let N := 2378239+1990656*k
  have p0 := OneFamilyIssuerPayment.contact B N 3652975306 3057647616 17 20317223 17006112 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 304414570 254803968 15 20317223 17006112 k (by decide +kernel)
  have p2 : Evidence B N (304414570+254803968*k) (2739731129+2293235712*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13720 (3+4*k) member13720 (by decide)
      (by dsimp [parent,ray13720]; omega) (by dsimp [parent,ray13720]; omega)
      (by dsimp [source,ray13720,N]; omega) (by dsimp [parent,ray13720,B]; omega)
    rw [show parent ray13720 (3+4*k)=304414570+254803968*k by dsimp [parent,ray13720]; ring,
      show 9*(304414570+254803968*k)-1=2739731129+2293235712*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 2739731129 2293235712 20 5714219 4782969 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 1155824218 967458816 14 5714219 4782969 k (by decide +kernel)
  have p5 : Evidence B N (1155824218+967458816*k) (10402417961+8707129344*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (3+4*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (3+4*k)=1155824218+967458816*k by dsimp [parent,ray13718]; ring,
      show 9*(1155824218+967458816*k)-1=10402417961+8707129344*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 10402417961 8707129344 3 11702720207 9795520512 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 32876777753 27518828544 11 11702720207 9795520512 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=32876777753+27518828544*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

end CollatzConjecture.OneFamilyTwoDyadicRows
