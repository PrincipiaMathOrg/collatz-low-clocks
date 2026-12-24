import Collatz.Community.Ledger.OneFamilyTwoDyadic13719Wallets

namespace CollatzConjecture.OneFamilyTwoDyadicRows
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilyOriginalIssuerSieve OneFamilySparseIssuerLabels
open OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem leaf13719_558_10 (k : ℕ) : AtRow ray13719 (558+1024*k) := by
  unfold AtRow
  rw [show source ray13719 (558+1024*k)=278581759+509607936*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (558+1024*k)=427901582026+782757789696*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  have dead := excluded 278581759 509607936 21 k (by decide) (by decide +kernel)
  rw [live] at dead
  contradiction

theorem leaf13719_302_9 (k : ℕ) : AtRow ray13719 (302+512*k) := by
  unfold AtRow
  rw [show source ray13719 (302+512*k)=151179775+254803968*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (302+512*k)=232212134602+391378894848*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  have dead := excluded 151179775 254803968 20 k (by decide) (by decide +kernel)
  rw [live] at dead
  contradiction

theorem leaf13719_174_9 (k : ℕ) : AtRow ray13719 (174+512*k) := by
  unfold AtRow
  rw [show source ray13719 (174+512*k)=87478783+254803968*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (174+512*k)=134367410890+391378894848*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 134367410890+391378894848*k
  let N := 87478783+254803968*k
  have p0 := OneFamilyIssuerPayment.contact B N 134367410890 391378894848 29 10773681959 31381059609 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 42514688602 123834728448 21 10773681959 31381059609 k (by decide +kernel)
  have p2 : Evidence B N (42514688602+123834728448*k) (382632197417+1114512556032*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (174+512*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (174+512*k)=42514688602+123834728448*k by dsimp [parent,ray13718]; ring,
      show 9*(42514688602+123834728448*k)-1=382632197417+1114512556032*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 382632197417 1114512556032 3 430461222095 1253826625536 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 1209306698009 3522410053632 11 430461222095 1253826625536 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=1209306698009+3522410053632*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip))))) inv live below

theorem leaf13719_430_9 (k : ℕ) : AtRow ray13719 (430+512*k) := by
  unfold AtRow
  rw [show source ray13719 (430+512*k)=214880767+254803968*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (430+512*k)=330056858314+391378894848*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  let B := 330056858314+391378894848*k
  let N := 214880767+254803968*k
  have p0 := OneFamilyIssuerPayment.contact B N 330056858314 391378894848 17 1835719679 2176782336 k (by decide +kernel)
  have p1 := OneFamilyIssuerPayment.contact B N 27504738154 32614907904 15 1835719679 2176782336 k (by decide +kernel)
  have p2 : Evidence B N (27504738154+32614907904*k) (247542643385+293534171136*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13720 (430+512*k) member13720 (by decide)
      (by dsimp [parent,ray13720]; omega) (by dsimp [parent,ray13720]; omega)
      (by dsimp [source,ray13720,N]; omega) (by dsimp [parent,ray13720,B]; omega)
    rw [show parent ray13720 (430+512*k)=27504738154+32614907904*k by dsimp [parent,ray13720]; ring,
      show 9*(27504738154+32614907904*k)-1=247542643385+293534171136*k by omega] at pay
    exact pay
  have p3 := OneFamilyIssuerPayment.contact B N 247542643385 293534171136 27 8821403921 10460353203 k (by decide +kernel)
  have p4 := OneFamilyIssuerPayment.contact B N 104432052826 123834728448 21 8821403921 10460353203 k (by decide +kernel)
  have p5 : Evidence B N (104432052826+123834728448*k) (939888475433+1114512556032*k) := by
    have pay := Evidence.earlier (B:=B) (N:=N) ray13718 (430+512*k) member13718 (by decide)
      (by dsimp [parent,ray13718]; omega) (by dsimp [parent,ray13718]; omega)
      (by dsimp [source,ray13718,N]; omega) (by dsimp [parent,ray13718,B]; omega)
    rw [show parent ray13718 (430+512*k)=104432052826+123834728448*k by dsimp [parent,ray13718]; ring,
      show 9*(104432052826+123834728448*k)-1=939888475433+1114512556032*k by omega] at pay
    exact pay
  have p6 := OneFamilyIssuerPayment.contact B N 939888475433 1114512556032 3 1057374534863 1253826625536 k (by decide +kernel)
  have p7 := OneFamilyIssuerPayment.contact B N 2970511724825 3522410053632 11 1057374534863 1253826625536 k (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [show 9*B-1=2970511724825+3522410053632*k by dsimp [B]; omega]
  exact label (p0.join (p1.flip.join (p2.join (p3.join (p4.flip.join (p5.join (p6.join (p7.flip)))))))) inv live below

theorem leaf13719_110_7 (k : ℕ) : AtRow ray13719 (110+128*k) := by
  unfold AtRow
  rw [show source ray13719 (110+128*k)=55628287+63700992*k by dsimp [source,ray13719]; ring,
    show parent ray13719 (110+128*k)=85445049034+97844723712*k by dsimp [parent,ray13719]; ring]
  intro P inv live below
  have dead := excluded 55628287 63700992 18 k (by decide) (by decide +kernel)
  rw [live] at dead
  contradiction

end CollatzConjecture.OneFamilyTwoDyadicRows
