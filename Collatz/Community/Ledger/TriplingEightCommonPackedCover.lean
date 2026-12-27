import Collatz.Community.Ledger.TriplingClockTwoNinePackedWordsA
import Collatz.Community.Ledger.TriplingClockTwoNinePackedWordsB
import Collatz.Community.Ledger.TriplingClockTwoNinePackedWordsC
import Collatz.Community.Ledger.TriplingEightCommonExtraWordsA
import Collatz.Community.Ledger.TriplingGatesKernel
namespace CollatzConjecture.TriplingEightCommonIntervalData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
abbrev mask : List (Nat × Nat) := [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280),(576,460)]
def unpack : Nat → Nat → List Nat
 | 0,_ => []
 | k+1,n => if n≤1 then [] else n%6 :: unpack k (n/6)
noncomputable def oldCode (i : Nat) : Nat :=
 if i<400 then TriplingClockTwoNinePackedInterval.book0[i-0]! else
 if i<800 then TriplingClockTwoNinePackedInterval.book1[i-400]! else
 if i<1200 then TriplingClockTwoNinePackedInterval.book2[i-800]! else
 if i<1600 then TriplingClockTwoNinePackedInterval.book3[i-1200]! else
 if i<2000 then TriplingClockTwoNinePackedInterval.book4[i-1600]! else
 if i<2400 then TriplingClockTwoNinePackedInterval.book5[i-2000]! else
 if i<2800 then TriplingClockTwoNinePackedInterval.book6[i-2400]! else
 if i<3200 then TriplingClockTwoNinePackedInterval.book7[i-2800]! else
 if i<3600 then TriplingClockTwoNinePackedInterval.book8[i-3200]! else
 if i<4000 then TriplingClockTwoNinePackedInterval.book9[i-3600]! else
 if i<4400 then TriplingClockTwoNinePackedInterval.book10[i-4000]! else
 if i<4800 then TriplingClockTwoNinePackedInterval.book11[i-4400]! else
 if i<5200 then TriplingClockTwoNinePackedInterval.book12[i-4800]! else
 TriplingClockTwoNinePackedInterval.book13[i-5200]!
noncomputable def extraCode (i : Nat) : Nat :=
 if i<400 then extra0[i-0]! else
 if i<800 then extra1[i-400]! else
 if i<1200 then extra2[i-800]! else
 extra3[i-1200]!
noncomputable def word (i : Nat) := unpack 300 (if i<5364 then oldCode i else extraCode (i-5364))
noncomputable def decode : Nat → Nat → List NCover → List NCover
 | 0,_,st => st
 | k+1,n,st =>
   if n≤1 then st else
   match n%4,st with
   | 3,_ => decode k (n/65536) (.word (word (n/4%16384)) :: st)
   | 1,r::l::other => decode k (n/4) (.two l r :: other)
   | 2,r::m::l::other => decode k (n/4) (.three l m r :: other)
   | 0,.word r :: .word l :: .word p :: other => decode k (n/4) (.fork p l r :: other)
   | _,_ => st
noncomputable def tree (n : Nat) := (decode 4096 n []).headD (.word [])
theorem pair {l r : NCover} {a s : Nat} (hl : gSafe mask 38 38 l a (2*s)=true)
    (hr : gSafe mask 38 38 r (a+s) (2*s)=true) :
    gSafe mask 38 38 (.two l r) a s=true := Bool.and_eq_true_iff.mpr ⟨hl,hr⟩
theorem triple {l m r : NCover} {a s : Nat} (hl : gSafe mask 38 38 l a (3*s)=true)
    (hm : gSafe mask 38 38 m (a+s) (3*s)=true) (hr : gSafe mask 38 38 r (a+2*s) (3*s)=true) :
    gSafe mask 38 38 (.three l m r) a s=true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hl,hm⟩,hr⟩
end CollatzConjecture.TriplingEightCommonIntervalData
