import Collatz.Community.Ledger.Row314SmallerTransfers
import Collatz.Ledger.AlternatingExit
import Collatz.Ledger.NegativeCycleMerger
import Collatz.Ledger.WeaverGateAlternates

namespace CollatzConjecture.Row314BatchMixedFloorContacts

open Function
open Row314SmallerTransfers (Meets)
open private shortcutIterate_alternating from Collatz.Ledger.AlternatingExit
open private weaverGate_allOdd from Collatz.Ledger.WeaverGateAlternates

set_option maxRecDepth 120000
set_option exponentiation.threshold 60000
set_option maxHeartbeats 3000000

def S : ℕ := 2^128*3^32000
def D : ℕ := 2^6450*3^27789
def F : ℕ := 2^44117*3^4012
abbrev M : ℕ := 2^60*729
def B (q : ℕ) := S*q-10866796334
def C (q : ℕ) := D*q-258780967118
def E (q : ℕ) := F*q-2722724785358

private theorem seed {j o n b : ℕ} (size : n≤2^j) (out : b≤3^o)
    (entry : shortcutStep^[j] (2^j-n)=3^o-b) (deriv : shortcutSlope j (2^j-n)=3^o)
    (w : ℕ) (hw : 0 < w) : shortcutStep^[j] (2^j*w-n)=3^o*w-b := by
  have add : w-1+1=w := Nat.sub_add_cancel hw
  have x := congrArg (fun k : ℕ => 2^j*k) add
  have y := congrArg (fun k : ℕ => 3^o*k) add
  simp only [Nat.mul_add,Nat.mul_one] at x y
  rw [show 2^j*w-n=2^j-n+2^j*(w-1) by omega,shortcutIterate_add_pow,entry,deriv]
  omega

private theorem signedRun {j o n b : ℕ} (size : n≤2^j) (out : b≤3^o)
    (entry : shortcutStep^[j] (2^j-n)=3^o-b) (deriv : shortcutSlope j (2^j-n)=3^o)
    (i v q : ℕ) (hq : 0 < q) :
    shortcutStep^[j] (2^(j+i)*3^v*q-n)=2^i*3^(o+v)*q-b := by
  rw [pow_add,pow_add,show 2^j*2^i*3^v*q=2^j*(2^i*3^v*q) by ac_rfl,
      seed size out entry deriv _ (by positivity)]
  congr 1
  ac_rfl

private theorem upper (i v q n : ℕ) :
    9*(2^i*3^v*q-n)-1=2^i*3^(v+2)*q-(9*n+1) := by
  rw [Nat.mul_sub,Nat.sub_sub,pow_add,show (3:ℕ)^2=9 by decide]
  congr 1
  ac_rfl

private theorem laps {p o n : ℕ}
    (cycle : ∀ k w : ℕ, 0 < w → shortcutStep^[p*k] ((2^p)^k*w-n)=(3^o)^k*w-n)
    (k i v q : ℕ) (hq : 0 < q) :
    shortcutStep^[p*k] (2^(p*k+i)*3^v*q-n)=2^i*3^(o*k+v)*q-n := by
  rw [pow_add,pow_add,pow_mul,pow_mul,
      show (2^p)^k*2^i*3^v*q=(2^p)^k*(2^i*3^v*q) by ac_rfl,cycle _ _ (by positivity)]
  congr 1
  ac_rfl

private theorem ones (k i q : ℕ) (hq : 0 < q) (big : 60≤k+i) :
    shortcutStep^[k] (M*(2^(k+i-60)*q)-1)=2^i*3^(k+6)*q-1 := by
  have s : 2^60*729*(2^(k+i-60)*q)=2^(1*k+i)*3^6*q := by
    rw [show 1*k+i=60+(k+i-60) by omega,pow_add,show (3:ℕ)^6=729 by decide]
    ac_rfl
  change shortcutStep^[k] (2^60*729*(2^(k+i-60)*q)-1)=_
  rw [s]
  simpa only [one_mul] using
    (laps (p:=1) (o:=1) (n:=1) (fun n w pos => by
      simpa only [one_mul,pow_one] using weaverGate_allOdd n w pos) k i 6 q hq)

/-- The two Floor comparisons bridge the negative-five and negative-seventeen
basins to the two normalized minus-one labels, for every positive lift. -/
theorem contacts (q : ℕ) (hq : 0 < q) :
    Meets (B q) (C q) ∧ Meets (9*B q-1) (E q) ∧
    Meets (9*C q-1) (M*(2^34117*q)-1) ∧ Meets (9*E q-1) (M*(2^47996*q)-1) := by
  have bl : shortcutStep^[80] (B q)=2^48*3^32031*q-5 :=
    signedRun (j:=80) (o:=31) (n:=10866796334) (b:=5)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) 48 32000 q hq
  have cl : shortcutStep^[102] (C q)=2^6348*3^27831*q-5 :=
    signedRun (j:=102) (o:=42) (n:=258780967118) (b:=5)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) 6348 27789 q hq
  have bh : shortcutStep^[110] (9*B q-1)=2^18*3^32051*q-17 := by
    unfold B S
    rw [upper]
    exact signedRun (j:=110) (o:=49) (n:=97801167007) (b:=17)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) 18 32002 q hq
  have el : shortcutStep^[99] (E q)=2^44018*3^4051*q-17 :=
    signedRun (j:=99) (o:=39) (n:=2722724785358) (b:=17)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) 44018 4012 q hq
  have ch : shortcutStep^[87] (9*C q-1)=2^6363*3^27820*q-1 := by
    unfold C D
    rw [upper]
    exact signedRun (j:=87) (o:=29) (n:=2329028704063) (b:=1)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) 6363 27791 q hq
  have eh : shortcutStep^[111] (9*E q-1)=2^44006*3^4056*q-1 := by
    unfold E F
    rw [upper]
    exact signedRun (j:=111) (o:=42) (n:=24504523068223) (b:=1)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) 44006 4014 q hq
  refine ⟨⟨80,3*2100+102,?_⟩,⟨110,11*4000+99,?_⟩,⟨87,27814,?_⟩,⟨111,4050,?_⟩⟩
  · rw [bl,iterate_add_apply,cl]
    exact (laps (p:=3) (o:=2) (n:=5) shortcutIterate_alternating 2100 48 27831 q hq).symm
  · rw [bh,iterate_add_apply,el]
    exact (laps (p:=11) (o:=7) (n:=17) shortcutIterate_minusSeventeenBlocks 4000 18 4051 q hq).symm
  · exact ch.trans (ones 27814 6363 q hq (by decide)).symm
  · exact eh.trans (ones 4050 44006 q hq (by decide)).symm

#print axioms contacts

end CollatzConjecture.Row314BatchMixedFloorContacts
