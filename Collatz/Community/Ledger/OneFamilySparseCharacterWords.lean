import Mathlib.Data.Nat.ChineseRemainder
import Collatz.Community.Ledger.AdjacentMergeRow18717
import Collatz.Community.Ledger.OneFamilySparseCharacterConnector

namespace CollatzConjecture.OneFamilySparseCharacterTower

open Function
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)
open TriplingOneFamilySparseRequests (Q)

def buyer (t : ℕ) := 154+432*t
def degree (t : ℕ) := 1459+4096*t
def donor (s : ℕ) := 7078034+2^23*(7+9*s)

def Phase (k t u s : ℕ) : Prop :=
  2^27*degree t = 15548057 + 3^(k+14)*u ∧ 2^k*u = 51463 + 59049*s

def Admitted (t : ℕ) : Prop := ∃ k u s, 67≤k ∧ Phase k t u s

private theorem affine (h a t : ℕ) :
    shortcutStep^[h] (a+2^h*t) = shortcutStep^[h] a + shortcutSlope h a*t :=
  shortcutIterate_add_pow h a t

theorem fixed (h a b p : ℕ) (eqn : (shortcutStep^[h] a,shortcutSlope h a)=(b,p))
    (t : ℕ) : shortcutStep^[h] (a+2^h*t)=b+p*t := by
  rw [affine,Prod.mk.inj eqn |>.1,Prod.mk.inj eqn |>.2]

theorem receiver (t : ℕ) : shortcutStep^[8] (degree t)=buyer t ∧
    shortcutStep^[11] (9*degree t-1)=shortcutStep^[3] (9*buyer t-1) := by
  change shortcutStep^[8] (1459+4096*t)=154+432*t ∧ _
  have xu : 9*degree t-1=13130+2^11*(18*t) := by unfold degree; omega
  have cu : 9*buyer t-1=1385+2^3*(486*t) := by unfold buyer; omega
  constructor
  · rw [show 1459+4096*t=1459+2^8*(16*t) by omega,
      fixed 8 1459 154 27 (by decide +kernel)]
    omega
  · rw [xu,cu,fixed 11 13130 1559 243 (by decide +kernel),
      fixed 3 1385 1559 9 (by decide +kernel)]
    omega

theorem connector_index {k t u s : ℕ} (phase : Phase k t u s) :
    ∃ z, degree t=11800+59049*z := by
  obtain ⟨eqn,_⟩ := phase
  have h : 134217728*degree t = 15548057 + 59049*(81*(3^k*u)) := by
    change 2^27*degree t = _
    rw [eqn,pow_add]
    ring
  have mm : 134217728*degree t ≡ 134217728*11800 [MOD 59049] := by
    change (134217728*degree t)%59049=(134217728*11800)%59049
    rw [h,Nat.add_mul_mod_self_left]
  have same := (Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.gcd 59049 134217728=1) mm)
  change degree t%59049=11800%59049 at same
  exact ⟨degree t/59049,by omega⟩


end CollatzConjecture.OneFamilySparseCharacterTower
