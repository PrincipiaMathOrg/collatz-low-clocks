import Collatz.Community.Ledger.Original54HeightOneBook
import Mathlib.Data.Nat.ModEq
namespace CollatzConjecture.Remaining729TwoContacts
open Function
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

def N (q : ℕ) := 131005696+306110016*q
def X (q : ℕ) := 129242395+301989888*q
def Y (q : ℕ) := 109048267+254803968*q

theorem geometry (q : ℕ) : N q=256+288*(454880+1062882*q) ∧
    0<X q ∧ X q%1152=667 ∧ X q<N q-12 ∧ 0<Y q ∧ Y q%1152=1099 ∧ Y q<N q-12 := by
  unfold N X Y;omega

theorem paths (q : ℕ) :
    shortcutStep^[24] (X q)=shortcutStep^[1] (N q/16-1) ∧
    shortcutStep^[15] (9*X q-1)=shortcutStep^[10] (Y q) ∧
    shortcutStep^[17] (9*Y q-1)=N q/8-1 := by
  have a:=lift (by decide +kernel : pair 24 1 129242395 8187855 301989888 19131876) q
  have b:=lift (by decide +kernel : pair 15 10 1163181554 109048267 2717908992 254803968) q
  have c:=lift (by decide +kernel : pair 17 0 981434402 16375711 2293235712 38263752) q
  rw [show N q/16-1=8187855+19131876*q by unfold N;omega,
      show N q/8-1=16375711+38263752*q by unfold N;omega,
      show 9*X q-1=1163181554+2717908992*q by unfold X;omega,
      show 9*Y q-1=981434402+2293235712*q by unfold Y;omega]
  exact ⟨a,b,c⟩

private theorem from_modular {e r m : ℕ} (checked : Nat.powMod 2 e m=r%m) :
    (2:ℕ)^e ≡ r [MOD m] := (Nat.powMod_def 2 e m).symm.trans checked

theorem powers (u : ℕ) : ∃ q,2^(770+54*(10935+59049*u))=N q := by
  have first : (2:ℕ)^591260 ≡ 131005696 [MOD 306110016] :=
    from_modular (by decide +kernel : Nat.powMod 2 591260 306110016=131005696%306110016)
  have step : 131005696*(2:ℕ)^3188646 ≡ 131005696 [MOD 306110016] := by
    change (_*2^3188646)%306110016=_
    rw [Nat.mul_mod,←Nat.powMod_def]
    decide +kernel
  have gen (z : ℕ) : (2:ℕ)^(591260+3188646*z) ≡ 131005696 [MOD 306110016] := by
    induction z with
    | zero=>simpa using first
    | succ z ih=>rw [Nat.mul_succ,←Nat.add_assoc,pow_add];exact (ih.mul_right _).trans step
  have h:=gen u
  rw [show 591260+3188646*u=770+54*(10935+59049*u) by omega] at h
  change _%306110016=131005696%306110016 at h
  norm_num at h
  let w:=(2:ℕ)^(770+54*(10935+59049*u))
  have eq:=(Nat.mod_add_div w 306110016).symm
  change w%306110016=131005696 at h
  rw [h] at eq
  exact ⟨w/306110016,eq⟩

#print axioms paths
#print axioms powers
end CollatzConjecture.Remaining729TwoContacts
