import Collatz.Community.Ledger.Original54HeightOneBook
import Mathlib.Data.Nat.ModEq
namespace CollatzConjecture.DepthEightPowerContacts
open Function
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
set_option exponentiation.threshold 2048

def v (q : ℕ) := 204337798072625822047305859321+1157756750738093858028716556288*q
def b (q : ℕ) := 18122410868333393457428513662162+102679698618486581521232959635456*q
def k (q : ℕ) := 2272983624190433109626555960+12878489246949316749617528832*q
def N (q : ℕ) := 654619283766844735572448116736+3709004903121403223889848303616*q
def s (z : ℕ) := 1722062702521+2541865828329*z

theorem geometry (q : ℕ) :
    N q=256+288*k q ∧ 6561*v q+70247=2048*N q ∧ v q%9=7 ∧ (k q)%2=0 ∧
    (56+72*k q)%16=8 ∧ b q=280554874066+173946175488*(104184014494665343367+590295810358705651712*q) ∧
    27*N q<b q ∧ b q<28*N q := by unfold N k v b;omega

theorem contacts (q : ℕ) :
    shortcutStep^[35] (b q)=81*v q-1 ∧ shortcutStep^[39] (9*b q-1)=shortcutStep^[4] (v q-1) := by
  have a:=lift (by decide +kernel : pair 35 0 18122410868333393457428513662162 16551361643882691585831774605000 102679698618486581521232959635456 93778296809785602500326041059328) q
  have c:=lift (by decide +kernel : pair 39 4 163101697815000541116856622959457 204337798072625822047305859320 924117287566379233691096636719104 1157756750738093858028716556288) q
  rw [show 81*v q-1=16551361643882691585831774605000+93778296809785602500326041059328*q by unfold v;omega,
      show v q-1=204337798072625822047305859320+1157756750738093858028716556288*q by unfold v;omega,
      show 9*b q-1=163101697815000541116856622959457+924117287566379233691096636719104*q by unfold b;omega]
  exact ⟨a,c⟩

private theorem labels {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

theorem equivalent {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (q : ℕ) :
    (P (b q) ↔ P (9*b q-1)) ↔ (P (81*v q-1) ↔ P (v q-1)) := by
  obtain ⟨hi,lo⟩:=contacts q
  have x:=labels inv 35 (b q)
  have y:=labels inv 39 (9*b q-1)
  rw [hi] at x;rw [lo] at y
  exact iff_congr x (y.trans (labels inv 4 (v q-1)).symm)

private theorem lift_phase {d e f b : ℕ} (base : (2:ℕ)^e ≡ b [MOD d]) (step : b*2^f ≡ b [MOD d]) (u : ℕ) :
    (2:ℕ)^(e+f*u) ≡ b [MOD d] := by
  induction u with
  | zero=>simpa using base
  | succ u ih => rw [Nat.mul_succ,←Nat.add_assoc,pow_add];exact (ih.mul_right _).trans step

private theorem from_modular {e r m : ℕ} (checked : Nat.powMod 2 e m=r%m) :
    (2:ℕ)^e ≡ r [MOD m] := (Nat.powMod_def 2 e m).symm.trans checked

private theorem initial_power : (2:ℕ)^92991385936904 ≡ 654619283766844735572448116736 [MOD 3709004903121403223889848303616] :=
  from_modular (by decide +kernel : Nat.powMod 2 92991385936904 3709004903121403223889848303616=654619283766844735572448116736%3709004903121403223889848303616)

private theorem period_power : (2:ℕ)^137260754729766 ≡ 1829824043682824516227349610496 [MOD 3709004903121403223889848303616] :=
  from_modular (by decide +kernel : Nat.powMod 2 137260754729766 3709004903121403223889848303616=1829824043682824516227349610496%3709004903121403223889848303616)

private theorem modular_period : 654619283766844735572448116736*(2:ℕ)^137260754729766 ≡ 654619283766844735572448116736 [MOD 3709004903121403223889848303616] :=
  (period_power.mul_left 654619283766844735572448116736).trans (by decide +kernel : 654619283766844735572448116736*1829824043682824516227349610496 ≡ 654619283766844735572448116736 [MOD 3709004903121403223889848303616])

theorem powers (z : ℕ) : ∃ q,2^(770+54*s z)=N q := by
  have h:=lift_phase initial_power modular_period z
  rw [show 92991385936904+137260754729766*z=770+54*s z by unfold s;omega] at h
  change _%3709004903121403223889848303616=654619283766844735572448116736%3709004903121403223889848303616 at h
  norm_num at h
  refine ⟨2^(770+54*s z)/3709004903121403223889848303616,?_⟩
  have e:=Nat.mod_add_div (2^(770+54*s z)) 3709004903121403223889848303616
  rw [h] at e
  unfold N
  omega

#print axioms contacts
#print axioms equivalent
#print axioms powers
end CollatzConjecture.DepthEightPowerContacts
