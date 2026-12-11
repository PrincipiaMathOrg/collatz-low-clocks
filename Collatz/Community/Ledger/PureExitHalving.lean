import Collatz.Community.Ledger.PureExitSandwich
import Collatz.Community.Ledger.PureExitOrder
namespace CollatzConjecture.PureExitHalving
open Function PureExitSandwich PureExitOdds MixedBundleTrajectory

def grade (t : ℕ) := 73+6*t
def power (t : ℕ) := 3^(518+42*t)
def bought (t : ℕ) : Prop := ∃ h y, power t=49+2^(h+2)*y ∧
    196609*y<81000*B (grade t) 1

private theorem two (t : ℕ) : 4*shortcutStep^[2] (U (grade t))+49=power t := by
  let e:=7*grade t+6
  let v:=(3:ℕ)^e
  have ex : e=2*(258+21*t)+1 := by unfold e grade;omega
  have oddpow : v%4=3 := by
    have mod : 3^e ≡ 3 [MOD 4] := by
      rw [ex,pow_add,pow_mul]
      simpa using (((by decide : (3:ℕ)^2 ≡ 1 [MOD 4]).pow (258+21*t)).mul_right 3)
    exact mod
  have big : 17≤v := Nat.le_trans (by decide : 17≤3^3) (Nat.pow_le_pow_right (by decide) (by unfold e grade;omega))
  have ep : 518+42*t=e+1 := by unfold e grade;omega
  have scale : power t=3*v := by unfold power;rw [ep,pow_succ];exact Nat.mul_comm _ _
  rw [scale]
  change 4*shortcutStep (shortcutStep (v-17))+49=3*v
  simp only [shortcutStep,Nat.even_iff];split_ifs <;> omega

private theorem halves (h y : ℕ) : shortcutStep^[h] (2^h*y)=y := by
  induction h with
  | zero=>simp
  | succ h ih=>
    rw [pow_succ,iterate_succ_apply]
    rw [show 2^h*2*y=2*(2^h*y) by ring]
    have step (z : ℕ) : shortcutStep (2*z)=z := by simp [shortcutStep,Nat.even_iff]
    rw [step,ih]

theorem clock {t h y : ℕ} (form : power t=49+2^(h+2)*y) :
    shortcutStep^[h+2] (U (grade t))=y := by
  have eq:=two t
  rw [form,pow_add] at eq
  have et : shortcutStep^[2] (U (grade t))=2^h*y := by
    rw [show 2^h*2^2*y=4*(2^h*y) by ring] at eq;omega
  rw [iterate_add_apply,et,halves]

theorem long {t h y : ℕ} (form : power t=49+2^(h+2)*y)
    (afford : 196609*y<81000*B (grade t) 1) : t<2*h := by
  by_contra! bad
  have low:=PureExitOdds.obstruction (grade t) (h+2) (by unfold grade;omega)
  rw [Nat.add_comm (a _) _,iterate_add_apply,(MixedLateMargins.exit _).2] at low
  change 81000*B (grade t) 1<196609*shortcutStep^[h+2] (U (grade t)) at low
  rw [clock form] at low;omega

private theorem congruence {t h y M : ℕ} (eq : power t=49+2^(h+2)*y) (div : M∣2^(h+2)) :
    49 ≡ power t [MOD M] := by
  rw [eq];exact Nat.ModEq.of_dvd div (by simp [Nat.ModEq,Nat.add_mod])

theorem spacing {s t : ℕ} (lt : s<t) (one : bought s) (two : bought t) :
    2^(s/2)∣t-s ∧ s+2^(s/2)≤t := by
  obtain ⟨h,y,f,ok⟩:=one
  obtain ⟨j,z,g,pay⟩:=two
  have L:=long f ok
  have R:=long g pay
  let H:=s/2
  let M:=2^(H+3)
  let d:=t-s
  have left : 49 ≡ power s [MOD M] := congruence f (Nat.pow_dvd_pow 2 (by unfold H;omega))
  have right : 49 ≡ power t [MOD M] := congruence g (Nat.pow_dvd_pow 2 (by unfold H;omega))
  have fac : power t=power s*(3^42)^d := by
    unfold power;rw [←pow_mul,←pow_add]
    congr 1;unfold d;omega
  have dvd:=Nat.ModEq.dvd' (left.symm.trans right)
  rw [fac,show power s*(3^42)^d-power s=power s*((3^42)^d-1) by rw [Nat.mul_sub,Nat.mul_one]] at dvd
  have cp : Nat.Coprime M (power s) := by
    unfold M power;exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have distance:=PureExitOrder.order H d (cp.dvd_of_dvd_mul_left dvd)
  exact ⟨distance,by have le:=Nat.le_of_dvd (by unfold d;omega : 0<d) distance;unfold d H at le;omega⟩
#print axioms clock
#print axioms long
#print axioms spacing
end CollatzConjecture.PureExitHalving
