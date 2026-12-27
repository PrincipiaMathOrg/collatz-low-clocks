import Collatz.Community.Ledger.PureCurrentIndices
import Collatz.Ledger.SignedShortcutClock
namespace CollatzConjecture.PureMaskObstruction
open MixedLateSquare HeightThreeDyadicCover PureCurrentIndices
set_option maxHeartbeats 1200000

/-- A seed congruent to −1 modulo 2^d starts with d odd steps. -/
theorem odd_run (d u : ℕ) (pu : 0<u) : shortcutOddCount d (2^d*u-1)=d := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    let m:=2^d*u
    have pos : 0 < m := Nat.mul_pos (Nat.two_pow_pos _) pu
    have e : 2^(d+1)*u=2*m := by unfold m;rw [pow_succ];ring
    have step : shortcutStep (2*m-1)=2^d*(3*u)-1 := by
      rw [show 2^d*(3*u)=3*m by unfold m;ring]
      simp only [shortcutStep,Nat.even_iff];split <;> omega
    rw [e,shortcutOddCount,step,ih _ (by omega)]
    simp only [Nat.even_iff];split <;> omega

/-- The floor and the lower odd-count test are incompatible on this chart. -/
theorem misses {j A u : ℕ} (pu : 0<u) (small : j<2^A) (start : 35+81*j=2^A*u-1)
    (n : ℕ) (pos : 0<n) : ¬accepts n j := by
  rintro ⟨floor,odds,_⟩
  let H:=100*n
  let d:=60*n+1
  have lo : 2^(98*n)≤j := floor.trans (Nat.mod_le ..)
  have long : 98*n<A := by
    by_contra! h
    exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h).trans lo)) small
  have fits : d≤A := by unfold d;omega
  have clock : d≤H := by unfold d H;omega
  have pow : 2^A=(2:ℕ)^d*2^(A-d) := by rw [←pow_add,Nat.add_sub_of_le fits]
  have run : shortcutOddCount d (35+81*j)=d := by
    rw [start,pow,Nat.mul_assoc];exact odd_run d _ (Nat.mul_pos (Nat.two_pow_pos _) pu)
  have rem : shortcutOddCount H (35+81*j)=shortcutOddCount H (35+81*(j%2^H)) := by
    rw [←shortcutOddCount_mod_pow H (35+81*j),←shortcutOddCount_mod_pow H (35+81*(j%2^H))]
    congr 1;simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
  have sum:=shortcutOddCount_add d (H-d) (35+81*j)
  rw [Nat.add_sub_of_le clock,run,rem] at sum
  change shortcutOddCount H (35+81*(j%2^H))≤60*n at odds
  unfold d at sum;omega

theorem base (t : ℕ) : source t+12=2^(exponent t) := by
  have large : 4≤exponent t := by unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) large
  unfold source MixedBundleTrajectory.B;rw [Nat.mul_one]
  change 2^(exponent t)-12+12=2^(exponent t);omega

/-- Extends the tested-seed obstruction to every pure exponent. The
long-odd-prefix argument was suggested by @rajagopalnagarajan on think-885fd61333fe. -/
theorem all (t n : ℕ) (pos : 0<n) : ¬accepts n (centre t) := by
  let A:=exponent t-6
  have minA : 6≤exponent t := by unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
  have pow : 2^(exponent t)=64*2^A := by
    unfold A;rw [show (64:ℕ)=2^6 by decide,←pow_add,Nat.add_sub_of_le minA]
  have eq:=base t
  rw [shape t,pow] at eq
  apply misses (A:=A) (u:=9) (by decide) (by omega) (by omega) n pos

#print axioms odd_run
#print axioms misses
#print axioms all
end CollatzConjecture.PureMaskObstruction
