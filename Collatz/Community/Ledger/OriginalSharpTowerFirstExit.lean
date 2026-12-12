import Collatz.Community.Ledger.OriginalSharpTowerCofactorChoice
import Collatz.Community.Ledger.OriginalSharedTowerSecondRequest

/-! # The two clocks immediately after the sharp upper odd run

The first halving of the crest has a unique predecessor. At the second
halving the neighbouring tower can enter. These facts locate the first
possible affordable contact having bounded excess clock.
-/
namespace CollatzConjecture.OriginalSharpTowerFirstExit

open Function
open OriginalOddTowerObservationBlock (anchor depth head_line)
open OriginalSharpTowerObservationBlock (Placed)
open OriginalSharpTowerObservation (scale_cost)
open OriginalSharpTowerPairDescent (laps)
open OriginalSharpTowerCofactorChoice (Normalized)
open OriginalSinglePairReduction (upper)
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 180000

abbrev exitClock (m : ℕ) := 2*laps m+40

private theorem head {m B w : ℕ} (binary : B%128=106) (address : Normalized m B w) :
    anchor B+1=2^(2*laps m+31)*w := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<128)
  rw [head_line binary,address,show (4:ℕ)^(laps m)=2^(2*laps m) from (pow_mul 2 2 (laps m)).symm,pow_add]
  ring

private theorem old {m B s y j : ℕ} (p : Placed m B) (scope : s≤depth m+7) (yp : 0<y)
    (fee : 155670*y≤B) (delay : j+2 ≤ s+10*m) : T^[j] y≠T^[s] (upper B) := by
  intro hit
  have cost:=(scale_cost p scope yp fee hit).2
  have steps:=shortcutOddCount_le j y
  omega

private theorem crest {m B w j y : ℕ} (p : Placed m B) (address : Normalized m B w)
    (yp : 0<y) (fee : 155670*y≤B) (delay : j+2≤(2*laps m+38)+10*m) :
    T^[j] y≠T^[2*laps m+38] (upper B) := by
  let h:=2*laps m+31
  have start:=head p.physical.binary address
  have form : anchor B=2^h*w-1 := by dsimp only [h];omega
  have wp : 0<w := by by_contra! hz;rw [show w=0 by omega,Nat.mul_zero] at start;omega
  have small : y<anchor B := by have line:=head_line p.physical.binary;omega
  have prior : h-1+7=depth m+7 := by dsimp only [h,laps,depth];omega
  intro hit
  rw [show 2*laps m+38=h+7 by dsimp only [h],iterate_add_apply] at hit
  change T^[j] y=T^[h] (anchor B) at hit
  have endpt : T^[j] y=3^h*w-1 := hit.trans (by rw [form,signedFive_adaptive_odd_run h w wp])
  obtain ⟨odds,previous|price⟩:=OriginalOddTowerFirstContact.contact
    (show 0<h by dsimp only [h];omega) wp (small.trans_eq form) endpt
  · have jp : 0<j := (Nat.zero_le h).trans_lt (odds.trans_le (shortcutOddCount_le j y))
    rw [←form] at previous
    have before : T^[j-1] y=T^[depth m+7] (upper B) := by
      rw [←prior,iterate_add_apply];exact previous
    apply old p le_rfl yp fee _ before
    dsimp only [laps,depth] at delay ⊢
    omega
  · have large:=p.scale
    dsimp only [h,laps] at price delay
    omega

private theorem first_half {v : ℕ} (positive : 0<v) (parity : Even (3*v-1)) :
    2*T (3*v-1)=3*v-1 ∧ ∀ x : ℕ,T x=T (3*v-1) → x=3*v-1 := by
  rw [shortcutStep,ite_eq_left parity,Nat.even_iff] at *
  constructor
  · omega
  · intro x hit
    unfold shortcutStep at hit
    split at hit <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega

/-- Every affordable contact strictly before the second halving requires
at least 10m−1 more source steps than upper steps. -/
theorem before {m B w s j y : ℕ} (p : Placed m B) (address : Normalized m B w)
    (phase : w%4=3) (yp : 0<y) (fee : 155670*y≤B) (early : s<exitClock m)
    (hit : T^[j] y=T^[s] (upper B)) : s+10*m≤j+1 := by
  by_contra! delay
  by_cases previous : s≤depth m+7
  · exact old p previous yp fee (by omega) hit
  have choice : s=2*laps m+38 ∨ s=(2*laps m+38)+1 := by
    dsimp only [exitClock,laps,depth] at previous early ⊢;omega
  rcases choice with rfl|rfl
  · exact crest p address yp fee (by omega) hit
  · let h:=2*laps m+31
    let v:=3^(2*laps m+30)*w
    have wp : 0<w := by omega
    have vp : 0<v := by dsimp only [v];positivity
    have eqv : 3^h*w=3*v := by
      rw [show h=(2*laps m+30)+1 by dsimp only [h],pow_succ];dsimp only [v];ring
    have form:=head p.physical.binary address
    have start : anchor B=2^h*w-1 := by dsimp only [h];omega
    have endpoint : T^[2*laps m+38] (upper B)=3*v-1 := by
      rw [show 2*laps m+38=h+7 by dsimp only [h],iterate_add_apply]
      change T^[h] (anchor B)=3*v-1
      rw [start,signedFive_adaptive_odd_run h w wp,eqv]
    have odd : Odd (3^h*w) := (show Odd (3:ℕ) by decide).pow.mul
      (by rw [Nat.odd_iff];omega)
    rw [eqv,Nat.odd_iff] at odd
    have halves:=first_half vp (by rw [Nat.even_iff];omega)
    rw [iterate_succ_apply',endpoint] at hit
    cases j with
    | zero =>
      rw [iterate_zero_apply] at hit
      have pp:=Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by decide : 2≤3) h)
      rw [eqv] at pp
      have a : 2*y<anchor B := by have line:=head_line p.physical.binary;omega
      have cap : anchor B≤3*v-1 := start.trans_le (Nat.sub_le_sub_right pp 1)
      have rate:=halves.1
      rw [←hit] at rate
      exact (a.trans_le cap).ne rate
    | succ j =>
      rw [iterate_succ_apply'] at hit
      exact crest p address yp fee (by omega) ((halves.2 _ hit).trans endpoint.symm)

/-- A source on the lower tower of the second request reaches the
upper parent at the second halving, with relative lag 76. -/
theorem arrival {m B C D Z : ℕ} (parent : T^[78] C=T^[4] (upper B))
    (fork : T^[2*laps m+114] C=T^[2*laps m+112] D) (source : T^[18] Z=T^[14] D) :
    T^[exitClock m+76] Z=T^[exitClock m] (upper B) := by
  have advance {x y i j : ℕ} (d : ℕ) (hit : T^[i] x=T^[j] y) : T^[d+i] x=T^[d+j] y :=
    (iterate_add_apply T d i x).trans ((congrArg (T^[d]) hit).trans (iterate_add_apply T d j y).symm)
  have entrance:=advance (2*laps m+98) source
  have finish:=advance (2*laps m+36) parent
  rw [show 2*laps m+98+18=exitClock m+76 by dsimp only [exitClock],
    show 2*laps m+98+14=2*laps m+112 by ring] at entrance
  rw [show 2*laps m+36+78=2*laps m+114 by ring,
    show 2*laps m+36+4=exitClock m by dsimp only [exitClock]] at finish
  exact entrance.trans (fork.symm.trans finish)

#print axioms before
#print axioms arrival
end CollatzConjecture.OriginalSharpTowerFirstExit
