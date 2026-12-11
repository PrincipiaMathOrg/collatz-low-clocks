import Collatz.Community.Ledger.OriginalCenteredHalfBarrier
import Collatz.Community.Ledger.OriginalEarlyPairClockTransfer

/-! # Isolation of the lower Forward arm from every nearby half

At a meeting the two signed magnitudes agree, as do the remaining powers
of two and the accumulated odd counts. After moving those counts to a
common reference clock, the parent's lower arm differs from all 42 child
arms and from the parent's upper arm.
-/
namespace CollatzConjecture.OriginalCenteredHalfIsolation

open Function
open OriginalCenteredHalfBarrier (Meets)
open private mag weight gain shift from Collatz.Community.Ledger.OriginalReturnClockBarrier
open private unique_powers from Collatz.Community.Ledger.OriginalEarlyPairClockTransfer
local notation "T" => shortcutStep
local notation "Ustar" => OriginalCenteredHalfBarrier.residual
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1024

private def odds : ℕ → ℕ → ℕ
  | 0,_ => 0
  | t+1,s => s%2+odds t (mag s)

private theorem gain_pow (t s : ℕ) : gain t s=3^(odds t s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [gain,odds,pow_add,ih]
    have bit : s%2=0 ∨ s%2=1 := by omega
    rcases bit with h|h <;> simp [weight,h]

private theorem odds_add (i j s : ℕ) : odds (i+j) s=odds i s+odds j (mag^[i] s) := by
  induction i generalizing s with
  | zero => simp [odds]
  | succ i ih => rw [Nat.succ_add,odds,odds,iterate_succ_apply,ih,Nat.add_assoc]

/-- Magnitude of the signed iterate and number of odd steps to reach it. -/
def signedKey (s t : ℕ) : ℕ×ℕ := (mag^[t] s,odds t s)

private def under : ℕ → ℕ → Bool
  | 0,_ => true
  | k+1,s => decide (s ≤ 66430) && under k (mag s)

private def checked (s t : ℕ) : Bool :=
  under (t+33) s && decide (mag^[33] (mag^[t] s)=mag^[t] s)

private theorem within {s i n : ℕ} (h : under n s=true) (hi : i<n) : mag^[i] s ≤ 66430 := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    rcases Bool.and_eq_true_iff.mp h with ⟨small,next⟩
    cases i with
    | zero => exact of_decide_eq_true small
    | succ i => rw [iterate_succ_apply];exact ih next (by omega)

private theorem period {s t : ℕ} (ck : checked s t=true) : mag^[33] (mag^[t] s)=mag^[t] s :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ck).2

private theorem bounded {s t : ℕ} (ck : checked s t=true) (i : ℕ) : mag^[i] s ≤ 66430 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases small : i<t+33
    · exact within (Bool.and_eq_true_iff.mp ck).1 small
    · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (by omega : t+33 ≤ i)
      have cut : mag^[t+33+k] s=mag^[t+k] s := by
        rw [Nat.add_comm (t+33) k,iterate_add_apply mag k (t+33),
          Nat.add_comm t 33,iterate_add_apply mag 33 t,period ck,
          ←iterate_add_apply,Nat.add_comm k t]
      rw [cut]
      exact ih _ (by omega)

private theorem period_cancel {x y : ℕ} (px : mag^[33] x=x) (py : mag^[33] y=y)
    (k : ℕ) (hit : mag^[k] x=mag^[k] y) : x=y := by
  have laps {z : ℕ} (h : mag^[33] z=z) (n : ℕ) : mag^[33*n] z=z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,iterate_add_apply,h,ih]
  have h:=congrArg (mag^[32*k]) hit
  change mag^[32*k] (mag^[k] x)=mag^[32*k] (mag^[k] y) at h
  rw [←iterate_add_apply,←iterate_add_apply,show 32*k+k=33*k by omega,
    laps px,laps py] at h
  exact h

private theorem advance {s r i j : ℕ} (eqn : signedKey s i=signedKey r j) (k : ℕ) :
    signedKey s (i+k)=signedKey r (j+k) := by
  obtain ⟨state,count⟩:=Prod.mk.inj eqn
  apply Prod.ext
  · change mag^[i+k] s=mag^[j+k] r
    rw [Nat.add_comm i k,Nat.add_comm j k,iterate_add_apply,iterate_add_apply,state]
  · change odds (i+k) s=odds (j+k) r
    rw [odds_add,odds_add,state,count]

private theorem rewind {s r p q k : ℕ} (ls : checked s p=true) (rs : checked r q=true)
    (eqn : signedKey s (p+k)=signedKey r (q+k)) : signedKey s p=signedKey r q := by
  obtain ⟨state,count⟩:=Prod.mk.inj eqn
  rw [Nat.add_comm p k,Nat.add_comm q k,iterate_add_apply mag k p,iterate_add_apply mag k q] at state
  have before:=period_cancel (period ls) (period rs) k state
  rw [odds_add,odds_add,before] at count
  exact Prod.ext before (Nat.add_right_cancel count)

private theorem align {s r p q i j : ℕ} (ls : checked s p=true) (rs : checked r q=true)
    (offset : i+q=j+p) (eqn : signedKey s i=signedKey r j) : signedKey s p=signedKey r q := by
  by_cases h : i ≤ p
  · have late:=advance eqn (p-i)
    rwa [show i+(p-i)=p by omega,show j+(p-i)=q by omega] at late
  · apply rewind (k:=i-p) ls rs
    rwa [show p+(i-p)=i by omega,show q+(i-p)=j by omega]

theorem parent_key : signedKey 89 102=(7,65) := by decide +kernel
private theorem lo_cert : checked 89 102=true := by decide +kernel
private theorem hi_cert : checked 1409 106=true := by decide +kernel
theorem upper_key : signedKey 1409 106=(5,64) := by decide +kernel

private def row (d e : ℕ) :=
  checked (2^e*d+1) (99+e) && decide (signedKey (2^e*d+1) (99+e)≠(7,65))

private theorem rows : (List.range 21).all (fun k=>row (k+1) 2 && row (k+1) 6)=true := by
  decide +kernel

private theorem child_cert {d e : ℕ} (dp : 0<d) (dl : d ≤ 21) (arm : e=2 ∨ e=6) :
    checked (2^e*d+1) (99+e)=true ∧ signedKey (2^e*d+1) (99+e)≠(7,65) := by
  have both:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows (d-1) (List.mem_range.mpr (by omega)))
  rw [show d-1+1=d by omega] at both
  have ok : row d e=true := arm.elim (fun h=>h ▸ both.1) (fun h=>h ▸ both.2)
  exact ⟨(Bool.and_eq_true_iff.mp ok).1,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2⟩

theorem child_key_ne {d e : ℕ} (dp : 0<d) (dl : d ≤ 21) (arm : e=2 ∨ e=6) :
    signedKey (2^e*d+1) (99+e)≠(7,65) := (child_cert dp dl arm).2

/-- A common cofactor makes the dyadic clock and the entire signed key
recoverable from one physical meeting in the preserved window. -/
theorem meeting_key {x y s r m n w i j b : ℕ} (wp : 0<w)
    (left : x+s=2^m*w) (right : y+r=2^n*w)
    (ls : (signedKey s i).1<2^b) (rs : (signedKey r j).1<2^b)
    (ic : i+b ≤ m) (jc : j+b ≤ n) (hit : T^[i] x=T^[j] y) :
    m-i=n-j ∧ signedKey s i=signedKey r j := by
  have leq:=shift left i (by omega)
  have req:=shift right j (by omega)
  have lc : 2^b∣T^[i] x+mag^[i] s := by
    rw [leq];exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : b ≤ m-i)) _
  have rc : 2^b∣T^[j] y+mag^[j] r := by
    rw [req];exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : b ≤ n-j)) _
  rw [hit] at lc leq
  have red:=Nat.ModEq.add_left_cancel' (T^[j] y)
    ((Nat.modEq_zero_iff_dvd.mpr lc).trans (Nat.modEq_zero_iff_dvd.mpr rc).symm)
  have same : mag^[i] s=mag^[j] r := by
    change mag^[i] s%2^b=mag^[j] r%2^b at red
    change mag^[i] s<2^b at ls
    change mag^[j] r<2^b at rs
    rwa [Nat.mod_eq_of_lt ls,Nat.mod_eq_of_lt rs] at red
  rw [same] at leq
  have raw:=leq.symm.trans req
  simp only [←Nat.mul_assoc] at raw
  have prod:=Nat.eq_of_mul_eq_mul_right wp raw
  rw [gain_pow,gain_pow] at prod
  obtain ⟨offset,count⟩:=unique_powers prod
  exact ⟨offset,Prod.ext same count⟩

private theorem arm_mass {X D e b w : ℕ} (xp : 0<X) (eqn : X+D=2^b*w) :
    2^e*X-1+(2^e*D+1)=2^(b+e)*w := by
  have pos : 0<2^e*X := by positivity
  calc _ = 2^e*(X+D) := by rw [Nat.mul_add];omega
       _ = _ := by rw [eqn,pow_add];ring

/-- All tips available from near-half calls, together with the upper parent tip. -/
def Auxiliary (U x : ℕ) := x=64*U-1 ∨ ∃ V, U/2 ≤ V+10 ∧ V ≤ U/2+10 ∧ (x=4*V-1 ∨ x=64*V-1)

/-- The parent's lower tip misses the upper parent tip and both tips of
every integer within ten of its half. Each comparison allows two
independent clocks. -/
theorem isolated {H U x : ℕ} (address : 2^(H+16)∣U+22) (aux : Auxiliary U x) :
    ¬Meets H (4*U-1) x := by
  have big : 64<2^(H+16) := (by decide : 64<2^16).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have bound : 2^(H+16) ≤ U+22 := Nat.le_of_dvd (by omega) address
  have up : 0<U := by omega
  obtain ⟨w,hq⟩:=address
  have wp : 0<w := by
    by_contra! h
    have zero : w=0 := by omega
    rw [zero,Nat.mul_zero] at hq
    omega
  have main : 4*U-1+89=2^(H+18)*w := arm_mass (e:=2) up hq
  have miss {x s m k : ℕ} (mass : x+s=2^m*w) (room : H+17 ≤ m) (clock : m+102=H+18+k)
      (ck : checked s k=true) (diff : signedKey s k≠(7,65)) : ¬Meets H (4*U-1) x := by
    rintro ⟨i,hi,j,hj,hit⟩
    obtain ⟨bits,key⟩:=meeting_key wp mass main
      ((bounded ck j).trans_lt (by decide : 66430<2^17))
      ((bounded lo_cert i).trans_lt (by decide : 66430<2^17))
      (by omega) (by omega) hit.symm
    exact diff ((align ck lo_cert (by omega) key).trans parent_key)
  rcases aux with rfl|⟨V,lower,upper,which⟩
  · exact miss (s:=1409) (m:=H+22) (k:=106) (arm_mass (e:=6) up hq)
      (by omega) (by omega) hi_cert (by rw [upper_key];decide)
  · let d:=U/2+11-V
    have half : U+22=2*(2^(H+15)*w) := by
      rw [hq,show H+16=H+15+1 by omega,pow_succ];ring
    have vp : 0<V := by omega
    have dp : 0<d := by dsimp only [d];omega
    have dl : d ≤ 21 := by dsimp only [d];omega
    have mass : V+d=2^(H+15)*w := by dsimp only [d];omega
    have avoid (e : ℕ) (arm : e=2 ∨ e=6) : ¬Meets H (4*U-1) (2^e*V-1) := by
      obtain ⟨ck,diff⟩:=child_cert dp dl arm
      exact miss (arm_mass vp mass) (by omega) (by omega) ck diff
    rcases which with rfl|rfl
    · exact avoid 2 (.inl rfl)
    · exact avoid 6 (.inr rfl)

/-- A bounded meeting permits an edge to any local tip. In addition, all
auxiliary tips may be freely connected, even across different child calls. -/
def Edge (H U x y : ℕ) :=
  (y=4*U-1 ∨ Auxiliary U y) ∧ (Meets H x y ∨ (Auxiliary U x ∧ Auxiliary U y))

theorem chain {H U x : ℕ} (address : 2^(H+16)∣U+22)
    (path : Relation.ReflTransGen (Edge H U) (4*U-1) x) : x=4*U-1 := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    rcases step with ⟨target,move⟩
    rcases target with same|near
    · exact same
    rcases move with hit|⟨left,_⟩
    · rw [ih] at hit
      exact (isolated address near hit).elim
    · rw [ih] at left
      exact (isolated address left ⟨0,Nat.zero_le _,0,Nat.zero_le _,rfl⟩).elim

theorem residual_isolated {x : ℕ} (aux : Auxiliary Ustar x) : ¬Meets 428 (4*Ustar-1) x :=
  isolated (show 2^(428+16)∣Ustar+22 from ⟨51,by decide +kernel⟩) aux

theorem residual_chain {x : ℕ} (path : Relation.ReflTransGen (Edge 428 Ustar) (4*Ustar-1) x) :
    x=4*Ustar-1 := chain (show 2^(428+16)∣Ustar+22 from ⟨51,by decide +kernel⟩) path

#print axioms meeting_key
#print axioms isolated
#print axioms residual_chain

end CollatzConjecture.OriginalCenteredHalfIsolation
