import Collatz.Community.Ledger.OriginalSignedWallCofactors
import Collatz.Community.Ledger.OriginalRelayClockSeparation

/-! # A common long odd tail for the two signed-wall paper sources

The two post-exit signed centers produced by a shift of seven both reach
minus one. A positive input in the same dyadic class therefore has a second
ordinary odd run on each orbit. A quantitative full-horizon bound applies
to each source independently. -/
namespace CollatzConjecture.OriginalSignedWallSevenShadows

open Function TriplingMersenneSupport TriplingOneFamilySparseRequests
open TriplingProfile214ThickOriginalS (T odd_run_endpoint odd_run_survives worst_halvings)
open OriginalSignedWallCofactors (Incidence)
open SparseReturnClockBarrier (row)
open private sparse_of_stays factors from Collatz.Community.Ledger.OriginalSignedWallCofactors
open private power_gain from Collatz.Community.Ledger.OriginalRelayClockSeparation

/-- The former signed magnitudes 8 and 45928 give two explicit entries to
a second, variable-length ordinary odd run. -/
theorem seven_shadows {D H q : ℕ} (long : 36≤H) (qp : 0<q) (near : D+7=2^H*q) :
    T^[3] (D-1)=2^(H-3)*q-1 ∧
    T^[36] (3^8*D-1)=2^(H-36)*(3^21*q)-1 := by
  let v:=2^(H-36)*q
  have vp : 0<v := by dsimp only [v];positivity
  have base : D+7=2^36*v := near.trans (factors long q)
  have three : D-1=0+2^3*(2^(H-3)*q-1) := by
    have b:=near.trans (factors (t:=3) (by omega) q)
    have p : 0<2^(H-3)*q := by positivity
    omega
  have l : T^[3] 0=0 ∧ shortcutSlope 3 0=1 := by decide +kernel
  have r : T^[36] 68719430808=1594322 ∧ shortcutSlope 36 68719430808=1594323 := by decide +kernel
  have wide : 3^8*D-1=68719430808+2^36*(6561*v-1) := by omega
  rw [three,shortcutIterate_add_pow,l.1,l.2,wide,shortcutIterate_add_pow,r.1,r.2]
  constructor
  · simp
  · rw [show 2^(H-36)*(3^21*q)=3^21*v by dsimp only [v];ring]
    omega

/-- A previously safe prefix followed by an odd run and a worst-case
halving budget suffices for the entire inclusive original source test. -/
theorem second_window {x p k Q r : ℕ} (qp : 0<Q) (first : ∀ i≤p, x≤T^[i] x)
    (atp : T^[p] x=2^k*Q-1) (size : Nat.size x≤p+k+r)
    (credit : 2^r*(x+1)≤3^k*Q) : ∀ i≤Nat.size x, x≤T^[i] x := by
  intro i hi
  by_cases early : i≤p
  · exact first i early
  by_cases middle : i≤p+k
  · let j:=i-p
    have initial := first p le_rfl
    rw [atp] at initial
    rw [show i=j+p by dsimp only [j];omega,iterate_add_apply,atp]
    exact initial.trans (odd_run_survives k Q qp j (by dsimp only [j];omega))
  · let j:=i-(p+k)
    have lim : j≤r := by dsimp only [j];omega
    have full : T^[k+p] x=3^k*Q-1 := by rw [iterate_add_apply,atp,odd_run_endpoint _ _ qp]
    have small := (Nat.mul_le_mul_right (x+1)
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) lim)).trans credit
    rw [Nat.mul_add,Nat.mul_one] at small
    have power : 0<(2:ℕ)^j := by positivity
    have paid : 2^j*x≤3^k*Q-1 := by omega
    rw [show i=j+(k+p) by dsimp only [j];omega,iterate_add_apply T j _,full]
    exact Nat.le_of_mul_le_mul_left (paid.trans (worst_halvings _ j)) power

/-- A linear lower bound on the second binary precision buys the whole
remaining horizon with room that is independent of the two cofactors. -/
theorem uniform_credit {d H r : ℕ} (room : 2*(d+r)+108≤H) :
    2^(d+H+r)≤3^(H-36) := by
  rw [show d+H+r=(H-36)+(d+r+36) by omega]
  exact power_gain (by omega)

private theorem first_prefix {x h w : ℕ} (long : 72≤h) (wp : 0<w) (start : x+1=2^h*w) :
    ∀ i≤h+36, x≤T^[i] x := by
  have initial : x=2^h*w-1 := by omega
  have gain : T^[h] x=3^h*w-1 := by rw [initial,odd_run_endpoint _ _ wp]
  intro i lim
  by_cases early : i≤h
  · simpa only [initial] using odd_run_survives h w wp i early
  · let j:=i-h
    have jl : j≤36 := by dsimp only [j];omega
    have credit:=power_gain (q:=36) long
    have reserve : 2^j*x+2^j≤3^h*w := calc
      _ = 2^j*(x+1) := by ring
      _ = 2^(h+j)*w := by rw [start,pow_add];ring
      _ ≤ 2^(h+36)*w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega))
      _ ≤ _ := Nat.mul_le_mul_right _ credit
    have pp : 0<(2:ℕ)^j := by positivity
    have paid : 2^j*x≤3^h*w-1 := by omega
    rw [show i=j+h by dsimp only [j];omega,iterate_add_apply,gain]
    exact Nat.le_of_mul_le_mul_left (paid.trans (worst_halvings _ j)) pp

/-- At arbitrary cofactor size the original row-17311 source survives
once the prescribed second binary run satisfies this linear bound. -/
theorem parent_sparse {B d w H q r : ℕ} (deep : 244≤d) (mass : B+6=2^d*w) (wp : 0<w)
    (inc : Incidence B) (qp : 0<q) (bound : q≤2^r)
    (near : 3^(d-11)*w+7=2^H*q) (room : 2*(d+r)+108≤H) : S B := by
  let h:=d-3
  obtain ⟨t,rowB,src,_⟩:=OriginalSignedWallCofactors.row_and_child deep mass wp inc
  let x:=source row t
  have start : x+1=2^h*w := src
  have at_h : T^[h] x=3^h*w-1 := by
    rw [show x=2^h*w-1 by omega,odd_run_endpoint _ _ wp]
  have a : 3^h*w=3^8*(3^(d-11)*w) := by
    change 3^(d-3)*w=_
    rw [show d-3=8+(d-11) by omega,pow_add];ring
  have terminal : T^[h+36] x=2^(H-36)*(3^21*q)-1 := by
    rw [Nat.add_comm h 36,iterate_add_apply,at_h,a]
    exact (seven_shadows (by omega) qp near).2
  have wle : w≤2^H*q := by
    have lo := Nat.le_mul_of_pos_left w (by positivity : 0<(3:ℕ)^(d-11))
    omega
  have upper : x+1≤2^(h+H)*q := calc
    _ = 2^h*w := start
    _ ≤ 2^h*(2^H*q) := Nat.mul_le_mul_left _ wle
    _ = _ := by rw [pow_add];ring
  have size : Nat.size x≤(h+36)+(H-36)+r := Nat.size_le.mpr (by
    have lim := upper.trans (Nat.mul_le_mul_left _ bound)
    rw [←pow_add] at lim
    rw [show h+36+(H-36)+r=h+H+r by omega]
    omega)
  have credit : 2^r*(x+1)≤3^(H-36)*(3^21*q) := calc
    _ ≤ 2^r*(2^(h+H)*q) := Nat.mul_le_mul_left _ upper
    _ = 2^(h+H+r)*q := by rw [pow_add (2:ℕ) (h+H) r];ring
    _ ≤ 2^(d+H+r)*q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (by dsimp only [h];omega))
    _ ≤ 3^(H-36)*q := Nat.mul_le_mul_right _ (uniform_credit room)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))
  apply rowB ▸ sparse_of_stays t
  exact second_window (by positivity) (first_prefix (by dsimp only [h];omega) wp start) terminal size credit

#print axioms seven_shadows
#print axioms second_window
#print axioms parent_sparse
end CollatzConjecture.OriginalSignedWallSevenShadows
