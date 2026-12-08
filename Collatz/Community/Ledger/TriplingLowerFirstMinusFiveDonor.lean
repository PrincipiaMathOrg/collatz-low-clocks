import Collatz.Community.Ledger.TriplingLowerFirstShortTwo

namespace CollatzConjecture.TriplingLowerFirstMinusFiveDonor
open TriplingAffineRoute
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest

set_option maxHeartbeats 900000 in
/-- The earlier parent (256Y−445)/81 pays 4Y−5 on the full remaining sign,
independently of the dyadic height and with the original induction budget. -/
theorem paid {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {v B Y J u : ℕ} (vp : 0<v)
    (parent : 2048*(2^40*v)=81*B+509) (axis : 65536*Y=3^36*v+18745)
    (depth : 2≤J) (fac : Y=2^J*u) (up : 0<u) (phase : (3^J*u)%4=3)
    (below : TriplingAgreementBelowWith W P B) : P (4*Y-5)↔P 1 := by
  obtain ⟨h,rfl⟩:=Nat.exists_eq_add_of_le depth
  let x:=2^h*u
  have yx : Y=4*x := by simpa [x,pow_add,Nat.mul_assoc] using fac
  have sign : (3^h*u)%4=3 := by
    rw [pow_add] at phase
    change (9*3^h*u)%4=3 at phase
    rw [Nat.mul_assoc] at phase
    rw [Nat.mul_mod 9,show 9%4=1 by decide,one_mul,Nat.mod_mod] at phase
    exact phase
  have xp : 0<x := Nat.mul_pos (by positivity) up
  have lin : 262144*x+387401744=387420489*(387420489*v+1) := by linarith only [axis,yx]
  have xr : x%387420489=8913166 := residue (r:=8913166) (by decide) lin (by decide)
  let i:=x/387420489
  have xx : x=8913166+387420489*i := by rw [←xr];exact (Nat.mod_add_div _ _).symm
  clear_value i
  let g:=value (112680019,4897760256) i
  have gg : 81*g+445=256*Y := by dsimp [g,value];linarith only [yx,xx]
  have gp : 0<g := by dsimp [g,value];clear * -i;omega
  have ad : g%9=1 := by dsimp [g,value];clear * -i;omega
  have pr : W g≤g := light_sound hw (c:=(112680019,4897760256)) (by decide) i
  have fee : g<B := by linarith only [gg,parent,axis,vp]
  have bought:=below g gp ad (pr.trans_lt (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))))
  have lower:=join hp (112680019,4897760256) (142610651,6198727824) 6 0 (by decide) i
  have upper:=join hp (1014120170,44079842304) (26739497,1162261467) 10 0 (by decide) i
  have l : P g↔P (4*Y-5) := by
    rw [show 4*Y-5=value (142610651,6198727824) i by dsimp [value];clear * -xx yx;omega]
    exact lower
  have r : P (9*g-1)↔P (3*x-1) := by
    have e₁ : 9*g-1=value (1014120170,44079842304) i := by dsimp [g,value];clear * -i;omega
    have e₂ : 3*x-1=value (26739497,1162261467) i := by dsimp [value];clear * -xx;omega
    rw [e₁,e₂];exact upper
  have lift:=label hp (adaptive_odd_shift h u up)
  have lift3:=label hp (adaptive_odd_shift h (3*u) (Nat.mul_pos (by decide) up))
  have eq : P (3*x-1)↔P (3*(3^h*u)-1) := by
    simpa [x,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using lift3
  have pair : P (3*x-1)↔P (x-1) := eq.trans ((adaptive_free_phase hp sign).symm.trans lift.symm)
  have pos : 0<x-1 := by clear * -xx;omega
  have price : 38*(x-1)<W B := by
    have pre : 38*x<B := by linarith only [parent,axis,vp,yx]
    exact (lt_of_le_of_lt (Nat.mul_le_mul_left 38 (Nat.sub_le _ _)) pre).trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B))
  exact l.symm.trans (bought.trans (r.trans (pair.trans (TriplingInitialInterval38.initial_interval hp hw below pos price))))

#print axioms paid
end CollatzConjecture.TriplingLowerFirstMinusFiveDonor
