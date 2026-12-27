import Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
import Collatz.Community.Ledger.OriginalPairTowerCompression
import Collatz.Community.Ledger.OriginalSignedWallShadowArithmetic

/-! # A common divisor of the shifted original endpoints

A sufficiently large common divisor of the two observed endpoints plus
one forces an exact proportionality. Running each remaining odd tower
synchronizes the original clocks. Its residual power of three is the
absolute difference of the two even counts after adding two to the
lower count. All observations use the original shortcut trajectories.
-/
namespace CollatzConjecture.OriginalPairShiftedDivisor

open Function
open TriplingPhysicalBitHorizonWords (Route odds offset itinerary route_iff odds_le)
open OriginalParentReturnWords (Meet)
open TriplingProfile214ThickOriginalS (odd_run_endpoint)
local notation "T" => shortcutStep
open private words from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
open private offset_with_denominator from Collatz.Community.Ledger.DeepMersenneMixedPurchase
open private tails from Collatz.Community.Ledger.OriginalPairDoublingTransfer
open private meet_symm from Collatz.Community.Ledger.OriginalParentReturnWords

/-- The shifted intercept lies between the ternary slope and the
all-odd intercept. -/
theorem intercept_bounds (w : List Bool) :
    3^(odds w)≤offset w+2^w.length ∧ offset w+2^w.length≤3^w.length := by
  refine ⟨?_,offset_with_denominator w⟩
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp only [odds,offset,List.length_cons,pow_succ] <;> omega

private theorem shifted {w : List Bool} {n x : ℕ} (p : Route w n x) :
    2^w.length*(x+1)=3^(odds w)*n+(offset w+2^w.length) := by
  rw [Nat.mul_add,(route_iff ..).mp p];ring

/-- With the actual word intercepts, the required modulus only needs
to exceed the two displayed constants. -/
theorem forced {u v : List Bool} {B x y M : ℕ} (bp : 0<B)
    (lo : Route u B x) (hi : Route v (9*B-1) y) (lx : M∣x+1) (ly : M∣y+1)
    (left : 9*3^(odds v)*(offset u+2^u.length)<M)
    (right : 3^(odds u)*(offset v+2^v.length-3^(odds v))<M) :
    3^(odds u)*2^v.length*(y+1)=9*3^(odds v)*2^u.length*(x+1) := by
  let A:=3^(odds u)
  let D:=3^(odds v)
  let U:=offset u+2^u.length
  let V:=offset v+2^v.length
  have l : 2^u.length*(x+1)=A*B+U := shifted lo
  have r : 2^v.length*(y+1)=9*D*B+(V-D) := by
    have raw : 2^v.length*(y+1)=D*(9*B-1)+V := shifted hi
    have off : V-D+D=V := Nat.sub_add_cancel (intercept_bounds v).1
    have addr:=congrArg (D*·) (show 9*B-1+1=9*B by omega)
    nlinarith only [raw,off,addr]
  have eqn : A*2^v.length*(y+1)+9*D*U=9*D*2^u.length*(x+1)+A*(V-D) := by
    rw [Nat.mul_assoc A,Nat.mul_assoc (9*D),l,r];ring
  have rem:=congrArg (·%M) eqn
  have dx : M∣9*D*2^u.length*(x+1) := dvd_mul_of_dvd_right lx _
  have dy : M∣A*2^v.length*(y+1) := dvd_mul_of_dvd_right ly _
  change 9*D*U<M at left
  change A*(V-D)<M at right
  simp only [Nat.add_mod (A*2^v.length*(y+1)),Nat.add_mod (9*D*2^u.length*(x+1)),
    Nat.mod_eq_zero_of_dvd dx,Nat.mod_eq_zero_of_dvd dy,zero_add,
    Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right] at rem
  rw [rem] at eqn
  exact Nat.add_right_cancel eqn

/-- The uniform threshold is sharp as a coefficient over all positive
starting parents, even at the two zero clocks. -/
theorem gcd_balance (i j B : ℕ) (bp : 0<B)
    (large : 9*3^(i+j)<(T^[i] B+1).gcd (T^[j] (9*B-1)+1)) :
    3^(shortcutOddCount i B)*2^j*(T^[j] (9*B-1)+1)=
      9*3^(shortcutOddCount j (9*B-1))*2^i*(T^[i] B+1) := by
  obtain ⟨u,ui,lo⟩:=words i B
  obtain ⟨v,vj,hi⟩:=words j (9*B-1)
  have ou:=(itinerary lo).2
  have ov:=(itinerary hi).2
  rw [ui] at ou
  rw [vj] at ov
  have capU : offset u+2^u.length≤3^i := ui ▸ (intercept_bounds u).2
  have capV : offset v+2^v.length≤3^j := vj ▸ (intercept_bounds v).2
  have quoU : 3^(odds u)≤3^i := (intercept_bounds u).1.trans capU
  have quoV : 3^(odds v)≤3^j := (intercept_bounds v).1.trans capV
  have left : 9*3^(odds v)*(offset u+2^u.length)≤9*3^(i+j) := by
    rw [Nat.mul_assoc,pow_add,mul_comm (3^i)]
    exact Nat.mul_le_mul_left 9 (Nat.mul_le_mul quoV capU)
  have right : 3^(odds u)*(offset v+2^v.length-3^(odds v))≤3^(i+j) := by
    rw [pow_add]
    exact Nat.mul_le_mul quoU ((Nat.sub_le ..).trans capV)
  have ans:=forced (M:=(T^[i] B+1).gcd (T^[j] (9*B-1)+1)) bp lo hi (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..) (left.trans_lt large)
    (right.trans_lt (by omega))
  simpa only [ui,vj,ou,ov] using ans

private theorem normalization {i j a b p q u v : ℕ} (ai : a≤ i) (bj : b≤ j)
    (uo : Odd u) (vo : Odd v)
    (bal : 3^a*2^j*(2^q*v)=9*3^b*2^i*(2^p*u)) :
    i+p=j+q ∧ 3^(j-b)*(3^q*v)=3^(2+(i-a))*(3^p*u) := by
  have eqn : 2^(j+q)*(3^a*v)=2^(i+p)*(3^(b+2)*u) := by
    rw [pow_add,pow_add,pow_add]
    calc _=3^a*2^j*(2^q*v) := by ring
         _=9*3^b*2^i*(2^p*u) := bal
         _=_ := by ring
  obtain ⟨time,units⟩:=OriginalSignedWallShadowArithmetic.strip vo uo eqn
  refine ⟨time.symm,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^(a+b))
  calc 3^(a+b)*(3^(j-b)*(3^q*v))=3^(j+q)*(3^a*v) := by
         simp only [←Nat.mul_assoc,←pow_add]
         congr 2
         omega
       _=3^(i+p)*(3^(b+2)*u) := by rw [time,units]
       _=3^(a+b)*(3^(2+(i-a))*(3^p*u)) := by
         simp only [←Nat.mul_assoc,←pow_add]
         congr 2
         omega

/-- Exact synchronized location after both maximal odd towers. The
exponents p and q are fixed by the required odd cofactors. -/
theorem tower_exit (i j B : ℕ) (bp : 0<B)
    (large : 9*3^(i+j)<(T^[i] B+1).gcd (T^[j] (9*B-1)+1)) :
    ∃ p q u v : ℕ, Odd u ∧ Odd v ∧ T^[i] B+1=2^p*u ∧ T^[j] (9*B-1)+1=2^q*v ∧
      i+p=j+q ∧ T^[i+p] B=3^p*u-1 ∧ T^[i+p] (9*B-1)=3^q*v-1 ∧
      3^(j-shortcutOddCount j (9*B-1))*(3^q*v)=3^(2+(i-shortcutOddCount i B))*(3^p*u) := by
  obtain ⟨p,u,ou,lo⟩:=Nat.exists_eq_two_pow_mul_odd (show T^[i] B+1≠0 by omega)
  obtain ⟨q,v,ov,hi⟩:=Nat.exists_eq_two_pow_mul_odd (show T^[j] (9*B-1)+1≠0 by omega)
  have bal:=gcd_balance i j B bp large
  rw [lo,hi] at bal
  obtain ⟨time,units⟩:=normalization (shortcutOddCount_le i B) (shortcutOddCount_le j (9*B-1)) ou ov bal
  refine ⟨p,q,u,v,ou,ov,lo,hi,time,?_,?_,units⟩
  · rw [Nat.add_comm i p,iterate_add_apply,show T^[i] B=2^p*u-1 by omega]
    exact odd_run_endpoint p u ou.pos
  · rw [time,Nat.add_comm j q,iterate_add_apply,show T^[j] (9*B-1)=2^q*v-1 by omega]
    exact odd_run_endpoint q v ov.pos

private theorem power_ratio {a b H K : ℕ} (low : b≤a) (bal : 3^b*K=3^a*H) :
    K=3^(a-b)*H := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^b)
  calc _=3^a*H := bal
       _=_ := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le low]

/-- The remaining exponent counts the excess even steps after shifting
the lower even count by two. -/
def gap (i j B : ℕ) : ℕ := Nat.dist (2+(i-shortcutOddCount i B)) (j-shortcutOddCount j (9*B-1))

/-- Both arms appear in the stated order or its reversal at a single
clock at least as large as both observations. -/
theorem synchronized (i j B : ℕ) (bp : 0<B)
    (large : 9*3^(i+j)<(T^[i] B+1).gcd (T^[j] (9*B-1)+1)) :
    ∃ m h : ℕ, max i j≤ m ∧ 0<h ∧ Odd h ∧
      ((T^[m] B=h-1 ∧ T^[m] (9*B-1)=3^(gap i j B)*h-1) ∨
       (T^[m] B=3^(gap i j B)*h-1 ∧ T^[m] (9*B-1)=h-1)) := by
  obtain ⟨p,q,u,v,ou,ov,_,_,time,lo,hi,bal⟩:=tower_exit i j B bp large
  have ml : max i j≤ i+p := max_le (by omega) (by omega)
  have ou' : Odd (3^p*u) := ((by decide : Odd (3:ℕ)).pow).mul ou
  have ov' : Odd (3^q*v) := ((by decide : Odd (3:ℕ)).pow).mul ov
  set a:=2+(i-shortcutOddCount i B)
  set b:=j-shortcutOddCount j (9*B-1)
  change 3^b*(3^q*v)=3^a*(3^p*u) at bal
  change ∃ m h : ℕ, _ ∧ _ ∧ _ ∧ ((_=h-1 ∧ _=3^(Nat.dist a b)*h-1) ∨ (_=3^(Nat.dist a b)*h-1 ∧ _=h-1))
  rcases le_total b a with forward|reverse
  · have r:=power_ratio forward bal
    exact ⟨_,_,ml,ou'.pos,ou',.inl ⟨lo,by rw [Nat.dist_eq_sub_of_le_right forward,←r,hi]⟩⟩
  · have r:=power_ratio reverse bal.symm
    exact ⟨_,_,ml,ov'.pos,ov',.inr ⟨by rw [Nat.dist_eq_sub_of_le reverse,←r,lo],hi⟩⟩

/-- The original independent meeting is exactly one odd-crest power-of-three comparison. -/
theorem reduction (i j B : ℕ) (bp : 0<B)
    (large : 9*3^(i+j)<(T^[i] B+1).gcd (T^[j] (9*B-1)+1)) :
    ∃ h : ℕ, 0<h ∧ Odd h ∧ (Meet B (9*B-1) ↔ Meet (h-1) (3^(gap i j B)*h-1)) := by
  obtain ⟨m,h,_,pos,odd,ends⟩:=synchronized i j B bp large
  refine ⟨h,pos,odd,?_⟩
  rcases ends with ⟨lo,hi⟩|⟨lo,hi⟩
  · exact tails lo hi
  · exact (tails lo hi).trans (meet_symm ..)

/-- Equal adjusted even counts produce a literal synchronous meeting. -/
theorem zero_gap (i j B : ℕ) (bp : 0<B)
    (large : 9*3^(i+j)<(T^[i] B+1).gcd (T^[j] (9*B-1)+1))
    (balanced : 2+(i-shortcutOddCount i B)=j-shortcutOddCount j (9*B-1)) :
    ∃ m≥max i j, T^[m] B=T^[m] (9*B-1) := by
  obtain ⟨m,h,room,_,_,ends⟩:=synchronized i j B bp large
  have g : gap i j B=0 := Nat.dist_eq_zero balanced
  simp only [g,pow_zero,one_mul] at ends
  rcases ends with ⟨lo,hi⟩|⟨lo,hi⟩ <;> exact ⟨m,room,lo.trans hi.symm⟩

/-- Three further simultaneous steps express the residual as an
iteration of the published signed factor-nine map. -/
theorem compressed (i j B : ℕ) (bp : 0<B)
    (large : 9*3^(i+j)<(T^[i] B+1).gcd (T^[j] (9*B-1)+1)) :
    ∃ h : ℕ, Odd h ∧ (Meet B (9*B-1) ↔ Meet (OriginalPairTowerCompression.base h)
      ((OriginalPairTowerCompression.step h)^[OriginalPairTowerCompression.index h (gap i j B)]
        (OriginalPairTowerCompression.base h))) := by
  obtain ⟨h,_,odd,red⟩:=reduction i j B bp large
  exact ⟨h,odd,red.trans (tails (OriginalPairTowerCompression.head odd) (OriginalPairTowerCompression.tower _ odd))⟩

theorem threshold_sharp : (8+1).gcd (9*8-1+1)=9*3^(0+0) ∧ 9*8-1+1≠9*(8+1) := by decide

#print axioms gcd_balance
#print axioms synchronized
#print axioms reduction
#print axioms zero_gap
#print axioms compressed
end CollatzConjecture.OriginalPairShiftedDivisor
