import Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
import Collatz.Community.Ledger.OriginalSignedWallIterationTariff

/-! # A common divisor that certifies a reduction to an original pair

With equal odd counts on two independently chosen prefixes, a large common
divisor of the lower value and the successor of the upper value forces a
new original comparison. Its upper arm is the observed upper value. Its
lower arm is obtained from the observed lower value by a power of two.
-/
namespace CollatzConjecture.OriginalCommonFactorPairReturn

open Function
open TriplingPhysicalBitHorizonWords (Route odds offset odds_le itinerary)
open OriginalSinglePairReduction (Coupled upper)
open OneFamilyChainEndToEnd (V)
open private eliminate words offset_small from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff
local notation "T" => shortcutStep

/-- The same elimination works for both original endpoints translated by
arbitrary nonnegative constants. Its conclusion retains the event's clocks. -/
theorem proportional {u v : List Bool} {B x y M s t : ℕ} (bp : 0<B)
    (lower : Route u B x) (higher : Route v (upper B) y) (lx : M∣x+s) (ly : M∣y+t)
    (left : 3^(odds u)*(offset v+2^v.length*t)<M)
    (right : 9*3^(odds v)*(offset u+2^u.length*s)+3^(odds u)*3^(odds v)<M) :
    3^(odds u)*(2^v.length*(y+t))=9*3^(odds v)*(2^u.length*(x+s)) := by
  let A:=3^(odds u)
  let D:=3^(odds v)
  let P:=2^u.length
  let Q:=2^v.length
  let l:=A*(offset v+Q*t)
  let r:=9*D*(offset u+P*s)+A*D
  have raw : A*(Q*y)+(9*D*offset u+A*D)=9*D*(P*x)+A*offset v := eliminate bp lower higher
  have eqn : A*(Q*(y+t))+r=9*D*(P*(x+s))+l := calc
    _=(A*(Q*y)+(9*D*offset u+A*D))+(A*Q*t+9*D*P*s) := by dsimp only [r];ring
    _=_ := by rw [raw];dsimp only [l];ring
  have divl : M∣A*(Q*(y+t)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ly _) _
  have divr : M∣9*D*(P*(x+s)) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right lx _) _
  have rem:=congrArg (fun n=>n%M) eqn
  have rl : r<M := right
  have ll : l<M := left
  simp only [Nat.add_mod (A*(Q*(y+t))),Nat.add_mod (9*D*(P*(x+s))),Nat.mod_eq_zero_of_dvd divl,
    Nat.mod_eq_zero_of_dvd divr,zero_add,Nat.mod_eq_of_lt rl,Nat.mod_eq_of_lt ll] at rem
  rw [rem] at eqn
  exact Nat.add_right_cancel eqn

private theorem dyadic {i j x C : ℕ} (h : 2^i*x=2^j*C) : T^[j] x=T^[i] C := calc
  _=T^[j] (T^[i] (2^i*x)) := by rw [shortcutFork_halvings]
  _=T^[i] (T^[j] (2^j*C)) := by rw [h,←iterate_add_apply,←iterate_add_apply,Nat.add_comm j i]
  _=_ := by rw [shortcutFork_halvings]

/-- Numbers measured on the two arms determine the new parent.
The two prefixes need only have equal odd counts. -/
theorem return_of_words {u v : List Bool} {B x y M : ℕ} (bp : 0<B)
    (lower : Route u B x) (higher : Route v (upper B) y) (same : odds u=odds v)
    (lo : M∣x) (hi : M∣y+1) (enough : 10*3^(u.length+v.length)≤M) :
    ∃ C, 0<C ∧ 9*C=y+1 ∧ 2^v.length*C=2^u.length*x ∧ Coupled B C := by
  have ao : 3^(odds u)≤3^u.length := Nat.pow_le_pow_right (by decide) (odds_le u)
  have bo : 3^(odds v)≤3^v.length := Nat.pow_le_pow_right (by decide) (odds_le v)
  have ac:=offset_small u;have bc:=offset_small v
  have saved : 3^(odds v)*offset u<3^(u.length+v.length) := by
    rw [pow_add,Nat.mul_comm (3^u.length)];exact Nat.mul_lt_mul_of_le_of_lt bo ac (by positivity)
  have small : 3^(odds u)*offset v<3^(u.length+v.length) := by
    rw [pow_add];exact Nat.mul_lt_mul_of_le_of_lt ao bc (by positivity)
  have room : 3^(odds u)*2^v.length≤3^(u.length+v.length) := by
    rw [pow_add];exact Nat.mul_le_mul ao (Nat.pow_le_pow_left (by decide) _)
  have both : 3^(odds u)*3^(odds v)≤3^(u.length+v.length) := by rw [pow_add];exact Nat.mul_le_mul ao bo
  have fit:=proportional (s:=0) (t:=1) bp lower higher (by simpa using lo) hi
    (by rw [Nat.mul_one,Nat.mul_add];omega) (by rw [Nat.mul_zero,Nat.add_zero,Nat.mul_assoc];omega)
  rw [Nat.add_zero,same] at fit
  have line : 2^v.length*(y+1)=9*(2^u.length*x) := Nat.eq_of_mul_eq_mul_left
    (by positivity : 0<3^(odds v)) (fit.trans (by ring))
  have div : 9∣y+1 := ((by decide : Nat.Coprime 9 2).pow_right v.length).dvd_of_dvd_mul_left
    (show 9∣2^v.length*(y+1) from ⟨_,line⟩)
  obtain ⟨C,cy⟩:=div
  have scaled : 2^v.length*C=2^u.length*x := Nat.eq_of_mul_eq_mul_left (by decide : 0<9) <| calc
    _=2^v.length*(y+1) := by rw [cy];ring
    _=_ := line
  have hiEnd : y=upper C := by unfold upper;omega
  have loEnd:=dyadic scaled.symm
  exact ⟨C,by omega,cy.symm,scaled,.inl ⟨⟨v.length+u.length,u.length,by
    rw [iterate_add_apply,(itinerary lower).1];exact loEnd⟩,⟨v.length,0,(itinerary higher).1.trans hiEnd⟩⟩⟩

theorem original (i j B : ℕ) (bp : 0<B)
    (same : shortcutOddCount i B=shortcutOddCount j (upper B))
    (large : 10*3^(i+j)≤(T^[i] B).gcd (T^[j] (upper B)+1)) :
    ∃ C, 0<C ∧ 9*C=T^[j] (upper B)+1 ∧ 2^j*C=2^i*(T^[i] B) ∧ Coupled B C := by
  obtain ⟨u,ul,lo⟩:=words i B
  obtain ⟨v,vl,hi⟩:=words j (upper B)
  have so : odds u=odds v := by
    have a:=(itinerary lo).2;have b:=(itinerary hi).2
    rw [ul] at a;rw [vl] at b;omega
  simpa only [ul,vl] using return_of_words bp lo hi so (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    (by simpa only [ul,vl] using large)

/-- All conditions are predicates of the two observed trajectories.
They suffice for an actual lower-rank call even from a sparse parent. -/
theorem affordable (i j B : ℕ) (bp : 0<B)
    (same : shortcutOddCount i B=shortcutOddCount j (upper B))
    (large : 10*3^(i+j)≤(T^[i] B).gcd (T^[j] (upper B)+1))
    (admitted : T^[j] (upper B)%81=8) (price : 196609*(T^[j] (upper B)+1)<B) :
    ∃ C>0, C%9=1 ∧ V C<V B ∧ Coupled B C := by
  obtain ⟨C,pos,mass,_,coupled⟩:=original i j B bp same large
  have cv : V C≤(9*196609)*C := (rank_bounds C).2
  have bv : B≤V B := (rank_bounds B).1
  exact ⟨C,pos,by omega,cv.trans_lt ((show (9*196609)*C<B by omega).trans_le bv),coupled⟩

#print axioms proportional
#print axioms original
#print axioms affordable
end CollatzConjecture.OriginalCommonFactorPairReturn
