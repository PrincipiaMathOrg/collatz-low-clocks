import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords
import Collatz.Community.Ledger.DeepMersenneMixedPurchase

/-! # Two sufficiently long runs of halvings force an original-pair meeting

Take independently chosen clocks on B and 9B−1. Their two affine word
equations leave a constant after eliminating B. If both new endpoints
have enough factors of two, this constant vanishes. Its ternary order
then forces the slopes to agree, so the trajectories have already met
by the larger of the two clocks.
-/
namespace CollatzConjecture.OriginalPairSimultaneousHalvings

open Function
open TriplingPhysicalBitHorizonWords (Route odds offset route_iff itinerary odds_le)
local notation "T" => shortcutStep

private theorem offset_unit (w : List Bool) :
    (odds w=0 ∧ offset w=0) ∨ (0<odds w ∧ ¬3∣offset w) := by
  induction w with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons b w ih =>
    cases b with
    | false =>
      simp only [odds,offset]
      rcases ih with ⟨o,z⟩|⟨p,u⟩
      · exact .inl ⟨o,by omega⟩
      · exact .inr ⟨p,by omega⟩
    | true =>
      simp only [odds,offset]
      refine .inr ⟨by omega,?_⟩
      rcases ih with ⟨o,z⟩|⟨p,u⟩
      · rw [o,z];decide
      · obtain ⟨t,eqn⟩:=dvd_pow_self 3 p.ne'
        rw [eqn];omega

private theorem offset_small (w : List Bool) : offset w<3^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have h:=Nat.pow_le_pow_right (by decide : 0<3) (odds_le w)
    cases b <;> simp only [offset,List.length_cons,pow_succ] <;> omega

private theorem order {l h x z : ℕ} (xu : ¬3∣x) (zu : ¬3∣z)
    (eqn : 3^l*z=3^h*x) : l=h := by
  have prim : Nat.Prime 3 := by decide
  have left : 3^l∣3^h := ((prim.coprime_iff_not_dvd.mpr xu).pow_left l).dvd_of_dvd_mul_right
    (show 3^l∣3^h*x from ⟨z,eqn.symm⟩)
  have right : 3^h∣3^l := ((prim.coprime_iff_not_dvd.mpr zu).pow_left h).dvd_of_dvd_mul_right
    (show 3^h∣3^l*z from ⟨x,eqn⟩)
  exact Nat.le_antisymm ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<(3:ℕ))).mp left)
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<(3:ℕ))).mp right)

/-- Vanishing of the constant forces exactly two additional odd steps
on the lower word. This conclusion is independent of the word lengths. -/
theorem odd_difference {u v : List Bool}
    (eqn : 3^(odds u)*offset v=9*3^(odds v)*offset u+3^(odds u)*3^(odds v)) :
    odds u=odds v+2 := by
  rcases offset_unit v with ⟨o,zero⟩|⟨pos,unit⟩
  · rw [o,zero,pow_zero,mul_zero,mul_one] at eqn
    have p : 0<3^(odds u) := by positivity
    omega
  have dv : 3∣3^(odds v) := dvd_pow_self 3 pos.ne'
  rcases offset_unit u with ⟨o,zero⟩|⟨_,un⟩
  · rw [o,zero,pow_zero,mul_zero,zero_add,one_mul,one_mul] at eqn
    exact False.elim (unit (eqn.symm ▸ dv))
  have le : 3^(odds v)≤offset v := Nat.le_of_mul_le_mul_left
    ((Nat.le_add_left _ _).trans_eq eqn.symm) (by positivity : 0<3^(odds u))
  have sum := Nat.sub_add_cancel le
  have good : ¬3∣offset v-3^(odds v) := by
    intro divides
    exact unit (sum ▸ dvd_add divides dv)
  apply order un good
  apply Nat.add_right_cancel (m:=3^(odds u)*3^(odds v))
  calc
    _=3^(odds u)*offset v := by rw [←Nat.mul_add,sum]
    _=9*3^(odds v)*offset u+3^(odds u)*3^(odds v) := eqn
    _=_ := by rw [pow_add];ring

private theorem compare {i j B U x y : ℕ} (lo : T^[i] B=x) (hi : T^[j] U=y)
    (eqn : 2^i*x=2^j*y) : T^[max i j] B=T^[max i j] U := by
  have step {i j B U x y : ℕ} (le : i≤j) (l : T^[i] B=x) (h : T^[j] U=y)
      (e : 2^i*x=2^j*y) : T^[j] B=T^[j] U := by
    have mul : x=2^(j-i)*y := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i)
      rw [←Nat.mul_assoc,←pow_add,show i+(j-i)=j by omega];exact e
    calc _=T^[j-i] (T^[i] B) := by rw [←iterate_add_apply,Nat.sub_add_cancel le]
         _=y := by rw [l,mul,shortcutFork_halvings]
         _=_ := h.symm
  rcases le_total i j with le|le
  · rw [max_eq_right le];exact step le lo hi eqn
  · rw [max_eq_left le];exact (step le hi lo eqn.symm).symm

private theorem eliminate {u v : List Bool} {B x y : ℕ} (bp : 0<B)
    (lo : Route u B x) (hi : Route v (9*B-1) y) :
    3^(odds u)*(2^v.length*y)+(9*3^(odds v)*offset u+3^(odds u)*3^(odds v)) =
      9*3^(odds v)*(2^u.length*x)+3^(odds u)*offset v := by
  rw [(route_iff ..).mp hi,(route_iff ..).mp lo]
  obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero bp.ne'
  rw [Nat.succ_eq_add_one,show 9*(t+1)-1=8+9*t by omega];ring

/-- If the dyadic modulus exceeds the two constant terms left by the
observed words, the original pair meets at the larger observed clock. -/
theorem forced {u v : List Bool} {B x y M : ℕ} (bp : 0<B)
    (lo : Route u B x) (hi : Route v (9*B-1) y) (lx : M∣x) (ly : M∣y)
    (left : 3^(odds u)*offset v<M)
    (right : 9*3^(odds v)*offset u+3^(odds u)*3^(odds v)<M) :
    T^[max u.length v.length] B=T^[max u.length v.length] (9*B-1) := by
  have raw:=eliminate bp lo hi
  have rem:=congrArg (fun n=>n%M) raw
  have dl : M∣3^(odds u)*(2^v.length*y) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ly _) _
  have dr : M∣9*3^(odds v)*(2^u.length*x) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right lx _) _
  simp only [Nat.add_mod (3^(odds u)*(2^v.length*y)),Nat.add_mod (9*3^(odds v)*(2^u.length*x)),
    Nat.mod_eq_zero_of_dvd dl,Nat.mod_eq_zero_of_dvd dr,zero_add,Nat.mod_eq_of_lt left,
    Nat.mod_eq_of_lt right] at rem
  have rel:=odd_difference rem.symm
  have scales : 3^(odds u)=9*3^(odds v) := by rw [rel,pow_add];ring
  rw [rem,scales] at raw
  apply compare (itinerary lo).1 (itinerary hi).1
  exact (Nat.eq_of_mul_eq_mul_left (by positivity : 0<9*3^(odds v)) (Nat.add_right_cancel raw)).symm

private theorem words (i B : ℕ) : ∃ w, w.length=i ∧ Route w B (T^[i] B) := by
  induction i generalizing B with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ i ih =>
    obtain ⟨w,len,rest⟩:=ih (T B)
    rw [iterate_succ_apply]
    by_cases e : Even B
    · exact ⟨false::w,by simp [len],T B,by rw [shortcutStep,ite_eq_left e];rw [Nat.even_iff] at e;omega,rest⟩
    · exact ⟨true::w,by simp [len],T B,by rw [shortcutStep,ite_eq_right e];rw [Nat.even_iff] at e;omega,rest⟩

/-- At any two observed clocks, a sufficiently large common divisor
certifies an actual synchronous meeting by the larger clock. -/
theorem common_divisor (i j B M : ℕ) (bp : 0<B) (enough : 10*3^(i+j)≤M)
    (lo : M∣T^[i] B) (hi : M∣T^[j] (9*B-1)) :
    T^[max i j] B=T^[max i j] (9*B-1) := by
  obtain ⟨u,ulen,lower⟩:=words i B
  obtain ⟨v,vlen,upper⟩:=words j (9*B-1)
  have ao : 3^(odds u)≤3^i := ulen ▸ Nat.pow_le_pow_right (by decide : 0<3) (odds_le u)
  have bo : 3^(odds v)≤3^j := vlen ▸ Nat.pow_le_pow_right (by decide : 0<3) (odds_le v)
  have ac : offset u<3^i := ulen ▸ offset_small u
  have bc : offset v<3^j := vlen ▸ offset_small v
  have lim : 3^(odds u)*offset v<3^(i+j) := by
    rw [pow_add];exact Nat.mul_lt_mul_of_le_of_lt ao bc (by positivity)
  have saved : 3^(odds v)*offset u<3^(i+j) := by
    rw [pow_add,Nat.mul_comm (3^i)];exact Nat.mul_lt_mul_of_le_of_lt bo ac (by positivity)
  have base : 3^(odds u)*3^(odds v)≤3^(i+j) := by rw [pow_add];exact Nat.mul_le_mul ao bo
  have right : 9*3^(odds v)*offset u+3^(odds u)*3^(odds v)<M := by rw [Nat.mul_assoc];omega
  simpa only [ulen,vlen] using forced bp lower upper lo hi (by omega) right

theorem gcd_forces_meeting (i j B : ℕ) (bp : 0<B)
    (large : 10*3^(i+j)≤(T^[i] B).gcd (T^[j] (9*B-1))) :
    T^[max i j] B=T^[max i j] (9*B-1) :=
  common_divisor i j B _ bp large (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

/-- Uniformly in the starting pair, two long runs of even steps in the
same clock window suffice. The clocks can be chosen independently. -/
theorem long_halvings {N i j B : ℕ} (bp : 0<B) (li : i≤N) (lj : j≤N)
    (lo : 2^(4*N+4)∣T^[i] B) (hi : 2^(4*N+4)∣T^[j] (9*B-1)) :
    T^[max i j] B=T^[max i j] (9*B-1) := by
  apply common_divisor i j B _ bp _ lo hi
  have h:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show i+j≤2*N by omega)
  calc
    _≤10*3^(2*N) := Nat.mul_le_mul_left _ h
    _≤2^(4*N+4) := by
      rw [pow_mul,pow_add,pow_mul,mul_comm (10:ℕ)]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) N) (by decide)

#print axioms odd_difference
#print axioms forced
#print axioms gcd_forces_meeting
#print axioms long_halvings
end CollatzConjecture.OriginalPairSimultaneousHalvings
