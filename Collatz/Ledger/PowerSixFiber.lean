import Collatz.Ledger.PowerSixPool

/-!
# An exact price improvement on an infinite progression

The smaller terminal y has only two original indices in its fibre.
The larger index x wins the price. At an arbitrary common address
giving the first unit price, the first short exit is already fixed.
-/
namespace CollatzConjecture.PowerSixFiber
open PowerSixRedirect (step dest route odd one_step fixed_iff Clear)
open PowerSixPool (fee push issued)
open PowerSixTariff (price)
open PowerSixOrbit (early middle core Primitive)
open PowerSixAddress (gate)
open PowerSixExit (out Tight)
set_option maxRecDepth 76000
set_option maxHeartbeats 120000000

variable {j z x y : ℕ}

def high (j : ℕ) := 1165+1536*j
def low (j : ℕ) := 983+1296*j
def buyer (j : ℕ) := 874+1152*j

theorem landed (j : ℕ) : route.Fixed (low j) := by
  have o : low j%2=1 := by unfold low;omega
  exact ⟨o,(fixed_iff o).mpr (by unfold Clear low;omega)⟩

theorem via (j : ℕ) : route.dest (high j)=low j := by
  change dest (high j)=low j
  have a : step (high j)=low j := by
    unfold step high low
    split_ifs <;> try unfold out
    all_goals omega
  rw [← one_step,a]
  exact (landed j).2

theorem only (o : z%2=1) (h : route.dest z=low j) : z=low j ∨ z=high j := by
  change dest z=low j at h
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    by_cases t : step z < z
    · have v:=ih _ t (odd o) ((one_step z).trans h)
      unfold step at v t
      unfold high low at v ⊢
      split_ifs at v t <;> try unfold out at v t
      all_goals omega
    rw [dest,dite_eq_right t] at h
    exact .inl h

theorem full (q : y%16=7) : price y=6*y+1 := by
  by_contra h
  have e:=PowerSixTariff.issued y
  have t:=PowerSixQuote.small e (lt_of_le_of_ne (PowerSixTariff.ceiling y) h)
  have a : PowerSixQuote.ask y=y := by unfold PowerSixQuote.ask;split_ifs <;> omega
  rw [a] at t
  rcases e with e|⟨e,_⟩
  · contradiction
  unfold early at t
  omega

theorem strict (j : ℕ) :
    gate (high j)=buyer j ∧ price (low j)=5899+7776*j ∧
    price (high j)=5243+6912*j ∧ fee route (low j)=5243+6912*j ∧
    fee route (low j) < price (low j) := by
  have b : gate (high j)=buyer j := by unfold gate high buyer;omega
  have h : price (high j)=5243+6912*j := by
    rw [(PowerSixAddress.tagged (x:=high j) (by unfold high;omega)).2.1,b]
    unfold buyer
    omega
  have l : price (low j)=5899+7776*j := by
    rw [full (by unfold low;omega)]
    unfold low
    omega
  have a:=push route (x:=high j) (by unfold high;omega)
  rw [via] at a
  obtain ⟨z,o,d,e⟩:=issued (landed j)
  rcases only o d with q|q <;> rw [q] at e <;> exact ⟨b,l,h,by omega,by omega⟩

theorem one_shift (r : y%512=239) (p : Primitive y) :
    price y ≤ early ((9*y+1)/8) := by
  have e : core ((9*y+1)/8)=y := by
    have g:=PowerSixQuote.shift (14+32*(y/512))
    rw [show 18*(14+32*(y/512))+17=(9*y+1)/8 by omega,
      show 16*(14+32*(y/512))+15=y by omega,PowerSixOrbit.unchanged p] at g
    exact g
  have l:=PowerSixTariff.discount (v:=(9*y+1)/8) (by omega)
    (PowerSixQuote.four (by unfold middle;omega))
  rwa [e] at l

theorem stable_exit (r : x%192=13) (h : Tight x) : route.Fixed (out x) := by
  obtain ⟨_,o,_,e,a,k⟩:=h
  have p : Primitive (out x) := by unfold Primitive;omega
  refine ⟨o,(fixed_iff o).mpr ⟨by omega,?_,?_,by omega⟩⟩
  · intro z
    have b:=PowerSixQuote.four (a:=middle (out x)) (by unfold middle;omega)
    omega
  intro z
  have g:=one_shift z p
  unfold early at k g
  omega

theorem short (r : x%192=13) (h : Tight x) : route.dest x=out x := by
  have e : step x=out x := by unfold step;split_ifs <;> omega
  change dest x=out x
  rw [← one_step,e]
  exact (stable_exit r h).2

#print axioms landed
#print axioms via
#print axioms only
#print axioms full
#print axioms strict
#print axioms one_shift
#print axioms stable_exit
#print axioms short
end CollatzConjecture.PowerSixFiber
