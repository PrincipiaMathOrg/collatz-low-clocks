import Collatz.Community.Ledger.Row314UpperRank

namespace CollatzConjecture.Row314RelaySelectedPrice

open ThreeHeightSixGateCertificates (Form value)
open Row314FourIntervalCore (Tree sub sub_value)
open Row314UnitSingle (lookup choose)

set_option maxRecDepth 170000
set_option maxHeartbeats 10000000

private def checkLeaf (f a : Form) : Bool :=
  decide ((a.constant % a.slope.gcd 6912 ≠ 4276 % a.slope.gcd 6912) ∨
    (f.constant+1 = 2*a.constant ∧ f.slope = 2*a.slope))

private def check : Tree → Form → Bool
  | .leaf _ _ _ [], _ => true
  | .leaf _ _ _ (g::_), f => checkLeaf f g.atIndex
  | .fork l r, f => check l (sub f 0 2) && check r (sub f 1 2)
  | .thirds l m r, f => check l (sub f 0 3) && check m (sub f 1 3) && check r (sub f 2 3)

private theorem residue (a s v k : Nat) (dvd : k ∣ s) : (a+s*v)%k = a%k := by
  obtain ⟨j,eq⟩ := dvd
  rw [eq, Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem leaf {f a : Form} {u t : Nat} (ok : checkLeaf f a = true)
    (eq : value a u = 4276+6912*t) : value f u+1 = 2*(4276+6912*t) := by
  rcases of_decide_eq_true ok with apart|⟨base,slope⟩
  · have e := congrArg (fun n => n % a.slope.gcd 6912) eq
    change (a.constant+a.slope*u)%_ = (4276+6912*t)%_ at e
    rw [residue _ _ _ _ (Nat.gcd_dvd_left _ _), residue _ _ _ _ (Nat.gcd_dvd_right _ _)] at e
    exact (apart e).elim
  · rw [←eq]
    unfold value
    rw [slope, Nat.mul_assoc, Nat.mul_add]
    omega

private theorem sound {tr : Tree} {f : Form} (ok : check tr f = true) (u t : Nat)
    (hit : lookup tr u = some (4276+6912*t)) : value f u + 1 = 2*(4276+6912*t) := by
  induction tr generalizing f u with
  | leaf i x j gs =>
    cases gs with
    | nil => contradiction
    | cons g rest => exact leaf ok (Option.some.inj hit)
  | fork l r ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rcases (show u=0+2*(u/2) ∨ u=1+2*(u/2) by omega) with h|h
    · have eq : value f u=value (sub f 0 2) (u/2) := by rw [sub_value,←h]
      rw [eq]
      rw [lookup,if_pos (show u%2=0 by omega)] at hit
      exact ih a _ hit
    · have eq : value f u=value (sub f 1 2) (u/2) := by rw [sub_value,←h]
      rw [eq]
      rw [lookup,if_neg (show u%2≠0 by omega)] at hit
      exact jh b _ hit
  | thirds l m r ih jh kh =>
    obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    rcases (show u=0+3*(u/3) ∨ u=1+3*(u/3) ∨ u=2+3*(u/3) by omega) with h|h|h
    · have eq : value f u=value (sub f 0 3) (u/3) := by rw [sub_value,←h]
      rw [eq]
      rw [lookup,if_pos (show u%3=0 by omega)] at hit
      exact ih a _ hit
    · have eq : value f u=value (sub f 1 3) (u/3) := by rw [sub_value,←h]
      rw [eq]
      rw [lookup,if_neg (show u%3≠0 by omega),if_pos (show u%3=1 by omega)] at hit
      exact jh b _ hit
    · have eq : value f u=value (sub f 2 3) (u/3) := by rw [sub_value,←h]
      rw [eq]
      rw [lookup,if_neg (show u%3≠0 by omega),if_neg (show u%3≠1 by omega)] at hit
      exact kh c _ hit

private theorem atRow {m t r : Nat} {tr : Tree} (ok : check tr ⟨r,36⟩ = true)
    (row : m%36=r) (hit : lookup tr (m/36) = some (4276+6912*t)) :
    m+1 = 2*(4276+6912*t) := by
  have e := sound ok _ _ hit
  change r+36*(m/36)+1 = _ at e
  omega

private theorem price_line {m v : Nat}
    (picked : Row314OrbitRank.single.pick m = some (4276+6912*v)) :
    m+1 = 2*(4276+6912*v) := by
  change choose m = _ at picked
  unfold choose at picked
  split at picked
  · exact atRow (r:=7) (tr:=Row314UnitSingle.twig7) (by decide +kernel) ‹_› picked
  · exact atRow (r:=11) (tr:=Row314UnitSingle.twig11) (by decide +kernel) ‹_› picked
  · exact atRow (r:=19) (tr:=Row314UnitSingle.twig19) (by decide +kernel) ‹_› picked
  · exact atRow (r:=23) (tr:=Row314UnitSingle.twig23) (by decide +kernel) ‹_› picked
  · exact atRow (r:=31) (tr:=Row314UnitSingle.twig31) (by decide +kernel) ‹_› picked
  · exact atRow (r:=35) (tr:=Row314UnitSingle.twig35) (by decide +kernel) ‹_› picked
  · contradiction

/-- Every input issuing this comparison is the displayed physical unit. -/
theorem issuer {m t : Nat} (picked : Row314OrbitRank.single.pick m = some (59572+110592*t)) :
    m = 119143+221184*t := by
  have s : 59572+110592*t = 4276+6912*(8+16*t) := by omega
  rw [s] at picked
  have eq := price_line picked
  omega

/-- Both ends of the proposed alternative have smaller unit representatives;
this is the larger of their two required physical bounds. -/
theorem bound_of_pick {m t : Nat}
    (picked : Row314OrbitRank.single.pick m = some (59572+110592*t)) :
    95423+177147*t < m := by
  have eq := issuer picked
  omega

#print axioms issuer
#print axioms bound_of_pick
end CollatzConjecture.Row314RelaySelectedPrice

namespace CollatzConjecture.Row314RelaySelectedPayment

open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open Row314OrbitRank (Agree)
open Row314UpperRank (cost)
open ThreeHeightSixGateCertificates (Form endpoint value)
open ThreeLowPairRank (Q)

/-- Both physical arms have earlier ordinary representatives at one and the
same issuer cutoff. These representatives work for every invariant label. -/
theorem words {P : ℕ → Prop} (inv : Inv P) (t : ℕ) :
    (P (59572+110592*t) ↔ P (11170+20736*t)) ∧
    (P (9*(59572+110592*t)-1) ↔ P (95423+177147*t)) := by
  have lo := Row314FourIntervalCore.clock_label inv ⟨59572,110592⟩ 4 t (by decide)
  have hi := Row314FourIntervalCore.clock_label inv ⟨536147,995328⟩ 12 t (by decide)
  rw [show endpoint ⟨59572,110592⟩ 4 = ⟨11170,20736⟩ by decide +kernel] at lo
  rw [show endpoint ⟨536147,995328⟩ 12 = ⟨95423,177147⟩ by decide +kernel] at hi
  change P (59572+110592*t) ↔ P (11170+20736*t) at lo
  change P (536147+995328*t) ↔ P (95423+177147*t) at hi
  rw [show 9*(59572+110592*t)-1=536147+995328*t by omega]
  exact ⟨lo,hi⟩

/-- The comparison is paid at its actual UpperRank price for every natural
parameter. No original-price premise or separate source witness is needed. -/
theorem pay {P : ℕ → Prop} (inv : Inv P) (t : ℕ)
    (low : Below cost P (59572+110592*t)) : Q P (59572+110592*t) := by
  by_contra no
  obtain ⟨m,first,choice⟩ := Row314UpperRank.failed inv
    (show Row314CriticalTransfer.Valid (59572+110592*t) from ⟨by omega,by omega⟩) low no
  rcases choice with top | ⟨_,picked⟩
  · have row := top.1
    omega
  · have cut := Row314RelaySelectedPrice.bound_of_pick picked
    obtain ⟨lo,hi⟩ := words inv t
    have a := first.prior (11170+20736*t) (by omega) (by omega) (by omega)
    have b := first.prior (95423+177147*t) (by omega) (by omega) cut
    exact no ((lo.trans a).trans (hi.trans b).symm)

#print axioms pay
end CollatzConjecture.Row314RelaySelectedPayment
