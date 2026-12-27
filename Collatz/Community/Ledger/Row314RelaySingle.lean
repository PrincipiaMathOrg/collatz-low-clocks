import Collatz.Community.Ledger.Row314RelayRung
import Collatz.Community.Ledger.Row314RelaySlope
import Collatz.Community.Ledger.Row314RelayPins

/-!
At the parameter u=3^p*t retain only t not divisible by four and only
one fixed direction. Its actual induction budget consists of this very
direction at earlier retained t. The first instance has p=2.
-/
namespace CollatzConjecture.Row314RelaySingle
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F AtE exchange)
open Row314RelayElevate (Falling)
open Row314RelayArrows (Plan Below)
open Row314RelayBeam (One price)
open Row314RelayPins (Given Enough paidAt Remaining)
set_option maxHeartbeats 5000000
set_option maxRecDepth 26000

def Sufficient (p : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Inv P → Falling P p → ∀ v, AtE P v

def sites (p : ℕ) (s : Bool) : Plan :=
  fun u r => ∃ t, t%4≠0 ∧ u=3^p*t ∧ r=s

def Early (P : ℕ → Prop) (p : ℕ) (s : Bool) (t : ℕ) :=
  ∀ w, w%4≠0 → w< t → One P s (3^p*w)

variable {p t : ℕ} {P : ℕ → Prop} {s : Bool}

theorem canonical (p : ℕ) (m : t%4≠0) : 3^p*t%4≠0 := by
  induction p with
  | zero => simpa using m
  | succ p ih =>
    rw [pow_succ',Nat.mul_assoc]
    omega

theorem falling (i : Inv P) (a : Given (sites p true) P) : Falling P p := by
  rintro _ ⟨v,rfl⟩
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases m : v%4=0
    · by_cases z : v=0
      · subst v
        simp
      have j:=ih (3*(v/4)) (by omega)
      have u:=exchange i (3^p*(v/4))
      have w:=exchange i (6*(3^p*(v/4)))
      rw [show 6*(3^p*(3*(v/4)))=3*(6*(3^p*(v/4))) by ring,
          Nat.mul_left_comm (3^p) 3] at j
      have e : 3^p*v=4*(3^p*(v/4)) := by
        rw [Nat.mul_left_comm 4 (3^p),show 4*(v/4)=v by omega]
      rw [e,Nat.mul_left_comm 6 4]
      exact fun z => u.mpr (j (w.mp z))
    exact a _ true ⟨v,m,rfl,rfl⟩

theorem full (g : Sufficient p) (i : Inv P) (a : Given (sites p s) P) (v : ℕ) :
    AtE P v := by
  cases s with
  | true => exact g P i (falling i a) v
  | false =>
    let C : ℕ → Prop:=fun n => ¬P n
    have j : Inv C:=fun n => not_congr (i n)
    have b : Given (sites p true) C := by
      rintro _ _ ⟨w,m,rfl,rfl⟩
      have e : F P (3^p*w) → F P (6*(3^p*w)) :=
        a _ false ⟨w,m,rfl,rfl⟩
      exact fun h f => h (e f)
    have z:=g C j (falling j b) v
    exact ⟨fun u => Classical.byContradiction fun f => z.mpr f u,
      fun u => Classical.byContradiction fun f => z.mp f u⟩

theorem enough (g : Sufficient p) (s : Bool) : Enough (sites p s) where
  canon := by
    rintro _ _ ⟨w,m,rfl,rfl⟩
    exact canonical _ m
  same := by
    rintro _ _ _ ⟨_,_,_,rfl⟩ ⟨_,_,_,rfl⟩
    rfl
  full := fun _ i h => full g i h

theorem budget (g : Sufficient p) (i : Inv P) (m : t%4≠0) :
    Below (paidAt (sites p s)) P (price (3^p*t)) s ↔ Early P p s t := by
  rw [Row314RelayPins.budget (enough g s) i ⟨t,m,rfl,rfl⟩]
  have z : 0<3^p := by positivity
  constructor
  · exact fun h w a b => h _ s ⟨w,a,rfl,rfl⟩ (Nat.mul_lt_mul_of_pos_left b z)
  rintro h _ _ ⟨w,a,rfl,rfl⟩ b
  exact h _ a (Nat.lt_of_mul_lt_mul_left b)

theorem nine : Sufficient 2 :=
  fun _ i h => Row314RelayRung.all_inputs i (Row314RelaySlope.four i h)

theorem at_level (g : Sufficient p) (s : Bool) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining (sites p s) ReachesOne :=
  Row314RelayPins.open_steps_iff (enough g s)

theorem open_steps_iff (s : Bool) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining (sites 2 s) ReachesOne :=
  at_level nine s

#print axioms canonical
#print axioms falling
#print axioms full
#print axioms enough
#print axioms budget
#print axioms nine
#print axioms at_level
#print axioms open_steps_iff
end CollatzConjecture.Row314RelaySingle
