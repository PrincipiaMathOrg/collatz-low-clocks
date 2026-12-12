import Collatz.Community.Ledger.Carry39551Machine
import Collatz.Community.Ledger.Carry39551Tickets
import Collatz.Community.Ledger.Row314ShieldFloor
namespace CollatzConjecture.Carry39551Joint
open Carry39551Chart Carry39551Tickets Carry39551Machine
open Row314ShieldFloor (Explicit' Kept' joint)
open Row314CommonRank (Paid)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
set_option maxRecDepth 30000
set_option maxHeartbeats 4400000

theorem kept (v : ℕ) : Kept' (C v) := by
  obtain ⟨ft,donor,edge⟩:=witnesses v
  refine ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (.inr (.inl ft)),?_⟩
  intro promoted
  exact promoted.2.2.2.2 (.inl ⟨B v,.inl (.inl donor),edge⟩)

private theorem exclusions {v : ℕ} (phase : v%4096=847) :
    (7+8*v)%32768≠20871 ∧ ¬Row314CompSixCuts.Six (7+8*v) ∧
      ¬Row314TwoFamilyIndependentFootprints.Checked (7+8*v) := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> omega
  intro hit
  rcases hit with cheap|splice|inside|⟨w,h,o⟩
  · have c := cheap_even cheap
    omega
  · have c := splice_even splice
    omega
  · have c := interior_even inside
    omega
  have id : w=v := by omega
  subst w
  rcases o with d|remote
  · rcases d with old|more
    · cases old <;> omega
    · cases more <;> omega
  · cases remote <;> omega

theorem explicit (v : ℕ) : Explicit' (index v) := by
  obtain ⟨eq,id,phase⟩:=chart v
  have guards:=exclusions phase
  refine ⟨.inr ⟨by omega,?_⟩,by rw [id];exact guards⟩
  change Kept' (Row314CommonRank.parent (index v))
  rw [eq];exact kept v

theorem repair {v n : ℕ} (go : Repaired v n) (L : ℕ) :
    Explicit' (index v) ∧ Paid (joint L) (index v) :=
  ⟨explicit v,Carry39551Machine.paid go _⟩

theorem family {k a : ℕ} (ok : good k a=true) (z L : ℕ) :
    let v:=a+2^k*z
    v%128≠63 ∧ Explicit' (index v) ∧ Paid (joint L) (index v) :=
  ⟨(Carry39551Chart.first ok z).1,explicit _,(Carry39551Chart.first ok z).2.2 _⟩

theorem initial (z L : ℕ) :
    let v:=1298+16384*z
    v%128≠63 ∧ Explicit' (index v) ∧ Paid (joint L) (index v) :=
  family (k:=14) (a:=1298) (by decide +kernel) z L

#print axioms explicit
#print axioms repair
#print axioms family
#print axioms initial
end CollatzConjecture.Carry39551Joint
