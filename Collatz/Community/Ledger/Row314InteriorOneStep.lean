import Collatz.Community.Ledger.Row314ShieldFloorCuts

namespace CollatzConjecture.Row314InteriorOneStep
open ThreeHeightSixGateCertificates (Form value Avoids)
open Row314FootInterior (Receipt)
open Row314ConditionalInterior (Registered Transition)
open private avoids_at mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 14000000
set_option maxRecDepth 36000

private def settled (f : Form) (r : Receipt) : Prop :=
  Avoids r.gate.form.constant r.gate.form.slope 576 82 ∨
  (f.constant%147456=51346 ∧ f.slope%147456=0 ∧
    r.gate.form.constant%82944=28882 ∧ r.gate.form.slope%82944=0 ∧
    16*r.gate.form.constant+2=9*f.constant ∧ 16*r.gate.form.slope=9*f.slope)

private instance (f : Form) (r : Receipt) : Decidable (settled f r) := by unfold settled; infer_instance

private theorem book_checked {f rs} (tag : Registered f rs) :
    rs.all (fun r => decide (settled f r))=true := by
  cases tag <;> decide +kernel

/-- All even-height transitions have the same affine law. The source and
arrival congruences distinguish the two ends of a transition. -/
theorem shape {b c : ℕ} (step : Transition b c) :
    b%147456=51346 ∧ c%82944=28882 ∧ 16*c+2=9*b := by
  obtain ⟨even,f,rs,registered,r,member,t,rfl,rfl⟩ := step
  have check : settled f r := of_decide_eq_true (List.all_eq_true.mp (book_checked registered) _ member)
  rcases check with outside | ⟨a,d,u,v,e,g⟩
  · exact (avoids_at outside t even).elim
  refine ⟨mod_val f t _ _ a d,mod_val r.gate.form t _ _ u v,?_⟩
  calc
    16*value r.gate.form t+2 = (16*r.gate.form.constant+2)+(16*r.gate.form.slope)*t := by unfold value; ring
    _ = 9*value f t := by rw [e,g]; unfold value; ring

theorem single_target {b c d : ℕ} (left : Transition b c) (right : Transition b d) : c=d := by
  have a := (shape left).2.2
  have b := (shape right).2.2
  omega

theorem strictly_smaller {b c : ℕ} (step : Transition b c) : c<b := by
  have eq := (shape step).2.2
  omega

theorem no_second_step {b c d : ℕ} (left : Transition b c) (right : Transition c d) : False := by
  have a := (shape left).2.1
  have b := (shape right).1
  have atTarget := congrArg (fun n : ℕ => n%128) a
  have atSource := congrArg (fun n : ℕ => n%128) b
  rw [Nat.mod_mod_of_dvd _ (by decide : 128∣82944)] at atTarget
  rw [Nat.mod_mod_of_dvd _ (by decide : 128∣147456)] at atSource
  omega

def Seed (R : ℕ → Prop) (c : ℕ) : Prop := Row314RebookedFootprints.Shield c ∧
  (Row314RepriceLower.DirectImages c ∨ ∃ b, R b ∧ Row314CarrySix.Edge b c)

/-- Shield membership has a seed witness or exactly one transition from such
 a witness. In particular its formal inductive closure needs no longer chains. -/
theorem shield_seed_or_step {R : ℕ → Prop} {c : ℕ} :
    Row314CarrySixShield.Shield R c ↔ Seed R c ∨ ∃ b, Seed R b ∧ Transition b c := by
  constructor
  · intro covered
    induction covered with
    | seed old witness => exact .inl ⟨old,witness⟩
    | next _ edge ih =>
      rcases ih with a|⟨w,_,before⟩
      · exact .inr ⟨_,a,edge⟩
      · exact (no_second_step before edge).elim
  · rintro (⟨old,seed⟩|⟨b,⟨old,seed⟩,step⟩)
    · exact .seed old seed
    · exact .next (.seed old seed) step

theorem shield_seed_or_predecessor {R : ℕ → Prop} {c : ℕ} :
    Row314CarrySixShield.Shield R c ↔
      Seed R c ∨ (Seed R ((16*c+2)/9) ∧ Transition ((16*c+2)/9) c) := by
  rw [shield_seed_or_step]
  constructor
  · rintro (seed|⟨b,seed,edge⟩)
    · exact .inl seed
    have eq := (shape edge).2.2
    have bEq : (16*c+2)/9=b := by rw [eq,Nat.mul_div_cancel_left _ (by decide : 0<9)]
    exact .inr (by rw [bEq]; exact ⟨seed,edge⟩)
  · rintro (seed|⟨seed,edge⟩)
    · exact .inl seed
    · exact .inr ⟨_,seed,edge⟩

theorem rebooked_seed_or_step {c : ℕ} :
    Row314RebookedFootprints.Shield c ↔ Row314RebookedFootprints.Seed c ∨
      ∃ b, Row314RebookedFootprints.Seed b ∧ Transition b c := by
  constructor
  · intro hit
    induction hit with
    | seed seed => exact .inl seed
    | next _ edge ih =>
      rcases ih with seed|⟨b,_,first⟩
      · exact .inr ⟨_,seed,edge⟩
      · exact (no_second_step first edge).elim
  · rintro (seed|⟨b,seed,edge⟩)
    · exact .seed seed
    · exact .next (.seed seed) edge

#print axioms shape
#print axioms single_target
#print axioms strictly_smaller
#print axioms no_second_step
#print axioms shield_seed_or_step
#print axioms shield_seed_or_predecessor
#print axioms rebooked_seed_or_step
end CollatzConjecture.Row314InteriorOneStep
