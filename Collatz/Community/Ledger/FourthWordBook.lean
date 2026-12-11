import Collatz.Community.Ledger.FourthWordRows1
import Collatz.Community.Ledger.FourthWordRows2
import Collatz.Community.Ledger.FourthWordRows3
import Collatz.Community.Ledger.FourthWordRows4
namespace CollatzConjecture.FourthWordBook
open FourthMixedWordCheck
open DeepTypedWords (cheap)
open EightGateMixedRow (source)
open TriplingAffineRoute (Form value)
open private small fits sound from Collatz.Community.Ledger.DeepTypedWords
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000

def rows := FourthWordRows1.rows ++ FourthWordRows2.rows ++ FourthWordRows3.rows ++ FourthWordRows4.rows
theorem checked : rows.all (fun v=>check v 5462)=true := by
  simp only [rows,List.all_append,FourthWordRows1.checked,FourthWordRows2.checked,FourthWordRows3.checked,FourthWordRows4.checked,Bool.true_and]

private theorem find (q : ℕ) : ∃ v∈rows,q=v.first+v.step*(q/v.step) := by
  have finite : (List.range 243).all (fun r=>rows.any (fun v=>decide (v.step∣243 ∧ r%v.step=v.first)))=true := by decide +kernel
  have mem : q%243∈List.range 243 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  obtain ⟨v,hm,h⟩:=List.any_eq_true.mp (List.all_eq_true.mp finite _ mem)
  obtain ⟨dvd,phase⟩:=of_decide_eq_true h
  have e:=Nat.mod_add_div q v.step
  rw [Nat.mod_mod_of_dvd q dvd] at phase
  rw [phase] at e
  exact ⟨v,hm,e.symm⟩

def gain (q : ℕ) := if q=0 then 5458 else 5462

private theorem weaken {d n m : ℕ} (a : cheap d 5462 n) (l : m≤5462) : cheap d m n := by
  obtain ⟨x,y,r,fee⟩:=a
  exact ⟨x,y,r,(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)).trans_lt fee⟩

theorem cover {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (q : ℕ)
    (pay : ∀ n,cheap (source q) (gain q) n → (P n ↔ P (9*n-1))) :
    P (source q) ↔ P (9*source q-1) := by
  apply EightGateMixedRow.cover inv q
  intro f mem
  have either : ∀ f∈EightGateMixedRow.gates, f∈small ∨ f=(50878,589824) := by decide +kernel
  rcases either f mem with light|rfl
  · by_cases zero : q=0
    · subst q
      have ok : ∀ g∈small,fits 298 3456 5458 g=true := by decide +kernel
      exact pay _ (sound (ok f light) 0)
    · let shift (g : Form) : Form := (g.1+g.2,g.2)
      have ok : ∀ g∈small,fits 3754 3456 5462 (shift g)=true := by decide +kernel
      obtain ⟨t,eq⟩:=Nat.exists_eq_succ_of_ne_zero zero
      subst q
      have ff : value (shift f) t=value f (t+1) := by unfold value shift;dsimp;ring
      have ss : 3754+3456*t=source (t+1) := by unfold source;omega
      have v:=sound (ok f light) t
      rw [ff,ss] at v
      exact pay _ (by simpa [gain] using v)
  · obtain ⟨v,mem,eq⟩:=find q
    have lift:=cell inv v 5462 (q/v.step) (List.all_eq_true.mp checked v mem)
    rw [←eq] at lift
    exact lift (fun n h=>pay n (weaken h (by unfold gain;split <;> decide)))

#print axioms cover
end CollatzConjecture.FourthWordBook
