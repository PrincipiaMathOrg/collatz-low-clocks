import Collatz.Community.Ledger.Row314FootData
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.Row314BoardTernaryFoot
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314FootRank (CompanionBook Foot)

/-- Original buyer forms for the seven board rows missing even the coarse Foot hull. -/
def buyers : List Form := [
  ⟨13794307858,28991029248⟩, ⟨4130631442,86973087744⟩,
  ⟨62112689938,260919263232⟩, ⟨670924304146,782757789696⟩,
  ⟨149085777682,782757789696⟩, ⟨1975520620306,2348273369088⟩,
  ⟨410005040914,2348273369088⟩]

private def apart (f g : Form) : Bool :=
  let d := Nat.gcd f.slope g.slope
  decide (f.constant % d ≠ g.constant % d)

private theorem apart_sound {f g : Form} (ok : apart f g = true) (j : ℕ)
    (hit : Nat.ModEq g.slope (value f j) g.constant) : False := by
  have base : Nat.ModEq (Nat.gcd f.slope g.slope) (value f j) f.constant := by
    have zero : Nat.ModEq (Nat.gcd f.slope g.slope) (f.slope*j) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    simpa only [value, Nat.add_zero] using zero.add_left f.constant
  exact (of_decide_eq_true ok) (base.symm.trans (hit.of_dvd (Nat.gcd_dvd_right _ _)))

private def common : Form := ⟨93970, 147456⟩

private def clear (g : Gate) : Bool :=
  apart common g.form || buyers.all (fun f => apart f g.form)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem all_books {gs : List Gate} (book : CompanionBook gs) : gs.all clear = true := by
  cases book <;> decide +kernel

/-- An exact modular exclusion from the original 787-book CompanionBook predicate. -/
theorem outside {f : Form} (mem : f ∈ buyers) (j : ℕ) : ¬ Foot (value f j) := by
  rintro ⟨gs,book,g,member,hit⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (all_books book) g member) with base | row
  · have data : buyers.all (fun f => decide
        (f.constant % 147456 = 93970 ∧ f.slope % 147456 = 0)) = true := by decide +kernel
    obtain ⟨r,s⟩ := of_decide_eq_true (List.all_eq_true.mp data f mem)
    have addr : value f j % 147456 = 93970 := by
      change (f.constant + f.slope*j) % 147456 = 93970
      simp [Nat.add_mod,Nat.mul_mod,r,s]
    have eqn : value f j = value common (value f j / 147456) := by
      change value f j = 93970+147456*(value f j / 147456)
      rw [←addr]
      exact (Nat.mod_add_div _ _).symm
    exact apart_sound base _ (eqn ▸ hit)
  · exact apart_sound (List.all_eq_true.mp row f mem) j hit

#print axioms outside
end CollatzConjecture.Row314BoardTernaryFoot
