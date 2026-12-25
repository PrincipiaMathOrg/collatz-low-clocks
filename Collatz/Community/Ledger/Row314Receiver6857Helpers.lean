import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest
import Mathlib.Data.Nat.ModEq
namespace CollatzConjecture.Row314Receiver6857Helpers
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314Receiver6857PrimitiveTest (helper1 helper2 helper3)
open Row314FootRank (CompanionBook Foot)
def helpers : List Form := [helper1,helper2,helper3]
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


def helper7 : Form := ⟨1773438249106,8349416423424⟩
def clear (g : Gate) : Bool := (helper7 :: helpers).all (fun f => apart f g.form)
set_option maxRecDepth 120000
set_option maxHeartbeats 240000000
theorem all_books {gs : List Gate} (book : CompanionBook gs) : gs.all clear = true := by
  cases book <;> decide +kernel

theorem outside_all {f : Form} (mem : f ∈ helper7 :: helpers) (j : ℕ) : ¬ Foot (value f j) := by
  rintro ⟨gs,book,g,member,hit⟩
  have pass := List.all_eq_true.mp (all_books book) _ member
  exact apart_sound (List.all_eq_true.mp pass _ mem) j hit
theorem outside {f : Form} (mem : f∈helpers) (j : ℕ) : ¬Foot (value f j) :=
  outside_all (List.mem_cons_of_mem _ mem) j

theorem outside7 (j : ℕ) : ¬Foot (value helper7 j) :=
  outside_all List.mem_cons_self j

#print axioms outside7
#print axioms outside
end CollatzConjecture.Row314Receiver6857Helpers
