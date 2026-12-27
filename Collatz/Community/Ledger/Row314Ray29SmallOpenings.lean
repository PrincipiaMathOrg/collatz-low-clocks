import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.Row314UnitContacts

/-! The two choices of the lower crest have literal same-donor upper purchases
on two small-opening cylinders. True is the plus branch, false the minus branch. -/
namespace CollatzConjecture.Row314Ray29SmallOpenings

open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Inv)
open Row314Ray29Transfer (B)
open Row314PositiveFloor (Pool line)
open ThreeLowPairRank (Q)

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

private def cofactorForm (plus : Bool) : ℕ × ℕ :=
  if plus then (267902583, 2^28) else (14642497969, 2^34)

private def mform (plus : Bool) : ℕ × ℕ :=
  let f := cofactorForm plus
  (19506205273950623233257643900550 + 3^67*f.1, 3^67*f.2)

private def dform (plus : Bool) : ℕ × ℕ :=
  let f := cofactorForm plus
  if plus then (17778031912109478327789325094414 + (2^49*3^36)*f.1, (2^49*3^36)*f.2)
  else (17069793384437168111296729823886 + 2^106*f.1, 2^106*f.2)

private def val (f : ℕ × ℕ) (u : ℕ) := f.1 + f.2*u
def source (plus : Bool) (u : ℕ) := val (mform plus) u
def donor (plus : Bool) (u : ℕ) := val (dform plus) u
def sourceClock (plus : Bool) : ℕ := if plus then 52 else 58
def donorClock (plus : Bool) : ℕ := if plus then 101 else 164

private def raw (f : ℕ × ℕ) (upper : Bool) : ℕ × ℕ :=
  if upper then (9*B f.1-1, (9*2972033482752)*f.2) else (B f.1, 2972033482752*f.2)

private theorem raw_val (f : ℕ × ℕ) (upper : Bool) (u : ℕ) :
    val (raw f upper) u = (if upper then 9*B (val f u)-1 else B (val f u)) := by
  cases upper <;> simp [val, raw, B, Nat.mul_add, ← Nat.mul_assoc] <;> omega

private def run : ℕ → ℕ → ℕ
  | 0,n => n
  | h+1,n => run h (if n % 2 = 0 then n/2 else (3*n+1)/2)

private theorem run_eq (h n : ℕ) : run h n = shortcutStep^[h] n := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [run, ih, Function.iterate_succ_apply]
    simp only [shortcutStep, Nat.even_iff]

private theorem affine {i j : ℕ} {f g : ℕ × ℕ} (u : ℕ)
    (fdiv : 2^i ∣ f.2) (gdiv : 2^j ∣ g.2)
    (base : run i f.1 = run j g.1)
    (next : run i (f.1+f.2) = run j (g.1+g.2)) :
    shortcutStep^[i] (val f u) = shortcutStep^[j] (val g u) := by
  obtain ⟨a, fa⟩ := fdiv
  obtain ⟨b, gb⟩ := gdiv
  simp only [run_eq, fa, gb, shortcutIterate_add_pow] at base next
  rw [base] at next
  have slope := Nat.add_left_cancel next
  simp only [val, fa, gb, Nat.mul_assoc, shortcutIterate_add_pow]
  rw [base, ← Nat.mul_assoc, ← Nat.mul_assoc, slope]

private theorem arm (plus upper : Bool) (u : ℕ) :
    shortcutStep^[sourceClock plus] (val (raw (mform plus) upper) u) =
      shortcutStep^[donorClock plus] (val (raw (dform plus) upper) u) := by
  apply affine
  all_goals cases plus <;> cases upper <;> decide +kernel

theorem contacts (plus : Bool) (u : ℕ) :
    (shortcutStep^[sourceClock plus] (B (source plus u)) =
      shortcutStep^[donorClock plus] (B (donor plus u))) ∧
    (shortcutStep^[sourceClock plus] (9*B (source plus u)-1) =
      shortcutStep^[donorClock plus] (9*B (donor plus u)-1)) := by
  constructor
  · simpa only [raw_val, Bool.false_eq_true, ite_false, source, donor] using arm plus false u
  · simpa only [raw_val, ite_true, source, donor] using arm plus true u

theorem strict_price (plus : Bool) (u : ℕ) :
    old (B (donor plus u)) < old (B (source plus u)) := by
  rw [Row314UnitContacts.price29, Row314UnitContacts.price29]
  apply Nat.mul_lt_mul_of_pos_left _ (by decide +kernel : 0 < L)
  apply Nat.add_lt_add_left
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  cases plus <;> simp [source, donor, val, mform, dform, cofactorForm] <;> omega

/-- The Pool can belong to a different buyer, at any sufficient original budget. -/
theorem purchase {P : ℕ → Prop} (inv : Inv P) (plus : Bool) (u R : ℕ)
    (pool : Pool P R) (price : old (B (donor plus u)) < R) : Q P (B (source plus u)) := by
  have paid := pool (B (donor plus u)) (by unfold B; omega) (by unfold B; omega) price
  obtain ⟨lo, hi⟩ := contacts plus u
  have l := line inv (sourceClock plus) (B (source plus u))
  have r := line inv (sourceClock plus) (9*B (source plus u)-1)
  rw [lo] at l
  rw [hi] at r
  exact l.trans ((line inv _ _).symm.trans (paid.trans ((line inv _ _).trans r.symm)))

/-- The literal original Below at the buyer suffices for either branch. -/
theorem at_buyer {P : ℕ → Prop} (inv : Inv P) (plus : Bool) (u : ℕ)
    (below : Row314CommonRank.Below old P (B (source plus u))) : Q P (B (source plus u)) := by
  apply purchase inv plus u (old (B (source plus u))) _ (strict_price plus u)
  intro d pos unit cost
  exact below d pos (by omega) cost

end CollatzConjecture.Row314Ray29SmallOpenings
