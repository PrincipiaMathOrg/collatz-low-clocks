import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.Row314UnitContacts

/-! One earlier ray-29 buyer reaches both raw ray-29 endpoints on a pure
ternary progression. All parameters, including zero, use the original tariff. -/
namespace CollatzConjecture.Row314Ray29PairedReturn

open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Inv)
open Row314Ray29Transfer (B)
open Row314PositiveFloor (Pool line)
open ThreeLowPairRank (Q)

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

def source (u : ℕ) := 8797195080652260244503056753591712606752461 + 3^91*u
def donor (u : ℕ) := 7492546015075267573748676035531874598458265 + 2^144*u

private def val (f : ℕ × ℕ) (u : ℕ) := f.1 + f.2*u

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


private def port (f : ℕ → ℕ) (s : ℕ) (high : Bool) : ℕ × ℕ :=
  if high then (9*B (f 0)-1, 9*2972033482752*s) else (B (f 0), 2972033482752*s)

private theorem source_port (high : Bool) (u : ℕ) :
    val (port source (3^91) high) u = (if high then 9*B (source u)-1 else B (source u)) := by
  cases high <;> simp [val, port, source, B, Nat.mul_add, ← Nat.mul_assoc] <;> omega

private theorem donor_port (high : Bool) (u : ℕ) :
    val (port donor (2^144) high) u = (if high then 9*B (donor u)-1 else B (donor u)) := by
  cases high <;> simp [val, port, donor, B, Nat.mul_add, ← Nat.mul_assoc] <;> omega

private theorem arm (high : Bool) (u : ℕ) :
    shortcutStep^[144] (val (port donor (2^144) high) u) = val (port source (3^91) high) u := by
  apply affine (j := 0)
  all_goals cases high <;> decide +kernel

/-- Both raw endpoints arrive at clock 144 in the same orientation. -/
theorem contacts (u : ℕ) :
    shortcutStep^[144] (B (donor u)) = B (source u) ∧
    shortcutStep^[144] (9*B (donor u)-1) = 9*B (source u)-1 := by
  constructor
  · simpa only [source_port, donor_port, Bool.false_eq_true, ite_false] using arm false u
  · simpa only [source_port, donor_port, ite_true] using arm true u

theorem earlier (u : ℕ) : donor u < source u := by
  simp [donor, source]
  omega

/-- The exact slope is a strict bound on the physical prices even at cofactor zero. -/
theorem price_ratio (u : ℕ) : 3^91*old (B (donor u)) < 2^144*old (B (source u)) := by
  rw [Row314UnitContacts.price29, Row314UnitContacts.price29]
  rw [Nat.mul_left_comm (3^91) L, Nat.mul_left_comm (2^144) L]
  apply Nat.mul_lt_mul_of_pos_left _ (by decide +kernel : 0 < L)
  simp [B, donor, source, Nat.mul_add, ← Nat.mul_assoc]
  omega

theorem strict_price (u : ℕ) : old (B (donor u)) < old (B (source u)) := by
  rw [Row314UnitContacts.price29, Row314UnitContacts.price29]
  apply Nat.mul_lt_mul_of_pos_left _ (by decide +kernel : 0 < L)
  apply Nat.add_lt_add_left
  exact Nat.mul_lt_mul_of_pos_left (earlier u) (by decide)

/-- An arbitrary original wallet can pay this comparison if it affords the donor. -/
theorem purchase {P : ℕ → Prop} (inv : Inv P) (u R : ℕ)
    (pool : Pool P R) (price : old (B (donor u)) < R) : Q P (B (source u)) := by
  have paid := pool (B (donor u)) (by unfold B; omega) (by unfold B; omega) price
  obtain ⟨lo, hi⟩ := contacts u
  have l := line inv 144 (B (donor u))
  have r := line inv 144 (9*B (donor u)-1)
  rw [lo] at l
  rw [hi] at r
  exact l.symm.trans (paid.trans r)

theorem at_buyer {P : ℕ → Prop} (inv : Inv P) (u : ℕ)
    (below : Row314CommonRank.Below old P (B (source u))) : Q P (B (source u)) := by
  apply purchase inv u (old (B (source u))) _ (strict_price u)
  intro d pos unit cost
  exact below d pos (by omega) cost

def outer (u : ℕ) := 779856323737410478108143146088992763228237 + 3^91*u
def inner (u : ℕ) := 664201411606840313741767845853725203394468 + 2^144*u

private theorem middle (u : ℕ) : source (inner u) = donor (outer u) := by
  simp [source, donor, inner, outer, Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- Iterating once gives a single earlier donor on a whole progression modulo 3^182. -/
theorem twice (u : ℕ) :
    shortcutStep^[288] (B (donor (inner u))) = B (source (outer u)) ∧
    shortcutStep^[288] (9*B (donor (inner u))-1) = 9*B (source (outer u))-1 ∧
    old (B (donor (inner u))) < old (B (source (outer u))) := by
  have lo := (contacts (inner u)).1
  have hi := (contacts (inner u)).2
  have lt := strict_price (inner u)
  rw [middle] at lo hi lt
  constructor
  · rw [show 288 = 144+144 by decide, Function.iterate_add_apply, lo, (contacts (outer u)).1]
  constructor
  · rw [show 288 = 144+144 by decide, Function.iterate_add_apply, hi, (contacts (outer u)).2]
  · exact lt_trans lt (strict_price (outer u))

end CollatzConjecture.Row314Ray29PairedReturn
