import Collatz.Community.Ledger.OriginalOwnerGateFloor
namespace CollatzConjecture.OriginalHalfGateFloor
open ThreeHeightSixGateCertificates (Form value endpoint upper Avoids)
open private endpoint_value upper_value avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open OriginalOwnerGateFloor (slope)
def level (i : ℕ) : ℕ := if i=1958 then 14 else if i=3993 then 107 else 128
theorem room {i : ℕ} (ne : i≠1958) : 64<level i := by unfold level;split_ifs <;> omega
def Tiny (b : ℕ) := 0<shortcutStep^[11] (9*b-1) ∧ shortcutStep^[11] (9*b-1)≤2*b
def eleven (f : Form) : Bool :=
  decide (0<f.constant ∧ 2^11∣(upper f).slope ∧ (endpoint (upper f) 11).constant≤2*f.constant ∧
    (endpoint (upper f) 11).slope≤2*f.slope)
def primitive (n : ℕ) (owner f : Form) :=
  slope n owner 64 f || decide (Avoids f.constant f.slope 9216 8146) || eleven f

theorem primitive_sound {n : ℕ} {owner f : Form} (ok : primitive n owner f=true) (u : ℕ)
    (row : value f u%9216=8146) (non : ¬Tiny (value f u)) : n*value owner u≤64*value f u := by
  unfold primitive at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with ((fit|apart)|small)
  · exact OriginalOwnerGateFloor.slope_sound fit u
  · exact ((avoids_at (of_decide_eq_true apart) u) row).elim
  obtain ⟨pos,prec,c,s⟩:=of_decide_eq_true small
  have step:=endpoint_value (upper f) 11 u prec
  rw [upper_value _ _ pos] at step
  apply (non ?_).elim
  constructor
  · have p : 0<9*value f u-1 := by unfold value;omega
    obtain ⟨k,eq⟩:=exists_collatzIterate_eq_shortcutIterate 11 (9*value f u-1)
    rw [←eq];exact iterate_collatzStep_pos p k
  · rw [step]
    have lim:=Nat.mul_le_mul_right u s
    unfold value;rw [Nat.mul_add,←Nat.mul_assoc];omega
#print axioms primitive_sound
end CollatzConjecture.OriginalHalfGateFloor
