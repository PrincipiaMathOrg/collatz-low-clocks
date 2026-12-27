import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
namespace CollatzConjecture.OriginalOwnerGateFloor
open ThreeHeightSixGateCertificates (Form value endpoint upper Avoids)
open private endpoint_value upper_value avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

def Dips (c : ℕ) := ∃ j,0<shortcutStep^[j] (9*c-1) ∧ shortcutStep^[j] (9*c-1)<4*c-1

def desk (f : Form) (j : ℕ) : Bool := decide
  (0<f.constant ∧ 2^j∣(upper f).slope ∧
   (endpoint (upper f) j).constant<4*f.constant-1 ∧ (endpoint (upper f) j).slope≤4*f.slope)

def slope (l : ℕ) (f : Form) (r : ℕ) (g : Form) : Bool :=
  decide (l*f.constant≤r*g.constant ∧ l*f.slope≤r*g.slope)

theorem slope_sound {l r : ℕ} {f g : Form} (ok : slope l f r g=true) (u : ℕ) :
    l*value f u≤r*value g u := by
  obtain ⟨base,step⟩:=of_decide_eq_true ok
  have more:=Nat.mul_le_mul_right u step
  unfold value
  nlinarith only [base,more]

theorem desk_sound {f : Form} {j : ℕ} (hit : desk f j=true) (u : ℕ) : Dips (value f u) := by
  obtain ⟨pos,exactly,base,step⟩:=of_decide_eq_true hit
  have at':=endpoint_value (upper f) j u exactly
  rw [upper_value f u pos] at at'
  refine ⟨j,?_,?_⟩
  · have p : 0<9*value f u-1 := by unfold value;omega
    obtain ⟨k,eq⟩:=exists_collatzIterate_eq_shortcutIterate j (9*value f u-1)
    rw [←eq];exact iterate_collatzStep_pos p k
  · rw [at']
    have more:=Nat.mul_le_mul_right u step
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega

def primitive (n : ℕ) (owner f : Form) :=
  slope n owner 64 f || decide (Avoids f.constant f.slope 576 82) || desk f 8 || desk f 10

theorem primitive_sound {n : ℕ} {owner f : Form} (ok : primitive n owner f=true) (u : ℕ)
    (row : value f u%576=82) (non : ¬Dips (value f u)) : n*value owner u≤64*value f u := by
  unfold primitive at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with (((fit|apart)|a)|b)
  · exact slope_sound fit u
  · exact ((avoids_at (of_decide_eq_true apart) u) row).elim
  · exact (non (desk_sound a u)).elim
  · exact (non (desk_sound b u)).elim
#print axioms primitive_sound
end CollatzConjecture.OriginalOwnerGateFloor
