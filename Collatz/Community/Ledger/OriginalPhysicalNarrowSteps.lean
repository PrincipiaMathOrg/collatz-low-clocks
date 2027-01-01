import Collatz.Community.Ledger.OriginalOwnerGateFloor
namespace CollatzConjecture.OriginalPhysicalNarrowSteps
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open OriginalOwnerGateFloor (desk)
def Peak (b x : ℕ) := 256*x≤729*b+62
instance (b x : ℕ) : Decidable (Peak b x) := by unfold Peak;infer_instance
def Narrow (b : ℕ) := ∃ j,0<shortcutStep^[j] (9*b-1) ∧ Peak b (shortcutStep^[j] (9*b-1))
def chart (i : Fin 16) : Form := ⟨82+576*i.val,9216⟩
def booked (i : Fin 16) (j : ℕ) : Bool :=
  let f:=chart i
  let q:=endpoint (upper f) j
  decide (2^j∣(upper f).slope ∧ ((4*f.constant-1≤q.constant ∧ 4*f.slope≤q.slope) ∨
    (Peak f.constant q.constant ∧ 256*q.slope≤729*f.slope)))
private theorem entries : ∀ i : Fin 16, booked i 8=true ∧ booked i 10=true := by decide_cbv

theorem arithmetic {b j : ℕ} (row : b%576=82) (clock : j=8 ∨ j=10)
    (drop : shortcutStep^[j] (9*b-1)<4*b-1) : Peak b (shortcutStep^[j] (9*b-1)) := by
  let i : Fin 16 := ⟨(b/576)%16,by omega⟩
  let t:=b/9216
  have base : b=value (chart i) t := by change b=82+576*((b/576)%16)+9216*(b/9216);omega
  have ok : booked i j=true := by rcases clock with rfl|rfl;exact (entries i).1;exact (entries i).2
  obtain ⟨prec,options⟩:=of_decide_eq_true ok
  have pos : 0<(chart i).constant :=by change 0<82+576*i.val;omega
  have stepped:=endpoint_value (upper (chart i)) j t prec
  rw [upper_value _ _ pos,←base] at stepped
  rw [stepped,base] at drop ⊢
  rcases options with big|small
  · have m:=Nat.mul_le_mul_right t big.2
    have c:=big.1
    unfold value at *
    rw [Nat.mul_add,←Nat.mul_assoc] at drop
    omega
  · have m:=Nat.mul_le_mul_right t small.2
    have c:=small.1
    unfold Peak value at *
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    omega

theorem desk_narrow {f : Form} {j : ℕ} (ok : desk f j=true) (u : ℕ)
    (clock : j=8 ∨ j=10) (row : value f u%576=82) : Narrow (value f u) := by
  obtain ⟨pos,prec,base,slope⟩:=of_decide_eq_true ok
  have a:=endpoint_value (upper f) j u prec
  rw [upper_value _ _ pos] at a
  have drop : shortcutStep^[j] (9*value f u-1)<4*value f u-1 := by
    rw [a]
    have m:=Nat.mul_le_mul_right u slope
    unfold value;rw [Nat.mul_add,←Nat.mul_assoc];omega
  refine ⟨j,?_,arithmetic row clock drop⟩
  have bp : 0<9*value f u-1 := by unfold value;omega
  obtain ⟨k,eq⟩:=exists_collatzIterate_eq_shortcutIterate j (9*value f u-1)
  rw [←eq];exact iterate_collatzStep_pos bp k

def owner : Form := ⟨2098,2304⟩
private theorem lower_sheet : endpoint owner 7=⟨443,486⟩ :=by decide_cbv
private theorem upper_sheet : endpoint (upper owner) 7=⟨3983,4374⟩ :=by decide_cbv
theorem companion (t : ℕ) (O : ℕ) (shape : O=2098+2304*t) :
    0<shortcutStep^[7] O ∧ shortcutStep^[7] O<2*O ∧
    0<shortcutStep^[7] (9*O-1) ∧ shortcutStep^[7] (9*O-1)<2*O := by
  have base : O=value owner t := shape
  have l:=endpoint_value owner 7 t (by decide)
  have r:=endpoint_value (upper owner) 7 t (by decide)
  rw [upper_value _ _ (by decide),←base,upper_sheet] at r
  rw [←base,lower_sheet] at l
  change shortcutStep^[7] O=443+486*t at l
  change shortcutStep^[7] (9*O-1)=3983+4374*t at r
  omega
#print axioms arithmetic
#print axioms desk_narrow
#print axioms companion
end CollatzConjecture.OriginalPhysicalNarrowSteps
