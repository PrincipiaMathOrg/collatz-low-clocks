import Collatz.Community.Ledger.OriginalPhysicalNarrowSteps
namespace CollatzConjecture.OriginalInverseOwnerClock
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open OriginalPhysicalNarrowSteps (chart)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open OriginalOwnerGateFloor (desk)

def Peak (b y : ℕ) := 1024*y≤2187*b+442
instance (b y : ℕ) : Decidable (Peak b y) := by unfold Peak;infer_instance
def Short (b : ℕ) := ∃ j,(j=8 ∨ j=10) ∧ shortcutStep^[j] (9*b-1)<4*b-1
def back (f : Form) := f.constant%3=2 ∧ f.slope%3=0
instance (f : Form) : Decidable (back f) := by unfold back;infer_instance
def near (f : Form) : Form :=
  if back f then ⟨(2*f.constant-1)/3,2*(f.slope/3)⟩ else f
theorem near_contact (f : Form) (t : ℕ) :
    ∃ k,shortcutStep^[k] (value (near f) t)=value f t := by
  by_cases h : back f
  · refine ⟨1,?_⟩
    rw [near,if_pos h]
    obtain ⟨c,s⟩:=h
    have cap : (2*f.constant-1)/3=2*(f.constant/3)+1 := by omega
    have div : f.slope=3*(f.slope/3) := by omega
    change shortcutStep ((2*f.constant-1)/3+2*(f.slope/3)*t)=f.constant+f.slope*t
    rw [cap]
    nth_rewrite 2 [div]
    simp only [Nat.mul_assoc]
    unfold shortcutStep
    have lower : f.constant=3*(f.constant/3)+2 := by omega
    simp only [Nat.even_iff]
    split <;> omega
  · exact ⟨0,by simp [near,h]⟩

def checked (i : Fin 16) (j : ℕ) : Bool :=
  let b:=chart i
  let f:=endpoint (upper b) j
  let g:=near f
  decide (2^j∣(upper b).slope ∧ (4*b.constant-1≤f.constant ∧ 4*b.slope≤f.slope ∨
    0<g.constant ∧ Peak b.constant g.constant ∧ 1024*g.slope≤2187*b.slope))
private theorem entries : ∀ i : Fin 16, checked i 8=true ∧ checked i 10=true := by decide_cbv

theorem arm {b : ℕ} (row : b%576=82) (hit : Short b) :
    ∃ y,0<y ∧ Peak b y ∧ ∃ j k,shortcutStep^[j] (9*b-1)=shortcutStep^[k] y := by
  obtain ⟨j,clock,drop⟩:=hit
  let i : Fin 16 := ⟨(b/576)%16,by omega⟩
  let t:=b/9216
  have base : b=value (chart i) t := by change b=82+576*((b/576)%16)+9216*(b/9216);omega
  have ok : checked i j=true := by rcases clock with rfl|rfl;exact (entries i).1;exact (entries i).2
  obtain ⟨prec,options⟩:=of_decide_eq_true ok
  have pos : 0<(chart i).constant :=by change 0<82+576*i.val;omega
  have e:=endpoint_value (upper (chart i)) j t prec
  rw [upper_value _ _ pos,←base] at e
  rcases options with large|small
  · rw [e,base] at drop
    have s:=Nat.mul_le_mul_right t large.2
    have c:=large.1
    unfold value at drop;rw [Nat.mul_add,←Nat.mul_assoc] at drop
    omega
  · let g:=near (endpoint (upper (chart i)) j)
    obtain ⟨cp,fit,s⟩:=small
    obtain ⟨k,match'⟩:=near_contact (endpoint (upper (chart i)) j) t
    refine ⟨value g t,?_,?_,j,k,e.trans match'.symm⟩
    · change 0<g.constant+g.slope*t
      change 0<g.constant at cp
      omega
    · have st:=Nat.mul_le_mul_right t s
      rw [base];unfold Peak value at *
      change 1024*g.constant≤2187*(chart i).constant+442 at fit
      change 1024*g.slope*t≤2187*(chart i).slope*t at st
      rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
      omega

theorem verified_desk {f : Form} {j : ℕ} (ok : desk f j=true) (u : ℕ) (clock : j=8∨j=10) :
    Short (value f u) := by
  obtain ⟨pos,prec,base,slope⟩:=of_decide_eq_true ok
  have a:=endpoint_value (upper f) j u prec
  rw [upper_value _ _ pos] at a
  refine ⟨j,clock,?_⟩
  rw [a]
  have m:=Nat.mul_le_mul_right u slope
  unfold value;rw [Nat.mul_add,←Nat.mul_assoc];omega
#print axioms near_contact
#print axioms arm

def best (i : Fin 16) (j : ℕ) := if i.val=13 then 8 else j
def cellTest (i : Fin 16) (j : ℕ) : Bool :=
  let b:=chart i
  let a:=endpoint (upper b) j
  let g:=near (endpoint (upper b) (best i j))
  decide (2^j∣(upper b).slope ∧ 2^(best i j)∣(upper b).slope ∧
    (4*b.constant-1≤a.constant ∧ 4*b.slope≤a.slope ∨
    0<g.constant ∧ (g.constant≤2*b.constant ∧ g.slope≤2*b.slope ∨
      i.val=14 ∧ 1024*g.constant=2187*b.constant+250 ∧ 1024*g.slope=2187*b.slope)))
private theorem cell_entries : ∀ i : Fin 16,cellTest i 8=true ∧ cellTest i 10=true := by decide_cbv

theorem dichotomy {b : ℕ} (row : b%576=82) (hit : Short b) :
    ∃ y,0<y ∧ (y≤2*b ∨ b%9216=8146 ∧ 1024*y=2187*b+250) ∧
      ∃ j k,shortcutStep^[j] (9*b-1)=shortcutStep^[k] y := by
  obtain ⟨j,clock,drop⟩:=hit
  let i : Fin 16 := ⟨(b/576)%16,by omega⟩
  let t:=b/9216
  have base : b=value (chart i) t := by change b=82+576*((b/576)%16)+9216*(b/9216);omega
  have ok : cellTest i j=true := by rcases clock with rfl|rfl;exact (cell_entries i).1;exact (cell_entries i).2
  obtain ⟨prec,better,options⟩:=of_decide_eq_true ok
  have pos : 0<(chart i).constant :=by change 0<82+576*i.val;omega
  have e:=endpoint_value (upper (chart i)) j t prec
  have ee:=endpoint_value (upper (chart i)) (best i j) t better
  rw [upper_value _ _ pos,←base] at e ee
  rcases options with large|small
  · rw [e,base] at drop
    have s:=Nat.mul_le_mul_right t large.2
    have c:=large.1
    unfold value at drop;rw [Nat.mul_add,←Nat.mul_assoc] at drop
    omega
  · let g:=near (endpoint (upper (chart i)) (best i j))
    obtain ⟨cp,kind⟩:=small
    obtain ⟨k,agree⟩:=near_contact (endpoint (upper (chart i)) (best i j)) t
    refine ⟨value g t,?_,?_,best i j,k,ee.trans agree.symm⟩
    · change 0<g.constant+g.slope*t
      change 0<g.constant at cp
      omega
    · rcases kind with small|hard
      · left
        have st:=Nat.mul_le_mul_right t small.2
        have c:=small.1
        change g.constant≤2*(chart i).constant at c
        change g.slope*t≤2*(chart i).slope*t at st
        rw [base];unfold value;rw [Nat.mul_add,←Nat.mul_assoc];omega
      · obtain ⟨idx,c,d⟩:=hard
        right
        refine ⟨?_,?_⟩
        · change (b/576)%16=14 at idx
          omega
        · change 1024*g.constant=2187*(chart i).constant+250 at c
          have st:=congrArg (·*t) d
          change 1024*g.slope*t=2187*(chart i).slope*t at st
          rw [base];unfold value
          rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc];omega
#print axioms dichotomy
end CollatzConjecture.OriginalInverseOwnerClock
