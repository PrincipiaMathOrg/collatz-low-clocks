import Collatz.Community.Ledger.Original54Crossed
import Collatz.Community.Ledger.Row314MiddleFootprints

namespace CollatzConjecture.Row314Original54FloorScreen
open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314FootInterior (Receipt)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor Image parent)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxHeartbeats 32000000
set_option maxRecDepth 30000

private def modulus (i : Fin 36) : ℕ := if i=15 then 4194304 else 8388608
private def screened : List (ℕ × ℕ) := [(8388608,4938290), (8388608,6236466), (4194304,1988914), (8388608,6957362), (8388608,534834), (8388608,2868018), (8388608,4076850), (8388608,3225394), (8388608,1900082), (8388608,2743602), (8388608,4542002), (8388608,7371058), (8388608,6151218), (8388608,3097906), (8388608,1486130), (8388608,3838770), (8388608,478514), (8388608,5122354), (8388608,1240882), (8388608,7158066), (8388608,7163186), (8388608,6081330), (8388608,151602), (65536,64562)]

private def clear (f : Form) : Bool :=
  screened.all fun p => decide (Avoids f.constant f.slope p.1 p.2)

private theorem avoid_of_clear {f : Form} {m r : ℕ} (cert : clear f=true)
    (mem : (m,r)∈screened) : Avoids f.constant f.slope m r :=
  of_decide_eq_true (List.all_eq_true.mp cert (m,r) mem)

private theorem no_value {f : Form} {m r : ℕ}
    (cert : clear f=true) (mem : (m,r)∈screened) (t : ℕ) : value f t%m≠r :=
  avoids_at (avoid_of_clear cert mem) t

private theorem called_clear {f gs} (book : Row314FootCallerCheap.Paired f gs) :
    gs.all (fun g => clear g.form)=true := by
  cases book <;> decide +kernel

private theorem not_called {n m r : ℕ} (mem : (m,r)∈screened) (phase : n%m=r) :
    ¬Row314FootCallerCheap.Called n := by
  rintro ⟨f,gs,book,g,member,t,_,rfl⟩
  exact (no_value (List.all_eq_true.mp (called_clear book) _ member) mem t) phase

private theorem interior_clear {rs} (book : Row314JointInterior.PathData rs) :
    rs.all (fun r : Receipt => clear r.gate.form)=true := by
  cases book <;> decide +kernel

private theorem not_interior {n m r : ℕ} (mem : (m,r)∈screened) (phase : n%m=r) :
    ¬Row314JointInterior.Donors n := by
  rintro ⟨rs,book,receipt,member,hit⟩
  have avoid := avoid_of_clear (List.all_eq_true.mp (interior_clear book) _ member) mem
  let d := Nat.gcd receipt.gate.form.slope m
  have lhs : n%d=r%d := by rw [←phase,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  have rhs : n%d=receipt.gate.form.constant%d := by
    have same := congrArg (fun x : ℕ => x%d) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..),Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)] at same
    exact same
  exact avoid (rhs.symm.trans lhs)

private def virtual (a d : ℕ) (g : Gate) : Form :=
  ⟨g.form.constant+g.form.slope*a,g.form.slope*d⟩

private theorem virtual_clear {gs a d} (book : Row314VirtualLocalRays.Used gs a d) :
    gs.all (fun g => clear (virtual a d g))=true := by
  cases book <;> decide +kernel

private theorem not_virtual {n m r : ℕ} (mem : (m,r)∈screened) (phase : n%m=r) :
    ¬Row314VirtualLocalRays.Donors n := by
  rintro ⟨gs,a,d,book,g,member,t,rfl⟩
  have addr : value g.form (a+d*t)=value (virtual a d g) t := by
    change g.form.constant+g.form.slope*(a+d*t)=
      g.form.constant+g.form.slope*a+g.form.slope*d*t
    ring
  rw [addr] at phase
  exact (no_value (List.all_eq_true.mp (virtual_clear book) _ member) mem t) phase

private theorem not_direct {n m r : ℕ} (mem : (m,r)∈screened) (phase : n%m=r) :
    ¬Row314DirectSupport.Donors n := by
  intro hit
  cases hit with
  | gate0 t => exact (no_value (f:=⟨31129325362,19327352832⟩) (by decide +kernel) mem t) phase
  | gate1 t => exact (no_value (f:=⟨102956847922,57982058496⟩) (by decide +kernel) mem t) phase
  | gate2 t => exact (no_value (f:=⟨64302142258,57982058496⟩) (by decide +kernel) mem t) phase
  | gate3 t => exact (no_value (f:=⟨132185465650,77309411328⟩) (by decide +kernel) mem t) phase
  | gate4 t => exact (no_value (f:=⟨810292663090,463856467968⟩) (by decide +kernel) mem t) phase
  | gate5 t => exact (no_value (f:=⟨14296163122,9663676416⟩) (by decide +kernel) mem t) phase
  | gate6 t => exact (no_value (f:=⟨655673840434,463856467968⟩) (by decide +kernel) mem t) phase
  | gate7 t => exact (no_value (f:=⟨83629495090,57982058496⟩) (by decide +kernel) mem t) phase
  | gate8 t => exact (no_value (f:=⟨501055017778,463856467968⟩) (by decide +kernel) mem t) phase
  | gate9 t => exact (no_value (f:=⟨678889313074,463856467968⟩) (by decide +kernel) mem t) phase
  | gate10 t => exact (no_value (f:=⟨833508135730,463856467968⟩) (by decide +kernel) mem t) phase
  | gate11 t => exact (no_value (f:=⟨524270490418,463856467968⟩) (by decide +kernel) mem t) phase
  | gate12 t => exact (no_value (f:=⟨136054711090,77309411328⟩) (by decide +kernel) mem t) phase

private theorem not_low {n m r : ℕ} (mem : (m,r)∈screened) (phase : n%m=r) : ¬LowDonors n := by
  rintro (called|interior|direct|virtual)
  · exact not_called mem phase called
  · exact not_interior mem phase interior
  · exact not_direct mem phase direct
  · exact not_virtual mem phase virtual

/-- Every potential old Image predecessor is outside all actual LowDonors. -/
theorem image_empty (n : ℕ) : ¬Image LowDonors n := by
  rintro ⟨t,_,source⟩
  have phase : parent (4775+8192*t)%65536=64562 := by
    change (82+288*(4775+8192*t))%65536=64562
    omega
  exact not_low (by decide +kernel : (65536,64562)∈screened) phase source

private theorem cell_residues : ∀ i : Fin 36, 13 ≤ i.val →
    (modulus i,(Original54Crossed.cell i).b%(modulus i))∈screened ∧
    (Original54Crossed.cell i).bs%(modulus i)=0 := by decide +kernel

private theorem buyer_residue {i : Fin 36} (h : 13 ≤ i.val) (q : ℕ) :
    Original54Crossed.B i q%(modulus i)=(Original54Crossed.cell i).b%(modulus i) := by
  unfold Original54Crossed.B
  rw [Nat.add_mod,Nat.mul_mod,(cell_residues i h).2,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]

theorem no_low (i : Fin 36) (h : 13 ≤ i.val) (q : ℕ) :
    ¬LowDonors (Original54Crossed.B i q) :=
  not_low (cell_residues i h).1 (buyer_residue h q)

/-- The complete companion-five cells where both legacy branches are excluded. -/
def offCells : List (Fin 36) := [13,14,15,16,17,19,21,22,23,24,25,26,27,29,30,32,33,35]

private theorem legacy_residue : ∀ i : Fin 36, i∈offCells → 13 ≤ i.val ∧
    Avoids 36658 82944 (modulus i) ((Original54Crossed.cell i).b%(modulus i)) := by decide +kernel

theorem no_floor {i : Fin 36} (h : i∈offCells) (q : ℕ) :
    ¬Floor LowDonors (Original54Crossed.B i q) := by
  obtain ⟨height,oldAvoid⟩ := legacy_residue i h
  rintro (low|⟨t,addr,_⟩|image)
  · exact no_low i height q low
  · have phase := buyer_residue height q
    change Original54Crossed.B i q=82+288*(127+288*t) at addr
    have form : Original54Crossed.B i q=36658+82944*t := by rw [addr]; ring
    rw [form] at phase
    exact (avoids_at oldAvoid t) phase
  · exact image_empty _ image

#print axioms image_empty
#print axioms no_low
#print axioms no_floor
end CollatzConjecture.Row314Original54FloorScreen
