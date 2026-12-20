import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Original54Crossed

namespace CollatzConjecture.Row314ShallowCell32NoFloor
open ThreeHeightSixGateCertificates (Gate value Avoids)
open Row314FootInterior (Receipt)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 16000000
set_option maxRecDepth 22000

abbrev modulus : ℕ := 262144
abbrev residue : ℕ := 80178

private def gateAvoid (g : Gate) : Bool :=
  decide (Avoids g.form.constant g.form.slope modulus residue)

private theorem called_avoid {f gs} (book : Row314FootCallerCheap.Paired f gs) :
    gs.all gateAvoid=true := by
  cases book <;> decide +kernel

private theorem not_called {n : ℕ} (phase : n%modulus=residue) :
    ¬Row314FootCallerCheap.Called n := by
  rintro ⟨f,gs,book,g,mem,t,_,rfl⟩
  have hit : gateAvoid g=true := List.all_eq_true.mp (called_avoid book) _ mem
  have avoid : Avoids g.form.constant g.form.slope modulus residue := of_decide_eq_true hit
  exact (avoids_at avoid t) phase

private theorem interior_avoid {rs} (book : Row314JointInterior.PathData rs) :
    rs.all (fun r : Receipt => gateAvoid r.gate)=true := by
  cases book <;> decide +kernel

private theorem not_interior {n : ℕ} (phase : n%modulus=residue) :
    ¬Row314JointInterior.Donors n := by
  rintro ⟨rs,book,r,mem,hit⟩
  have checked : gateAvoid r.gate=true := List.all_eq_true.mp (interior_avoid book) _ mem
  have avoid : Avoids r.gate.form.constant r.gate.form.slope modulus residue :=
    of_decide_eq_true checked
  let k := Nat.gcd r.gate.form.slope modulus
  have left : n%k=residue%k := by
    rw [←phase,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  have right : n%k=r.gate.form.constant%k := by
    have same := congrArg (fun x : ℕ => x%k) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..),Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)] at same
    exact same
  exact avoid (right.symm.trans left)

private def virtualAvoid (a d : ℕ) (g : Gate) : Bool :=
  decide (Avoids (g.form.constant+g.form.slope*a) (g.form.slope*d) modulus residue)

private theorem virtual_avoid {gs a d} (use : Row314VirtualLocalRays.Used gs a d) :
    gs.all (virtualAvoid a d)=true := by
  cases use <;> decide +kernel

private theorem not_virtual {n : ℕ} (phase : n%modulus=residue) :
    ¬Row314VirtualLocalRays.Donors n := by
  rintro ⟨gs,a,d,use,g,mem,t,rfl⟩
  have checked : virtualAvoid a d g=true := List.all_eq_true.mp (virtual_avoid use) _ mem
  have avoid : Avoids (g.form.constant+g.form.slope*a) (g.form.slope*d) modulus residue :=
    of_decide_eq_true checked
  have form : value g.form (a+d*t)=g.form.constant+g.form.slope*a+g.form.slope*d*t := by
    unfold value
    ring
  rw [form] at phase
  exact (avoids_at avoid t) phase

private theorem not_direct {n : ℕ} (phase : n%modulus=residue) :
    ¬Row314DirectSupport.Donors n := by
  intro hit
  cases hit <;> exact (avoids_at (by decide +kernel) _) phase

theorem not_low {n : ℕ} (phase : n%modulus=residue) :
    ¬LowDonors n := by
  rintro (called|interior|direct|virtual)
  · exact not_called phase called
  · exact not_interior phase interior
  · exact not_direct phase direct
  · exact not_virtual phase virtual

/-- This complete modular slice is disjoint from the two exceptional Floor
charts as well as the finite low-donor books. -/
theorem not_floor_at_residue {n : ℕ} (phase : n%modulus=residue) : ¬Floor LowDonors n := by
  rintro (low|⟨t,row,_⟩|⟨t,row,_⟩)
  · exact not_low phase low
  · change n=82+288*(127+288*t) at row
    have form : n=36658+82944*t := by rw [row]; ring
    rw [form] at phase
    exact (avoids_at (by decide +kernel) t) phase
  · change n=82+288*(1007+1728*t) at row
    have form : n=290098+497664*t := by rw [row]; ring
    rw [form] at phase
    exact (avoids_at (by decide +kernel) t) phase

/-- The shallow cell-32 source input from the exact Original54 table. -/
abbrev shallow (k : ℕ) : ℕ := Original54Crossed.B 32 (48768888+129140163*k)

theorem shallow_chart (k : ℕ) :
    shallow k=7721562275657638820146+20446719959719867318272*k := by
  have base : (Original54Crossed.cell 32).b=117780056455474 := by decide +kernel
  have step : (Original54Crossed.cell 32).bs=158329674399744 := by decide +kernel
  unfold shallow Original54Crossed.B
  rw [base,step]
  ring

/-- The residue class is static on the entire original cell, independently
of the extra ternary restriction used by the shallow payment. -/
theorem cell_residue (q : ℕ) : Original54Crossed.B 32 q%modulus=residue := by
  have base : (Original54Crossed.cell 32).b%modulus=residue := by decide +kernel
  have step : (Original54Crossed.cell 32).bs%modulus=0 := by decide +kernel
  unfold Original54Crossed.B
  rw [Nat.add_mod,Nat.mul_mod,step,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,base]

theorem cell_not_floor (q : ℕ) : ¬Floor LowDonors (Original54Crossed.B 32 q) :=
  not_floor_at_residue (cell_residue q)

theorem shallow_residue (k : ℕ) : shallow k%modulus=residue := cell_residue _

theorem not_floor (k : ℕ) : ¬Floor LowDonors (Original54Crossed.B 32 (48768888+129140163*k)) :=
  cell_not_floor _

#print axioms not_low
#print axioms not_floor_at_residue
#print axioms shallow_chart
#print axioms cell_residue
#print axioms cell_not_floor
#print axioms shallow_residue
#print axioms not_floor
end CollatzConjecture.Row314ShallowCell32NoFloor
