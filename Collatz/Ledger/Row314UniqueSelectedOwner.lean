import Collatz.Ledger.Row314RecursiveTerminalRays

namespace CollatzConjecture.Row314UniqueSelectedOwner
open ThreeHeightSixGateCertificates (Form value Avoids)
open Row314EnvelopePaths (Claim)
open Row314CompFiveData (header header_bound)
open Row314CompFiveLocate (pick)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def separate (i : ℕ) (f : Form) (j : ℕ) : Bool :=
  if j=i then true else match header j with
  | none => true
  | some d => decide (Avoids d.form.constant d.form.slope f.slope (f.constant%f.slope))

/-- A physical cylinder missed by every distinct header has the indicated
selected owner at every parameter. The selector need not be unfolded. -/
theorem pick_exact {i x u z : ℕ} {d : Claim} {f : Form}
    (unique : (List.range 4865).all (separate i f)=true)
    (present : header i=some d) (positive : 0<d.form.slope)
    (target : value d.form u=2098+2304*x) (within : value f z=value d.form u) :
    pick x=some ⟨i,d,u⟩ := by
  obtain ⟨⟨j,c,v⟩,picked,hdr,address,_⟩ := Row314CompFiveLocate.pick_spec x
  change header j=some c at hdr
  change value c.form v=2098+2304*x at address
  have ji : j=i := by
    by_contra ne
    have cert := List.all_eq_true.mp unique j (List.mem_range.mpr (header_bound hdr))
    have apart : Avoids c.form.constant c.form.slope f.slope (f.constant%f.slope) := by
      simpa [separate,ne,hdr] using cert
    apply (avoids_at apart v)
    change value c.form v%f.slope=_
    rw [address,←target,←within]
    simp [value,Nat.add_mod]
  subst j
  rw [present] at hdr
  cases Option.some.inj hdr
  have eq : d.form.slope*v=d.form.slope*u := Nat.add_left_cancel (address.trans target.symm)
  have vu := Nat.eq_of_mul_eq_mul_left positive eq
  simpa only [vu] using picked

#print axioms pick_exact
end CollatzConjecture.Row314UniqueSelectedOwner
