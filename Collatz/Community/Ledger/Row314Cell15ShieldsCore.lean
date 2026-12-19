import Collatz.Community.Ledger.Row314MiddleTwoHelpers

/-! # Shield for the 515 base rows of the last Middle cell-15 comparison (n-277884a2ed)

Each row of the table in n-277884a2ed names a helper progression `D = a+s*z`, a zero-based
gate of a companion book `Row314FootRank.b…` carrying `D`, and a zero-based `Used` ticket gate
carrying the book's `Row314CarrySix` source on the same parameter. As in
`Row314MiddleTwoHelpers.Cell15Row3.D` (src_cheap, edge, legacy, shield), this gives
`Row314TwoFamilyIndependentFootprints.Shield (a+s*z)` for every `z`. The arithmetic of each row
(both affine substitutions, `D%576=82`, source `946 mod 4608`) is one kernel-decided `Fits`;
the generic `shield_row` does the rest.
-/

namespace CollatzConjecture.Row314Cell15Shields
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314FootOne (Ticket)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 2048

/-- The arithmetic of one row: `D = a+s*m` sits on gate `g` at parameter `j+k*m`, the source
`value f (j+k*m)` sits on ticket `tk` at parameter `r0+r1*m`. -/
def Fits (a s j k r0 r1 : ℕ) (g : Gate) (f : Form) (tk : Ticket) : Prop :=
  a=g.form.constant+g.form.slope*j ∧ s=g.form.slope*k ∧
  f.constant+f.slope*j=tk.gate.form.constant+tk.gate.form.slope*r0 ∧
  f.slope*k=tk.gate.form.slope*r1 ∧
  a%576=82 ∧ s%576=0 ∧ (f.constant+f.slope*j)%4608=946 ∧ (f.slope*k)%4608=0

instance (a s j k r0 r1 : ℕ) (g : Gate) (f : Form) (tk : Ticket) : Decidable (Fits a s j k r0 r1 g f tk) := by
  unfold Fits; infer_instance

private theorem mod_line {x y M r : ℕ} (hx : x%M=r) (hy : y%M=0) (m : ℕ) : (x+y*m)%M=r := by
  obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero hy
  rw [Nat.mul_assoc, Nat.add_mul_mod_self_left, hx]

/-- One row: companion book, carry-six book and used ticket list give `Shield` on the whole line. -/
theorem shield_row {gs : List Gate} {f : Form} {ts : List Ticket}
    (cb : Row314FootRank.CompanionBook gs) (fresh : Row314RebookCompSix.seeds gs≠Row314RebookCompSix.seeds Row314FootRank.b81_28)
    (bk : Row314CarrySix.Book f gs) (us : Row314TwoFamilyIndependentOne.Used ts)
    {g : Gate} (gm : g∈gs) {tk : Ticket} (tm : tk∈ts) {a s j k r0 r1 : ℕ}
    (fits : Fits a s j k r0 r1 g f tk) (m : ℕ) : Shield (a+s*m) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := fits
  have src : value f (j+k*m)=(f.constant+f.slope*j)+(f.slope*k)*m := by unfold value; ring
  have legacy : Row314RebookCompSix.LegacyH1 (a+s*m) := by
    refine ⟨mod_line h5 h6 m,gs,cb,fresh,g,gm,?_⟩
    rw [h1,h2,show g.form.constant+g.form.slope*j+g.form.slope*k*m=
      g.form.constant+g.form.slope*(j+k*m) by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  have cheap : CheapSix (value f (j+k*m)) := by
    refine Or.inl ⟨by rw [src]; exact mod_line h7 h8 m,ts,us,tk,tm,r0+r1*m,?_⟩
    rw [src,h3,h4]; unfold value; ring
  have edge : Row314CarrySix.Edge (value f (j+k*m)) (a+s*m) :=
    ⟨f,gs,bk,g,gm,j+k*m,rfl,by rw [h1,h2]; unfold value; ring⟩
  exact .seed (.seed (Or.inl legacy)) (Or.inr ⟨_,cheap,edge⟩)

#print axioms shield_row
end CollatzConjecture.Row314Cell15Shields
