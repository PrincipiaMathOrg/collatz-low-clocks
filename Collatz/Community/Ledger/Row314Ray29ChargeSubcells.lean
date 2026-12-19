import Collatz.Community.Ledger.Row314Ray29Periodic

namespace CollatzConjecture.Row314Ray29ChargeSubcells

open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old L lp cap_shield)
open Row314CommonRank (Below)
open Row314Ray29Transfer (B D)
open Row314Ray29Periodic (Y)
open Row314UnitContacts (price29)
open Row314DyadicAnchor (contact)
open ThreeLowPairRank (Q)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable {P : ℕ → Prop}

/-- The second ordinary endpoint of the shared original-wallet portal. -/
abbrev Z (t : ℕ) := 475530688721+282429536481*t

private abbrev C (t : ℕ) := 938260441810+557256278016*t

private theorem legacy (t : ℕ) : Row314RebookCompSix.LegacyH1 (C t) := by
  refine ⟨by unfold C; omega,Row314FootRank.b81_46,.of81_46,?_,
    Row314FootRank.b81_46[8]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),?_⟩
  · decide +kernel
  · change C t%573308928=900344530%573308928
    unfold C
    omega

private theorem caller (t : ℕ) : Row314CarrySix.Edge (D t) (C t) := by
  refine ⟨_,_,.b81_46,Row314FootRank.b81_46[8]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),1635+972*t,?_,?_⟩
  · change D t=586162+373248*(1635+972*t)
    unfold D
    omega
  · change C t=900344530+573308928*(1635+972*t)
    unfold C
    omega

private theorem held (t : ℕ) : Row314TwoFamilyIndependentFootprints.Shield (C t) := by
  have six : Row314TwoFamilyIndependentFootprints.CheapSix (D t) :=
    .inr (.inr (.ray3 t (by omega)))
  exact .seed (.seed (.inl (legacy t))) (.inr ⟨D t,six,caller t⟩)

/-- This comparison uses the original Below hypothesis at the original row29
buyer. The helper is Shield even when it is discounted. -/
private theorem yz (inv : Inv P) (t : ℕ) (low : Below old P (B t)) :
    P (Y t) ↔ P (Z t) := by
  have price : old (C t)<old (B t) := calc
    old (C t) ≤ L*C t := cap_shield (by unfold C; omega) (held t)
    _ < L*B t := Nat.mul_lt_mul_of_pos_left (by unfold C B; omega) lp
    _ = old (B t) := (price29 t).symm
  have paid : Q P (C t) := low (C t) (by unfold C; omega) (by unfold C; omega) price
  have left := contact inv ⟨938260441810,557256278016⟩
    ⟨1956916415,1162261467⟩ 20 0 t
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right := contact inv ⟨8444343976289,5015306502144⟩
    ⟨475530688721,282429536481⟩ 20 0 t
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change P (C t) ↔ P (Y t) at left
  change P (8444343976289+5015306502144*t) ↔ P (Z t) at right
  rw [show 8444343976289+5015306502144*t=9*C t-1 by unfold C; omega] at right
  change P (C t) ↔ P (9*C t-1) at paid
  exact left.symm.trans (paid.trans right)

open ThreeHeightSixGateCertificates (Form value endpoint)
open Row314Ray29Periodic (X arms)

private def lower (r h : ℕ) : Form := ⟨X r, 847288609443 * 2^h⟩
private def sibling (r h : ℕ) : Form := ⟨Z r, 282429536481 * 2^h⟩

/-- Compare both affine coefficients after the indicated number of ordinary steps. -/
def endpointsMatch (r h : ℕ) : Bool := decide (endpoint (lower r h) h = endpoint (sibling r h) h)

/-- Every accepted residue gives the original buyer comparison on the full progression. -/
theorem pay (r h : ℕ) (ok : endpointsMatch r h = true) (inv : Inv P) (j : ℕ)
    (low : Below old P (B (r + 2^h*j))) : Q P (B (r + 2^h*j)) := by
  have eq : endpoint (lower r h) h = endpoint (sibling r h) h := of_decide_eq_true ok
  have paired := contact inv (lower r h) (sibling r h) h h j
    ⟨847288609443, Nat.mul_comm _ _⟩ ⟨282429536481, Nat.mul_comm _ _⟩ eq
  have xz : P (X (r + 2^h*j)) ↔ P (Z (r + 2^h*j)) := by
    simpa only [lower, sibling, value, X, Z, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using paired
  exact (arms inv _).mpr (xz.trans (yz inv _ low).symm)

/-- Two rows from the charge roster under distinct open depth-20 nodes. -/
theorem first_cells : endpointsMatch 6303 23 = true ∧ endpointsMatch 32930 23 = true := by decide +kernel

theorem pay6303 (inv : Inv P) (j : ℕ) (low : Below old P (B (6303 + 2^23*j))) :
    Q P (B (6303 + 2^23*j)) := pay _ _ first_cells.1 inv j low

theorem pay32930 (inv : Inv P) (j : ℕ) (low : Below old P (B (32930 + 2^23*j))) :
    Q P (B (32930 + 2^23*j)) := pay _ _ first_cells.2 inv j low

#print axioms pay
#print axioms pay6303
#print axioms pay32930

end CollatzConjecture.Row314Ray29ChargeSubcells
