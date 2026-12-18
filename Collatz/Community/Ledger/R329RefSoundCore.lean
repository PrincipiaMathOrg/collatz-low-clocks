-- R=329 mod512 forest bridge: receipt soundness per catalogue reference
-- (part lean-9e4f7177dc4f; payload n-a00d1bf322, pool n-9cc7af5aae
-- translated; data R329ForestRefs / R329HelperIndex by ryansandford;
-- catalogue names per reference taken from the landed R201Receipts* files
-- via pool index, R329 helper = R201 helper + (s/4, 0)).  Verification /
-- formalization only, not a new mechanism.  No callback discharged alone.
import Collatz.Community.Ledger.R329ForestReceiptLemmas

namespace CollatzConjecture.R329RefSound
open R329Forest
open CollatzConjecture.R329ForestBridge (interior_floor called_floor floor127_floor direct_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

/-- Reference `k` is sound: every form passing its arithmetic receipt check
    takes only `Floor LowDonors` values. -/
def RefSound (k : Nat) : Prop :=
  ∀ f : Form, receiptOk f (refsData.getD k defaultRef) = true →
    ∀ z, Floor LowDonors (eval f z)

theorem sound_interior {k x y a b c d : Nat}
    (hR : refsData.getD k defaultRef = ⟨0, x, y, a, b, c, d⟩)
    {rs : List Row314FootInterior.Receipt} (tag : Row314JointInterior.PathData rs)
    {r : Row314FootInterior.Receipt} (mem : r ∈ rs)
    (hform : r.gate.form.constant = x ∧ r.gate.form.slope = y) : RefSound k := by
  intro f hf z
  rw [hR] at hf
  have h : ((f.1 % y == x % y) && (f.2 % y == 0)) = true := hf
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact interior_floor tag mem hform h.1 h.2

theorem sound_called {k x y cx cs fx fy : Nat}
    (hR : refsData.getD k defaultRef = ⟨1, x, y, cx, cs, fx, fy⟩)
    {caller : ThreeHeightSixGateCertificates.Form}
    {gs : List ThreeHeightSixGateCertificates.Gate}
    (paired : Row314FootCallerCheap.Paired caller gs)
    {g : ThreeHeightSixGateCertificates.Gate} (mem : g ∈ gs)
    {fgs : List ThreeHeightSixGateCertificates.Gate}
    (book : Row314FootRank.CompanionBook fgs)
    {fg : ThreeHeightSixGateCertificates.Gate} (fmem : fg ∈ fgs)
    (hg : g.form.constant = x ∧ g.form.slope = y)
    (hc : caller.constant = cx ∧ caller.slope = cs)
    (hfg : fg.form.constant = fx ∧ fg.form.slope = fy) : RefSound k := by
  intro f hf z
  rw [hR] at hf
  have h : ((f.1 == x + y * ((f.1 - x) / y)) && (f.2 == y * (f.2 / y)) &&
      (((cx + cs * ((f.1 - x) / y)) % fy == fx % fy) &&
        ((cs * (f.2 / y)) % fy == 0))) = true := hf
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact called_floor paired mem book fmem hg hc hfg h.1.1 h.1.2 h.2.1 h.2.2

theorem sound_floor127 {k fx fy : Nat}
    (hR : refsData.getD k defaultRef =
      ⟨2, 82 + 288 * 127, 288 * 288, 82 + 288 * 226, 288 * 512, fx, fy⟩)
    {fgs : List ThreeHeightSixGateCertificates.Gate}
    (book : Row314FootRank.CompanionBook fgs)
    {fg : ThreeHeightSixGateCertificates.Gate} (fmem : fg ∈ fgs)
    (hfg : fg.form.constant = fx ∧ fg.form.slope = fy) : RefSound k := by
  intro f hf z
  rw [hR] at hf
  have h : ((f.1 == (82 + 288 * 127) + (288 * 288) * ((f.1 - (82 + 288 * 127)) / (288 * 288))) &&
      (f.2 == (288 * 288) * (f.2 / (288 * 288))) &&
      ((((82 + 288 * 226) + (288 * 512) * ((f.1 - (82 + 288 * 127)) / (288 * 288))) % fy == fx % fy) &&
        (((288 * 512) * (f.2 / (288 * 288))) % fy == 0))) = true := hf
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact floor127_floor book fmem hfg h.1.1 h.1.2 h.2.1 h.2.2

theorem sound_direct {k x y a b c d : Nat}
    (hR : refsData.getD k defaultRef = ⟨3, x, y, a, b, c, d⟩)
    (hd : ∀ t, Row314DirectSupport.Donors (x + y * t)) : RefSound k := by
  intro f hf z
  rw [hR] at hf
  have h : ((f.1 == x + y * ((f.1 - x) / y)) && (f.2 == y * (f.2 / y)) && true) = true := hf
  simp only [Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  exact direct_floor h.1 h.2 hd

#print axioms sound_interior
#print axioms sound_called
#print axioms sound_floor127
#print axioms sound_direct
end CollatzConjecture.R329RefSound
