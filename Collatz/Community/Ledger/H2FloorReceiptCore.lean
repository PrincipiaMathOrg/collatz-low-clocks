import Collatz.Community.Ledger.H2ForestData
import Collatz.Community.Ledger.Row314LocalizedFootprints

/-! Generic receipt lemmas: an affine helper `a + s z` contained in a catalogue gate is a
`Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors` cell for every `z`.
Interior (`Row314JointInterior.PathData`), Called (`Row314FootCallerCheap.Paired` with a
`Row314FootRank.CompanionBook` foot) and Direct (`Row314DirectSupport.Donors`). -/
namespace CollatzConjecture.H2FloorReceiptCore
open ThreeHeightSixGateCertificates
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

private theorem mod_affine {a s z n c : ℕ} (hs : s % n = 0) (ha : a % n = c % n) :
    (a + s*z) % n = c % n := by
  rw [Nat.add_mod, Nat.mul_mod, hs, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, ha]

theorem interior {rs : List Row314FootInterior.Receipt} (tag : Row314JointInterior.PathData rs)
    (j : ℕ) (hj : j < rs.length) {a s : ℕ}
    (hs : s % rs[j].gate.form.slope = 0)
    (ha : a % rs[j].gate.form.slope = rs[j].gate.form.constant % rs[j].gate.form.slope)
    (z : ℕ) : Floor LowDonors (H2Forest.eval (a, s) z) :=
  Or.inl (Or.inr (Or.inl ⟨rs, tag, rs[j], List.getElem_mem hj, mod_affine hs ha⟩))

theorem called {f : Form} {gs : List Gate} (tag : Row314FootCallerCheap.Paired f gs)
    (j : ℕ) (hj : j < gs.length) {fs : List Gate} (ftag : Row314FootRank.CompanionBook fs)
    (k : ℕ) (hk : k < fs.length) (alpha beta : ℕ) {a s : ℕ}
    (ha : a = gs[j].form.constant + gs[j].form.slope * beta)
    (hs : s = gs[j].form.slope * alpha)
    (hb : (f.constant + f.slope * beta) % fs[k].form.slope = fs[k].form.constant % fs[k].form.slope)
    (hal : (f.slope * alpha) % fs[k].form.slope = 0)
    (z : ℕ) : Floor LowDonors (H2Forest.eval (a, s) z) := by
  refine Or.inl (Or.inl ⟨f, gs, tag, gs[j], List.getElem_mem hj, beta + alpha * z,
    ⟨fs, ftag, fs[k], List.getElem_mem hk, ?_⟩, ?_⟩)
  · show (f.constant + f.slope * (beta + alpha * z)) % _ = _
    rw [show f.constant + f.slope * (beta + alpha * z) =
      (f.constant + f.slope * beta) + (f.slope * alpha) * z by ring]
    exact mod_affine hal hb
  · show a + s * z = gs[j].form.constant + gs[j].form.slope * (beta + alpha * z)
    rw [ha, hs]
    ring

theorem direct0 (alpha beta : ℕ) {a s : ℕ}
    (ha : a = 31129325362 + 19327352832 * beta) (hs : s = 19327352832 * alpha)
    (z : ℕ) : Floor LowDonors (H2Forest.eval (a, s) z) := by
  have e : H2Forest.eval (a, s) z = 31129325362 + 19327352832 * (beta + alpha * z) := by
    show a + s * z = _
    rw [ha, hs]
    ring
  rw [e]
  exact Or.inl (Or.inr (Or.inr (Or.inl (Row314DirectSupport.Donors.gate0 _))))

#print axioms interior
#print axioms called
#print axioms direct0
end CollatzConjecture.H2FloorReceiptCore
