import Collatz.Community.Ledger.Row314LocalizedFootprints

/-!
# The 4775-ray image of `LowDonors` is empty

Every gate in the four catalogues behind `Row314LocalizedFootprints.LowDonors`
(485 `Called` gates, 576 `JointInterior` receipts, 13 `DirectSupport` gates,
76 `VirtualLocalRays` gates) has a slope divisible by some `m ∈ {9216, 589824,
1179648, 2359296}` (all dividing `2359296`) whose constant is not `≡ 1375282 (mod m)`.
Hence no donor lies on `1375282+2359296*t = parent (4775+8192*t)`, and
`Row314StratifiedPrice.Image LowDonors` is empty.
-/

namespace CollatzConjecture.ImageLowDonorsEmpty
open ThreeHeightSixGateCertificates

/-- Residue obstruction at modulus `m`. -/
def okm (m : ℕ) (f : Form) : Bool :=
  2359296 % m == 0 && f.slope % m == 0 && f.constant % m != 1375282 % m

def ok (f : Form) : Bool := [9216, 589824, 1179648, 2359296].any fun m => okm m f

theorem okm_slope {m : ℕ} {f : Form} (h : okm m f = true) : m ∣ f.slope := by
  simp only [okm, Bool.and_eq_true, beq_iff_eq] at h
  exact Nat.dvd_of_mod_eq_zero h.1.2

theorem okm_core {m : ℕ} {f : Form} (h : okm m f = true) (u : ℕ)
    (hmod : (1375282+2359296*u) % m = f.constant % m) : False := by
  simp only [okm, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hM, -⟩, hc⟩ := h
  apply hc
  rw [← hmod]
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hM
  rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem ok_value {f : Form} (h : ok f = true) (t u : ℕ) : value f t ≠ 1375282+2359296*u := by
  intro e
  obtain ⟨m, -, hm⟩ := List.any_eq_true.mp h
  obtain ⟨k, hk⟩ := okm_slope hm
  apply okm_core hm u
  rw [← e]
  show (f.constant + f.slope*t) % m = _
  rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem ok_mod {f : Form} (h : ok f = true) (u : ℕ) :
    (1375282+2359296*u) % f.slope ≠ f.constant % f.slope := by
  intro e
  obtain ⟨m, -, hm⟩ := List.any_eq_true.mp h
  have hd := okm_slope hm
  apply okm_core hm u
  calc (1375282+2359296*u) % m = (1375282+2359296*u) % f.slope % m := (Nat.mod_mod_of_dvd _ hd).symm
    _ = f.constant % f.slope % m := by rw [e]
    _ = f.constant % m := Nat.mod_mod_of_dvd _ hd

theorem called_ok {f : Form} {gs : List Gate}
    (p : Row314FootCallerCheap.Paired f gs) : (gs.all fun g => ok g.form) = true := by
  cases p <;> decide +kernel

theorem interior_ok {rs : List Row314FootInterior.Receipt}
    (p : Row314JointInterior.PathData rs) : (rs.all fun r => ok r.gate.form) = true := by
  cases p <;> decide +kernel

theorem virtual_ok {gs : List Gate} {a d : ℕ}
    (p : Row314VirtualLocalRays.Used gs a d) : (gs.all fun g => ok g.form) = true := by
  cases p <;> decide +kernel

theorem not_called (u : ℕ) : ¬Row314FootCallerCheap.Called (1375282+2359296*u) := by
  rintro ⟨f, gs, p, g, hg, t, -, e⟩
  exact ok_value (List.all_eq_true.mp (called_ok p) g hg) t u e.symm

theorem not_interior (u : ℕ) : ¬Row314JointInterior.Donors (1375282+2359296*u) := by
  rintro ⟨rs, p, r, hr, e⟩
  exact ok_mod (List.all_eq_true.mp (interior_ok p) r hr) u e

theorem not_direct (u : ℕ) : ¬Row314DirectSupport.Donors (1375282+2359296*u) := by
  intro h
  generalize hb : 1375282+2359296*u = b at h
  cases h <;> omega

theorem not_virtual (u : ℕ) : ¬Row314VirtualLocalRays.Donors (1375282+2359296*u) := by
  rintro ⟨gs, a, d, p, g, hg, t, e⟩
  exact ok_value (List.all_eq_true.mp (virtual_ok p) g hg) (a+d*t) u e.symm

/-- No `LowDonors` donor lies on the residue class `1375282 mod 2359296`. -/
theorem not_lowDonors (t : ℕ) : ¬Row314LocalizedFootprints.LowDonors (1375282+2359296*t) := by
  rintro (h|h|h|h)
  exacts [not_called t h, not_interior t h, not_direct t h, not_virtual t h]

theorem parent_4775 (t : ℕ) : Row314StratifiedPrice.parent (4775+8192*t) = 1375282+2359296*t := by
  show 82+288*(4775+8192*t) = _
  omega

/-- Corollary: the 4775-ray image of `LowDonors` is empty. -/
theorem image_lowDonors_empty (b : ℕ) :
    ¬Row314StratifiedPrice.Image Row314LocalizedFootprints.LowDonors b := by
  rintro ⟨t, -, h⟩
  rw [parent_4775] at h
  exact not_lowDonors t h

end CollatzConjecture.ImageLowDonorsEmpty
