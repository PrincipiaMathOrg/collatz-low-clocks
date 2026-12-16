import Collatz.Community.Ledger.Row314LocalizedFootprints

/-! The small H2 parents `2098+2304t` (`t < 633`, i.e. below `p = 1460530`) and the three
image sources `parent (4775+8192u) = 1375282+2359296u` (`u < 3`) are not `LowDonors`.
Interior donors are refuted over the 71 path books by kernel computation; `Called`,
`Direct` and `Virtual` donors all have gate constants above these points. -/
namespace CollatzConjecture.H2AnchorDonorCheck
open ThreeHeightSixGateCertificates
open Row314FootInterior (Receipt)
open Row314LocalizedFootprints (LowDonors)

/-- One interior path book avoids every small H2 parent and the three image sources. -/
def interiorClear (rs : List Receipt) : Bool :=
  (List.range 633).all (fun t => rs.all fun r =>
      (2098+2304*t) % r.gate.form.slope != r.gate.form.constant % r.gate.form.slope) &&
    (List.range 3).all (fun u => rs.all fun r =>
      (1375282+2359296*u) % r.gate.form.slope != r.gate.form.constant % r.gate.form.slope)

theorem interiorClear_of_path {rs : List Receipt} (b : Row314JointInterior.PathData rs) :
    interiorClear rs = true := by
  cases b <;> decide +kernel

/-- One caller book: every gate constant exceeds `3734578`, and `6093874` sits on no gate. -/
def calledClear (gs : List Gate) : Bool :=
  gs.all fun g => decide (3734578 < g.form.constant) &&
    (decide (6093874 < g.form.constant) || 6093874 % g.form.slope != g.form.constant % g.form.slope)

theorem calledClear_of_paired {f : Form} {gs : List Gate} (b : Row314FootCallerCheap.Paired f gs) :
    calledClear gs = true := by
  cases b <;> decide +kernel

def virtualClear (gs : List Gate) : Bool :=
  gs.all fun g => decide (6093874 < g.form.constant)

theorem virtualClear_of_used {gs : List Gate} {a d : ℕ} (u : Row314VirtualLocalRays.Used gs a d) :
    virtualClear gs = true := by
  cases u <;> decide +kernel

theorem direct_large {b : ℕ} (hit : Row314DirectSupport.Donors b) : 14296163122 ≤ b := by
  cases hit <;> omega

theorem virtual_large {b : ℕ} (hit : Row314VirtualLocalRays.Donors b) : 6093874 < b := by
  obtain ⟨gs, a, d, used, g, mem, t, rfl⟩ := hit
  have all := virtualClear_of_used used
  simp only [virtualClear, List.all_eq_true, decide_eq_true_eq] at all
  have := all g mem
  change 6093874 < g.form.constant + g.form.slope * (a+d*t)
  omega

theorem not_called {b : ℕ} (hb : b ≤ 3734578 ∨ b = 6093874) : ¬ Row314FootCallerCheap.Called b := by
  rintro ⟨f, gs, paired, g, mem, t, _, rfl⟩
  have all := calledClear_of_paired paired
  simp only [calledClear, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at all
  obtain ⟨big, far⟩ := all g mem
  have hv : value g.form t = g.form.constant + g.form.slope * t := rfl
  rw [hv] at hb
  rcases hb with hb | hb
  · omega
  · rcases far with far | far
    · omega
    · rw [← hb] at far
      exact far (Nat.add_mul_mod_self_left _ _ _)

theorem not_interior {b : ℕ}
    (hb : (∃ t, t < 633 ∧ b = 2098+2304*t) ∨ (∃ u, u < 3 ∧ b = 1375282+2359296*u)) :
    ¬ Row314JointInterior.Donors b := by
  rintro ⟨rs, path, r, mem, hit⟩
  have all := interiorClear_of_path path
  simp only [interiorClear, List.all_eq_true, Bool.and_eq_true, List.mem_range, bne_iff_ne,
    ne_eq] at all
  rcases hb with ⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩
  · exact all.1 t ht r mem hit
  · exact all.2 u hu r mem hit

/-- No small H2 parent below `p` is a low donor. -/
theorem not_low_parent {t : ℕ} (ht : t < 633) : ¬ LowDonors (2098+2304*t) := by
  rintro (hit | hit | hit | hit)
  · exact not_called (Or.inl (by omega)) hit
  · exact not_interior (Or.inl ⟨t, ht, rfl⟩) hit
  · have := direct_large hit; omega
  · have := virtual_large hit; omega

/-- None of the three image sources is a low donor. -/
theorem not_low_image {u : ℕ} (hu : u < 3) : ¬ LowDonors (1375282+2359296*u) := by
  rintro (hit | hit | hit | hit)
  · refine not_called ?_ hit
    rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl <;> omega
  · exact not_interior (Or.inr ⟨u, hu, rfl⟩) hit
  · have := direct_large hit; omega
  · have := virtual_large hit; omega

#print axioms not_low_parent
#print axioms not_low_image
end CollatzConjecture.H2AnchorDonorCheck
