import Collatz.Community.Ledger.Row314ConditionalInteriorCore
import Collatz.Community.Ledger.Row314RepriceLower

namespace CollatzConjecture.Row314CrossedShieldGeometry

open ThreeHeightSixGateCertificates (value Avoids)
open Row314ConditionalInterior (Registered Transition)
open Row314FootInterior (Receipt)
open Row314RepriceLower (DirectImages)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 20000

abbrev buyer (u : ℕ) : ℕ := 1069882424722+5566277615616*u
abbrev helper (u : ℕ) : ℕ := 237751649938+1236950581248*u

private def avoidsBoth (r : Receipt) : Bool :=
  decide (Avoids 1069882424722 5566277615616 r.gate.form.slope
            (r.gate.form.constant%r.gate.form.slope) ∧
          Avoids 237751649938 1236950581248 r.gate.form.slope
            (r.gate.form.constant%r.gate.form.slope))

set_option maxHeartbeats 0 in
private theorem registered_avoids {f} {rs : List Receipt} (book : Registered f rs) :
    rs.all avoidsBoth = true := by
  cases book <;> decide +kernel

private theorem gate_residue (r : Receipt) (t : ℕ) :
    value r.gate.form t % r.gate.form.slope =
      r.gate.form.constant % r.gate.form.slope := by
  simp [value, Nat.add_mod]

/-- Neither arm of the crossed chart is a terminal of a registered Interior path. -/
theorem buyer_no_transition {b u : ℕ} : ¬Transition b (buyer u) := by
  rintro ⟨_,f,rs,registered,r,member,t,_,eq⟩
  have avoid : Avoids 1069882424722 5566277615616 r.gate.form.slope
      (r.gate.form.constant%r.gate.form.slope) :=
    (of_decide_eq_true (List.all_eq_true.mp (registered_avoids registered) r member)).1
  apply avoids_at avoid u
  change buyer u % r.gate.form.slope = r.gate.form.constant % r.gate.form.slope
  rw [eq]
  exact gate_residue r t

theorem helper_no_transition {b u : ℕ} : ¬Transition b (helper u) := by
  rintro ⟨_,f,rs,registered,r,member,t,_,eq⟩
  have avoid : Avoids 237751649938 1236950581248 r.gate.form.slope
      (r.gate.form.constant%r.gate.form.slope) :=
    (of_decide_eq_true (List.all_eq_true.mp (registered_avoids registered) r member)).2
  apply avoids_at avoid u
  change helper u % r.gate.form.slope = r.gate.form.constant % r.gate.form.slope
  rw [eq]
  exact gate_residue r t

set_option maxHeartbeats 0 in
private theorem direct_transfer_aux {x : ℕ} (hit : DirectImages x) :
    ∀ u, buyer u = x → DirectImages (helper u) := by
  cases hit <;> intro u eq
  all_goals try (exfalso; simp only [buyer] at eq; omega)
  case ray29 t =>
    have address : 1112012375698+660451885056*t = helper u := by
      simp only [buyer,helper] at eq ⊢
      omega
    exact address ▸ DirectImages.ray17 t
  case ray31 t =>
    have address : 1387729143442+1174136684544*t = helper u := by
      simp only [buyer,helper] at eq ⊢
      omega
    exact address ▸ DirectImages.ray18 t
  case ray35 t =>
    have address : 1779108038290+1174136684544*t = helper u := by
      simp only [buyer,helper] at eq ⊢
      omega
    exact address ▸ DirectImages.ray23 t
  case ray42 t =>
    have address : 189640977565330+95105071448064*t = helper u := by
      simp only [buyer,helper] at eq ⊢
      omega
    exact address ▸ DirectImages.ray41 t

/-- Every direct Shield image on the buyer progression has its crossed
receiver in the direct Shield image catalog. -/
theorem direct_transfer {u : ℕ} (hit : DirectImages (buyer u)) :
    DirectImages (helper u) :=
  direct_transfer_aux hit u rfl

#print axioms buyer_no_transition
#print axioms helper_no_transition
#print axioms direct_transfer
end CollatzConjecture.Row314CrossedShieldGeometry
