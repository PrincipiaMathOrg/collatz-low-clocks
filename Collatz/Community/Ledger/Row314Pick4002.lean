import Collatz.Community.Ledger.Row314SelectedTerminalFee

/-!
# The selected terminal at `t = 4002` (LowDonors `9222706`)

`2098 + 2304·4002 = 9222706`. The frozen residue tree `Row314CompFiveLocate.pick` selects
at `t = 4002` the contact with DAG index `87`, original claim fee `5435931856` and parameter `74`
(kernel evaluation). Its value is `9222706`, so the claim form has `value form 74 = 9222706`
(form `15922 + 124416·u` at `u = 74`). Consequently, by
`Row314SelectedTerminalFee.selected_bound`, every `c` with `Used 87 74 c` satisfies
`c ≤ 5435931856 · 9222706`.

The membership `Used 87 74 16395922` itself and the terminal `32023` claim are not proved here.
-/

namespace CollatzConjecture.Row314Pick4002

open Row314CompFiveLocate (pick pick_spec)
open Row314CompFiveGraph (Used)

theorem pick_4002 :
    (pick 4002).map (fun z => (z.index, z.claim.fee, z.parameter)) = some (87, 5435931856, 74) := by
  decide +kernel

theorem pick_4002_spec : ∃ z, pick 4002 = some z ∧ z.index = 87 ∧
    z.claim.fee = 5435931856 ∧ z.parameter = 74 ∧
    ThreeHeightSixGateCertificates.value z.claim.form z.parameter = 9222706 := by
  obtain ⟨z, hz, _, hv, _⟩ := pick_spec 4002
  have h := pick_4002
  rw [hz] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hi, hf, hp⟩ := h
  exact ⟨z, hz, hi, hf, hp, hv.trans (by norm_num)⟩

/-- Every validated dependency `c` of the selected terminal is within its original fee cap. -/
theorem used_le {c : ℕ} (used : Used 87 74 c) : c ≤ 5435931856 * 9222706 := by
  obtain ⟨z, hz, hi, hf, hp, _⟩ := pick_4002_spec
  have := Row314SelectedTerminalFee.selected_bound hz (by rw [hi, hp]; exact used)
  rw [hf, show (2098 : ℕ) + 2304 * 4002 = 9222706 by norm_num] at this
  exact this

end CollatzConjecture.Row314Pick4002
