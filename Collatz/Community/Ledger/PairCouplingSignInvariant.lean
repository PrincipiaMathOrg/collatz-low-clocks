import Mathlib
namespace PairCouplingSignInvariant
/-- Source n-6c2653049c: four arms, Phi=eD+eL, Psi=eD-eU, contacts eD=eC.
Census/simulation values are explicit hypotheses, not proved here. -/
def phi (eD eL : ℤ) : ℤ := eD + eL
def psi (eD eU : ℤ) : ℤ := eD - eU
theorem phi_initial : phi 10 (-8) = 2 := by norm_num [phi]
theorem psi_initial : psi 10 (-13) = 23 := by norm_num [psi]
theorem contact_phi {eD eL eC : ℤ} (h : eD = eC) : phi eD eL = eC + eL := by rw [phi, h]
theorem contact_psi {eD eU eC : ℤ} (h : eD = eC) : psi eD eU = eC - eU := by rw [psi, h]
theorem phi_eq_psi_iff {eD eL eU : ℤ} : phi eD eL = psi eD eU ↔ eL = -eU := by
  simp [phi, psi]; omega
theorem aligned_pos {e m : ℤ} (he : e = -1) (hm : 0 < m) : e * m < 0 := by rw [he]; omega
theorem aligned_neg {e m : ℤ} (he : e = 1) (hm : m < 0) : e * m < 0 := by rw [he]; omega
theorem inward_never_decrease {eC eC' : ℤ} (h : eC ≤ eC') (hθ : 1 ≤ eC) : 1 ≤ eC' := by omega
theorem phase1_bounds {eD eC θ diverted : ℤ}
    (hD : 10 ≤ eD) (hC : θ ≤ eC) (hdiv : 7 ≤ diverted ∧ diverted ≤ 109)
    (hθ : θ = 1 ∨ θ = 2 ∨ θ = 3 ∨ θ = 5 ∨ θ = 8 ∨ θ = 13 ∨ θ = 21) :
    10 ≤ eD ∧ θ ≤ eC ∧ 7 ≤ diverted ∧ diverted ≤ 109 ∧ 1 ≤ θ ∧ θ ≤ 21 := by
  refine ⟨hD, hC, hdiv.1, hdiv.2, ?_, ?_⟩ <;> rcases hθ with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
theorem contact_positive {eD eC : ℤ} (h : eD = eC) (hD : 10 ≤ eD) : 10 ≤ eC := by omega
end PairCouplingSignInvariant
