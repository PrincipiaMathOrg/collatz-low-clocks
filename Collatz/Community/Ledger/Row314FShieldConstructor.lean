import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314RebookCompSixCore
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneBooks
import Collatz.Community.Ledger.Row314JointOwnOne
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

/-!
# Minimal F Shield generic constructor (landed names)

Generic `shield_F_of_gate_ticket` citing landed Row314 modules, plus one
seeds record.  Chain: landed Row314 FootData/CarrySix/Rebook/TwoFamily/
JointOwnOne modules -> this constructor -> Row314 ray15 F assembly records
-> Remaining / `noDivergentOrbit` callback.  The assembly records and the
callback itself remain open; Collatz is not proved.
-/

namespace CollatzConjecture.Row314FShieldConstructor
set_option exponentiation.threshold 2048
set_option maxRecDepth 30000
set_option maxHeartbeats 40000000

theorem shield_F_of_gate_ticket
    {Gl : List ThreeHeightSixGateCertificates.Gate}
    {Tl : List Row314FootOne.Ticket}
    {g : ThreeHeightSixGateCertificates.Gate} {r : Row314FootOne.Ticket}
    {gc gs fc fs tc ts D0 Ds α β γ δ : Nat}
    (hComp : Row314FootRank.CompanionBook Gl) (hBook : Row314CarrySix.Book ⟨fc, fs⟩ Gl)
    (hSeeds : Row314RebookCompSix.seeds Gl ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28)
    (hg_mem : g ∈ Gl) (hg_form : g.form = ⟨gc, gs⟩)
    (hUsed : Row314TwoFamilyIndependentOne.Used Tl) (hr_mem : r ∈ Tl) (hr_form : r.gate.form = ⟨tc, ts⟩)
    (hD0 : D0 = gc + gs * α) (hDs : Ds = gs * β)
    (hsrc0 : fc + fs * α = tc + ts * γ) (hsrc1 : fs * β = ts * δ)
    (hD576 : D0 % 576 = 82) (hDs576 : Ds % 576 = 0)
    (h946 : (fc + fs * α) % 4608 = 946) (h946s : (fs * β) % 4608 = 0) :
    ∀ k, Row314TwoFamilyIndependentFootprints.Shield (D0 + Ds * k) ∧ (D0 + Ds * k) % 576 = 82 := by
  intro k
  have h576 : (D0 + Ds * k) % 576 = 82 := by
    have h : (Ds * k) % 576 = 0 := by rw [Nat.mul_mod, hDs576]; simp
    omega
  have hD_eq : D0 + Ds * k = gc + gs * (α + β * k) := by
    rw [hD0, hDs, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have hcong : (D0 + Ds * k) % g.form.slope
      = g.form.constant % g.form.slope := by
    rw [hg_form, hD_eq]
    exact Nat.add_mul_mod_self_left gc gs (α + β * k)
  have legacy : Row314RebookCompSix.LegacyH1 (D0 + Ds * k) :=
    ⟨h576, Gl, hComp, hSeeds, g, hg_mem, hcong⟩
  have hsrc_eq : fc + fs * (α + β * k) = tc + ts * (γ + δ * k) := by
    have h := congrArg (· * k) hsrc1
    have e1 : fc + fs * (α + β * k) = (fc + fs * α) + (fs * β) * k := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have e2 : tc + ts * (γ + δ * k) = (tc + ts * γ) + (ts * δ) * k := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    rw [e1, e2, hsrc0, h]
  have h946k : (fc + fs * (α + β * k)) % 4608 = 946 := by
    have e1 : fc + fs * (α + β * k) = (fc + fs * α) + (fs * β) * k := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have h : ((fs * β) * k) % 4608 = 0 := by rw [Nat.mul_mod, h946s]; simp
    omega
  have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (fc + fs * (α + β * k)) :=
    Or.inl ⟨h946k, Tl, hUsed, r, hr_mem, γ + δ * k,
      by rw [hr_form]; exact hsrc_eq⟩
  have edge : Row314CarrySix.Edge (fc + fs * (α + β * k)) (D0 + Ds * k) :=
    ⟨⟨fc, fs⟩, Gl, hBook, g, hg_mem, α + β * k, rfl,
      by rw [hg_form]; exact hD_eq⟩
  exact ⟨.seed (.seed (Or.inl legacy))
    (Or.inr ⟨fc + fs * (α + β * k), cheap, edge⟩), h576⟩

theorem seeds_b243_217 : Row314RebookCompSix.seeds Row314FootRank.b243_217 ≠ Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel

end CollatzConjecture.Row314FShieldConstructor
