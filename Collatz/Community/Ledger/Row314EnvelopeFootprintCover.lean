import Collatz.Community.Ledger.Row314EnvelopeFootprint

namespace CollatzConjecture.Row314EnvelopeFootprintCover

open Row314EnvelopePaths (Claim)
open Row314EnvelopeFootprint (PaidAt)
open ThreeHeightSixGateCertificates (value)
open private Rebases rebase_at offset stride from
  Collatz.Community.Ledger.Row224HeightThreeDAG

def sub (n : Claim) (r m : ℕ) : Claim :=
  ⟨⟨n.form.constant+n.form.slope*r, n.form.slope*m⟩, n.fee⟩

private theorem shift (n : Claim) (r m u : ℕ) :
    value (sub n r m).form u = value n.form (r+m*u) := by
  unfold sub value
  dsimp only
  ring

def Fits (d n : Claim) : Prop := Rebases d.form n.form ∧ d.fee ≤ n.fee

instance (d n : Claim) : Decidable (Fits d n) := by unfold Fits; infer_instance

theorem restrict {cheap P : ℕ → Prop} {d n : Claim}
    (h : Fits d n) (pay : PaidAt cheap P d) : PaidAt cheap P n := by
  intro u buy
  obtain ⟨reb,fee⟩ := h
  have paid := pay (offset d.form n.form + stride d.form n.form*u)
  rw [rebase_at reb u] at paid
  exact paid (fun c eligible row protect le =>
    buy c eligible row protect (le.trans (Nat.mul_le_mul_right _ fee)))

/-- A proof over a sub-footprint is valid under any larger shared footprint. -/
theorem mono {small cheap P : ℕ → Prop} {n : Claim}
    (inc : ∀ c, small c → cheap c) (pay : PaidAt small P n) : PaidAt cheap P n := by
  intro u buy
  exact pay u (fun c eligible row protect le => buy c (inc c eligible) row protect le)

theorem split_all {n : Claim} {cheap P : ℕ → Prop} {m : ℕ} (pos : 0 < m)
    (hs : ∀ i, i < m → PaidAt cheap P (sub n i m)) : PaidAt cheap P n := by
  intro u buy
  have h := hs (u%m) (Nat.mod_lt _ pos) (u/m)
  rw [shift, Nat.mod_add_div] at h
  exact h buy

theorem binary {cheap P : ℕ → Prop} {n : Claim}
    (lo : PaidAt cheap P (sub n 0 2)) (hi : PaidAt cheap P (sub n 1 2)) :
    PaidAt cheap P n := by
  apply split_all (m := 2) (by decide)
  intro i bound
  rcases (show i = 0 ∨ i = 1 by omega) with eq | eq
  · exact eq ▸ lo
  · exact eq ▸ hi

theorem ternary {cheap P : ℕ → Prop} {n : Claim}
    (lo : PaidAt cheap P (sub n 0 3)) (mid : PaidAt cheap P (sub n 1 3))
    (hi : PaidAt cheap P (sub n 2 3)) : PaidAt cheap P n := by
  apply split_all (m := 3) (by decide)
  intro i bound
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with eq | eq | eq
  · exact eq ▸ lo
  · exact eq ▸ mid
  · exact eq ▸ hi

#print axioms restrict
#print axioms mono
#print axioms split_all
#print axioms binary
#print axioms ternary
end CollatzConjecture.Row314EnvelopeFootprintCover
