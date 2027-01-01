import Collatz.Community.Ledger.OneFamilyReduction
import Collatz.Community.Ledger.TriplingOneFamilyMixed214Interval

namespace CollatzConjecture.TriplingMixed214FullRank
open TriplingOneFamilyMixed214Interval

/-- On a realized ray both terminals fit the original full-family induction at the parent. -/
theorem original_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {H k : ℕ} (high : 96 ≤ H) (ray : Realizes H k)
    (below : ∀ i : ℕ, 10+144*i < 10+144*k → (P (10+144*i) ↔ P (9*(10+144*i)-1))) :
    (P (10+144*k) ↔ P 1) ∧ (P (9*(10+144*k)-1) ↔ P 1) := by
  obtain ⟨w, z, shape, stop⟩ := ray
  obtain ⟨lower, upper, xpos, zpos, xpaid, zpaid⟩ := physical_endpoints hp high shape stop
  have pay (n : ℕ) (pos : 0 < n) (fits : 196609*n < 10+144*k) : P n ↔ P 1 :=
    OneFamilyReduction.invariant_below_of_profile214 hp n
      (fun i hi => below i (hi.trans fits)) n pos le_rfl
  exact ⟨lower.trans (pay _ xpos xpaid), upper.trans (pay _ zpos zpaid)⟩

/-- Every height H ≥ 96 and ternary residue admits a whole progression. -/
theorem every_ternary_class {H : ℕ} (high : 96 ≤ H) (e r : ℕ) :
    ∃ b : ℕ, b < 4^H*3^e ∧ ∀ t : ℕ, let k := b+(4^H*3^e)*t
      k ≡ r [MOD 3^e] ∧ Realizes H k ∧
      (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ i : ℕ, 10+144*i < 10+144*k → (P (10+144*i) ↔ P (9*(10+144*i)-1))) →
        (P (10+144*k) ↔ P 1) ∧ (P (9*(10+144*k)-1) ↔ P 1)) := by
  obtain ⟨b, hb, rays⟩ := ternary_refinement high e r
  refine ⟨b, hb, fun t => ?_⟩
  obtain ⟨congruence, ray⟩ := rays t
  exact ⟨congruence, ray, fun _ hp held => original_labels hp high ray held⟩

#print axioms original_labels
#print axioms every_ternary_class
end CollatzConjecture.TriplingMixed214FullRank
