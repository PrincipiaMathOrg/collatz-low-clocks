import Collatz.Community.Ledger.Row314CriticalTransfer

/-!
# Existence of an active buyer is price-free

Whether some valid `b` is `Row314CriticalTransfer.Active U b` does not depend on
the price `U`: it holds exactly when some valid `b` fails `Q P b` for some
shortcut-invariant `P`. Take such a failure of least price `U b` (`Nat.find` on
the value); minimality is exactly `Below U P b`.
-/
namespace CollatzConjecture.PriceFreeActive

/-- The price `U` plays no role in whether an active buyer exists. -/
theorem active_exists_iff (U : ℕ → ℕ) :
    (∃ b, Row314CriticalTransfer.Active U b) ↔
      ∃ b, ∃ P : ℕ → Prop, Row314CriticalTransfer.Valid b ∧
        Row314CriticalTransfer.Inv P ∧ ¬ThreeLowPairRank.Q P b := by
  constructor
  · rintro ⟨b, v, P, inv, _, nq⟩
    exact ⟨b, P, v, inv, nq⟩
  · rintro ⟨b, P, v, inv, nq⟩
    classical
    have ex : ∃ k, ∃ c, Row314CriticalTransfer.Valid c ∧ ¬ThreeLowPairRank.Q P c ∧ U c = k :=
      ⟨U b, b, v, nq, rfl⟩
    obtain ⟨c, vc, nc, ec⟩ := Nat.find_spec ex
    refine ⟨c, vc, P, inv, ?_, nc⟩
    intro d pd md lt
    by_contra nd
    exact Nat.find_min ex (lt.trans_eq ec) ⟨d, ⟨pd, md⟩, nd, rfl⟩

/-- Any two prices have an active buyer together or not at all. -/
theorem active_exists_congr (U V : ℕ → ℕ) :
    (∃ b, Row314CriticalTransfer.Active U b) ↔ (∃ b, Row314CriticalTransfer.Active V b) :=
  (active_exists_iff U).trans (active_exists_iff V).symm

#print axioms active_exists_iff
#print axioms active_exists_congr
end CollatzConjecture.PriceFreeActive
