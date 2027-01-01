import Collatz.Community.Ledger.Row314Exact29Common2156

namespace CollatzConjecture.Row314Exact29Common2156Client

/-- The entire even lane of the common parent at the original physical buyer. -/
theorem native_original (t : ℕ) (address : t % 2187 = 1078) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (441988712243111602450 + (2^37 * 3^21) * t)) :
    ThreeLowPairRank.Q P (441988712243111602450 + (2^37 * 3^21) * t) := by
  have index : t = 1078 + 2187 * (t / 2187) := by omega
  have same : 441988712243111602450 + (2^37 * 3^21) * t =
      Row314Exact29Common2156.buyer (t / 2187) := by
    unfold Row314Exact29Common2156.buyer Row314Exact29Common2156.tubeIndex
      Row314Exact29Common2156.sourceIndex Row314Exact29Common2156.t
    omega
  rw [same] at prior ⊢
  exact Row314Exact29Common2156.original _ inv prior

/-- Read the same lane directly from the common even parameter v = 2t. -/
theorem shared_even (v : ℕ) (even : v % 2 = 0) (address : v % 2187 = 2156)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (441988712243111602450 + (2^37 * 3^21) * (v / 2))) :
    ThreeLowPairRank.Q P (441988712243111602450 + (2^37 * 3^21) * (v / 2)) := by
  apply native_original (v / 2) _ inv prior
  omega

#print axioms native_original
#print axioms shared_even
end CollatzConjecture.Row314Exact29Common2156Client
