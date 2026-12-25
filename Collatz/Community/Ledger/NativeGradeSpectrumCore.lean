import Collatz.Community.Ledger.NestedPhasePaymentCore

/- Native grade spectrum, linear window (lean-7685440a86c4),
   staged core. Window arithmetic, census counts, depth-set
   shape, and the Paid-implies-test composition interface.
   NOT established here: WalletGradeProjection.relative,
   WalletAllIntegerPrice.gap/drift, WalletAllSuffixRate.persistent
   instantiation, the 16383+8511 / 142+51 census data, the
   same-depth suffix identity, receipts or evaluators
   (n-1a10a2278b). Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.NativeGradeSpectrumCore

/-- Census totals named in the part. -/
theorem census_counts :
    16383 + 8511 = 24894 ∧ 142 + 51 = 193 ∧ 172 - 153 = 19 := by
  norm_num

/-- The two linear windows: the Paid window is the stricter one,
    by exactly 19. -/
theorem window_strict {K r : ℕ} (h : 3 * r + 172 ≤ K) :
    3 * r + 153 ≤ K ∧ K - 153 = (K - 172) + 19 := by
  constructor
  · omega
  · omega

/-- In the wide window the horizon exceeds the depth budget by
    at least 153, so in particular r < K whenever r ≥ 1. -/
theorem window_horizon {K r : ℕ} (h : 3 * r + 153 ≤ K) (hr : 1 ≤ r) :
    r < K ∧ 153 ≤ K := by
  constructor <;> omega

/-- Admissible same-depth indices: l ∈ {2,4,5,8,9,10} ∪ [12, r]. -/
def Admissible (r l : ℕ) : Prop :=
  l = 2 ∨ l = 4 ∨ l = 5 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ (12 ≤ l ∧ l ≤ r)

/-- Below 12 the admissible indices are exactly the six named
    values; the gaps are 0, 1, 3, 6, 7, 11. -/
theorem admissible_below_twelve {r l : ℕ} (hl : l < 12) :
    Admissible r l ↔
      (l = 2 ∨ l = 4 ∨ l = 5 ∨ l = 8 ∨ l = 9 ∨ l = 10) := by
  unfold Admissible
  constructor
  · rintro (h | h | h | h | h | h | ⟨h12, -⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · omega
  · rintro (h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-- Every index from 12 to r is admissible, and no index above
    max r 10 is. -/
theorem admissible_range {r l : ℕ} (h12 : 12 ≤ l) (hlr : l ≤ r) :
    Admissible r l :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h12, hlr⟩)))))

theorem not_admissible_above {r l : ℕ} (h : r < l) (h10 : 10 < l) :
    ¬ Admissible r l := by
  rintro (h2 | h4 | h5 | h8 | h9 | h10' | ⟨-, hlr⟩) <;> omega

/-- Composition interface for the strict window: if the census
    rows cover every original Paid caller and each row forces
    the native test, original Paid implies the test. Census
    coverage and row forcing are caller hypotheses. -/
theorem paid_implies_test {Caller Row : Type}
    {paid test : Caller → Prop} {covers : Row → Caller → Prop}
    {forces : Row → Caller → Prop}
    (hcover : ∀ c, paid c → ∃ w, covers w c)
    (hforce : ∀ w c, covers w c → forces w c)
    (happly : ∀ w c, forces w c → paid c → test c) :
    ∀ c, paid c → test c := by
  intro c hc
  obtain ⟨w, hw⟩ := hcover c hc
  exact happly w c (hforce w c hw) hc

/-- Equivalence packaging for the wide window: a native
    criterion equivalent to the suffix identity at some
    admissible depth. Both directions are caller hypotheses. -/
theorem criterion_iff_identity {Suffix : Type} {r : ℕ}
    {criterion : Suffix → Prop} {identity : Suffix → ℕ → Prop}
    (hfwd : ∀ s, criterion s → ∃ l, Admissible r l ∧ identity s l)
    (hbwd : ∀ s l, Admissible r l → identity s l → criterion s) :
    ∀ s, criterion s ↔ ∃ l, Admissible r l ∧ identity s l := by
  intro s
  constructor
  · exact hfwd s
  · rintro ⟨l, hl, hid⟩
    exact hbwd s l hl hid

end CollatzConjecture.NativeGradeSpectrumCore
