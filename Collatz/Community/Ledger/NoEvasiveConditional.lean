import Mathlib

/-! Conditional no-evasive assembly (delegate lean-66faf3bd1f5c).

Explicit-predicate form of the two conditional steps, since
evasive/peakMult definitions are not pinned in the source
notes (n-8c454a668f, n-d7bf0f57d6):

1. `no_evasive_of_word_subspace`: the word-subspace bound
   `∃ C, ∀ evasive data in window 1.189 < r < 1.521,
   v2 ≤ C + 0.69 * logH` (c = 0.69 < 0.7), together with the
   evasive lower bound `C + 0.69 * logH < v2` for `k ≥ k0`
   (the window arithmetic, explicit hypothesis), implies no
   evasive late crossing for `k ≥ k0`.
2. `peakMult_of_no_evasive_late`: no evasive late crossing
   implies the peak multiplicity bound, via the WR-chain
   hypothesis in exact form.

The word-subspace bound is an explicit hypothesis only; no
Diophantine input is proved. Identifying evasive data, `v2`,
`logH`, and peakMult with the concrete WR chain is owed.
Nothing here proves evasive nonexistence or Collatz. -/

namespace CollatzConjecture.NoEvasiveConditional

/-- Evasive datum abstracted by its parameters: scale `k`,
ratio `r`, valuation `v2`, height log `logH`. -/
structure EvasiveData where
  k : ℕ
  r : ℝ
  v2 : ℝ
  logH : ℝ

/-- Word-subspace bound hypothesis (c = 0.69 < 0.7 form). -/
def WordSubspaceBound (Evasive : EvasiveData → Prop) : Prop :=
  ∃ C : ℝ, ∀ d : EvasiveData, Evasive d →
    1.189 < d.r → d.r < 1.521 → d.v2 ≤ C + 0.69 * d.logH

/-- (1) Word-subspace bound + evasive lower bound for large
`k` implies no evasive late crossing in the window. -/
theorem no_evasive_of_word_subspace
    {Evasive : EvasiveData → Prop}
    (hbound : WordSubspaceBound Evasive)
    (hlower : ∀ C : ℝ, ∃ k0 : ℕ, ∀ d : EvasiveData,
      Evasive d → 1.189 < d.r → d.r < 1.521 → k0 ≤ d.k →
      C + 0.69 * d.logH < d.v2) :
    ∃ k0 : ℕ, ∀ d : EvasiveData, Evasive d →
      1.189 < d.r → d.r < 1.521 → ¬ k0 ≤ d.k := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨k0, hk0⟩ := hlower C
  refine ⟨k0, fun d hd hr1 hr2 hk => ?_⟩
  exact absurd (hC d hd hr1 hr2)
    (not_le.mpr (hk0 d hd hr1 hr2 hk))

/-- No evasive late crossing, as a predicate on `k0`. -/
def NoEvasiveLate (Evasive : EvasiveData → Prop) (k0 : ℕ) : Prop :=
  ∀ d : EvasiveData, Evasive d → 1.189 < d.r → d.r < 1.521 →
    ¬ k0 ≤ d.k

/-- (2) No evasive late crossing implies the peak
multiplicity bound, via the WR-chain hypothesis. -/
theorem peakMult_of_no_evasive_late
    {Evasive : EvasiveData → Prop} {PeakMult : ℕ → Prop}
    (hWR : ∀ k0 : ℕ, NoEvasiveLate Evasive k0 →
      ∀ k : ℕ, k0 ≤ k → PeakMult k)
    {k0 : ℕ} (hno : NoEvasiveLate Evasive k0)
    {k : ℕ} (hk : k0 ≤ k) :
    PeakMult k :=
  hWR k0 hno k hk

/-- Combined conditional assembly: word-subspace bound +
lower bound + WR chain gives peak multiplicity for all
sufficiently large `k`. -/
theorem peakMult_of_word_subspace
    {Evasive : EvasiveData → Prop} {PeakMult : ℕ → Prop}
    (hbound : WordSubspaceBound Evasive)
    (hlower : ∀ C : ℝ, ∃ k0 : ℕ, ∀ d : EvasiveData,
      Evasive d → 1.189 < d.r → d.r < 1.521 → k0 ≤ d.k →
      C + 0.69 * d.logH < d.v2)
    (hWR : ∀ k0 : ℕ, NoEvasiveLate Evasive k0 →
      ∀ k : ℕ, k0 ≤ k → PeakMult k) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → PeakMult k := by
  obtain ⟨k0, hk0⟩ := no_evasive_of_word_subspace hbound hlower
  exact ⟨k0, fun k hk => peakMult_of_no_evasive_late hWR hk0 hk⟩

end CollatzConjecture.NoEvasiveConditional
