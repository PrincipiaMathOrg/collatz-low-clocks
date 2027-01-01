import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.MixedDescentExactStrength

/-!
# Six plain-stride mergers covering 16% of the mixed-descent candidate density

The ledger's `ShortcutMergerCertificate` (visitor stride a pure power of two, `B = 1`) already
reaches a large part of the clock-12 merger slice of `MergerSliceClock12`. Six certificates do it:
`n ≡ 2^m - 1 (mod 2^(m+2))` with visitor `2^(m-1) - 1` for `m = 6, 8, 10`, and
`n ≡ 3 * 2^m - 1 (mod 2^(m+2))` with visitor `3 * 2^(m-1) - 1` for `m = 5, 7, 9`, each at clocks
`(m + 2, m + 1)`. The existing ledger certificate `⟨6, 5, 1, 15, 7⟩` is the case `m = 4` of the
first pattern.

Together the six certificates cover 34 residue classes modulo `4096` that are not removed by the
filter. By an exact count modulo `2^12 * 3^7` (not part of this file), those classes hold 39,610 of
the 247,860 candidate classes, which is 15.98% of the density of `MixedShortcutCandidate`.

For example, `slice_mod_8957952_63` is the sub-case `n ≡ 63 (mod 2^12 * 3^7)` of
`meetsSmaller_of_mod256_sixtyThree`.
-/

namespace CollatzConjecture.MergerSliceB1

/-- Six plain-stride merger certificates: target clock, visitor clock, target factor `1`,
least target residue, visitor. -/
def plainMergers : List ShortcutMergerCertificate :=
  [⟨7, 6, 1, 95, 47⟩, ⟨8, 7, 1, 63, 31⟩, ⟨9, 8, 1, 383, 191⟩, ⟨10, 9, 1, 255, 127⟩, ⟨11, 10, 1, 1535, 767⟩, ⟨12, 11, 1, 1023, 511⟩]

theorem plainMergers_valid : ∀ c ∈ plainMergers, c.Valid := by
  have h : (plainMergers.all fun c => decide c.Valid) = true := by decide
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)

theorem meetsSmaller_of_plainMergers {n : ℕ} {c : ShortcutMergerCertificate}
    (hc : c ∈ plainMergers) (hm : n % c.modulus = c.residue) : MeetsSmaller n :=
  c.meetsSmaller (plainMergers_valid c hc) hm

/-- The 34 residue classes modulo `4096` that survive the filter's own tests and are covered. -/
def plainResidues4096 : List ℕ :=
  [63, 223, 255, 319, 479, 831, 895, 991, 1023, 1247, 1279, 1343, 1407, 1503, 1535, 1919, 2015, 2111, 2271, 2303, 2367, 2431, 2527, 2879, 2943, 3039, 3135, 3327, 3391, 3455, 3551, 3583, 3903, 3967]

theorem plainResidues4096_covered :
    ∀ r ∈ plainResidues4096, ∃ c ∈ plainMergers, c.modulus ∣ 4096 ∧ r % c.modulus = c.residue := by
  decide

/-- Every start in one of the 34 listed classes modulo `4096` meets a strictly smaller orbit. -/
theorem meetsSmaller_of_plainResidues4096 {n : ℕ} (hn : n % 4096 ∈ plainResidues4096) :
    MeetsSmaller n := by
  obtain ⟨c, hc, hdvd, hr⟩ := plainResidues4096_covered _ hn
  exact meetsSmaller_of_plainMergers hc (by rw [← Nat.mod_mod_of_dvd n hdvd]; exact hr)

/-- No listed class is removed by the filter's tests that depend only on `n % 4096`: each lies in
`7, 11, 15 (mod 16)`, has no forward shortcut descent within twelve steps, and avoids the ledger's
power-of-two certificate class `15 (mod 64)`. -/
theorem plainResidues4096_survive : ∀ r ∈ plainResidues4096,
    (r % 16 = 7 ∨ r % 16 = 11 ∨ r % 16 = 15) ∧ ¬ HasShortShortcutDescent 12 r ∧ r % 64 ≠ 15 := by
  unfold HasShortShortcutDescent
  decide

/-- The flagship class: every `n ≡ 63 (mod 256)` meets the smaller start `31 + 128 t`. -/
theorem meetsSmaller_of_mod256_sixtyThree {n : ℕ} (hn : n % 256 = 63) : MeetsSmaller n :=
  let c : ShortcutMergerCertificate := ⟨8, 7, 1, 63, 31⟩
  c.meetsSmaller (by decide) hn

end CollatzConjecture.MergerSliceB1
