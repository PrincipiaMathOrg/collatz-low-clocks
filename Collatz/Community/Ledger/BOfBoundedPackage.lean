import Collatz.Community.Ledger.BOfChannelCount

/-!
# BOf bounded package (PREP, do not submit until BOfChannelCount lands)

Consumer: bridge item (e) `m-f3191c395625` multiplicity channel prune.
Packages the landed max bound with the channel-count bound for a
canonical word (strictly increasing channels, every entry `≥ 2`)
bounded by `q ≥ 2`: length at most `q - 1` and `BOf pos ≤ M(q)`.
Also the length-to-channel form: a nonempty canonical word has a
channel at least `length + 1`. Abstract bounds only; `m(B_k) = 7`
all-k NOT claimed (refuted k=61,64), no Step/Q(B)/Gamma/
identification claim, Collatz not proved.
-/

namespace CollatzConjecture.BOfBoundedPackage

open CollatzConjecture.BAppendPrepend
open CollatzConjecture.BOfMaxBound
open CollatzConjecture.BOfChannelCount

/-- Bounded package: canonical word with entries in `[2, q]` has
`length + 1 ≤ q` and `BOf pos ≤ 3^q - 2^(q+1)`. -/
theorem bounded_package (pos : List ℕ) (q : ℕ) (hq : 2 ≤ q)
    (hpair : pos.Pairwise (· < ·)) (hge : ∀ x ∈ pos, 2 ≤ x)
    (hle : ∀ x ∈ pos, x ≤ q) :
    pos.length + 1 ≤ q ∧ BOf pos ≤ (3 : ℤ) ^ q - 2 ^ (q + 1) :=
  ⟨length_add_one_le_of_le pos q hq hpair hge hle,
   BOf_le_max pos q hq hpair hge hle⟩

/-- Length-to-channel: a nonempty canonical word has a channel
at least `length + 1`. -/
theorem exists_ge_length_add_one (pos : List ℕ)
    (hpair : pos.Pairwise (· < ·)) (hge : ∀ x ∈ pos, 2 ≤ x)
    (_hne : 1 ≤ pos.length) :
    ∃ x ∈ pos, pos.length + 1 ≤ x := by
  rcases pos with _ | ⟨a, as⟩
  · simp at _hne
  · by_cases h2 : 2 ≤ (a :: as).length
    · obtain ⟨x, hxmem, hxgt⟩ := exists_gt_of_length_le (a :: as)
        (a :: as).length h2 hpair hge le_rfl
      exact ⟨x, hxmem, by omega⟩
    · have has : as = [] := by
        cases as with
        | nil => rfl
        | cons b bs => simp at h2
      subst has
      exact ⟨a, by simp, by
        have ha2 := hge a (by simp)
        simp
        omega⟩

end CollatzConjecture.BOfBoundedPackage
