import Collatz.Community.Ledger.BOfMaxBoundPrune

/-!
# BOf channel-count prune (PREP, do not submit until BOfMaxBoundPrune lands)

Consumer: bridge item (e) `m-f3191c395625` multiplicity channel prune.
A canonical word (strictly increasing channels, every entry `≥ 2`)
with every entry `≤ q` has at most `q - 1` channels; equivalently a
canonical word with at least `q` channels uses a channel `> q`.
Abstract list bound only; `m(B_k) = 7` all-k NOT claimed (refuted
k=61,64), no Step/Q(B)/Gamma/identification claim, Collatz not proved.
-/

namespace CollatzConjecture.BOfChannelCount

/-- Count bound: canonical word with entries in `[2, q]` has
length at most `q - 1`. -/
theorem length_add_one_le_of_le (pos : List ℕ) (q : ℕ) (hq : 2 ≤ q)
    (hpair : pos.Pairwise (· < ·)) (hge : ∀ x ∈ pos, 2 ≤ x)
    (hle : ∀ x ∈ pos, x ≤ q) :
    pos.length + 1 ≤ q := by
  have hnodup : pos.Nodup := hpair.imp (fun h => ne_of_lt h)
  have hsub : pos.toFinset ⊆ Finset.Icc 2 q := by
    intro x hx
    simp only [List.mem_toFinset] at hx
    exact Finset.mem_Icc.mpr ⟨hge x hx, hle x hx⟩
  have hcard : pos.toFinset.card ≤ (Finset.Icc 2 q).card :=
    Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup, Nat.card_Icc] at hcard
  omega

/-- Count prune: a canonical word with at least `q` channels uses
a channel exceeding `q`. -/
theorem exists_gt_of_length_le (pos : List ℕ) (q : ℕ) (hq : 2 ≤ q)
    (hpair : pos.Pairwise (· < ·)) (hge : ∀ x ∈ pos, 2 ≤ x)
    (hlen : q ≤ pos.length) :
    ∃ x ∈ pos, q < x := by
  by_contra h
  push_neg at h
  have := length_add_one_le_of_le pos q hq hpair hge h
  omega

end CollatzConjecture.BOfChannelCount
