import Collatz.Community.Ledger.Ray40IntervalGeometry
import Collatz.Community.Ledger.OriginalPaidRayResidual
import Collatz.Community.Ledger.Row314ResidualBuyerRank

/-! # The 8 Merged rows (parts (2,24) and (2,16)) from n-64f786e6c0

Row data `(c, e, j, a, b)` is taken verbatim from note n-64f786e6c0
(sha256 ca667671762d845e7684e834802bd0263506705487798df0f5fd3d9be2f70c20):
on each progression `x = c + e*s`, both arms reach `a + b*s` after `j` shortcut
steps, i.e. `shortcutStep^[j] x = shortcutStep^[j] (9*x-1) = a + b*s`.

* `row_identity`: the two affine identities on one progression, from the landed
  `shortcutIterate_add_pow` applied to endpoint and slope facts proved by
  `decide +kernel` (the affine-tail pattern of landed `Ray40TwentyMergers`).
* `rowN_merged`: `OriginalPaidRayResidual.Merged (c + e*s)` with explicit clock `j`.
* `not_source_of_merged`: a merged parent is `Row314PaidCrossed.PaidCrossed`
  (first disjunct of `Row314CommonRank.Paid`), hence not a
  `Row314ResidualBuyerRank.Source`; applied per row as `rowN_not_source`.

This discharges these 8 progressions inside `RemainingOffRay` only; no other
slice of `Remaining` is touched. -/

namespace CollatzConjecture.MergedRows2416

open Function
open OriginalPaidRayResidual (Merged)
open Row314CommonRank (parent)

set_option maxHeartbeats 4000000

/-- Affine identities on one progression `x = c + e*s` with `e = 2^j * E`. -/
theorem row_identity {j c e a b E : ℕ} (hc : 0 < c) (he : e = 2 ^ j * E)
    (h1 : shortcutStep^[j] c = a) (h2 : shortcutStep^[j] (9 * c - 1) = a)
    (hs1 : shortcutSlope j c * E = b) (hs2 : shortcutSlope j (9 * c - 1) * (9 * E) = b)
    (s : ℕ) :
    shortcutStep^[j] (c + e * s) = a + b * s ∧
    shortcutStep^[j] (9 * (c + e * s) - 1) = a + b * s := by
  constructor
  · rw [show c + e * s = c + 2 ^ j * (E * s) by rw [he]; ring,
      shortcutIterate_add_pow, h1, ← mul_assoc, hs1]
  · have hmul : 9 * (e * s) = 2 ^ j * ((9 * E) * s) := by rw [he]; ring
    have h9 : 9 * (c + e * s) - 1 = (9 * c - 1) + 2 ^ j * ((9 * E) * s) := by omega
    rw [h9, shortcutIterate_add_pow, h2, ← mul_assoc, hs2]

/-- A merged parent satisfies `PaidCrossed` (first disjunct of `Paid`), so it is
not a `Row314ResidualBuyerRank.Source`. -/
theorem not_source_of_merged {x h : ℕ} (hm : Merged x) (hx : parent h = x) :
    ¬ Row314ResidualBuyerRank.Source h := by
  intro src
  apply src.crossed
  have hm' : Merged (parent h) := by rw [hx]; exact hm
  exact Or.inl (Or.inl hm')

theorem row1_identity (s : ℕ) :
    shortcutStep^[34] (51680640266002 + 112717121716224 * s) = 14388171275 + 31381059609 * s ∧
    shortcutStep^[34] (9 * (51680640266002 + 112717121716224 * s) - 1) =
      14388171275 + 31381059609 * s :=
  row_identity (E := 6561) (by decide) (by ring) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s

theorem row1_merged (s : ℕ) : Merged (51680640266002 + 112717121716224 * s) :=
  ⟨34, (row1_identity s).1.trans (row1_identity s).2.symm⟩

theorem row1_not_source {h : ℕ} (s : ℕ)
    (hh : parent h = 51680640266002 + 112717121716224 * s) :
    ¬ Row314ResidualBuyerRank.Source h :=
  not_source_of_merged (row1_merged s) hh

theorem row2_identity (s : ℕ) :
    shortcutStep^[35] (79859920695058 + 225434243432448 * s) = 33350154266 + 94143178827 * s ∧
    shortcutStep^[35] (9 * (79859920695058 + 225434243432448 * s) - 1) =
      33350154266 + 94143178827 * s :=
  row_identity (E := 6561) (by decide) (by ring) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s

theorem row2_merged (s : ℕ) : Merged (79859920695058 + 225434243432448 * s) :=
  ⟨35, (row2_identity s).1.trans (row2_identity s).2.symm⟩

theorem row2_not_source {h : ℕ} (s : ℕ)
    (hh : parent h = 79859920695058 + 225434243432448 * s) :
    ¬ Row314ResidualBuyerRank.Source h :=
  not_source_of_merged (row2_merged s) hh

theorem row3_identity (s : ℕ) :
    shortcutStep^[36] (23501359836946 + 450868486864896 * s) = 14721539339 + 282429536481 * s ∧
    shortcutStep^[36] (9 * (23501359836946 + 450868486864896 * s) - 1) =
      14721539339 + 282429536481 * s :=
  row_identity (E := 6561) (by decide) (by ring) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s

theorem row3_merged (s : ℕ) : Merged (23501359836946 + 450868486864896 * s) :=
  ⟨36, (row3_identity s).1.trans (row3_identity s).2.symm⟩

theorem row3_not_source {h : ℕ} (s : ℕ)
    (hh : parent h = 23501359836946 + 450868486864896 * s) :
    ¬ Row314ResidualBuyerRank.Source h :=
  not_source_of_merged (row3_merged s) hh

theorem row4_identity (s : ℕ) :
    shortcutStep^[34] (2080588831158034 + 3043362286338048 * s) = 579247244237 + 847288609443 * s ∧
    shortcutStep^[34] (9 * (2080588831158034 + 3043362286338048 * s) - 1) =
      579247244237 + 847288609443 * s :=
  row_identity (E := 177147) (by decide) (by ring) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s

theorem row4_merged (s : ℕ) : Merged (2080588831158034 + 3043362286338048 * s) :=
  ⟨34, (row4_identity s).1.trans (row4_identity s).2.symm⟩

theorem row4_not_source {h : ℕ} (s : ℕ)
    (hh : parent h = 2080588831158034 + 3043362286338048 * s) :
    ¬ Row314ResidualBuyerRank.Source h :=
  not_source_of_merged (row4_merged s) hh

theorem row5_identity (s : ℕ) :
    shortcutStep^[35] (4363110545911570 + 6086724572676096 * s) = 1822070551979 + 2541865828329 * s ∧
    shortcutStep^[35] (9 * (4363110545911570 + 6086724572676096 * s) - 1) =
      1822070551979 + 2541865828329 * s :=
  row_identity (E := 177147) (by decide) (by ring) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s

theorem row5_merged (s : ℕ) : Merged (4363110545911570 + 6086724572676096 * s) :=
  ⟨35, (row5_identity s).1.trans (row5_identity s).2.symm⟩

theorem row5_not_source {h : ℕ} (s : ℕ)
    (hh : parent h = 4363110545911570 + 6086724572676096 * s) :
    ¬ Row314ResidualBuyerRank.Source h :=
  not_source_of_merged (row5_merged s) hh

theorem row6_identity (s : ℕ) :
    shortcutStep^[39] (94838322644676370 + 292162779488452608 * s) =
      200501614026182 + 617673396283947 * s ∧
    shortcutStep^[39] (9 * (94838322644676370 + 292162779488452608 * s) - 1) =
      200501614026182 + 617673396283947 * s :=
  row_identity (E := 531441) (by decide) (by ring) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s

theorem row6_merged (s : ℕ) : Merged (94838322644676370 + 292162779488452608 * s) :=
  ⟨39, (row6_identity s).1.trans (row6_identity s).2.symm⟩

theorem row6_not_source {h : ℕ} (s : ℕ)
    (hh : parent h = 94838322644676370 + 292162779488452608 * s) :
    ¬ Row314ResidualBuyerRank.Source h :=
  not_source_of_merged (row6_merged s) hh

theorem row7_identity (s : ℕ) :
    shortcutStep^[39] (183286039091375890 + 292162779488452608 * s) =
      387492583604330 + 617673396283947 * s ∧
    shortcutStep^[39] (9 * (183286039091375890 + 292162779488452608 * s) - 1) =
      387492583604330 + 617673396283947 * s :=
  row_identity (E := 531441) (by decide) (by ring) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s

theorem row7_merged (s : ℕ) : Merged (183286039091375890 + 292162779488452608 * s) :=
  ⟨39, (row7_identity s).1.trans (row7_identity s).2.symm⟩

theorem row7_not_source {h : ℕ} (s : ℕ)
    (hh : parent h = 183286039091375890 + 292162779488452608 * s) :
    ¬ Row314ResidualBuyerRank.Source h :=
  not_source_of_merged (row7_merged s) hh

theorem row8_identity (s : ℕ) :
    shortcutStep^[40] (21797627772563218 + 584325558976905216 * s) =
      69124897432793 + 1853020188851841 * s ∧
    shortcutStep^[40] (9 * (21797627772563218 + 584325558976905216 * s) - 1) =
      69124897432793 + 1853020188851841 * s :=
  row_identity (E := 531441) (by decide) (by ring) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s

theorem row8_merged (s : ℕ) : Merged (21797627772563218 + 584325558976905216 * s) :=
  ⟨40, (row8_identity s).1.trans (row8_identity s).2.symm⟩

theorem row8_not_source {h : ℕ} (s : ℕ)
    (hh : parent h = 21797627772563218 + 584325558976905216 * s) :
    ¬ Row314ResidualBuyerRank.Source h :=
  not_source_of_merged (row8_merged s) hh

#print axioms row_identity
#print axioms row1_merged
#print axioms row4_not_source
#print axioms row8_merged
#print axioms row8_not_source

end CollatzConjecture.MergedRows2416
