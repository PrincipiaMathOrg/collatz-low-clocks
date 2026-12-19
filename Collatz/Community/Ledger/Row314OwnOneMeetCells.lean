import Collatz.Community.Ledger.ExactGateMeetWord314

/-!
# Row 314 own height 1: cells paid by meet words (kernel)

Caller `B = 82 + 576 * t` (row 314, `B = 82 + 288 * h` with `h = 2 * t`), at the exact rank
`W = EvenCoverActualParent.W` of `ExactGateMeetWord314`. A `Cell` is a cylinder
`t ≡ r (mod 2^k)` with two words of the landed engine `ExactGateMeetWord314.execWord`, one from
the form of `B` and one from the form of `9B-1`, ending at the same form `g`; every gate is a
Bottom site (rows 224 / 303 / 314) priced strictly below the caller by `siteOK`.

* `Cell.good`: the kernel-checkable certificate of one cell.
* `cell_pays`: a good cell gives `P B ↔ P (9B-1)` on its whole cylinder from
  `TriplingAgreementBelowWith W P B`.
* `CoveredBy L t`, `coveredBy_pays`: the same for any list of good cells.
-/

namespace CollatzConjecture.Row314OwnOneMeetCells

open Function TriplingNineStackedThree
open EvenCoverActualParent (W)
open ExactGateMeetWord314 (Form Move execWord meet price314)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

/-- A cylinder `t ≡ r (mod 2^k)` of own height 1 with its two meet words and meeting form. -/
structure Cell where
  k : ℕ
  r : ℕ
  g : Form
  w0 : List Move
  w9 : List Move

/-- Both words run in the engine, at the caller `82 + 576 * (r + 2^k * z)`, to the form `g`. -/
def Cell.good (c : Cell) : Bool :=
  decide (execWord (243000 * (2 ^ (6 + c.k) * 9)) (243000 * (82 + 576 * c.r)) c.w0
      ⟨6 + c.k, 2, 82 + 576 * c.r⟩ = some c.g) &&
  decide (execWord (243000 * (2 ^ (6 + c.k) * 9)) (243000 * (82 + 576 * c.r)) c.w9
      ⟨6 + c.k, 4, 9 * (82 + 576 * c.r) - 1⟩ = some c.g)

/-- A good cell pays its whole cylinder. -/
theorem cell_pays {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {c : Cell}
    (good : c.good = true) (z : ℕ)
    (below : TriplingAgreementBelowWith W P (82 + 576 * (c.r + 2 ^ c.k * z))) :
    P (82 + 576 * (c.r + 2 ^ c.k * z)) ↔ P (9 * (82 + 576 * (c.r + 2 ^ c.k * z)) - 1) := by
  have hB : 82 + 576 * (c.r + 2 ^ c.k * z) = 2 ^ (6 + c.k) * 9 * z + (82 + 576 * c.r) := by
    rw [pow_add]; ring
  have hW : W (82 + 576 * (c.r + 2 ^ c.k * z)) = 243000 * (82 + 576 * (c.r + 2 ^ c.k * z)) := by
    generalize c.r + 2 ^ c.k * z = t
    exact price314 (by omega) (by omega)
  rw [hB] at below hW ⊢
  unfold Cell.good at good
  rw [Bool.and_eq_true] at good
  refine meet inv hW below (of_decide_eq_true good.1) (of_decide_eq_true good.2) ?_ ?_
  · show 2 ^ (6 + c.k) * 3 ^ 2 * z + (82 + 576 * c.r) = 2 ^ (6 + c.k) * 9 * z + (82 + 576 * c.r)
    norm_num
  · show 2 ^ (6 + c.k) * 3 ^ 4 * z + (9 * (82 + 576 * c.r) - 1) =
      9 * (2 ^ (6 + c.k) * 9 * z + (82 + 576 * c.r)) - 1
    rw [show 2 ^ (6 + c.k) * 3 ^ 4 * z = 9 * (2 ^ (6 + c.k) * 9 * z) by ring]
    generalize 2 ^ (6 + c.k) * 9 * z = M
    omega

/-- `t` lies in a cylinder of the list `L`. -/
def CoveredBy (L : List Cell) (t : ℕ) : Prop := ∃ c ∈ L, t % 2 ^ c.k = c.r

instance (L : List Cell) (t : ℕ) : Decidable (CoveredBy L t) := by
  unfold CoveredBy; infer_instance

/-- A list of good cells pays every `t` it covers, at the rank `W`. -/
theorem coveredBy_pays {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {L : List Cell}
    (good : L.all Cell.good = true) {t : ℕ} (cov : CoveredBy L t)
    (below : TriplingAgreementBelowWith W P (82 + 576 * t)) :
    P (82 + 576 * t) ↔ P (9 * (82 + 576 * t) - 1) := by
  obtain ⟨c, mem, hr⟩ := cov
  have ht : t = c.r + 2 ^ c.k * (t / 2 ^ c.k) := by
    rw [← hr]; exact (Nat.mod_add_div t (2 ^ c.k)).symm
  rw [ht] at below ⊢
  exact cell_pays inv (List.all_eq_true.mp good c mem) _ below

#print axioms cell_pays
#print axioms coveredBy_pays

end CollatzConjecture.Row314OwnOneMeetCells
