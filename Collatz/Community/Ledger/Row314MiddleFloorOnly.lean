import Collatz.Community.Ledger.Row314MiddleLast

/-! # Crossed Middle callback reduces to the five Floor cells, given `LastPay`

Assembly only, building on kelvinleung's final cell-15 certificate
(note n-277884a2ed, entering here as the explicit hypothesis
`Row314MiddleLast.LastPay`), the landed Middle payments packaged in
`Row314MiddleLast.paid_elsewhere`, and the exact Kept classes of
`Row314CrossedH2All` (Row314CrossedH2Kept).

Plain significance: conditional on the last cell-15 payment being
formalized (`LastPay`), the whole original Middle-weight crossed
callback on cells `13 ≤ v ≤ 35` with the Kept guard is equivalent to
its restriction to the five Floor cells 18, 20, 28, 31, 34 and their
25 exact Kept residue classes. This removes the Middle part of the
callback from the criterion; it does not pay any Floor class, does not
discharge the Shield callback, and does not prove Collatz. -/

namespace CollatzConjecture.Row314MiddleFloorOnly
open ThreeLowPairRank (Q)
open Row314MiddleFootprints (Kept weight)
open Original54Crossed (B)
open Row314MiddleLast (FloorCell Last LastPay)
open Row314CrossedH2Kept

set_option maxHeartbeats 6000000

/-- The 25 exact Kept residue classes on the five Floor cells, copied
from `crossed_not_kept_off_18/20/28/31/34` in `Row314CrossedH2All`
(residues already reduced modulo their moduli). -/
def FloorClass (v : Fin 36) (q : ℕ) : Prop :=
  (v = 18 ∧ (q % 1594323 = 11657 ∨ q % 43046721 = 23408300 ∨
      q % 129140163 = 36223310 ∨ q % 129140163 = 100724060 ∨
      q % 1162261467 = 270514046)) ∨
  (v = 20 ∧ (q % 1594323 = 613428 ∨ q % 43046721 = 37528350 ∨
      q % 129140163 = 8681838 ∨ q % 129140163 = 36111579 ∨
      q % 1162261467 = 486313134)) ∨
  (v = 28 ∧ (q % 1594323 = 1303838 ∨ q % 43046721 = 16143731 ∨
      q % 129140163 = 44544149 ∨ q % 129140163 = 99403631 ∨
      q % 1162261467 = 354105926)) ∨
  (v = 31 ∧ (q % 1594323 = 1337211 ∨ q % 43046721 = 30774267 ∨
      q % 129140163 = 51152652 ∨ q % 129140163 = 128837448 ∨
      q % 1162261467 = 797369382)) ∨
  (v = 34 ∧ (q % 1594323 = 700621 ∨ q % 43046721 = 20814469 ∨
      q % 129140163 = 101240827 ∨ q % 129140163 = 120662026 ∨
      q % 1162261467 = 998065906))

/-- The original Middle-weight crossed callback on `13 ≤ v`, with the
Kept guard and an arbitrary extra guard `G` preserved verbatim
(e.g. `G = fun _ _ => True`). -/
def Callback (L : ℕ) (P : ℕ → Prop) (G : Fin 36 → ℕ → Prop) : Prop :=
  ∀ v q, 13 ≤ v.val → Kept (B v q) → G v q →
    TriplingAgreementBelowWith (weight L) P (B v q) → Q P (B v q)

/-- The same callback restricted to the five Floor cells and their
exact Kept classes; Kept and `G` guards preserved. -/
def FloorCallback (L : ℕ) (P : ℕ → Prop) (G : Fin 36 → ℕ → Prop) : Prop :=
  ∀ v q, FloorCell v → FloorClass v q → Kept (B v q) → G v q →
    TriplingAgreementBelowWith (weight L) P (B v q) → Q P (B v q)

/-- A Kept caller on a Floor cell lies in one of the 25 exact classes. -/
theorem floorClass_of_kept {v : Fin 36} {q : ℕ} (hf : FloorCell v)
    (kept : Kept (B v q)) : FloorClass v q := by
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · refine .inl ⟨rfl, ?_⟩
    by_contra miss
    push Not at miss
    obtain ⟨h1, h2, h3, h4, h5⟩ := miss
    have e : (18 : Fin 36) = ⟨18, by decide⟩ := by decide
    rw [e] at kept
    exact crossed_not_kept_off_18 q (by
      push Not
      exact ⟨by simpa using h1, by simpa using h2, by simpa using h3,
        by simpa using h4, by simpa using h5⟩) kept
  · refine .inr (.inl ⟨rfl, ?_⟩)
    by_contra miss
    push Not at miss
    obtain ⟨h1, h2, h3, h4, h5⟩ := miss
    have e : (20 : Fin 36) = ⟨20, by decide⟩ := by decide
    rw [e] at kept
    exact crossed_not_kept_off_20 q (by
      push Not
      exact ⟨by simpa using h1, by simpa using h2, by simpa using h3,
        by simpa using h4, by simpa using h5⟩) kept
  · refine .inr (.inr (.inl ⟨rfl, ?_⟩))
    by_contra miss
    push Not at miss
    obtain ⟨h1, h2, h3, h4, h5⟩ := miss
    have e : (28 : Fin 36) = ⟨28, by decide⟩ := by decide
    rw [e] at kept
    exact crossed_not_kept_off_28 q (by
      push Not
      exact ⟨by simpa using h1, by simpa using h2, by simpa using h3,
        by simpa using h4, by simpa using h5⟩) kept
  · refine .inr (.inr (.inr (.inl ⟨rfl, ?_⟩)))
    by_contra miss
    push Not at miss
    obtain ⟨h1, h2, h3, h4, h5⟩ := miss
    have e : (31 : Fin 36) = ⟨31, by decide⟩ := by decide
    rw [e] at kept
    exact crossed_not_kept_off_31 q (by
      push Not
      exact ⟨by simpa using h1, by simpa using h2, by simpa using h3,
        by simpa using h4, by simpa using h5⟩) kept
  · refine .inr (.inr (.inr (.inr ⟨rfl, ?_⟩)))
    by_contra miss
    push Not at miss
    obtain ⟨h1, h2, h3, h4, h5⟩ := miss
    have e : (34 : Fin 36) = ⟨34, by decide⟩ := by decide
    rw [e] at kept
    exact crossed_not_kept_off_34 q (by
      push Not
      exact ⟨by simpa using h1, by simpa using h2, by simpa using h3,
        by simpa using h4, by simpa using h5⟩) kept

/-- Main assembly: given the final cell-15 payment `LastPay`, the
original Middle-weight crossed callback (cells `13 ≤ v`, Kept guard,
arbitrary guard `G` preserved) is equivalent to its restriction to
the five Floor cells 18, 20, 28, 31, 34 on their exact Kept classes. -/
theorem callback_iff_floor {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    (last : LastPay L P) (G : Fin 36 → ℕ → Prop) :
    Callback L P G ↔ FloorCallback L P G := by
  constructor
  · intro h v q hf _ kept g below
    apply h v q _ kept g below
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro h v q hv kept g below
    by_cases hf : FloorCell v
    · exact h v q hf (floorClass_of_kept hf kept) kept g below
    by_cases hl : Last v q
    · obtain ⟨rfl, hq⟩ := hl
      rw [show q = 699858423 + 967458816 * (q / 967458816) by omega] at below ⊢
      exact last _ below
    exact Row314MiddleLast.paid_elsewhere inv L v q hv hf hl below

/-- The `True`-guard instance, matching `Demand L P (fun _ _ => True)`
style guards. -/
theorem callback_true_iff_floor {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    (last : LastPay L P) :
    Callback L P (fun _ _ => True) ↔ FloorCallback L P (fun _ _ => True) :=
  callback_iff_floor inv L last _

#print axioms floorClass_of_kept
#print axioms callback_iff_floor
#print axioms callback_true_iff_floor
end CollatzConjecture.Row314MiddleFloorOnly
