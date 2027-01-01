import Collatz.Community.Ledger.PairedSignedLeak

/-!
# Missing indices on the rungs of a signed leak

Label core of anton's note n-c26424ce74, for any predicate `P` with `P n ↔ P (shortcutStep n)`.
`Missing P x` means `P x`, `P (3x)` and `¬P (6x+1)`.

* `minus_one`: `P (2^k y - 1) ↔ P (3^k y - 1)` (the odd run of `PairedHalfMerge`).
* `hit`: `P (y - 1) ↔ P (3y - 1)` when `y ≡ 3 (mod 4)`.
* `four_add_one`: `P (4x+1) ↔ P x` for odd `x`.
* `rung`: if `3x+1 = 2^n c` and `3^n c = 4r+1`, then `P (3x) ↔ P r` and `P (6x+1) ↔ P (9r+2)`.
  Hence `Missing P x ↔ P x ∧ P r ∧ ¬P (9r+2)` (`missing_iff`), and `4x+1` has rung `9r+2`
  (`ladder`). On the ladder `x_{j-1} = 4 x_j + 1` of anton's note, a rejected rung `r_{j-1}` above a
  paid rung `r_j` is a Missing index at `x_j` (`low_missing`).
* `missing_pair`: if `z ≡ 1 (mod 4)`, `81z-1` and `729z-1` are paid and `243z-5`, `729z-5` are
  rejected, then `32z-1` and `96z-1` are both Missing.
* `stop_missing`: at a stop `r = 4w+1` of `PairedSignedLeak` whose upper rung `9r+2` is paid and
  with `16w+5 = 81z`, the indices `32z-1` and `96z-1` are Missing.
-/

namespace CollatzConjecture.PairedSignedMissing

open PairedSignedLeak

variable {P : ℕ → Prop}

/-- Missing at `x`: `x` and `3x` paid, `6x+1` rejected. -/
def Missing (P : ℕ → Prop) (x : ℕ) : Prop := P x ∧ P (3 * x) ∧ ¬P (6 * x + 1)

theorem iter (i : Inv P) (k n : ℕ) : P (shortcutStep^[k] n) ↔ P n := by
  induction k generalizing n with
  | zero => exact Iff.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (shortcutStep n)).trans (i n).symm

/-- The odd run `2^k y - 1 ↦ 3^k y - 1`. -/
theorem minus_one (i : Inv P) (k y : ℕ) (p : 0 < y) : P (2 ^ k * y - 1) ↔ P (3 ^ k * y - 1) := by
  have h := iter i k (2 ^ k * y - 1)
  rw [PairedHalfMerge.odd_run k y p] at h
  exact h.symm

theorem hit (i : Inv P) {y : ℕ} (h : y % 4 = 3) : P (y - 1) ↔ P (3 * y - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, y = 4 * t + 3 := ⟨y / 4, by omega⟩
  have a : P (4 * t + 3 - 1) ↔ P (3 * t + 2) :=
    (ev i (show 4 * t + 3 - 1 = 2 * (2 * t + 1) by omega)).trans
      (od2 i (k := t) (b := 3 * t + 2) rfl rfl)
  have b : P (3 * (4 * t + 3) - 1) ↔ P (3 * t + 2) :=
    (ev i (show 3 * (4 * t + 3) - 1 = 2 * (6 * t + 4) by omega)).trans
      (ev i (show 6 * t + 4 = 2 * (3 * t + 2) by ring))
  exact a.trans b.symm

theorem four_add_one (i : Inv P) {x : ℕ} (o : x % 2 = 1) : P (4 * x + 1) ↔ P x := by
  have a : P (4 * x + 1) ↔ P (3 * x + 1) :=
    (od2 i (k := 2 * x) (b := 6 * x + 2) (by ring) (by ring)).trans
      (ev i (show 6 * x + 2 = 2 * (3 * x + 1) by ring))
  have b : P x ↔ P (3 * x + 1) :=
    (od i (b := (3 * x + 1) / 2) o (by omega)).trans
      (ev i (show 3 * x + 1 = 2 * ((3 * x + 1) / 2) by omega)).symm
  exact a.trans b.symm

/-- The two labels of an odd index `x` read on its rung `r`. -/
theorem rung (i : Inv P) {x n c r : ℕ} (hc : 0 < c) (e : 3 * x + 1 = 2 ^ n * c)
    (f : 3 ^ n * c = 4 * r + 1) : (P (3 * x) ↔ P r) ∧ (P (6 * x + 1) ↔ P (9 * r + 2)) := by
  constructor
  · have a := minus_one i n c hc
    rw [show 2 ^ n * c - 1 = 3 * x by omega, show 3 ^ n * c - 1 = 2 * (2 * r) by omega] at a
    exact a.trans ((ev i (a := 2 * (2 * r)) (b := 2 * r) rfl).trans (ev i (a := 2 * r) (b := r) rfl))
  · have s1 : P (6 * x + 1) ↔ P (9 * x + 2) := od2 i (k := 3 * x) (by ring) (by ring)
    have a := minus_one i n (3 * c) (by omega)
    have g1 : 2 ^ n * (3 * c) = 3 * (2 ^ n * c) := by ring
    have g2 : 3 ^ n * (3 * c) = 12 * r + 3 := by
      rw [show 3 ^ n * (3 * c) = 3 * (3 ^ n * c) by ring, f]
      ring
    rw [show 2 ^ n * (3 * c) - 1 = 9 * x + 2 by omega, g2] at a
    have h := hit i (y := 12 * r + 3) (by omega)
    rw [show 3 * (12 * r + 3) - 1 = 2 * (2 * (9 * r + 2)) by omega] at h
    exact s1.trans (a.trans (h.trans ((ev i (a := 2 * (2 * (9 * r + 2))) (b := 2 * (9 * r + 2)) rfl).trans
      (ev i (a := 2 * (9 * r + 2)) (b := 9 * r + 2) rfl))))

/-- Missing at `x` read on its rung. -/
theorem missing_iff (i : Inv P) {x n c r : ℕ} (hc : 0 < c) (e : 3 * x + 1 = 2 ^ n * c)
    (f : 3 ^ n * c = 4 * r + 1) : Missing P x ↔ P x ∧ P r ∧ ¬P (9 * r + 2) := by
  obtain ⟨a, b⟩ := rung i hc e f
  unfold Missing
  rw [a, b]

/-- The next index `4x+1` of the ladder has rung `9r+2`. -/
theorem ladder {x n c r : ℕ} (e : 3 * x + 1 = 2 ^ n * c) (f : 3 ^ n * c = 4 * r + 1) :
    3 * (4 * x + 1) + 1 = 2 ^ (n + 2) * c ∧ 3 ^ (n + 2) * c = 4 * (9 * r + 2) + 1 := by
  constructor
  · rw [pow_add]
    have : 3 * (4 * x + 1) + 1 = 4 * (3 * x + 1) := by ring
    rw [this, e]
    ring
  · rw [pow_add, show 3 ^ n * 3 ^ 2 * c = 9 * (3 ^ n * c) by ring, f]
    ring

/-- A rejected rung `9r+2` above a paid rung `r` gives a Missing index at the odd `x` of `r`,
whenever `x` is paid (on anton's ladder, `x ~ 4x+1 ~ … ~ t`). -/
theorem low_missing (i : Inv P) {x n c r : ℕ} (hc : 0 < c) (e : 3 * x + 1 = 2 ^ n * c)
    (f : 3 ^ n * c = 4 * r + 1) (px : P x) (pr : P r) (nr : ¬P (9 * r + 2)) : Missing P x :=
  (missing_iff i hc e f).mpr ⟨px, pr, nr⟩

/-- Two Missing indices from two paid and two rejected values at `D = 81z`. -/
theorem missing_pair (i : Inv P) {z : ℕ} (hz : z % 4 = 1) (p1 : P (81 * z - 1))
    (p9 : P (729 * z - 1)) (n3 : ¬P (243 * z - 5)) (n9 : ¬P (729 * z - 5)) :
    Missing P (32 * z - 1) ∧ Missing P (96 * z - 1) := by
  have z0 : 0 < z := by omega
  have h243 : P (243 * z - 1) ↔ P (729 * z - 1) := by
    have h := hit i (y := 243 * z) (by omega)
    rwa [show 3 * (243 * z) - 1 = 729 * z - 1 by omega] at h
  have mb : P (32 * z - 1) ↔ P (243 * z - 1) := by
    have a := minus_one i 5 z z0
    rwa [show (2 : ℕ) ^ 5 = 32 by norm_num, show (3 : ℕ) ^ 5 = 243 by norm_num] at a
  have md : P (96 * z - 1) ↔ P (729 * z - 1) := by
    have a := minus_one i 5 (3 * z) (by omega)
    rwa [show (2 : ℕ) ^ 5 * (3 * z) = 96 * z by ring,
      show (3 : ℕ) ^ 5 * (3 * z) = 729 * z by ring] at a
  have m36 : P (36 * z - 1) ↔ P (81 * z - 1) := by
    have a := minus_one i 2 (9 * z) (by omega)
    rwa [show (2 : ℕ) ^ 2 * (9 * z) = 36 * z by ring,
      show (3 : ℕ) ^ 2 * (9 * z) = 81 * z by ring] at a
  have m108 : P (108 * z - 1) ↔ P (243 * z - 1) := by
    have a := minus_one i 2 (27 * z) (by omega)
    rwa [show (2 : ℕ) ^ 2 * (27 * z) = 108 * z by ring,
      show (3 : ℕ) ^ 2 * (27 * z) = 243 * z by ring] at a
  have tb : P (3 * (32 * z - 1)) ↔ P (36 * z - 1) :=
    (od2 i (k := 48 * z - 2) (b := 144 * z - 4) (by omega) (by omega)).trans
      ((ev i (show 144 * z - 4 = 2 * (72 * z - 2) by omega)).trans
        (ev i (show 72 * z - 2 = 2 * (36 * z - 1) by omega)))
  have td : P (3 * (96 * z - 1)) ↔ P (108 * z - 1) :=
    (od2 i (k := 144 * z - 2) (b := 432 * z - 4) (by omega) (by omega)).trans
      ((ev i (show 432 * z - 4 = 2 * (216 * z - 2) by omega)).trans
        (ev i (show 216 * z - 2 = 2 * (108 * z - 1) by omega)))
  have sb : P (6 * (32 * z - 1) + 1) ↔ P (243 * z - 5) :=
    (od2 i (k := 96 * z - 3) (b := 288 * z - 7) (by omega) (by omega)).trans
      ((od2 i (k := 144 * z - 4) (b := 432 * z - 10) (by omega) (by omega)).trans
        ((ev i (show 432 * z - 10 = 2 * (216 * z - 5) by omega)).trans
          ((od2 i (k := 108 * z - 3) (b := 324 * z - 7) (by omega) (by omega)).trans
            ((od2 i (k := 162 * z - 4) (b := 486 * z - 10) (by omega) (by omega)).trans
              (ev i (show 486 * z - 10 = 2 * (243 * z - 5) by omega))))))
  have sd : P (6 * (96 * z - 1) + 1) ↔ P (729 * z - 5) :=
    (od2 i (k := 288 * z - 3) (b := 864 * z - 7) (by omega) (by omega)).trans
      ((od2 i (k := 432 * z - 4) (b := 1296 * z - 10) (by omega) (by omega)).trans
        ((ev i (show 1296 * z - 10 = 2 * (648 * z - 5) by omega)).trans
          ((od2 i (k := 324 * z - 3) (b := 972 * z - 7) (by omega) (by omega)).trans
            ((od2 i (k := 486 * z - 4) (b := 1458 * z - 10) (by omega) (by omega)).trans
              (ev i (show 1458 * z - 10 = 2 * (729 * z - 5) by omega))))))
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact mb.mpr (h243.mpr p9)
  · exact tb.mpr (m36.mpr p1)
  · exact fun h => n3 (sb.mp h)
  · exact md.mpr p9
  · exact td.mpr (m108.mpr (h243.mpr p9))
  · exact fun h => n9 (sd.mp h)

/-- At a stop `r = 4w+1` with paid upper rung `9r+2` and `D = 16w+5 = 81z`, both `32z-1` and
`96z-1` are Missing. -/
theorem stop_missing (i : Inv P) {w z : ℕ} (l : Leak P (4 * w + 1)) (s : P (4 * w))
    (up : P (9 * (4 * w + 1) + 2)) (hD : 16 * w + 5 = 81 * z) :
    Missing P (32 * z - 1) ∧ Missing P (96 * z - 1) := by
  obtain ⟨-, -, -, -, n48, n144⟩ := stop_labels i l s
  have p1 : P (81 * z - 1) := by
    rw [show 81 * z - 1 = 2 * (2 * (4 * w + 1)) by omega]
    exact (ev i (a := 2 * (2 * (4 * w + 1))) (b := 2 * (4 * w + 1)) rfl).mpr
      ((ev i (a := 2 * (4 * w + 1)) (b := 4 * w + 1) rfl).mpr l.paid)
  have p9 : P (729 * z - 1) := by
    rw [show 729 * z - 1 = 2 * (2 * (9 * (4 * w + 1) + 2)) by omega]
    exact (ev i (a := 2 * (2 * (9 * (4 * w + 1) + 2))) (b := 2 * (9 * (4 * w + 1) + 2)) rfl).mpr
      ((ev i (a := 2 * (9 * (4 * w + 1) + 2)) (b := 9 * (4 * w + 1) + 2) rfl).mpr up)
  have n3 : ¬P (243 * z - 5) := by
    rwa [show 243 * z - 5 = 48 * w + 10 by omega]
  have n9 : ¬P (729 * z - 5) := by
    rwa [show 729 * z - 5 = 144 * w + 40 by omega]
  exact missing_pair i (by omega) p1 p9 n3 n9

#print axioms iter
#print axioms minus_one
#print axioms hit
#print axioms four_add_one
#print axioms rung
#print axioms missing_iff
#print axioms ladder
#print axioms low_missing
#print axioms missing_pair
#print axioms stop_missing

end CollatzConjecture.PairedSignedMissing
