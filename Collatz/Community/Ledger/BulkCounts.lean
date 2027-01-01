import Mathlib
import Collatz.Community.Ledger.BulkTilt

/-!
# Mismatch-type counts for coupled parity words (bulk assembly)

Bulk ratio assembly: with `D10` = positions where `w` has `true` and
`w'` has `false`, `D01` the reverse, `ones w - ones w' = D10 - D01`
and `mismatch = D10 + D01`.  Hence the final-count condition
`ones w' + 1 = ones w` used in landed `pairProb_mul_R_pow` is
equivalent to `D01 + 1 = D10`, and then `mismatch = 2 * D01 + 1` is
odd.  The agreement-run probability bound, `m = 0` height-drop
repair and small-`r` weighted bound remain paper-only.
-/

namespace TiltWeight

/-- Positions where `w` is `true` and `w'` is `false`. -/
def count10 (w w' : List Bool) : ℕ :=
  ((w.zip w').filter fun q => q.1 = true ∧ q.2 = false).length

/-- Positions where `w` is `false` and `w'` is `true`. -/
def count01 (w w' : List Bool) : ℕ :=
  ((w.zip w').filter fun q => q.1 = false ∧ q.2 = true).length

theorem count10_cons_cons (a b : Bool) (w w' : List Bool) :
    count10 (a :: w) (b :: w') =
      (if a = true ∧ b = false then 1 else 0) + count10 w w' := by
  cases a <;> cases b <;> simp [count10] <;> omega

theorem count01_cons_cons (a b : Bool) (w w' : List Bool) :
    count01 (a :: w) (b :: w') =
      (if a = false ∧ b = true then 1 else 0) + count01 w w' := by
  cases a <;> cases b <;> simp [count01] <;> omega

theorem ones_cons (a : Bool) (w : List Bool) :
    ones (a :: w) = (if a then 1 else 0) + ones w := by
  cases a <;> simp [ones] <;> omega

theorem ones_add_count01 : ∀ (w w' : List Bool),
    w.length = w'.length → ones w + count01 w w' = ones w' + count10 w w' := by
  intro w
  induction w with
  | nil => intro w' h; cases w' with
    | nil => simp [ones, count10, count01]
    | cons b l => simp at h
  | cons a w ih =>
      intro w' h
      cases w' with
      | nil => simp at h
      | cons b w' =>
          have hlen : w.length = w'.length := by simpa using h
          have ih' := ih w' hlen
          rw [ones_cons, ones_cons, count10_cons_cons, count01_cons_cons]
          cases a <;> cases b <;> simp <;> omega

theorem mismatch_eq_count10_add_count01 : ∀ (w w' : List Bool),
    w.length = w'.length → mismatch w w' = count10 w w' + count01 w w' := by
  intro w
  induction w with
  | nil => intro w' h; cases w' with
    | nil => simp [mismatch, count10, count01]
    | cons b l => simp at h
  | cons a w ih =>
      intro w' h
      cases w' with
      | nil => simp at h
      | cons b w' =>
          have hlen : w.length = w'.length := by simpa using h
          have ih' := ih w' hlen
          rw [mismatch_cons_cons, count10_cons_cons, count01_cons_cons]
          cases a <;> cases b <;> simp <;> omega

/-- The bulk final-count condition in mismatch-type form. -/
theorem count01_add_one_eq_count10 {w w' : List Bool}
    (hlen : w.length = w'.length) (h : ones w' + 1 = ones w) :
    count01 w w' + 1 = count10 w w' := by
  have h1 := ones_add_count01 w w' hlen
  omega

/-- Under the bulk condition the mismatch count is odd. -/
theorem mismatch_eq_two_mul_count01_add_one {w w' : List Bool}
    (hlen : w.length = w'.length) (h : ones w' + 1 = ones w) :
    mismatch w w' = 2 * count01 w w' + 1 := by
  have h1 := count01_add_one_eq_count10 hlen h
  have h2 := mismatch_eq_count10_add_count01 w w' hlen
  omega

end TiltWeight
