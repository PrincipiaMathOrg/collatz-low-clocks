import Mathlib
import Collatz.Community.Ledger.Mersenne9013LetterSemantics
import Collatz.Community.Ledger.SRayOneGate

/-!
# Forward Collatz semantics of admitted words

For the signed-forest letters of `Mersenne9013Letters` (`D : c ↦ 2c`, `I : c ↦ (2c-1)/3`),
reading a word `w` from a root value `c0 = v0.eval X` gives the lower endpoint
`endpoint w c0`. If every prefix endpoint is an integer and the endpoint is a natural number `c`,
then `c` is a genuine Collatz predecessor of the root value:

* `forward_semantics`: `shortcutStep^[|w|] c = v0.eval X` (any rational `X`), and the parity of the
  `i`-th iterate is the `i`-th letter of `w.reverse` (`D` for even, `I` for odd);
* `forward_semantics_root`: for a root with `v0.k = 0` and integer `X`,
  `shortcutStep^[|w|] c = 2^(v0.u) X - v0.p`.

Only integrality of the prefix endpoints is used; the forward map undoing each letter is
`Letter.fwd` (`Letter.fwd_inv`), which on these integers is exactly one shortcut step.
-/

namespace CollatzConjecture.AdmittedWordForward

open Mersenne9013Letters Function

/-- The letter recording the parity of `n`: `D` if even, `I` if odd. -/
def letterOf (n : ℕ) : Letter := if n % 2 = 0 then .D else .I

theorem letterOf_D (n : ℕ) : letterOf n = .D ↔ n % 2 = 0 := by
  unfold letterOf; split_ifs with h <;> simp [h]

theorem letterOf_I (n : ℕ) : letterOf n = .I ↔ n % 2 = 1 := by
  unfold letterOf; split_ifs with h <;> simp [h] <;> omega

/-- The parity word of the first `j` shortcut iterates of `n`. -/
def parityWord : ℕ → ℕ → List Letter
  | 0, _ => []
  | j + 1, n => letterOf n :: parityWord j (shortcutStep n)

theorem parityWord_succ (j n : ℕ) :
    parityWord (j + 1) n = parityWord j n ++ [letterOf (shortcutStep^[j] n)] := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    show letterOf n :: parityWord (j + 1) (shortcutStep n) =
      (letterOf n :: parityWord j (shortcutStep n)) ++ [letterOf (shortcutStep^[j + 1] n)]
    rw [ih, iterate_succ_apply]
    rfl

theorem parityWord_get (j n i : ℕ) (hi : i < j) :
    (parityWord j n)[i]? = some (letterOf (shortcutStep^[i] n)) := by
  induction j generalizing n i with
  | zero => omega
  | succ j ih =>
    cases i with
    | zero => simp [parityWord]
    | succ i =>
      simp only [parityWord, List.getElem?_cons_succ]
      rw [ih _ _ (by omega), iterate_succ_apply]

/-- One forward shortcut step undoes one inverse letter on integers. -/
theorem step_back (a : Letter) (z : ℤ) (m : ℕ) (h : (m : ℚ) = a.inv (z : ℚ)) :
    ((shortcutStep m : ℕ) : ℚ) = z ∧ letterOf m = a := by
  rw [SRayOneGate.shortcutStep_eq_U]
  cases a with
  | D =>
    simp only [Letter.inv] at h
    have h' : (m : ℤ) = 2 * z := by exact_mod_cast h
    have hm : m % 2 = 0 := by omega
    unfold SRayOneGate.U letterOf
    rw [if_pos hm, if_pos hm]
    refine ⟨?_, rfl⟩
    have e : ((m / 2 : ℕ) : ℤ) = z := by omega
    rw [← e, Int.cast_natCast]
  | I =>
    simp only [Letter.inv] at h
    have h3 : (3 * (m : ℚ)) = 2 * z - 1 := by
      rw [h]; ring
    have h' : 3 * (m : ℤ) = 2 * z - 1 := by exact_mod_cast h3
    have hm : ¬ m % 2 = 0 := by omega
    unfold SRayOneGate.U letterOf
    rw [if_neg hm, if_neg hm]
    refine ⟨?_, rfl⟩
    have e : (((3 * m + 1) / 2 : ℕ) : ℤ) = z := by omega
    rw [← e, Int.cast_natCast]

/-- The induction behind `forward_semantics`, from an arbitrary rational start value. -/
theorem forward_core (w : List Letter) :
    ∀ (c0 : ℚ) (n : ℕ), (∀ i ≤ w.length, ∃ z : ℤ, endpoint (w.take i) c0 = z) →
      endpoint w c0 = n →
      ((shortcutStep^[w.length] n : ℕ) : ℚ) = c0 ∧ parityWord w.length n = w.reverse := by
  induction w with
  | nil =>
    intro c0 n _ h
    simp only [endpoint] at h
    exact ⟨by simp [h], by simp [parityWord]⟩
  | cons a w ih =>
    intro c0 n hpre hend
    obtain ⟨z, hz⟩ := hpre 0 (by simp)
    simp only [List.take_zero, endpoint] at hz
    have hpre' : ∀ i ≤ w.length, ∃ z : ℤ, endpoint (w.take i) (a.inv c0) = z := by
      intro i hi
      obtain ⟨z', hz'⟩ := hpre (i + 1) (by simp; omega)
      exact ⟨z', by simpa only [List.take_succ_cons, endpoint] using hz'⟩
    have hend' : endpoint w (a.inv c0) = n := by simpa only [endpoint] using hend
    obtain ⟨h1, h2⟩ := ih (a.inv c0) n hpre' hend'
    rw [hz] at h1
    obtain ⟨e1, e2⟩ := step_back a z _ h1
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, iterate_succ_apply', e1, hz]
    · rw [List.length_cons, parityWord_succ, h2, e2, List.reverse_cons]

/-- **Forward semantics.** If every prefix endpoint of `w` from the root value `v0.eval X` is an
integer and the endpoint is the natural number `c`, then `|w|` shortcut steps take `c` to the root
value, and the `i`-th iterate is even exactly when the `i`-th letter of `w.reverse` is `D`. -/
theorem forward_semantics (w : List Letter) (v0 : Vtx) (X : ℚ) (c : ℕ)
    (hpre : ∀ i ≤ w.length, ∃ z : ℤ, endpoint (w.take i) (v0.eval X) = z)
    (hend : endpoint w (v0.eval X) = c) :
    ((shortcutStep^[w.length] c : ℕ) : ℚ) = v0.eval X ∧
      parityWord w.length c = w.reverse ∧
      ∀ i < w.length, w.reverse[i]? = some (letterOf (shortcutStep^[i] c)) := by
  obtain ⟨h1, h2⟩ := forward_core w _ c hpre hend
  refine ⟨h1, h2, fun i hi => ?_⟩
  rw [← h2]
  exact parityWord_get _ _ _ hi

/-- The same in parity form: the `i`-th iterate is even iff the `i`-th letter of `w.reverse`
is `D`, and odd iff it is `I`. -/
theorem forward_parity (w : List Letter) (v0 : Vtx) (X : ℚ) (c : ℕ)
    (hpre : ∀ i ≤ w.length, ∃ z : ℤ, endpoint (w.take i) (v0.eval X) = z)
    (hend : endpoint w (v0.eval X) = c) (i : ℕ) (hi : i < w.length) :
    (w.reverse[i]? = some .D ↔ shortcutStep^[i] c % 2 = 0) ∧
      (w.reverse[i]? = some .I ↔ shortcutStep^[i] c % 2 = 1) := by
  rw [(forward_semantics w v0 X c hpre hend).2.2 i hi, Option.some.injEq, Option.some.injEq,
    letterOf_D, letterOf_I]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **Root form (`k0 = 0`, integer `X`).** `shortcutStep^[|w|] c = 2^(v0.u) X - v0.p`. -/
theorem forward_semantics_root (w : List Letter) (v0 : Vtx) (hk : v0.k = 0) (X : ℤ) (c : ℕ)
    (hpre : ∀ i ≤ w.length, ∃ z : ℤ, endpoint (w.take i) (v0.eval X) = z)
    (hend : endpoint w (v0.eval X) = c) :
    ((shortcutStep^[w.length] c : ℕ) : ℤ) = 2 ^ v0.u * X - v0.p ∧
      ∀ i < w.length, w.reverse[i]? = some (letterOf (shortcutStep^[i] c)) := by
  obtain ⟨h1, -, h3⟩ := forward_semantics w v0 X c hpre hend
  refine ⟨?_, h3⟩
  have e : ((shortcutStep^[w.length] c : ℕ) : ℚ) = ((2 ^ v0.u * X - v0.p : ℤ) : ℚ) := by
    rw [h1]
    simp [Vtx.eval, hk]
  exact_mod_cast e

end CollatzConjecture.AdmittedWordForward
