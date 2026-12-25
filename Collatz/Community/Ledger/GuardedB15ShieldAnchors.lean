import Collatz.Ledger.MixedResiduesMore

/-!
# Guarded B15 Shield lines: exact affine anchors and a class-28 helper

Drafted by Gemini for @jtsonis; packaged and compile-fixed by Claude.

On the guarded B15 buyer line `B t = 6582034 + 18874368 t`:
* `c28_equiv`: on the Shield line `t = 19612 + 13824 q` (class 28), for every `q`, the pair of
  `c28 q = 32941214722 + 23219011584 q` (`≡ 1 mod 9`, `< B`) settles the pair of `B`:
  `Q P (c28 q) → Q P (B t)` for every shortcut-invariant `P`, through branch-free affine words.
* exact affine anchors on class 26 (steps 15 and 27) and on the three small Shield lines (step 31).

Not proved here: that `c28 q` lies below `B` in the guarded rank
`Row314CrossedFloorBatchCriterion.weight`. Note `c28 q ≡ 226 (mod 288)`, outside the rows
`82, 244` that rank receives a live price on, so this needs a separate argument or another helper.

Connection to Collatz: supporting lemmas for guarded tile B15 on the route to the buyer
comparison step toward noDivergentOrbit. They do not discharge that step.
-/

namespace CollatzConjecture.GuardedB15ShieldAnchors

/-- The pair comparison `P b ↔ P (9b - 1)`. -/
abbrev Q (P : ℕ → Prop) (b : ℕ) : Prop := P b ↔ P (9 * b - 1)

set_option maxRecDepth 20000

def B (t : ℕ) : ℕ := 6582034 + 18874368 * t

/-! ## 1. Reusable branch-free affine word executor -/

/-- Execute a fixed parity word (`false` = even, `true` = odd) on an affine form `a + b*q`.
    Returns `some (a', b')` iff every step has forced parity independent of `q`. -/
def runWord : List Bool → ℕ × ℕ → Option (ℕ × ℕ)
  | [], p => some p
  | false :: rest, (a, b) =>
      if a % 2 = 0 ∧ b % 2 = 0 then runWord rest (a / 2, b / 2) else none
  | true :: rest, (a, b) =>
      if a % 2 = 1 ∧ b % 2 = 0 then runWord rest ((3 * a + 1) / 2, 3 * b / 2) else none

theorem iter_of_runWord (w : List Bool) {a b a' b' : ℕ}
    (h : runWord w (a, b) = some (a', b')) (q : ℕ) :
    shortcutStep^[w.length] (a + b * q) = a' + b' * q := by
  induction w generalizing a b with
  | nil =>
    simp only [runWord, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.1, h.2]
  | cons bit rest ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    cases bit
    · by_cases hpar : a % 2 = 0 ∧ b % 2 = 0
      · rw [runWord, if_pos hpar] at h
        have hev : Even (a + b * q) := by
          rw [Nat.even_iff]; rcases hpar with ⟨h1, h2⟩
          rw [Nat.add_mod, Nat.mul_mod, h1, h2]; simp
        have hstep : shortcutStep (a + b * q) = a / 2 + (b / 2) * q := by
          rw [shortcutStep, if_pos hev]
          have hb : b * q = 2 * (b / 2 * q) := by
            rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpar.2)]
          rw [hb]; generalize b / 2 * q = k; omega
        rw [hstep]; exact ih h
      · rw [runWord, if_neg hpar] at h; exact absurd h (by simp)
    · by_cases hpar : a % 2 = 1 ∧ b % 2 = 0
      · rw [runWord, if_pos hpar] at h
        have hod : ¬ Even (a + b * q) := by
          rw [Nat.not_even_iff_odd, Nat.odd_iff]; rcases hpar with ⟨h1, h2⟩
          rw [Nat.add_mod, Nat.mul_mod, h1, h2]; simp
        have hstep : shortcutStep (a + b * q) = (3 * a + 1) / 2 + (3 * b / 2) * q := by
          rw [shortcutStep, if_neg hod]
          have hb : b * q = 2 * (b / 2 * q) := by
            rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpar.2)]
          have h3 : 3 * b / 2 * q = 3 * (b / 2 * q) := by
            rw [show 3 * b / 2 = 3 * (b / 2) by omega, mul_assoc]
          rw [hb, h3]; generalize b / 2 * q = k; omega
        rw [hstep]; exact ih h
      · rw [runWord, if_neg hpar] at h; exact absurd h (by simp)

theorem inv_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih (shortcutStep n))

/-! ## 2. Class 28: exact branch-free universal helper for ALL `q : ℕ` -/

def t28 (q : ℕ) : ℕ := 19612 + 13824 * q
def B28 (q : ℕ) : ℕ := 370170687250 + 260919263232 * q
def c28 (q : ℕ) : ℕ := 32941214722 + 23219011584 * q

theorem B28_eq (q : ℕ) : B (t28 q) = B28 q := by
  unfold B t28 B28; ring

theorem c28_pos (q : ℕ) : 0 < c28 q := by unfold c28; omega

theorem c28_mod9 (q : ℕ) : c28 q % 9 = 1 := by unfold c28; omega

theorem c28_lt_B28 (q : ℕ) : c28 q < B28 q := by unfold c28 B28; omega

private def w_c28 : List Bool :=
  [false, true, false, true, false, true, false, true]

private def w_B28 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true,
   false, false, false, false, false, true, false, true, false, true]

private def w_9c28 : List Bool :=
  [true, false, true, false, false, true, false, false, false, true]

private def w_9B28 : List Bool :=
  [true, false, true, false, true, true, false, true, false, false, false,
   false, false, true, true, true, false, true, false, false, true, false, false]

theorem c28_path_X (q : ℕ) :
    shortcutStep^[8] (c28 q) = shortcutStep^[21] (B28 q) := by
  have h1 := iter_of_runWord w_c28
    (a := 32941214722) (b := 23219011584)
    (a' := 10422806222) (b' := 7346640384) (by decide) q
  have h2 := iter_of_runWord w_B28
    (a := 370170687250) (b := 260919263232)
    (a' := 10422806222) (b' := 7346640384) (by decide) q
  simp only [w_c28, w_B28, List.length_cons, List.length_nil] at h1 h2
  change shortcutStep^[8] (32941214722 + 23219011584 * q) =
    shortcutStep^[21] (370170687250 + 260919263232 * q)
  rw [h1, h2]

theorem c28_path_Y (q : ℕ) :
    shortcutStep^[10] (9 * c28 q - 1) = shortcutStep^[23] (9 * B28 q - 1) := by
  have h1 := iter_of_runWord w_9c28
    (a := 296470932497) (b := 208971104256)
    (a' := 23451313997) (b' := 16529940864) (by decide) q
  have h2 := iter_of_runWord w_9B28
    (a := 3331536185249) (b := 2348273369088)
    (a' := 23451313997) (b' := 16529940864) (by decide) q
  have e1 : 9 * c28 q - 1 = 296470932497 + 208971104256 * q := by unfold c28; omega
  have e2 : 9 * B28 q - 1 = 3331536185249 + 2348273369088 * q := by unfold B28; omega
  simp only [w_9c28, w_9B28, List.length_cons, List.length_nil] at h1 h2
  rw [e1, e2, h1, h2]

/-- Exact equivalence reduction for ALL `q : ℕ`, bypassing every 2-adic cut on class 28. -/
theorem c28_equiv (q : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hc : Q P (c28 q)) : Q P (B28 q) := by
  have hx1 := inv_iter inv 8 (c28 q)
  have hx2 := inv_iter inv 21 (B28 q)
  have hX : P (c28 q) ↔ P (B28 q) := hx1.trans (by rw [c28_path_X q]; exact hx2.symm)
  have hy1 := inv_iter inv 10 (9 * c28 q - 1)
  have hy2 := inv_iter inv 23 (9 * B28 q - 1)
  have hY : P (9 * c28 q - 1) ↔ P (9 * B28 q - 1) :=
    hy1.trans (by rw [c28_path_Y q]; exact hy2.symm)
  exact hX.symm.trans (hc.trans hY)

/-! ## 3. Class 26: exact branch-free anchor identities (steps 15, 20, 27) -/

def t26 (q : ℕ) : ℕ := 9658 + 5184 * q
def B26 (q : ℕ) : ℕ := 182295228178 + 97844723712 * q
def X26_15 (q : ℕ) : ℕ := 12166737794 + 6530347008 * q
def X26_20 (q : ℕ) : ℕ := 3421895005 + 1836660096 * q
def X26_27 (q : ℕ) : ℕ := 721805978 + 387420489 * q

theorem B26_eq (q : ℕ) : B (t26 q) = B26 q := by unfold B t26 B26; ring

private def w_B26_15 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false, false]
private def w_Y26_15 : List Bool :=
  [true, false, true, false, true, true, false, true, false, false, false, false, false, true, true]

/-- Step 15 of class 26 (universal to all of B15): `Y = 9*X - 1`, with `X / B ≈ 0.06674`. -/
theorem B26_anchor_15 (q : ℕ) :
    shortcutStep^[15] (B26 q) = X26_15 q ∧
    shortcutStep^[15] (9 * B26 q - 1) = 9 * X26_15 q - 1 := by
  constructor
  · have h := iter_of_runWord w_B26_15
      (a := 182295228178) (b := 97844723712)
      (a' := 12166737794) (b' := 6530347008) (by decide) q
    simpa [w_B26_15, B26, X26_15] using h
  · have h := iter_of_runWord w_Y26_15
      (a := 1640657053601) (b := 880602513408)
      (a' := 109500640145) (b' := 58773123072) (by decide) q
    have e1 : 9 * B26 q - 1 = 1640657053601 + 880602513408 * q := by unfold B26; omega
    have e2 : 9 * X26_15 q - 1 = 109500640145 + 58773123072 * q := by unfold X26_15; omega
    simp only [w_Y26_15, List.length_cons, List.length_nil] at h
    rw [e1, e2]; exact h

private def w_B26_27 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, false, false, true, true, false, false]
private def w_Y26_27 : List Bool :=
  [true, false, true, false, true, true, false, true, false, false, false, false, false, true,
   true, true, false, true, false, false, true, false, true, false, true, false, false]

/-- First branch step (step 27) of class 26: `Y = 9*X - 4`.
    Permanent cut sits at `q* = -721805978 / 387420489 ∈ ℤ_2` (`X → 0`, `Y → -1`). -/
theorem B26_anchor_27 (q : ℕ) :
    shortcutStep^[27] (B26 q) = X26_27 q ∧
    shortcutStep^[27] (9 * B26 q - 1) = 9 * X26_27 q - 4 := by
  constructor
  · have h := iter_of_runWord w_B26_27
      (a := 182295228178) (b := 97844723712)
      (a' := 721805978) (b' := 387420489) (by decide) q
    simpa [w_B26_27, B26, X26_27] using h
  · have h := iter_of_runWord w_Y26_27
      (a := 1640657053601) (b := 880602513408)
      (a' := 6496253798) (b' := 3486784401) (by decide) q
    have e1 : 9 * B26 q - 1 = 1640657053601 + 880602513408 * q := by unfold B26; omega
    have e2 : 9 * X26_27 q - 4 = 6496253798 + 3486784401 * q := by unfold X26_27; omega
    simp only [w_Y26_27, List.length_cons, List.length_nil] at h
    rw [e1, e2]; exact h


/-! ## 4. Three small Shield lines: exact step-31 anchors (`Y = 9*X - 28`) -/

def tS1 (q : ℕ) : ℕ := 14554135 + 6718464 * q
def tS2 (q : ℕ) : ℕ := 16793623 + 6718464 * q
def tS3 (q : ℕ) : ℕ := 19033111 + 6718464 * q

def BS1 (q : ℕ) : ℕ := 274700106493714 + 126806761930752 * q
def BS2 (q : ℕ) : ℕ := 316969027137298 + 126806761930752 * q
def BS3 (q : ℕ) : ℕ := 359237947780882 + 126806761930752 * q

def XS1_31 (q : ℕ) : ℕ := 5506416243926 + 2541865828329 * q
def XS2_31 (q : ℕ) : ℕ := 6353704853369 + 2541865828329 * q
def XS3_31 (q : ℕ) : ℕ := 7200993462812 + 2541865828329 * q

theorem BS1_eq (q : ℕ) : B (tS1 q) = BS1 q := by unfold B tS1 BS1; ring
theorem BS2_eq (q : ℕ) : B (tS2 q) = BS2 q := by unfold B tS2 BS2; ring
theorem BS3_eq (q : ℕ) : B (tS3 q) = BS3 q := by unfold B tS3 BS3; ring

private def w_XS_31 : List Bool :=
  [false, true, false, true, true, true, false, true, true, false, true, false, false, false,
   false, false, true, false, true, false, true, true, false, true, true, false, false, true,
   false, true, true]
private def w_YS_31 : List Bool :=
  [true, false, true, false, true, true, false, true, false, false, false, false, false, true,
   true, true, false, true, false, false, true, true, true, true, false, false, false, true,
   false, true, true]

/-- First branch step (step 31) of all three small Shield lines: `Y = 9*X - 28`. -/
theorem BS1_anchor_31 (q : ℕ) :
    shortcutStep^[31] (BS1 q) = XS1_31 q ∧
    shortcutStep^[31] (9 * BS1 q - 1) = 9 * XS1_31 q - 28 := by
  constructor
  · have h := iter_of_runWord w_XS_31
      (a := 274700106493714) (b := 126806761930752)
      (a' := 5506416243926) (b' := 2541865828329) (by decide) q
    simpa [w_XS_31, BS1, XS1_31] using h
  · have h := iter_of_runWord w_YS_31
      (a := 2472300958443425) (b := 1141260857376768)
      (a' := 49557746195306) (b' := 22876792454961) (by decide) q
    have e1 : 9 * BS1 q - 1 = 2472300958443425 + 1141260857376768 * q := by unfold BS1; omega
    have e2 : 9 * XS1_31 q - 28 = 49557746195306 + 22876792454961 * q := by unfold XS1_31; omega
    simp only [w_YS_31, List.length_cons, List.length_nil] at h
    rw [e1, e2]; exact h

theorem BS2_anchor_31 (q : ℕ) :
    shortcutStep^[31] (BS2 q) = XS2_31 q ∧
    shortcutStep^[31] (9 * BS2 q - 1) = 9 * XS2_31 q - 28 := by
  constructor
  · have h := iter_of_runWord w_XS_31
      (a := 316969027137298) (b := 126806761930752)
      (a' := 6353704853369) (b' := 2541865828329) (by decide) q
    simpa [w_XS_31, BS2, XS2_31] using h
  · have h := iter_of_runWord w_YS_31
      (a := 2852721244235681) (b := 1141260857376768)
      (a' := 57183343680293) (b' := 22876792454961) (by decide) q
    have e1 : 9 * BS2 q - 1 = 2852721244235681 + 1141260857376768 * q := by unfold BS2; omega
    have e2 : 9 * XS2_31 q - 28 = 57183343680293 + 22876792454961 * q := by unfold XS2_31; omega
    simp only [w_YS_31, List.length_cons, List.length_nil] at h
    rw [e1, e2]; exact h

theorem BS3_anchor_31 (q : ℕ) :
    shortcutStep^[31] (BS3 q) = XS3_31 q ∧
    shortcutStep^[31] (9 * BS3 q - 1) = 9 * XS3_31 q - 28 := by
  constructor
  · have h := iter_of_runWord w_XS_31
      (a := 359237947780882) (b := 126806761930752)
      (a' := 7200993462812) (b' := 2541865828329) (by decide) q
    simpa [w_XS_31, BS3, XS3_31] using h
  · have h := iter_of_runWord w_YS_31
      (a := 3233141530027937) (b := 1141260857376768)
      (a' := 64808941165280) (b' := 22876792454961) (by decide) q
    have e1 : 9 * BS3 q - 1 = 3233141530027937 + 1141260857376768 * q := by unfold BS3; omega
    have e2 : 9 * XS3_31 q - 28 = 64808941165280 + 22876792454961 * q := by unfold XS3_31; omega
    simp only [w_YS_31, List.length_cons, List.length_nil] at h
    rw [e1, e2]; exact h


end CollatzConjecture.GuardedB15ShieldAnchors
