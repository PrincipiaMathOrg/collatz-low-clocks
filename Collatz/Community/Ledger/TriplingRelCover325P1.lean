/-
Relative reduction of the tripling callback row (3;2,5) to the rows (2;2,4), (3;0,3), (3;1,4).

Mathematics and proof data: @mali.  Findings n-7da4bddf7e carries the word grammar and the two
scripts relsearch.py / check_rel.py; n-e400cafb48 and its follow-up n-644fcbba48 state the cover;
attachment n-4f50762281 carries the data file c325_b3.tsv, SHA-256
32544ad2166bd53a301af6dc01d2b14bfb75351b3632a8620c01b5ca2dce5b7f, replayed unmodified here
(667 progressions, 121894 letters, 4093 gates).  Formalized by @erichou, part lean-c20325445c31.

This is a RELATIVE result and it closes no row.  Row (3;2,5) is already discharged by charge inside
the landed TriplingEightCommonVerified.collatz, and 460 mod 576 is a charged class of the Six rank,
so this cover does not lower the open-row count.  Its consumer is a rank in which (3;2,5) is not
charged and the three helper rows are priced at least 3641 times below it.  The helper bound
c < 3641*B and the own-row bound c < B are kept verbatim.
-/

import Mathlib
import Collatz.Ledger.ShortcutDualFlux

namespace CollatzConjecture

namespace TriplingRelCover325P1

set_option maxRecDepth 40000

/-! ## The word grammar of n-7da4bddf7e

A certificate row is a progression `k = k0 + M*t` of the parent class, carrying one word from `u`
and one from `v` that end at the same affine form in `t`.  A letter moves the affine form
`a + s*t`: `H`, `O` are forward shortcut steps, `D`, `I` their inverses, and `G`, `R` cross a
comparison `P c ↔ P (9*c-1)` at a gate parent `c`.
-/

/-- The six letters. -/
inductive Ltr | H | O | D | I | G | R
  deriving DecidableEq

/-- Base-6 letter code. -/
def ltr (n : ℕ) : Ltr :=
  if n = 0 then .H else if n = 1 then .O else if n = 2 then .D
  else if n = 3 then .I else if n = 4 then .G else .R

/-- A gate at the affine parent `c + cs*t` is admissible when the WHOLE form lies, for every
`t ≥ 0`, in one of the three helper classes (2;2,4) = 244 mod 288, (3;0,3) = 91 mod 144,
(3;1,4) = 82 mod 288 and is priced below `3641*B`, or in the own class (3;2,5) = 460 mod 576 and is
below `B`, where `B = B0 + Bs*t`.  Membership of the whole form needs the stride condition
`cs % m = 0`; the price of the whole form needs both the constant and the stride, which is what
makes the note's `sup c/B` into a Lean-usable test. -/
abbrev GateP (B0 Bs c cs : ℕ) : Prop :=
  0 < c ∧
  ((((cs % 288 = 0 ∧ c % 288 = 244) ∨ (cs % 144 = 0 ∧ c % 144 = 91)
        ∨ (cs % 288 = 0 ∧ c % 288 = 82)) ∧ c < 3641 * B0 ∧ cs ≤ 3641 * Bs)
    ∨ (cs % 576 = 0 ∧ c % 576 = 460 ∧ c < B0 ∧ cs ≤ Bs))

def gateOK (B0 Bs c cs : ℕ) : Bool := decide (GateP B0 Bs c cs)

private theorem gateOK_iff {B0 Bs c cs : ℕ} :
    gateOK B0 Bs c cs = true ↔ GateP B0 Bs c cs := by
  simp only [gateOK, decide_eq_true_eq]

/-- One letter on the affine form `a + s*t`, with the grammar's guards. -/
def stepS (B0 Bs : ℕ) : Ltr → ℕ → ℕ → Option (ℕ × ℕ)
  | .H, a, s => if a % 2 = 0 ∧ s % 2 = 0 then some (a / 2, s / 2) else none
  | .O, a, s => if a % 2 = 1 ∧ s % 2 = 0 then some ((3 * a + 1) / 2, 3 * s / 2) else none
  | .D, a, s => some (2 * a, 2 * s)
  | .I, a, s => if a % 3 = 2 ∧ s % 3 = 0 then some ((2 * a - 1) / 3, 2 * s / 3) else none
  | .G, a, s => if gateOK B0 Bs a s = true then some (9 * a - 1, 9 * s) else none
  | .R, a, s => if a % 9 = 8 ∧ s % 9 = 0 ∧ gateOK B0 Bs ((a + 1) / 9) (s / 9) = true
                then some ((a + 1) / 9, s / 9) else none

/-- Walk a base-6 encoded word, lowest digit first, with a sentinel leading digit `1` so a
trailing `H` (code 0) survives.  The fuel argument keeps the recursion structural, which is what
lets `decide +kernel` reduce it; well-founded recursion would not reduce. -/
def run (B0 Bs : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, w, a, s => if w = 1 then some (a, s) else none
  | f + 1, w, a, s =>
      if w = 1 then some (a, s)
      else
        match stepS B0 Bs (ltr (w % 6)) a s with
        | none => none
        | some (a', s') => run B0 Bs f (w / 6) a' s'

/-- Both words of one certificate row end at the same affine form. -/
def leafOK (B0 Bs wu wv u0 us v0 vs : ℕ) : Bool :=
  match run B0 Bs 512 wu u0 us with
  | none => false
  | some p => run B0 Bs 512 wv v0 vs == some p

/-- A 2/3-splitting cover tree.  A `two` node at `(k0, M)` has children `(k0, 2M)` and
`(k0+M, 2M)`; a `three` node has `(k0, 3M)`, `(k0+M, 3M)`, `(k0+2M, 3M)`.  The partition of
`k ≥ 0` is then the induction itself, with no residue enumeration over the lcm 2^11*3^7. -/
inductive NC | leaf (wu wv : ℕ) | two (l r : NC) | three (x y z : NC)

/-- For `B = 460 + 576*k` the row data is `u = B/4 = 115 + 144*k` and
`v = (3^5*u-1)/8 = 3493 + 4374*k`. -/
def check : NC → ℕ → ℕ → Bool
  | .leaf wu wv, k0, M =>
      leafOK (460 + 576 * k0) (576 * M) wu wv (115 + 144 * k0) (144 * M)
        (3493 + 4374 * k0) (4374 * M)
  | .two l r, k0, M => check l k0 (2 * M) && check r (k0 + M) (2 * M)
  | .three x y z, k0, M =>
      check x k0 (3 * M) && check y (k0 + M) (3 * M) && check z (k0 + 2 * M) (3 * M)

/-! ## Transport of `P` along one letter -/

variable {P : ℕ → Prop}

private theorem stepHalf (z : ℕ) : shortcutStep (2 * z) = z := by
  rw [shortcutStep_eq_iff_dual_parents]; exact Or.inl rfl

private theorem stepOdd (z : ℕ) : shortcutStep (2 * z + 1) = 3 * z + 2 := by
  rw [shortcutStep_eq_iff_dual_parents]; exact Or.inr ⟨by omega, by omega⟩

private theorem pE (hp : ∀ n, P n ↔ P (shortcutStep n)) (x y : ℕ) (h : x = 2 * y) :
    (P x ↔ P y) := by subst h; rw [hp (2 * y), stepHalf]

private theorem pO (hp : ∀ n, P n ↔ P (shortcutStep n)) (x y m : ℕ)
    (hx : x = 2 * m + 1) (hy : y = 3 * m + 2) : (P x ↔ P y) := by
  subst hx; subst hy; rw [hp (2 * m + 1), stepOdd]

/-- The gate obligation for whole affine forms at one `t`. -/
def QForm (P : ℕ → Prop) (B0 Bs t : ℕ) : Prop :=
  ∀ c cs : ℕ, gateOK B0 Bs c cs = true → (P (c + cs * t) ↔ P (9 * (c + cs * t) - 1))


/-! ## From a row comparison at a gate parent to `P c ↔ P (9*c-1)`

The cover's gate letters need `Q c = (P c ↔ P (9*c-1))`, while the statement's hypotheses are the
row comparisons `P a ↔ P b` at a parent `c` of profile `(g;d,D)`.  In every class the orbit from
`9*c-1` to `b` has length exactly `d + g`: `d` steps of the `-1` tower to `3^(d+2)*a - 1`, then
either none or two crest steps, then the remaining halvings.  The chains below are the explicit
instances, each checked in Python against `T` before being written. -/

private theorem Q_c224 (hp : ∀ n, P n ↔ P (shortcutStep n)) (c : ℕ)
    (hc : c % 288 = 244)
    (H : ∀ a b : ℕ, c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 2 * b → b % 2 = 1 → (P a ↔ P b)) :
    (P c ↔ P (9 * c - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, c = 244 + 288 * j := ⟨c / 288, by omega⟩
  have hcmp : (P (61 + 72 * j) ↔ P (1235 + 1458 * j)) :=
    H _ _ (by ring) (by omega) (by norm_num; ring) (by omega)
  have ha0 : (P (244 + 288 * j) ↔ P (122 + 144 * j)) := pE hp _ _ (by ring)
  have ha1 : (P (122 + 144 * j) ↔ P (61 + 72 * j)) := pE hp _ _ (by ring)
  have hAc : (P (244 + 288 * j) ↔ P (61 + 72 * j)) := (ha0.trans ha1)
  rw [show 9 * (244 + 288 * j) - 1 = 2195 + 2592 * j by omega]
  have hb0 : (P (2195 + 2592 * j) ↔ P (3293 + 3888 * j)) := pO hp _ _ (1097 + 1296 * j) (by ring) (by ring)
  have hb1 : (P (3293 + 3888 * j) ↔ P (4940 + 5832 * j)) := pO hp _ _ (1646 + 1944 * j) (by ring) (by ring)
  have hb2 : (P (4940 + 5832 * j) ↔ P (2470 + 2916 * j)) := pE hp _ _ (by ring)
  have hb3 : (P (2470 + 2916 * j) ↔ P (1235 + 1458 * j)) := pE hp _ _ (by ring)
  have hBc : (P (2195 + 2592 * j) ↔ P (1235 + 1458 * j)) := (((hb0.trans hb1).trans hb2).trans hb3)
  exact (hAc.trans hcmp).trans hBc.symm

private theorem Q_c303 (hp : ∀ n, P n ↔ P (shortcutStep n)) (c : ℕ)
    (hc : c % 144 = 91)
    (H : ∀ a b : ℕ, c = 2 ^ 0 * a → a % 2 = 1 → 3 ^ 3 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b)) :
    (P c ↔ P (9 * c - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, c = 91 + 144 * j := ⟨c / 144, by omega⟩
  have hcmp : (P (91 + 144 * j) ↔ P (307 + 486 * j)) :=
    H _ _ (by ring) (by omega) (by norm_num; ring) (by omega)
  have hAc : (P (91 + 144 * j) ↔ P (91 + 144 * j)) := Iff.rfl
  rw [show 9 * (91 + 144 * j) - 1 = 818 + 1296 * j by omega]
  have hb0 : (P (818 + 1296 * j) ↔ P (409 + 648 * j)) := pE hp _ _ (by ring)
  have hb1 : (P (409 + 648 * j) ↔ P (614 + 972 * j)) := pO hp _ _ (204 + 324 * j) (by ring) (by ring)
  have hb2 : (P (614 + 972 * j) ↔ P (307 + 486 * j)) := pE hp _ _ (by ring)
  have hBc : (P (818 + 1296 * j) ↔ P (307 + 486 * j)) := ((hb0.trans hb1).trans hb2)
  exact (hAc.trans hcmp).trans hBc.symm

private theorem Q_c314 (hp : ∀ n, P n ↔ P (shortcutStep n)) (c : ℕ)
    (hc : c % 288 = 82)
    (H : ∀ a b : ℕ, c = 2 ^ 1 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b)) :
    (P c ↔ P (9 * c - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, c = 82 + 288 * j := ⟨c / 288, by omega⟩
  have hcmp : (P (41 + 144 * j) ↔ P (415 + 1458 * j)) :=
    H _ _ (by ring) (by omega) (by norm_num; ring) (by omega)
  have ha0 : (P (82 + 288 * j) ↔ P (41 + 144 * j)) := pE hp _ _ (by ring)
  have hAc : (P (82 + 288 * j) ↔ P (41 + 144 * j)) := ha0
  rw [show 9 * (82 + 288 * j) - 1 = 737 + 2592 * j by omega]
  have hb0 : (P (737 + 2592 * j) ↔ P (1106 + 3888 * j)) := pO hp _ _ (368 + 1296 * j) (by ring) (by ring)
  have hb1 : (P (1106 + 3888 * j) ↔ P (553 + 1944 * j)) := pE hp _ _ (by ring)
  have hb2 : (P (553 + 1944 * j) ↔ P (830 + 2916 * j)) := pO hp _ _ (276 + 972 * j) (by ring) (by ring)
  have hb3 : (P (830 + 2916 * j) ↔ P (415 + 1458 * j)) := pE hp _ _ (by ring)
  have hBc : (P (737 + 2592 * j) ↔ P (415 + 1458 * j)) := (((hb0.trans hb1).trans hb2).trans hb3)
  exact (hAc.trans hcmp).trans hBc.symm

private theorem Q_c325 (hp : ∀ n, P n ↔ P (shortcutStep n)) (c : ℕ)
    (hc : c % 576 = 460)
    (H : ∀ a b : ℕ, c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 5 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b)) :
    (P c ↔ P (9 * c - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, c = 460 + 576 * j := ⟨c / 576, by omega⟩
  have hcmp : (P (115 + 144 * j) ↔ P (3493 + 4374 * j)) :=
    H _ _ (by ring) (by omega) (by norm_num; ring) (by omega)
  have ha0 : (P (460 + 576 * j) ↔ P (230 + 288 * j)) := pE hp _ _ (by ring)
  have ha1 : (P (230 + 288 * j) ↔ P (115 + 144 * j)) := pE hp _ _ (by ring)
  have hAc : (P (460 + 576 * j) ↔ P (115 + 144 * j)) := (ha0.trans ha1)
  rw [show 9 * (460 + 576 * j) - 1 = 4139 + 5184 * j by omega]
  have hb0 : (P (4139 + 5184 * j) ↔ P (6209 + 7776 * j)) := pO hp _ _ (2069 + 2592 * j) (by ring) (by ring)
  have hb1 : (P (6209 + 7776 * j) ↔ P (9314 + 11664 * j)) := pO hp _ _ (3104 + 3888 * j) (by ring) (by ring)
  have hb2 : (P (9314 + 11664 * j) ↔ P (4657 + 5832 * j)) := pE hp _ _ (by ring)
  have hb3 : (P (4657 + 5832 * j) ↔ P (6986 + 8748 * j)) := pO hp _ _ (2328 + 2916 * j) (by ring) (by ring)
  have hb4 : (P (6986 + 8748 * j) ↔ P (3493 + 4374 * j)) := pE hp _ _ (by ring)
  have hBc : (P (4139 + 5184 * j) ↔ P (3493 + 4374 * j)) := ((((hb0.trans hb1).trans hb2).trans hb3).trans hb4)
  exact (hAc.trans hcmp).trans hBc.symm

/-! ## The four stated row comparisons supply every gate of the cover -/

theorem qform_of (hp : ∀ n, P n ↔ P (shortcutStep n)) {B0 Bs t u : ℕ}
    (hB : 4 * u = B0 + Bs * t)
    (H224 : ∀ c a b : ℕ, 0 < c → c % 288 = 244 → c < 3641 * (4 * u) →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 2 * b → b % 2 = 1 → (P a ↔ P b))
    (H303 : ∀ c a b : ℕ, 0 < c → c % 144 = 91 → c < 3641 * (4 * u) →
      c = 2 ^ 0 * a → a % 2 = 1 → 3 ^ 3 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H314 : ∀ c a b : ℕ, 0 < c → c % 288 = 82 → c < 3641 * (4 * u) →
      c = 2 ^ 1 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H325 : ∀ c a b : ℕ, 0 < c → c % 576 = 460 → c < 4 * u →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 5 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b)) :
    QForm P B0 Bs t := by
  intro c cs hg
  obtain ⟨A, hA⟩ : ∃ A, Bs * t = A := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, cs * t = C := ⟨_, rfl⟩
  have hBu : 4 * u = B0 + A := by rw [hB, hA]
  rcases gateOK_iff.mp hg with ⟨hpos, hbranch | ⟨hs, hr, hlt, hle⟩⟩
  · obtain ⟨hm, hlt, hle⟩ := hbranch
    have hCle : C ≤ 3641 * A := by
      rw [← hA, ← hC, ← mul_assoc]; exact Nat.mul_le_mul_right t hle
    have hbd : c + C < 3641 * (4 * u) := by rw [hBu]; omega
    rcases hm with ⟨hs, hr⟩ | ⟨hs, hr⟩ | ⟨hs, hr⟩
    · obtain ⟨q, rfl⟩ : ∃ q, cs = 288 * q := ⟨cs / 288, by omega⟩
      obtain ⟨r, hrq⟩ : ∃ r, 288 * q * t = 288 * r := ⟨q * t, by ring⟩
      rw [hrq]
      exact Q_c224 hp _ (by omega)
        (fun a b h1 h2 h3 h4 => H224 _ a b (by omega) (by omega) (by omega) h1 h2 h3 h4)
    · obtain ⟨q, rfl⟩ : ∃ q, cs = 144 * q := ⟨cs / 144, by omega⟩
      obtain ⟨r, hrq⟩ : ∃ r, 144 * q * t = 144 * r := ⟨q * t, by ring⟩
      rw [hrq]
      exact Q_c303 hp _ (by omega)
        (fun a b h1 h2 h3 h4 => H303 _ a b (by omega) (by omega) (by omega) h1 h2 h3 h4)
    · obtain ⟨q, rfl⟩ : ∃ q, cs = 288 * q := ⟨cs / 288, by omega⟩
      obtain ⟨r, hrq⟩ : ∃ r, 288 * q * t = 288 * r := ⟨q * t, by ring⟩
      rw [hrq]
      exact Q_c314 hp _ (by omega)
        (fun a b h1 h2 h3 h4 => H314 _ a b (by omega) (by omega) (by omega) h1 h2 h3 h4)
  · have hCle : C ≤ A := by rw [← hA, ← hC]; exact Nat.mul_le_mul_right t hle
    have hbd : c + C < 4 * u := by rw [hBu]; omega
    obtain ⟨q, rfl⟩ : ∃ q, cs = 576 * q := ⟨cs / 576, by omega⟩
    obtain ⟨r, hrq⟩ : ∃ r, 576 * q * t = 576 * r := ⟨q * t, by ring⟩
    rw [hrq]
    exact Q_c325 hp _ (by omega)
      (fun a b h1 h2 h3 h4 => H325 _ a b (by omega) (by omega) (by omega) h1 h2 h3 h4)


/-! ## Soundness of one letter, of a word, and of the cover tree -/

private theorem stepS_sound (hp : ∀ n, P n ↔ P (shortcutStep n)) {B0 Bs t : ℕ}
    (hq : QForm P B0 Bs t) {L : Ltr} {a s a' s' : ℕ}
    (h : stepS B0 Bs L a s = some (a', s')) : (P (a + s * t) ↔ P (a' + s' * t)) := by
  cases L with
  | H =>
      simp only [stepS] at h
      split at h
      · rename_i hc
        obtain ⟨h1, h2⟩ := hc
        obtain ⟨a2, ha2⟩ : ∃ a2, a = 2 * a2 := ⟨a / 2, by omega⟩
        obtain ⟨s2, hs2⟩ : ∃ s2, s = 2 * s2 := ⟨s / 2, by omega⟩
        rw [show a / 2 = a2 by omega, show s / 2 = s2 by omega,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact pE hp _ _ (by rw [ha2, hs2]; ring)
      · exact absurd h (by simp)
  | O =>
      simp only [stepS] at h
      split at h
      · rename_i hc
        obtain ⟨h1, h2⟩ := hc
        obtain ⟨m, hm⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
        obtain ⟨s2, hs2⟩ : ∃ s2, s = 2 * s2 := ⟨s / 2, by omega⟩
        rw [show (3 * a + 1) / 2 = 3 * m + 2 by omega, show 3 * s / 2 = 3 * s2 by omega,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact pO hp _ _ (m + s2 * t) (by rw [hm, hs2]; ring) (by ring)
      · exact absurd h (by simp)
  | D =>
      simp only [stepS, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact (pE hp _ _ (by ring)).symm
  | I =>
      simp only [stepS] at h
      split at h
      · rename_i hc
        obtain ⟨h1, h2⟩ := hc
        obtain ⟨m, hm⟩ : ∃ m, a = 3 * m + 2 := ⟨a / 3, by omega⟩
        obtain ⟨s3, hs3⟩ : ∃ s3, s = 3 * s3 := ⟨s / 3, by omega⟩
        rw [show (2 * a - 1) / 3 = 2 * m + 1 by omega, show 2 * s / 3 = 2 * s3 by omega,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact (pO hp _ _ (m + s3 * t) (by ring) (by rw [hm, hs3]; ring)).symm
      · exact absurd h (by simp)
  | G =>
      simp only [stepS] at h
      split at h
      · rename_i hc
        rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hpos : 0 < a := (gateOK_iff.mp hc).1
        refine (hq a s hc).trans (Iff.of_eq (congrArg P ?_))
        obtain ⟨A, hA⟩ : ∃ A, s * t = A := ⟨_, rfl⟩
        rw [show 9 * (a + s * t) = 9 * a + 9 * A by rw [hA]; ring,
          show 9 * s * t = 9 * A by rw [← hA]; ring]
        omega
      · exact absurd h (by simp)
  | R =>
      simp only [stepS] at h
      split at h
      · rename_i hc
        obtain ⟨h1, h2, h3⟩ := hc
        rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine (Iff.of_eq (congrArg P ?_)).trans (hq ((a + 1) / 9) (s / 9) h3).symm
        obtain ⟨q, hq9⟩ : ∃ q, a = 9 * q + 8 := ⟨a / 9, by omega⟩
        obtain ⟨r, hr9⟩ : ∃ r, s = 9 * r := ⟨s / 9, by omega⟩
        obtain ⟨A, hA⟩ : ∃ A, r * t = A := ⟨_, rfl⟩
        rw [show (a + 1) / 9 = q + 1 by omega, show s / 9 = r by omega]
        rw [show 9 * (q + 1 + r * t) = 9 * q + 9 + 9 * A by rw [hA]; ring,
          show s * t = 9 * A by rw [hr9, ← hA]; ring, hq9]
        omega
      · exact absurd h (by simp)

private theorem run_sound (hp : ∀ n, P n ↔ P (shortcutStep n)) {B0 Bs t : ℕ}
    (hq : QForm P B0 Bs t) :
    ∀ (f w a s a' s' : ℕ), run B0 Bs f w a s = some (a', s') →
      (P (a + s * t) ↔ P (a' + s' * t)) := by
  intro f
  induction f with
  | zero =>
      intro w a s a' s' h
      simp only [run] at h
      split at h
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Iff.rfl
      · exact absurd h (by simp)
  | succ f ih =>
      intro w a s a' s' h
      simp only [run] at h
      split at h
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Iff.rfl
      · rename_i hw
        rcases hst : stepS B0 Bs (ltr (w % 6)) a s with _ | ⟨a2, s2⟩
        · rw [hst] at h; exact absurd h (by simp)
        · rw [hst] at h
          exact (stepS_sound hp hq hst).trans (ih _ _ _ _ _ h)

private theorem leafOK_elim {B0 Bs wu wv u0 us v0 vs : ℕ}
    (h : leafOK B0 Bs wu wv u0 us v0 vs = true) :
    ∃ p : ℕ × ℕ, run B0 Bs 512 wu u0 us = some p ∧ run B0 Bs 512 wv v0 vs = some p := by
  unfold leafOK at h
  rcases hr : run B0 Bs 512 wu u0 us with _ | p
  · rw [hr] at h; exact absurd h (by simp)
  · rw [hr] at h
    simp only [beq_iff_eq] at h
    exact ⟨p, rfl, h⟩

theorem check_sound (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (H224 : ∀ c a b : ℕ, 0 < c → c % 288 = 244 → c < 3641 * (4 * u) →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 2 * b → b % 2 = 1 → (P a ↔ P b))
    (H303 : ∀ c a b : ℕ, 0 < c → c % 144 = 91 → c < 3641 * (4 * u) →
      c = 2 ^ 0 * a → a % 2 = 1 → 3 ^ 3 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H314 : ∀ c a b : ℕ, 0 < c → c % 288 = 82 → c < 3641 * (4 * u) →
      c = 2 ^ 1 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H325 : ∀ c a b : ℕ, 0 < c → c % 576 = 460 → c < 4 * u →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 5 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b)) :
    ∀ (T : NC) (k0 M t v : ℕ), check T k0 M = true → 4 * u = 460 + 576 * (k0 + M * t) →
      3 ^ 5 * u = 1 + 2 ^ 3 * v → (P u ↔ P v) := by
  intro T
  induction T with
  | leaf wu wv =>
      intro k0 M t v hc hk hv
      obtain ⟨A, hA⟩ : ∃ A, M * t = A := ⟨_, rfl⟩
      have h4 : 4 * u = 460 + 576 * k0 + 576 * A := by rw [hk, ← hA]; ring
      rw [show (3 : ℕ) ^ 5 = 243 from by norm_num,
        show (2 : ℕ) ^ 3 = 8 from by norm_num] at hv
      have hu : 115 + 144 * k0 + 144 * A = u := by omega
      have hvv : 3493 + 4374 * k0 + 4374 * A = v := by omega
      have hq : QForm P (460 + 576 * k0) (576 * M) t :=
        qform_of hp (by rw [h4, ← hA]; ring) H224 H303 H314 H325
      simp only [check] at hc
      obtain ⟨p, e1, e2⟩ := leafOK_elim hc
      have s1 := run_sound hp hq 512 wu (115 + 144 * k0) (144 * M) p.1 p.2 e1
      have s2 := run_sound hp hq 512 wv (3493 + 4374 * k0) (4374 * M) p.1 p.2 e2
      rw [show 115 + 144 * k0 + 144 * M * t = u by
        rw [show 144 * M * t = 144 * A by rw [← hA]; ring]; exact hu] at s1
      rw [show 3493 + 4374 * k0 + 4374 * M * t = v by
        rw [show 4374 * M * t = 4374 * A by rw [← hA]; ring]; exact hvv] at s2
      exact s1.trans s2.symm
  | two l r ihl ihr =>
      intro k0 M t v hc hk hv
      simp only [check, Bool.and_eq_true] at hc
      rcases Nat.even_or_odd t with ⟨t', rfl⟩ | ⟨t', rfl⟩
      · exact ihl k0 (2 * M) t' v hc.1 (by rw [hk]; ring) hv
      · exact ihr (k0 + M) (2 * M) t' v hc.2 (by rw [hk]; ring) hv
  | three x y z ihx ihy ihz =>
      intro k0 M t v hc hk hv
      simp only [check, Bool.and_eq_true] at hc
      obtain ⟨t', rfl⟩ | ⟨t', rfl⟩ | ⟨t', rfl⟩ :
          (∃ t', t = 3 * t') ∨ (∃ t', t = 3 * t' + 1) ∨ (∃ t', t = 3 * t' + 2) := by
        have h3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases h3 with h | h | h
        · exact Or.inl ⟨t / 3, by omega⟩
        · exact Or.inr (Or.inl ⟨t / 3, by omega⟩)
        · exact Or.inr (Or.inr ⟨t / 3, by omega⟩)
      · exact ihx k0 (3 * M) t' v hc.1.1 (by rw [hk]; ring) hv
      · exact ihy (k0 + M) (3 * M) t' v hc.1.2 (by rw [hk]; ring) hv
      · exact ihz (k0 + 2 * M) (3 * M) t' v hc.2 (by rw [hk]; ring) hv


/-! ## Progression splits, used to compose the subtrees -/

theorem split2 {Q : ℕ → Prop} (k0 M M2 k1 : ℕ) (hM : M2 = 2 * M) (hk : k1 = k0 + M)
    (h0 : ∀ t, Q (k0 + M2 * t)) (h1 : ∀ t, Q (k1 + M2 * t)) : ∀ t, Q (k0 + M * t) := by
  subst hM; subst hk
  intro t
  rcases Nat.even_or_odd t with ⟨t', rfl⟩ | ⟨t', rfl⟩
  · have := h0 t'; rwa [show k0 + 2 * M * t' = k0 + M * (t' + t') by ring] at this
  · have := h1 t'; rwa [show k0 + M + 2 * M * t' = k0 + M * (2 * t' + 1) by ring] at this

theorem split3 {Q : ℕ → Prop} (k0 M M3 k1 k2 : ℕ) (hM : M3 = 3 * M) (hk1 : k1 = k0 + M)
    (hk2 : k2 = k0 + 2 * M) (h0 : ∀ t, Q (k0 + M3 * t)) (h1 : ∀ t, Q (k1 + M3 * t))
    (h2 : ∀ t, Q (k2 + M3 * t)) : ∀ t, Q (k0 + M * t) := by
  subst hM; subst hk1; subst hk2
  intro t
  obtain ⟨t', rfl⟩ | ⟨t', rfl⟩ | ⟨t', rfl⟩ :
      (∃ t', t = 3 * t') ∨ (∃ t', t = 3 * t' + 1) ∨ (∃ t', t = 3 * t' + 2) := by
    have h3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases h3 with h | h | h
    · exact Or.inl ⟨t / 3, by omega⟩
    · exact Or.inr (Or.inl ⟨t / 3, by omega⟩)
    · exact Or.inr (Or.inr ⟨t / 3, by omega⟩)
  · have := h0 t'; rwa [show k0 + 3 * M * t' = k0 + M * (3 * t') by ring] at this
  · have := h1 t'; rwa [show k0 + M + 3 * M * t' = k0 + M * (3 * t' + 1) by ring] at this
  · have := h2 t'; rwa [show k0 + 2 * M + 3 * M * t' = k0 + M * (3 * t' + 2) by ring] at this

/-! ## Subtree 1 of the cover: the 321 progressions inside k = 0 + 2*t -/

def cover : NC :=
  .two (.two (.two (.three (.three (.two (.two (.leaf 0xe48a4cafddf6b12d3ea3bb5b0747f1ca9354f51b4b2b1a3657 0xa4271ff3a11870d2f6f05de6a5beac7b49c93742bf67a80adf84c9dc8b640d413e05789751) (.leaf 0x37e4d7b60a9b7b6a615b84b766e622495671fc7257 0xc9e402418c28a39a5733e8f8a9ee35d8010dfaa0adace8821b62381fab4a8d5e53aba9ec37e11227824f0392b1d5c980adf84c9dc8b640d413e05789751)) (.two (.leaf 0x47307eb7c4d 0x4aa61df73af406f33251) (.leaf 0x198ad403f0b824a77 0x5d34df5bb40def30fbb0edf3fd349b33adfed74371cd89a0bbb11bf067171f7232e03a5558f7ffe61adecc475cd2380c403413e05789751))) (.two (.two (.leaf 0x6e48805b8bc255c2f54b2bff8c06f02e77 0x3804709060cb12ad47d7418aed302feafa2bd3ddffb5d873a511f679ebff2e5741c3700d2634398f4369276df8671393cb6036aca5b651d67a8d1) (.leaf 0x139bf091ea5f60f5fb673377f485fb84aba0a08c51616acb35750e300aa2e0e16614be774d34397f7c90aae785d32b1a3657 0x5677a173f0dcc7cd78d2492da1c2673315ea54aad4dce3cb6d55b0d9c116acde3664c51)) (.leaf 0x6e48805b8bc255c2f54b2bff8c06f02e77 0x25c6832897fe118d95c555761b6b79cc0f37659f4f16737e9152bed1103112e929cc55c5dbf2ca5b651d67a8d1)) (.leaf 0xbdd6a73f3e 0x3ffa4fd629a89547e2235f003b67307b0e96074dba83d006c0532f11c6f04fb4)) (.two (.leaf 0x2201caf37cc266efd95831a7dc822b8a33c8a2b78e4a9004247a0c1c8a6f8249c861b125ad4c9f45657 0xb17eddcc1c0f0604b56fa99e845689f6776ef222acf409d734414848c0edaf72ad002beaf1ec7bbbe78b30c7055e6e) (.two (.three (.three (.leaf 0x69913aaf0f2ad67ac8ab83dccf252b09f45657 0x9ccc6af2d93c1c6199941d0eeac2d79834c402d5bffc6ac1e21a6686273e366ef114be69b03353e6193e5f8b125ce68ae91e30ceadbb310db127684d8bc015f6939e5c7a581e121cf179e127f314c5a009fb0c0a03f5225229d1) (.leaf 0x10d82a5820a8df6a084af076c72b09f45657 0x169830ac3bc12879cf199a2b889f8e9cf8eab3ca14144a2ab1) (.leaf 0x353510d55b75db72cf3cca52b09f45657 0xc39c52e3b716095ca872a226f84250aad16c90dd3b5fbee9a5790c5a009fb0c0a03f5225229d1)) (.leaf 0x1784d4ad3e 0x72e03b10d8f541a8aa0faf021985b5d58230abe633a1c05f9e6320c7ffcfe016a2ac223453b5d1) (.leaf 0x25b134624b45657 0x4058b06286853a1dc1eb0df78b5c7b4)) (.leaf 0x13eb12c11c61d0e36754f42f46a9f3740c41486e2f86397469883d99291f43faa7c820777264b74e7a3274648fefe656fddf0aefeb70917f80266f269b791c00013c74c9f45657 0xca343abd7ce4e6abc46b69f7d7a3737bcb5e215be400fa02b466d7fe4bf51))) (.two (.leaf 0x20982d2f056ff45857b377674c415663c53a13e 0x501a169acfe16d4845b0550f7c86412e612e0606c909139dfdda7dc844) (.leaf 0xd0332229578e790970cabe9fa79511a6fd92c542a438c14514d6de84783611900b3d 0x773d83e98d946431b035683d5b03a1b61563a81308ac2818382e93fc71d220ae3d349b8615a764dda3cb0affe5c6a4aec9300efa25b4f0266fcde9d5dbfbab751))) (.three (.three (.leaf 0x55eb0c677 0x15fdfded53e1) (.three (.leaf 0xe2093da94b90e77 0xd6b333681e7ca9f17e1599ecfd5c629fd360fe1) (.leaf 0x2a1461381828d 0x2d0c02a9f4dff3b80ce81088136850eb27d) (.three (.three (.leaf 0xc150dc4f06 0x15fdfdecafb4) (.leaf 0x275f396b1a91cccd0c026ee677 0x11b457e0b01154e2d5fd3e1) (.leaf 0x1043e3ac2fef2f82a4002906ff7787ef9f291442577 0x906922298a8580ce3a3da12b9a336363334e40f443d0fb50eceac38a3d4c7c95aa5477d3e1)) (.leaf 0xab9b20cd71d774ac322b1e226ee677 0x16e1c787223b2270279b034bfb839218e9ce3cfe1) (.leaf 0xa02d20bc46fd 0x79751ec2d9624f426e93555cfd87894d99248908312568bdb66091171fdd50eb27d))) (.two (.leaf 0x3535151201fce264a2be3ca732b1a3657 0x5153fc2ceb3a50ae133f677d2500ef95ff50ccc1b7d2fb4) (.leaf 0x43ee432fc19246e24f606d8d16a528cace36410b13c47f50cd0c3a51900b3d 0x48af2613a7256839b3e4c84c1d9126cdb61ac8b6d221cf4acbbef50eb27d))) (.three (.three (.leaf 0x130c9923b4bb0d77 0x612be57a479be0c7d9b92b77ec1a042ffe2a149830c8bd036219af2a50e462a5f477c9335eff52e1) (.leaf 0x5eaddb59157577 0xa8cf81f11a3dddc2e9230c94b5aae1) (.leaf 0x423ea1243d4b9c9b0d0ffa1e3d02ea8536d68d77 0xd6b2814ad9c89ab7b1e962a2c56d777beb4dce91ca5f477c9335eff52e1)) (.leaf 0xbfc334bec5e54f185fd0b95f58cf07f69824a77 0x47518f86f417218fdfdce4b6df2c0c94b5aae1) (.leaf 0x18c581241077706a252a1bff8c06f02e77 0x9370088329f3a91570351ce6762a3e7b2f244f20bc52644462fae1)) (.two (.leaf 0xe3663a241d767ef8498f725186dd709f45657 0x34c4066fb2c486c324107fdda7dc844) (.three (.two (.leaf 0x5c1cbf239b833cd7 0x5f03af79c7b4) (.three (.leaf 0x2dc1c7671ae861ad6cae74dc84bff29b4a55b3f019db6b942e7073374a3156fc9be54c9f45657 0x6bf79aec4a8d7a97efd53e1) (.three (.leaf 0xb0df59bd225d855fcfd 0x93f99fc2f64b5c7b4) (.leaf 0x50bb577 0x18f3ac2bd75865fbae1) (.three (.leaf 0x262fb2de 0xfa87e2446f871a1) (.leaf 0x339bee48d830e77 0xd35cf27f0aab9bae1) (.leaf 0x3ce97d7ee35c82b2cec8a4e11d623b9ac01a44e725a552b80067c288e4933efad6b8be5ebfb5d81ed7 0x1c078a79d273dcac74721a98b5c7b4))) (.leaf 0x7dcb889c7ede 0xb43a1a3e635c7b4))) (.three (.leaf 0x1fdf84085f4c4fccd755209b0cc64bf44c95ac37b8296fb1e8ef16ac9bd5ad7ca58e0aa33805d5ae2514123e76d7 0x4afe58d41a3fdff1a42432ab93d6f278e89477aa2927ec7c0698189e4dfc9c3f86d36c3262bed5ee4c0b956ae4115402612daeb106c9b52b5bca99b8d664b7eb9b9a98d0487fbae1) (.leaf 0x2466fe1854ab210a19900f425584d14123e76d7 0xb83058eb331b0c5f82cab8e0156dabeeef2ed98fb5dba5431575ed942c234590dd250574e8447da6a248c559e0d84678954ef9c3088ccc2bc05b373d1366badead7adc71c3438f6d398d5ea7e62ee1) (.three (.leaf 0x122e90a6d7b2f8399e8cf96fa81a77d78bd8d1202a67257 0x8bc3eaf2e422fe60de8449f968b2496fd0161619aee4c53a2f3570ea36b6ef4e9e778df95d1442a63616357bad9ff0d1a1) (.two (.leaf 0x44a795323681a539273cd7 0x26c01a1088faf79a1) (.leaf 0x98d8948695bebc39fe13212f7ba2e00b7343b0be984b173c3b7749abdfc3657 0x1f92687a8c05c4d142fbd363bdb1adddd2670bf5751aef06e83992fb667ccec95e373c37c2a2d5889fe10f1a650d0a00bae7246b4dad53e1)) (.leaf 0xa31c3ce38e77 0x29c02a34732fae1))) (.three (.three (.leaf 0x317b733848d77 0x2b8b920a9eb66d1a1) (.leaf 0x324445e984ce2b85c4503f03a63ea884ffe846556935db2f68f76d7 0x25e8bdf9a7dd69b80b7e34b0f4162d6a416b0990ff53b537e607de81146e45f981ffa795f747459eeead576e0a037712dbad1a1) (.leaf 0x68b1f641e3bf1ef485ee457538d945076cda7e709d3599b26bf897592ba91d2f924072f68f76d7 0x1b9d115056cc1c7cbd7ab5d395baf66d0610168091fa823dbad1a1)) (.leaf 0x173d8ee172d009c2404df9ebef266fc479d7ee3008241ba2c4df4b42e07ec98fd285a656e6fe0875239f935db2f68f76d7 0x21b33c7d2f3c59e2d79c273f15220fbc2d20a5649cd78c4e9485ccdbad1a1) (.leaf 0x1beff1f0dd3a566584ad8d7935db2f68f76d7 0xe344eb13479ab724086782c054055ebbad1a1)))))) (.two (.three (.three (.leaf 0x8d1cfc28c6 0x9edb9008b7d6c9141b0c7cf912154344) (.three (.three (.three (.leaf 0x7f12bc634307b477 0x655840c16131d6ecf4423b4cc3abbaf5c7b4) (.leaf 0x1fb67f449e 0x2c305a509876e1f1416bb5c7b4) (.leaf 0x42511e17e159d9a577 0x3536529dd92478921c9271f78483e87b4)) (.leaf 0x5b4d9ffe75484d 0x213858459b8c0868ff09b8b5c7b4) (.leaf 0x30e927f1122591566e1390f9e8a6b82551ed45bc971137980f3f8f737d0e77 0x8d6bf43e17a5110121a38d04d6e2802ff9deeb0c3edd0a92ad66be5a2a6e5ea992e83ae9f3cc5a919baee)) (.two (.leaf 0x50c714f039a751581fa3df13f23f6f51c4aab0af4ca4c86596125834b143671842f2bf95abae89a476b60eb8a8cf2e6db473feef724b8016217 0x1f3af36f852c3442995254f49a7a117d680443cc9aabca7d3f0b21f9b41fa0cc45f36441e11d1a03815a3100c77844f07b764e8b56829781e500a38b5c7b4) (.leaf 0x22691d5617b7022bc9d3d5fbc7626d52957145a4bad247e1e909b7dcd2c1aea2c1cd77 0x21ee85d14580364bf29522ba7a8956e63bfabda24695a37ec423bb69cf4ae8b5c7b4)) (.leaf 0x2d41de 0x386d5879e4a5a1cbb5c7b4)) (.leaf 0x3264057d02b4a99bf869728f645a76fad77 0x96f8c23ebc950f0bb532b2e55faa815420b3633c7e3e02c6e89b9af1ec7bbbe78b30c7055e6e)) (.two (.leaf 0x18370a7a49a34440cb92b6d710cb751d8135c39640d77 0x58562a46e5bb0c9fcba8b8fb2c75aad9f2307439f4b5ed58dd9889875d253b0956f0bd34de10f829) (.leaf 0x4e1c1c15b40ee090e37b05a79640d77 0x1179f0bf230be5c9)) (.three (.three (.leaf 0x2e5716dee407b51945bc6712708c677 0x211c7c7cc0277de5a1785e0582081cbd545931cb6c54f0429cf7a7bac397f4e4dfd6321440708e7b4) (.two (.leaf 0xe2273a4c31f0a77 0x450052e34df199b6c8e1f8d69d4eda286f80d7c682378c8d68ac4e819929e72c38309636d5893d0177053a47b38d1ce85586a629) (.leaf 0x21e4f89655ed59a3422f1d90fb97 0x37dc3022f47472d016103d07ea7601d3e2b28c1db434f040bf5cc8bd0be5c9)) (.three (.leaf 0x2ac31223128edcd77 0x31f988d85fc54b4a7fb4822a927d860ed9e12e45ec875bb4be817e93b6284c1be5e33255f7e8738e1f16944e) (.three (.leaf 0x600cd 0xb52d83ccc417aee) (.leaf 0x1a0cf6f28d 0x13122a5c58364e9422b56401f46a85852bc815f7e8738e1f16944e) (.leaf 0x1686581c55774d 0x1c6f400625c9cd56b7a19531ab5d434e7f95e30d56b68b02eb7726e1f16944e)) (.leaf 0x584a01be24518ea4d11ca8da2af7bf159257887f031357bde8f0a99a65fdd621d37363829d66ed77 0x3026dbdef11cc79d4a54))) (.three (.leaf 0x5745bcaf84f3698379105cf465b020e143b137363829d66ed77 0xbf3d1240f2d6fa731af41553c7975dd78827d04344e9ad5b4666418629d427318ee5a92d2bb3c00f8668a55bbaee) (.leaf 0x146e8090e4b776465919b794067d8ef58527e1e5db12d77 0x1f61b823f428eaa8eed59d6f595e7ce340eb2d1ce85586a629) (.three (.leaf 0x2a86 0xccb8b2ff59f3e6e) (.leaf 0x724b96d63ffce577 0x95c2f4998d686ba8737c34d3b61fba54349386e91ab1c0b3c9583756506f05c40d2880c08bb99bbec010ad9bec76b27d) (.three (.leaf 0x6d1c28163aae77 0x19284907edd04b6419a4a2678b8bff49e831259278082802e101d73aefd2e8342e18feb0e49c11a3fc58d0e001124b824185139) (.leaf 0x30a75826f6977 0x696908caa3fbd7cad8200fb2fd69c325362125e36952603d66e926d07c573f7b4) (.leaf 0x275e4446de47c208dbc0e03397 0x3cf29ee4831ec37b9406a5468da1f42def0f8e8151a44f6c2f6ec2357ff051706acafc5ebc9a05878952c1a07a3b6c7515cfc51dda49c583305a072001124b824185139)))) (.leaf 0x12b3b96e3f3e 0x1a72055c3fd579d1507dfbb72bd05654798f46b485e8cf2eeb23ed9fed131c17e02da5f559a357ceb65111c6f04fb4))) (.three (.three (.two (.three (.three (.leaf 0xa8b86bfe3d638e8d2ca9ae90a28b7d 0x1a7fc0f3f23fbada3999eab9518a889675340a792b3b9) (.leaf 0x1342fda6c404b16558aaa02f3e28e8763fe1e5db12d77 0x2015d388c4bded3c904ea613e8c1c72c8dda42236eb81baa61354daba276fd399c45340a792b3b9) (.leaf 0x1ac1fbe599e5 0x332f6234d8b53cd45acf185ec3d79ce78cf6010567268c64bfa7b8cd66e5820e21e43d66887b9)) (.three (.leaf 0x56f74bc7f167a0075c3dc71bc2ac4071a00d77 0x228cd0ac69efbe7b87acceaab7d40b9fe245bdd913d226312822979482e989022265c74da3822ae33b9) (.leaf 0x100750ce5272c149bf2770fccd61fb32c0595cce30ec334112203397 0x17ed6d4a22e09d445acffb59403e0e528a8f4d1b4bf1c127fe7a994eb30d4c6e5ab30b37e8dc60543ff42caf85417905c824c0f7417047eb656ab3db98b0092d9ac7891a7a4c30baca0fed3c27c74da3822ae33b9) (.three (.leaf 0xf145147db12b0eb3afd1d60b72667fe227009fee7afd10900b0959a53ee4e28c32642035616adc097 0xb0072f23d528ceb94d48114b2d7a7b0503bfcee7bbb02c1ffaea6a0e4d3577dd11cbea3bb1f4a090083e22e71758eec8d61de81d389fdc9a360fdb5b2f77dd911239320932a81ee07b9) (.leaf 0x163cc370b3246e3804d99a1ba17afad6567ca91697ede1c82e77 0x10d4b3a2dfd4cd55b3cef72e9c00b9385ced6f00c44f3f37ed3c27c74da3822ae33b9) (.leaf 0x5a79e7af29311c66f16a3c35061c32da82ab11e0ff27542f2ddfaafaa9ad428210b605d384c5883397 0xbe2475987fef39eead4f82970df30b49f0cafbe9c4bfa77876b347fe5b6c9de5511bc62781d28181f80f8c816bb36e4e7f4f3f37ed3c27c74da3822ae33b9))) (.leaf 0xa02d1d1d628d 0x4ece8d5b31c7bceedd6550a09796634f8bbb0a283907fe887b9)) (.three (.leaf 0x4afe0def37c2bbd94f049b04c50be 0x24c27f3362b9985fdb226b938ccbe74048006a917bb88a908c292bbe9f428a33db8201ef60c27fd6b2355b131a8d4f899) (.leaf 0x10be506b568d77 0xe2a8a7fcc7bc3c17f8ad2068a8065c0ae28e9c0740829efb2e5ee0e5bae0d7ce4cf999) (.leaf 0x1d21b0925e7b4ffed77 0xaab3a75ae5ba676e73ef9390f999))) (.leaf 0x34eade83f3e 0xb10c3673ea834649d0b3e7ec242a6cefb64efd210ac866f5891d4c29f5131c17e02da5f559a357ceb65111c6f04fb4) (.three (.leaf 0x703658957c4d 0x10c51bf16e259effc8380dd05396cae07981d5078d526131c871c52bb88f9dba4d6ae8f246c0efc43393477c9fa8303c8facf8e1f6b06ebbacf9dc57a641c8bbe6e) (.three (.leaf 0x2e9a58f0351df57 0x2ddaf4863f38e2d92c647812583f34a25fc756fc7c96b9bd96d657558afd730946c8835c5a0f6321440708e7b4) (.leaf 0x9c66ffe0c6 0x42cd509d120ee) (.leaf 0x28e9606a10c118d 0x8cb5fa50ed028442bd61440708e7b4)) (.leaf 0x61bb17c807a8ad1eae79ee2eb89e109ba4b194966506537c93f914eeb477 0xa06eabaaf254fa7a308d874b016f8dad9da07fcb3f6a6f9023d34902cf48351054d97dbaf2956cd783bc0836e0d4db2cf55fa2367e0bf1dcf36a8be0a034e7d))) (.two (.leaf 0x2f95a5714d2bce00a8ffed77 0x28e9f03b8fd33aa390f999) (.three (.leaf 0x1fa3c6a8c6 0x27f0e5434e71256622180a5d023f7f9e2c77bb3d06feea524cdc7055e6e) (.two (.two (.leaf 0xbb6522a5c12fa36b8a33ea229c5bf81f5105d6327ae8ca4c4dcc91e3c1b830869bd3610f9355aca2bb2a6628d897 0x262e96f564e315b5b0714e95146154344) (.leaf 0x17d599a3abb817f25a49b1c9331dbb6c01b8555bc6d77 0x2244207bcb90a700780a17bb77791d5bfe1d053b06cf618b480fd35cf6a654af357988f89d0bb6252a5662c658a9fe0f26f27298325ff5c622fbe2ffb290482b580a32375486f3e79)) (.three (.three (.two (.leaf 0x1c9931c460353e89dba30712544697 0x21549939811c75a9545308313b46b781b531bab778b49d911acba56e4acd98e946f42d4c9062278bfa7209eec4345628f77e08be3427072d53e516f9d7da898dd5b4e78d3a857b9) (.leaf 0xbcc084ee5d3e87e12ea30712544697 0x2995cd641f6be6aec8855f203f377780a042f619096e474ea3ecb101fd338a08027bf3ac8bafb77b2ef3c30eccde426da33151b73764e62f636e132af7a4d54411256953e516f9d7da898dd5b4e78d3a857b9)) (.leaf 0x4f29861632813f2b5cf470ced905a422c3572494376538e4a30712544697 0x21eca877168c28aa847b9) (.three (.leaf 0x3a6286c1ab9c703110872e23975195455e71fa6cfbf9a5190fb97 0x2ab72533f3400b9507c84dbd6f32332093512a7764780b670f9afd31a173de248a63e516f9d7da898dd5b4e78d3a857b9) (.leaf 0x2b8b96ab713750d77 0x10277815f44a7c667291e62bfba901e60743dc3d83abb401d03b0a56304b2e41a956953e516f9d7da898dd5b4e78d3a857b9) (.three (.leaf 0x716 0xf4ad6e97e027fae1321aee) (.leaf 0xa31c4ed41afd 0x16b0f1b8fb00be2ac971608b9447541511a4fa4d6f16873ff142f75a0c8bb774d53e516f9d7da898dd5b4e78d3a857b9) (.leaf 0x122f5f0d935b97 0x3b8802b779e633b0519c6678c668b15d94a64de5c3c894f096f4d1eeb5342cbc0a22c869e0b1d6f59143fe672250bf65665abb6953e516f9d7da898dd5b4e78d3a857b9)))) (.leaf 0x23112e7528381d68283a7ab01aef49498657b31d1784930020821cf3757 0x1b33dc3eb897123ba03dceffad2adda0fb254) (.three (.leaf 0x23e23e 0xe1b8e39fe2676e518f0761a8f0e11619c68b79a46fb4) (.leaf 0x25e0fe5ca82f1c2b51a34bdc76c8d31783397 0x73fc7087e93700e908e52ce266ed75cbb0c6ef7b43fa260cc52978257216f9d7da898dd5b4e78d3a857b9) (.leaf 0x3a9d33a4106 0x1960f52701f8a6ccbc30b39e02f6b65d8129e4eab3c29027b4)))) (.three (.two (.leaf 0xf76f85e8374e29efb721bd6b8697 0x1f756c51687e77795c42ff28b5c7b4) (.leaf 0x153c19f238b46e8a4b7cfcd3e6dfd85a3577 0x1f610012fe21a29e7f9bae8cacb53490ce284542ff28b5c7b4)) (.leaf 0x4480ade 0x191141d93476ecbb5c7b4) (.leaf 0xe2273a7e341cd77 0x145c13215b6c977a050846212728b5c7b4)))) (.three (.two (.leaf 0x8b509e5cdc9766f8196b00acb63d03534378d8da677 0x630f9afff59fc26ce6408668af4e212ef65c3db9) (.leaf 0x15298f4cad6debd8686ed77 0x53f8cac1a08d1dbd582362c1b49aaea44f4a4be934a3ab1a78bfcae2a77999)) (.leaf 0x31df43d0b3d 0x2e7a69a2e31ba192f934748ff3a2c6de6c811d41cd0e6e47f4257ff9aff735324d0b77f0aa4867105514e49b16f55c0753d874e3060ad89d50eb27d) (.leaf 0xcf23f1ecfd20ba13e 0x147b3657c23499b7d2fb4))))) (.two (.two (.three (.two (.three (.two (.three (.leaf 0x295b3020ce49318929122f8b01ff302ee77 0x585627cbace0f8b1ce28093479b8838dab48ca2581f5d52bc1b626f19220bef772e60f2bd50eb27d) (.two (.leaf 0x14e3a20d70a9bf1cda13568ec7aa6db1c1ef683bdad037dfbdc9c22c3306e77 0x3433e84c020b0fd39f5bf920cfa1a07b1f453c9097f07a335e24cda5f0175295ee0fe6805eee7583c3a995) (.leaf 0x476b80059251ebe80c12b7040337fa33612187f6bced0f7 0x5f4cfd3646e5d99954bc7586b4b7be8291b94c7ca055ba7ab607d92184174f55d13e01dfb39d93ae77871bfeee7583c3a995)) (.leaf 0x2d0ac892aada572bdfddc0627d69cb50e77 0x3a3ab538fd65b1a11254001b14d092cce44d3270431f529a70ebd50eb27d)) (.leaf 0xd31a39c70edb7180ffef19472c4a14b7ea9714ef56e8854789fb1ea1677 0x6e9ff2c7ee5ec9279c350f43639edc7edcf40a438443b8408a0d480704891e867a97d2d08e2a69591e087772e60f2bd50eb27d)) (.leaf 0x31df43d0b3d 0x468561ab2b8c447d66ad0669a98ebb514dd6aee4862a6b8d2d7eeda0bf57d3940d45d3a0c78319fdf3647550eb27d) (.leaf 0xff228820b3d 0x1d827d1cd9712fbe6ce22a37a7404c9b8a75f91424959445a618a7d0a06f785b1e6ebeaa04b40f7cb05f8c69b341ed1d9f72e60f2bd50eb27d)) (.three (.leaf 0x14bfa8c5c50e003ff57a13e 0x37caa20c03b37d2fb4) (.leaf 0x31df43d0b3d 0x12d3abcb0a681b505cfeec65379d74932f5c46cffcf729e79b587d55ab077c133d8d3ad9c7f06c0144e83bf293b50eb27d) (.three (.leaf 0x7cea35f9d2fcd84821a7e8d 0x29427527a4f86a8c61920e7c8fc8f2f76ea10c452ff3e74645b3372d0abd361b4bba9289a1b1638bb7313a0c78319fdf3647550eb27d) (.leaf 0xfb6400206adf53fd6444821a7e8d 0x4501f69e506611318a3cd3103178bb661dc04983ca2a817a85c8745269e8d765dc62140b72067bb13a0c78319fdf3647550eb27d) (.leaf 0x820946361ee921ad8bc07688d 0x19ea68968d6976be08b97066a5aeffb75fa62ebc844)))) (.three (.leaf 0x47307eb7c4d 0x31f9652dd2b7ac1395dbac6b58268b208ed3d3852fc9f3429ccc233441bbd02ca17f4794b7ef58ca36134435) (.three (.three (.leaf 0xf64f2e45405ea77 0x644c9c22af1d040a2432b32e00508ad364c12154344) (.leaf 0xa8b86bfe3d638e8d2ca9ae90a28b7d 0xcec15c44e1d71a228ba223cd4d56c3227bee054458c2794b7ef58ca36134435) (.leaf 0x1ac1fbe599e5 0x6c4c5169950470bd89f4bcea4792c614fe450f2a73c237650c174efbf4ee31f3a763c7c535d2489552420f2297fbdcb6531d2614d623a6c13d636ec9ed256fb6837bf40a134435)) (.leaf 0xa02d1d1d628d 0x3132dfa4599aef4c1e5f387e688b1c9d79ce40b752c095) (.two (.two (.two (.leaf 0x168658315b8677 0x8332519d1d7ff8a581e29bda9c8edf2892bd72fa0f985) (.leaf 0x6475e287bb8677 0xa15c957f4c2bf2672f1bd8f48dc0a8d63655649cf562cd7363ccb748f20998f45f2e4eae05)) (.leaf 0x23813208dfb8677 0x11d5522e880653d88af7eb598029cc13cd318a2a2cc0f804794b7ef58ca36134435)) (.two (.two (.leaf 0x168658315b8677 0x2982ebd2b6559c8fd33ad7c25b885cb55528233b884b4765) (.leaf 0x2e55cb948fd4547ae8901aa442b30f7 0x1e07ff4a3680f9902bfdfba0991f010f948fc4225505c92c62af48351a77bc4b523776d2a850adc2d913b6797f4233b884b4765)) (.leaf 0x168658315b8677 0x212d61f3a52b0d53ba5)))) (.leaf 0x12b3b96e3f3e 0xeb4bbd522beb802680df2102aa1bbe28d71fe907c6556d3b25c2eabaf45b822c97767530ee8a5a3f11d505fe697f7a3e3e14aca8c579f6e5786f04fb4)) (.three (.leaf 0x39793d0ea77 0x2218f6dc6f5c7b4) (.three (.leaf 0x6d1c281295ea77 0x371f25ebbd6e549de869321f5266e) (.three (.leaf 0x4a9bf53f4616fccc19c44946ec819f8b67f1cba892389da31a62c760b0b5ddcaa6b7f805f089ac5c077e61f4496e5ebb6d526dcf67843be2f78e71ebbaaf0d3d261cf3757 0x10b16f58baae00ce178b5b963dfe4138998c31b45fb7326c30a5c7ec4da4b0714f05bd7ea93f734323bcb5995746e7f4aae9cbbe57017ed5fa28714995) (.three (.leaf 0x16b8b03d9bfa77f913b041b69a13ad0e77 0x2276a341347ba0339d57a31d8a0b18c506ad75d3976a970a6caa69a268d3fe3095ffc57197b9eddc40e2034a0f253e74de411f70a602444c84961884e76ee) (.three (.leaf 0x83e19e82ea77 0x4b0bfe24f3a01b6eb8f1e27b4) (.three (.leaf 0x458b83cf3c7704a0d8c66716526caddd12253a8ceae3004c94d7ceb258f33cf036c01167951533047d27f06ac9db575cb46e77 0x12b0adf93ea8042ba7b2be2111993df0ce98793d37740f955779dab61ec88be0972704c84b7eab06595a2633fb05a8b739235b5d2b95f7545caf267299f7c16adacd23b5008d9cd9df180962495b5c28dfe7aed39c01239672172b05c8feb227d) (.leaf 0x13015d55a4e3914d 0x1b5bf2bd6625b628099586957aaa369fdce8a07867a58d9f6582c8e0b4d64a999d37a74344) (.leaf 0x1231ecda66ea77 0xa8da30d8a752f59194a70f6fb4)) (.three (.leaf 0x995c85684d 0x23364976d9e0905295b4d89c47ae6d2890496ca8c656dfa28714995) (.leaf 0x130c9c34c24e8d9f 0x20f8688d90f39b893564b2728a2b7d871f0b8a4eb35020ea697d47d95da9a0d0040773f3ec46c1437ec8493e7721496bd11b618e51e95c302251bf4cfa982fa6d1a5018bc57062196dfa28714995) (.leaf 0x899fe282f6c77d 0x14364ca0e7fecfbb976e45c6b47c1f4907573daecfd2669791495fa7eab71ba1ec26457d1b6e671095182ac5dfc65836a3cd1944bbbdf1e8c9fb01b32886e106c))) (.leaf 0x1a1090f8c6 0x94cc777a84d79613d0a89bfe8d22f10d4190d2c62eda1800bc6a16eb747c3821d6553eae)) (.leaf 0x4d1e7986c4d48d77 0x941d7fa92017a25aa36ee)) (.leaf 0x13dcbcd3a983bc91b71081287adb960e77 0xd81f932562d23e0525c21974ceb5b957f38333c29027b4)) (.leaf 0x8d1cfc28c6 0x14ae5c7d5ad54fc6f3a8f03225707399cef1adb483e6d7e047055e6e))) (.three (.three (.three (.three (.three (.two (.three (.leaf 0x405016288acb67ce74efe6c6a141af7 0x299811284bd19eb93605b10512d0d245dcb2b962f62d460c5c8242ebd35080959380a8e6c2be690465d4639613655efb8dfc095613e95451e6a33b0399571162ed5eb19f0e4e3951b4f5) (.leaf 0x12de07a8d343db8ad4bd8dacdf617b5dc5218f26063bd2c47242347f9c26354eeae8c8e49e65139f4998c1f5cf554b2056d57cccb3a1af7 0xd576c44fe138a637a901b285c5a6f67f77052ac62e0cbd0ac296b676969b4a44a5640fc06921fd19662b8f1e27b4) (.leaf 0x8df6e084331f36289e4c7e6c6a141af7 0x8aabc6fe440a3cceddacf20607ae372cb2239c5d520bcd235ca88857e48245f280b1de9aa51681482f854b314a5c545f5882faa97efa25ee11d09c9dce48493c3af096bf6e8ca863004659b79031ae429a37c8d70692c70ac1c90929f42e637aa2ae0e29e17a09e16b74886e106c)) (.two (.leaf 0x42f1a8387357ca926f71c8f6b404b49d13a88245213bba40d311c9d02ea3de4beb96a141af7 0x1b5bf2c24adc3cafe760eefe99917d4ff2c3b479f4065c00f719c96ea28d456dfa28714995) (.two (.leaf 0x2f565e2270247300b1005e40d2121504b484b23a39a3c8dc7d50f5df7 0xa2b37466483cb5a33b3453c259854c07e45cb8809098d8f2e23454) (.leaf 0xa840ddeefa4761e97dca042d5371f7 0x2ac573fedcee3f0ce9a9f6ee45a25d0a15812cb52628b385361e31519cc58d4486804a3c6feb50b406bf09a2f4e3457befaccad844d930498ce201a97d8baa5de14c21a56dfa28714995)))) (.leaf 0x1b2f6277f8c6 0xc3ad0bbc942f18d463c5da90b923ef812154344) (.leaf 0x10741e8f8aba2f40cb9134f93a2a7a63c5bf14825388cbbf956eb6b32be82f166aa7384bcfb8dad7444623577 0x13cf8e8dd030fd62818befce284c84961884e76ee)) (.leaf 0x23a4a97c4948d77 0x1526b72247a36ac25aa36ee) (.three (.leaf 0x47308861106 0x2f568ebf2604a8b77cff0b1ce05ffa13100f537a5845186f17ce45aee) (.leaf 0x1d20d84d17a9f4478c6 0x28c912cf40e9c028714995) (.leaf 0x2e4a58acdec3a9781b0e2302504428c3c6298fa4d9341dd5e2c4c9ef2fe1f29359f27e56977 0x8b20f9af69e0acda9300961ab1efe20bd3ff2e81b2a2d5d2509fdcb54b8ec0623c1fecd7c343c12154344))) (.leaf 0xf95cf6b4be69e 0x6f323fe9575cfa83f0e0f5d2be6b7302a8fc183957f38333c29027b4) (.two (.two (.two (.two (.leaf 0x2c6c6701fad287f343fa13a9177a03757590f3901af7 0x249109f62d1353e4d290f9ebedcf4f0443602da488bdc335) (.three (.two (.leaf 0xb0b9b9fdd6fc60a776446834299c8049e07679e4ce3ff26175faf0e71acf7 0x357ada1394968be4daf0579d1a84b5a81660a2b04d0b059d3a0cb5d8affd9ae69da0a4158441d424b235) (.leaf 0x61307d5121995db6c5ba9f5cebc1288c44dd3fda63cdcf7 0x6afe054ec387ff2ebbb5b4e2f8bbc55dce64b11ee849bc4b6158441d424b235)) (.leaf 0xa1ccb3b3e184fb59b2db5364d1c3cc8e34dda9cf7 0x2f8d645efe412052b93d5e74e62d83d4d2faa16e849bc4b6158441d424b235) (.leaf 0xdfec1b29e8df6fa7cbb1d38dcffb3a56344558d7626e0f955f590f3901af7 0x71170548726dcd51406e773048432cf60f9db6c2d55b5239b024b235))) (.two (.three (.leaf 0x1e4c417bda942830aed161d270fd4560c6d63033e7ab588ef0448abe49395680acc05f58f7 0x4bb5c8e2e31442cb26b048c879f6e0b60ff76356f668885d10d531a20c8c54ad20fd3dbc5040198d73d4ec90f0614effd56b6bdab4c127e44a28ec4f40b5) (.leaf 0xc28dda982fbb609a5868229fef8e59eed5f6ef5906cad4c2b9c809111e491d8abb2f9af7 0x108b95367e2195867e7a6fcabf791f22847aada6659baede9d43a8c0e5432585b61b7c4428a7036bdab4c127e44a28ec4f40b5) (.leaf 0x20ba2afed818cc18a6b20ab5c4037372dd7ac9fec8dc6a141af7 0xb5269d03619ee659d49cbb7319a77b6442427ec2ab4c127e44a28ec4f40b5)) (.leaf 0x8068189f129ca141af7 0x980c109e8badb8494d7d3285cbe3c6d80b9dcf848e249278dd94f768f9f4121fa5dbc7256e6f6443d6bdab4c127e44a28ec4f40b5))) (.leaf 0xdbe4f588e6cfc694f1ed17bda794dd4c549cb6c0e054cc84e6f21a39086f7 0x9ccbcda53d5fe835697febd0777cb58af7bd96f194ca54ddb4587d391319b3379bdb3be2236bf9e95276d40ffdb210e6936e9f79c36a0e3fabd9abb0d9b78d330bec0db80abb6e9cff93c4fad239614034494f0a6656688e0275)) (.leaf 0xf3c955e05cb61bb1106df7 0x23110544d37b2f0731b02586ae41e44dc976167391aa0b7769321f5266e))) (.leaf 0x1fa3c6a8c6 0x7e3bb823bbddb23fa17b631fa1f8181381f1adb483e6d7e047055e6e) (.three (.leaf 0x1fb1d78237dc228ffe4fc996a4652185a3577 0x1342cff65a3a2e7bc866822ab01603ce0b84f80b5c7b4) (.leaf 0x6cc4115ff561e6e8f2b47561a0fc975784e8c247cc99be3c6b6b85e599cf9ad4a77 0x1444546469511f5bb912df15cbb5c7b4) (.leaf 0x2a32c6c7ede 0x25020f4afa9b5c7b4))) (.two (.leaf 0x1c78c0dc7930a1d3b5a5c979268ca6c0a62cdc3983bc174c46751f1b56e262d641900b3d 0x52554177c31294bf20033af07db90396ba6b4c9dda68976255ee18e7a243b066f633057fad7ce59c7550eb27d) (.three (.two (.leaf 0x31df43d0b3d 0x10c51b76e09c0ba983633f9e8668c9965f3af9936e651ac070c1b0930437c4575b8e9dba83329c849d8ea3008e37610cd54f96b9d61dd0041fe58258b3812154344) (.three (.leaf 0x3bb8ea1cb76429fc896efd4bed1900b3d 0x2c38f762fa66bda2f2f70d5f20ae9cd13de348bec0da27e643449c829f7b2771694aa2ea005795b9048da3060ad89d50eb27d) (.leaf 0x14446e8dfb2b90ac04b7f44b1e2f9af7 0x57fbf14970b4ed5974ece56de3a16c4f28f8a919f853f77a64a645aeed206ed9d7f7a217af4bb0c2325463faab769de02f443d864e940a975d550eb27d) (.two (.leaf 0x16eff820df7d57 0x1a79c1a56634737195a16133f6944e5d7ac144a3b0d8ce8f40b5) (.leaf 0x2fa882a55f9dbc46adc3898d98285d6159b1242b3d7604a22dc8015c15c5902ad82b75dcba81a0d 0x119f67adafef641eb6e8f9c9df2838bc6b01dfa9e6384c0fe5b44b2f065a63035fa7df2482235665f32cfde3017e90fbf90ef076180880aaa0c63561d7064a9092d84a8da3060ad89d50eb27d)))) (.leaf 0x31df43d0b3d 0x92e4dc15f46c21915f50acddf4d929549ace995e5136ec54ca7d938e5adb27ed3fac0d31ed7a4a5187aec42aebaa284c78319fdf3647550eb27d) (.leaf 0x4fe2b09b6fd0a13e 0xa4e55aea652bb46fb64f66f925d2288d0c958146f1acd787b4bf8db7e788cb2fcdf5ed4398c1b7d2fb4))) (.three (.leaf 0x12b3b96e3f3e 0x5d269406f25a5f0c674348bfc2df619a9dbd4eba3905e4a47aefcf1c9f8be2da971c0acbf17bdad54e23b31d0bdb80af621e0d021c88a287cf325b8fe10c4159ff0312c5be79f6e5786f04fb4) (.two (.leaf 0x703658957c4d 0x11b43c565d04d3782c03439c6b7ba38959e17b1f508310d4e8abf1fc07f07769f2d70bbb9ae4d98d017815729bf3fd074c148fffd184109025053cc620b8490126db9306b3d60e3a3f76ddf6ca36134435) (.leaf 0x703658957c4d 0x5f4f986c6a14243efa8a738e005527684e1ecf1f8924b0eb4dc9f7e7576196394a8fc9b4ad3db082b9ec07ed0eca36134435)) (.two (.two (.two (.two (.three (.three (.leaf 0x5d857852d2f516400a6fd8bbbb3804ab334563a6d312479ca81c2b30f7 0x67e30c664befa01b990a83d26bd692f74feb392318c2bd6ed6baedf9eacd43cbcf332289649b93876a168d4d270b2131df09ffa4f73d345333c8736e9170275) (.leaf 0xb9f70f4a149738cfc260bd9c1dca0f80c0b775cb293a6d312479ca81c2b30f7 0x5a5395a1187003727216f61df1e01b1a18b93579d8de16aefea3a4af7c3059bc6981a4f5b41b45d180da2b1a346b5a3c1fa5cc50e0275) (.leaf 0x190c40c7b53f0c3eaccd1e088771e9659eff1e29013a6d312479ca81c2b30f7 0xc476829e15e33ff324b9daa93e8ecab14ad6f3d721715a4125dad283c8b2bcaf3d803d3fb8dbc60c9e9a00f18061657181e2566fe82c15f38480ad0eca36134435)) (.three (.leaf 0xd7ff7d 0x6203236707991e1b0acb815838b4254cfd9b4bb1aaa009859b4ebbb43b784dafec1dd969b0790ca36134435) (.leaf 0x31883e2ec866963e26768d5b41fb2f5f45fa9eb7556b6b014c3ecf65f7588c7c62f7 0x64288fd62e3b76321ec48b43231b78e8b38bdc7f3486a76cdf5b99bf2b805aa7369f7dfc9a9d95f161d9deb58a06f2bd2ec9ed256fb6837bf40a134435) (.three (.leaf 0xd7ff7d 0xe5111607a3b7a7caf1ac3d075a126586359831400b0c5b7114f20b9c703c361fa7eca36134435) (.leaf 0xf803493c5ace2c6982e3293ed588c7c62f7 0x2ea6727497fc0f2c9812f3ad1acea948df64200f53f7faa7eea36b27d) (.leaf 0x50c6e8d 0x22ef4b3e4ee3e6e))) (.leaf 0x441df428d 0x4766386212aaab25c858541b6f9c47cee492ca0b752c095)) (.leaf 0x89fc822aef0ecc174ecd5253578a9ffa478e8c9bf63a6d312479ca81c2b30f7 0x2f43bde7ff63e3270cea461e1f2f556058b39a998b4ee7c9a08e303e63c7a9eec1909a6c498a6a35d39a36b7af438d5e7da274f510e4ab708ffe5f5)) (.three (.three (.leaf 0x420eada92747375eae9b59d37442b30f7 0x31a963b22f3323390a4b27f6e20ca467727bff41db8fdd3564d456c264e42decbe81fa8827f073f593b76fa15d369b119fed38ddb1521c5166a4906f900b5e0e23bd065d4112b20d0f06395ca2c35618bdcb7679b329080b7b63bb95acda8a59bdb6c7b2edb62fd969b0790ca36134435) (.leaf 0x1974e2683f78f526832841987c5ad3122fbf39ad0f1bd6525e8ed2995d0fa2f0bf242efee99bb9b978b1b420ccd0f5d56da4616f7 0x146862e360a9addc52d72ff38b9c6199f823cbcc5cdd18b02783055e083aaa78c92a546013c4361ec03dc7776ba940ea023640416eca36134435) (.leaf 0x2038254b7d 0x3ee357d60b37fa5a1e6b45e36135e88b3359f123cd410fa44e0743b784dafec1dd969b0790ca36134435)) (.three (.leaf 0x10e8dc5d97bb4df81f98c9cbfff7442b30f7 0x6b7a6656ee561d9f1e3c2afa52b39e55b62968467024ab463bde82653e84f4dbffa4f5b41b45d180da2b1a346b5a3c1fa5cc50e0275) (.three (.leaf 0xd5af1065dc8acc00a4c758a6259815c89ee4deb9c10ace55328f2826cf0f76b4dc86b3fe9352cbd20928a50fa55bb5c56fc3ddd60de4ee9de199b0c9f97ee2da4616f7 0x6d2c597fd1251dbbe754884704cf8f41daa2089b2990631d734cec684aa6a9a0070c92fecaf4b88c3ea7fb27444c1781ba0bf9ec7f4ba5e9a0b752c095) (.leaf 0x6613637ec87d9960a3af4f677 0x8e5bd84cda98b28bcc8adde03e6e) (.leaf 0x398159ad38d 0x2c9300bf05dc8a4ac7f7bf5af0d0002a77d1fe06b4)) (.leaf 0x1ab23320268d 0x9b7e8ae38498dea65c844a4e7b251a5e9a0b752c095)) (.three (.three (.leaf 0x370c997e56a78aead17677 0x7a8b59b4fb55b945bd0dfe130042eb8aa7786cf07f9619c25c27a9e4c29bffc0c320990c93e02b8fdf00fbd932a2728657015814bdce0083901a903f35b09e7d7f5eb96126873163830af24766e926d07c573f7b4) (.leaf 0x1ee439e5 0xba2d4c524639a47c9790525d4ce8e85de63689daa16f7e13c6002a7048c2cc696c9c625338f162d81c6de6f7729e5136fd4f5) (.leaf 0x203828d9e5 0x18e59f3aee1f0e8c425d24737aafb59442f9f3ce4af4c90beb1e8a1df16ef599a83665f3e819f6ebd94a529277c9548d7338595729e5136fd4f5)) (.leaf 0x15faf359468d 0x43ad386810f29dfec0c9ae68e9626c805127eaadbec76b27d) (.leaf 0x2a86 0xccb8b2ff59f3e6e)))) (.two (.two (.leaf 0x3a1772a9693f4a8ea05d096842b30f7 0x16b161e595e1f7f7d57148facf6b2d5bf90700daff1d9f49a9c22010b6695cc2af5fd2e87e5c2b30ce44b2bcb3e60a35) (.leaf 0xb5a2556ad21e577 0x98d8994d82b82426b2a8f49f1002acf19f61c2b1f72469bb69eef5d63ae5335)) (.two (.leaf 0x8d7f8053f90f856ceb6536f4abd1c20ce8e0a22b800ce698fa0c734e25c0f8290ced88c81f2912c89d8f7 0x28201b5cbb9bd0a9eae2bdf76b01c3ea50986d267a645f3db735014471718b3f474c1545613db251ee22359720fd2be0599f4c3d671557d27f9f9673fddb1772a87f566b80244e1e4cbc03a9a855757630dbf94fab9490fec4f40b5) (.two (.leaf 0x98c37705b91b72b4af8da6e17355560489c77da9970093c895a4122442b30f7 0xe70abc60fbd006a9d25078b5) (.leaf 0xb5a2556ad21e577 0x3b922669cfa643de3ddbf8cb32fdaa66424599adc434ed47f06b5))))) (.two (.two (.three (.leaf 0x7d1de975f2046debf27b1a77d147d50f5df7 0x19540ae06308bbd713bf5aab79ef3258b52643c53db160f546af68b36a5a852d331d15793c5bc47840bddaca36134435) (.leaf 0x168658315b8677 0x3a4f40b79b558b875b29f970586fa9dd9aca36134435) (.leaf 0x53ad007d8e0c4c0f812f34c4291b3ddce1d763147d50f5df7 0xc8e573ea85cd11ea36134435)) (.two (.leaf 0xb5a2556ad21e577 0x5bcfab25e50e1ca3a3812cc2f202cc30376bfaf5b5f9bf9b1f60aaf455560b752c095) (.two (.leaf 0x6a3c38b614155d3dca1e577 0x22d00f3e15f878cf97b71e19953dbcbf7b12b22e22b88b2fc353d03197a701e2500979cf15e855c5a7176b520e185b67d19548b4dd07ac3d1c1bf9cc2bef2843d38ffd082ded8b4aca36134435) (.leaf 0x5edf7614fe931748b52fcb56f053352d6eb73adfd31a97330e9c7ca75262fb7e8afd7b6053af63d82fbdca1e577 0x27eb7153c7262996a1b678ede9afd8854727ef2a040da02e60a999bd1b4878bd48761bab61189b65f87cfa8fd03d95e3762f1761d2dc0c3478465dba5dc2c5408e9aa51c1bf9cc2bef2843d38ffd082ded8b4aca36134435)))) (.three (.three (.leaf 0x112bd4db6fa0f055690f9e58b7ffc42b30f7 0x114dec14a4dc01708f0815c5438ba6702a2b4357ebd4198e776ff367cdd0e9a59a3c55d43515) (.leaf 0x1ab23320268d 0x230695d48654f83e4abbfad69e64890314c88808ff798b4995) (.leaf 0x168658315b8677 0xc42f05d34baf18ca88769f04d75a7b22ba4547caa0c2a772fed5c26b5a59b068adb703f158eb72383070273c317bdabb1f15e8a7ed02015282f7761c797ff868fcbf154a68409835f5647dfc009654a1d8f1419e5720eeb9ad27c30b44679fef8c6bbea77d1fe06b4)) (.three (.leaf 0xa8b86bfe3d638e8d2ca9ae90a28b7d 0xcec15c44e1d71a2e34bc57ffd0ab25ca0e00348fec1dd969b0790ca36134435) (.leaf 0x7720410999e5 0xd87f86a291d653a6dc6bb0cf2912fc40abf96a4fb53ce5d13bebd4cb89cfc2001c403881fa29829cc690dc7d2c2576b703ae58ce9eaa168a147911b05b30a6ab889f43baf48edf4012643bc807954151a95e1f2776072ed99651c6a332ca36134435) (.leaf 0x224a956d3053fea09160e5003e42641a3df014f83e93a83f2ae997639dc6c990e03f74a21ed6b00a56015ce4e1f5253a26e5fd5899f132f7 0x6204d68feb316a568eb82086f1faa9c5248b37120aff0ffa7492f5bf4039660f50be55501fdbc0fdd7e332ca36134435)) (.leaf 0x3a9d2a0628d 0x2a400cc7c28b096fc1f11a3d4f82c7f8b0e0b752c095))))))) (.two (.three (.three (.leaf 0xbdd6a73f3e 0x155ed966d9b397b6a1e6f4ace46ec73628e060400139f85c0d971db2cfeab40d4ad3aeed7b05177fc54d19f811c6f04fb4) (.three (.leaf 0x2dcf50d29636c46bd8cf44398d6f715f89f 0x2a3fd45ded81707062b31412f11f5d594f5b0c0fccb9a82545a6f206a7042d649b85a51d40e0ed06fc9964f1cee0d690cc82596086a9eeafbb56c55d8bbf9e0cba0f398c35ebedd04850f936df544454e6bb4) (.leaf 0x1b9d26909f9a530f7afe41416020e47efcfa925a2251f4a251df57 0x16b1783570a537a1051067c06efbdd966c4c1342a7c477376afa725d34abde812dd92813e1561a5eae6321440708e7b4) (.three (.leaf 0x703658957c4d 0x1f57ba86752c3b7e98553a51f66279629014b14b7ecd0d6aed1de9368b6236204d9450770829d7cfb0be0a034e7d) (.leaf 0x81be59a280c6 0xc3d8a5cb32d6e5e64d628e54b2154344) (.three (.leaf 0x1c0c7dca5e1f79d914bc66d6414fb16c5eb68b02e67036e23508991379565ee9eaeb99ead5ab82f7b41a3f3afe638557 0x1eaacfac02bb11492e6b492f06649d66cc4baae028c92a738f9ed13b6f4bd3836aa0032d4f654dd75fa5afa7329e60cdd66faee) (.three (.leaf 0x8bcb28278a1f9b40ad18737a9b2c6e03ae41ef4e6261e0169c2b30f7 0x1501a9bbc39cf3748c7195ce3848a4850d963ce9617f275fea042ccfef14c8f4084cbac82d10cbf28a0032d4f654dd75fa5afa7329e60cdd66faee) (.leaf 0xa31c4f699b7d 0x632c3f6f307d8b9f418a77040221400a669e60cdd66faee) (.three (.leaf 0x4c9d5acd2e285cd51838a4b943c08b47d94f2d0d7a9ef28a66a712645ae07eef019daba0d16c4fa84bab0b1cdfe1c6b33844a80c20eb62c9e1a6e0fbad97ad604ff9854bf436f81aa442b30f7 0x2380e2ef5200556af2ab97c7d963793a15b05dee99628270aaedd5cf3b823503d2292a92ca413fcbb7529348f0148c42e643e44f8f636a7975228a0032d4f654dd75fa5afa7329e60cdd66faee) (.leaf 0x1e38ca156b4438f7195cd0cc90087f1f04b8b577e26b6bea838be81f01577879e9fd8bca64c44079861ad97ad604ff9854bf436f81aa442b30f7 0x1e04ce12ca2a2183c13f5a139f9efbde183ecb4929cdb461f40603126e0032d4f654dd75fa5afa7329e60cdd66faee) (.leaf 0x441f8e38d 0x40ff3e72e3158de7b4))) (.three (.leaf 0x94a106bbc386361cc613875c18a47fad9e 0x332f5a5354e7f871bfeafdaa2f6dfaf84e3f49bc9f1078a9438356bf2151fa129e60cdd66faee) (.leaf 0x3d2a957cf134d 0x671223a4fbd61fd9a4881e1f260cdd66faee) (.leaf 0x30e04cdf5de5a410702ed49b7d 0xa8215bba94b2c7497b6b612ba226e0d24ec52db43fa5afa7329e60cdd66faee))))) (.three (.leaf 0x159fb567628d 0x6b37cee6efdf56765d) (.two (.leaf 0x18c581ae941c80e05ce7b3c9dbcf7d83b7 0x9e1a880dfe62ccc2b10b99142ce7614f57cbc79dcff4bd61419f6fad25489663ca86abb3709836a76c20accd908b0317e127bdc30ec407d9518edca36134435) (.leaf 0x23813208dfb8677 0x4827d0d38f6ca428c83374a6170cd1ca36134435)) (.three (.two (.leaf 0x130c9923b4d4ae77 0x993c0f7ed817ad7058e8a273c9cf59981ca36134435) (.leaf 0x22a32281be4a35bb7 0x644c9c22af1d040a2432b32e00508ad364c12154344)) (.leaf 0xa8b86bfe3d638e8d2ca9ae90a28b7d 0xcec15c44e1d71a2e34bc57ffd0ab25ca0e00348fec1dd969b0790ca36134435) (.leaf 0x3f18a2b6bfdfb4e76541f431c9d99e5 0x1ee06fc86e8d9d01c5cde63a6f4315f8fd4ad456eda4fa35beaf34c3087f6e02927d11f1db1e837bf40a134435)))) (.three (.leaf 0x1fa3c6a8c6 0xb8497ccba05702061afaf1d6b9938a5f61a134e7d) (.two (.leaf 0x281f0173815e5253f365e7b378d8be56683be68017c2a17b88b1d4b5c39f0122e6b7 0xacf14dbfdc42483dd2db10b5c7b4) (.leaf 0x158d8c855bb7 0xb43a1a3e635c7b4)) (.three (.leaf 0x545f66c66 0x6eb27734e962a6d8e0091d539204c7e21194132886e106c) (.leaf 0x545f66c66 0x2bd2d85fd63aed7a28ac0432185df890c3b51857d147e781c6f99fc75fe4a9b38c1896d075e76ee) (.two (.leaf 0x28ea8f085235bb7 0x24c4086593dfe39ddd93228376a18a75ecb747055e6e) (.leaf 0x5fbc8a95dc98833a7a6536628002b538d9b142f0b7fef7335dc13d18cf175ced112f0861010e1da59fd27b5dbc25a6531d4b5c39f0122e6b7 0x3f0c821352aed394bcde09fd182c833cc491b8af7893e13ff71a229b47055e6e)))) (.three (.leaf 0x4915acb72084b4cab0f49022a4ff905d8548a9ac1ea9593b845d13dbef1876211b1703734451900b3d 0x45ca8f844530745b7395755a0f606036c24aca9532dac7eed8f47bdd23ee22d277fcc8d78576f2448f1bf196265746154344) (.leaf 0x938bcc800a0a92bdfa13e 0x37caa20c03b37d2fb4) (.two (.leaf 0x9663e20e2247543cda677 0x40bcf5403cdd0eb27d) (.leaf 0x10b468d 0x1a8b1364d673e4136739d43f150eb27d)))) (.three (.three (.three (.leaf 0x152614c92598aab218fa13e 0x2e59aa7cc69a1eb799281987df9ad6bb4) (.leaf 0x27ce86861cfa13e 0xcea1b1fabe969c3c005a56b4) (.leaf 0xbdd6a7fa8d 0x25d56ac72bbda1924bde750eb27d)) (.leaf 0xd87b68e00451d9a7e8d 0x266c2df78eb33771d2facca322fb7d5856412b332bc88513977b10b61dd1fd950eb27d) (.three (.two (.two (.two (.leaf 0xdfe53e6a5e084b0688616d77cd5a6639d589f5aad9f967ee544da51ac5822e9230f46080634473aff4d803f301de7424e83bdb48fb89f7cd1d4aca0aef6bced0f7 0x483c59cacc99bcb1a70043f207db24244ba6c03d) (.three (.leaf 0x825552d9af09300b86a928f7c3f0da972482acc18aaade58e677 0x1073919bb97018849aa2623b72b6ae9b93903c021ec3d3c86bea4c1aa59d57a999b6a5d602c3da8244ba6c03d) (.three (.leaf 0x2c923adb9b6815f48fb61d6a988ccce77 0x77b7e0c567511d8f517c5fac93950eb27d) (.leaf 0xf3c03253ffa0cc68fd5537 0x149630d5cbb7c4b5b7aadfdedfc849713c71c607d85c8941bdba000bcca191bc5f423fe25285966f5af6006924b464c319fab70d8c6c93950eb27d) (.leaf 0x1eec31b25db6da2cdf091d2647a5ae27e74cb6fc2c2eac15771d89595d1ce77 0x185eacf36a778c5f3c07404671c8f48353c61e19cc96dd532cd3cef5081deb404c802bade2bf956748460f758b70d8c6c93950eb27d)) (.leaf 0x887e4633a9c421761a6f15711e1c0a430c13a2cc74a8a411088d0c228fc8ad4189c17eb2cb37 0x487a89a6cbc33d5def6b32cfa05b50ef6ad702c3da8244ba6c03d))) (.three (.leaf 0x257179dee584abc3e53d7b23cfa3dc81a0d 0x70f3642fadbfb7d9da0b73ee94c2e42e5aa860d9575689260d23e079bd02ad89cf8603be56c853f8869fd1a5b5950eb27d) (.leaf 0x5425ef6d3ed6403ef0eec89c3050eded1a0bc1ee1b67743423dd363ef5b7f8ccd32cc9f58c6af28182f1ad7245ecaae6cd0ea3e9dc81a0d 0x33dd3e07fdfce1dddd4f7953711b613fae4da53dd0f71a8c31e8fe5a2c19d2d924dede6aa392d34f9a1f43c11436456c853f8869fd1a5b5950eb27d) (.three (.leaf 0xd74e4d 0x644cc3541ce21dadcddfe94e19722f84f15950eb27d) (.two (.three (.leaf 0xb15155eec77a90a665603ed89b51bafb7fabca0514401dc81a0d 0xabc385218f78d808026bfff50eb6e5c52df953a8684cfa855c7bc87436456c853f8869fd1a5b5950eb27d) (.leaf 0xe54b095fda97b5dfe116ba2fad4c81a0d 0x2be7b67298da69467c432f7023ae81b23b60a2401df507e931f813485f0da83aa185315a50a92425950eb27d) (.leaf 0x415e18e69bb2d8c6b66ab1e737ba4dc09a1c08a764725b7ac90c456badb24d8b833316d37 0x308824978f2ce59f5e35f922a85aa00a7c6cf19f11d25697bfb7d56c853f8869fd1a5b5950eb27d)) (.leaf 0x2ed02759f5192c7bd2881a0d 0x6ce87117df8c227b403302071b5feb6e40939853f8869fd1a5b5950eb27d)) (.leaf 0xbf8850715e93af23bb7d27bdc81a0d 0x191a9bad84e68904c423e4a57eff59faa433036f84bdcd14e8d6c853f8869fd1a5b5950eb27d)))) (.leaf 0x7ed06fb26b39f5e6743f715a19ed2ce817665132e0436e164adb55b7207081a0d 0x4cd256396c950e564a24c02ceba89d1090e859f8f7c969284351329eb75316ace10b9)) (.leaf 0xd74522db9828d 0x29c11f908ce1a5d) (.three (.leaf 0x106f11209d0c6b206c11a0253a1bed104a287111ce0013992c4037167631b4b9441cb30327af7d57 0x9c8bbac065b999c5436011869ae77d4a0788ac59a61e55492091171fdd50eb27d) (.leaf 0xdedb87fef0367b97639d00aec48bf1f8de7bb8aa19d7e3a3337b5b4b36b38c0ca856b9df05753b2e52d26ee677 0x5a6f9a8f8ceda3ba7e954f49577cf8cad3df14546b1c803e9a76f7561074a38bab74b838b26acc421498d77c4f8798aeed06e6a1529d907d950eb27d) (.two (.leaf 0x76b4d062905d647bffbed52d485003ae927462401b38b59b439f99e7b91c767ff9641d8f962283cd486060254ee2ad46d9c4f827e7f859b8d26ee677 0x197feb1d2238a4ada8d20ebf520f784fbf2704db04e470f1cf0b02e0448f44ea76852531a15f33f46073f592a4b02eed06e6a1529d907d950eb27d) (.leaf 0x1c1e9bdba09769fe4038ded26ee677 0x28504c56513469e6ddb0e12a8bc1b6809a7aed42ed06e6a1529d907d950eb27d))))) (.three (.three (.two (.leaf 0xd5072c356e5f577 0x23bdbb846c7d411640b2aeb95712bd0425d4deb2b8b0a15c1d5bad5033dd874f9e8eded196d9bbf4da5474b817ae8a55bbaee) (.two (.two (.three (.leaf 0x47308855b9e 0x148ff39f1d86b3a9929d24cec643d98b140835a6848b027ed8ccdce32e4b52f770179239865418906a8735408228aa918eae8a55bbaee) (.leaf 0x1ab23320268d 0xf912625910951c56bfcd703ae9fe4817f9b408ff798b4995) (.three (.leaf 0x456b62efe6d9b8193899c6bed7cf70256c03320918e1cbb8677 0x23ddf0cc85de9bd951d3ace052d4cb5603ab4fd17a51d5b256f17a8f39d9149fc499146c6296bb42d07a8cee90bc8739db3f295212685a4d937588ea8aa0ff75260a6e8b3107d) (.three (.leaf 0x87261432a02b7d 0x667ad4793ff23b13c48d317e91deb2e93ecafcd013a6de8e76a0ff75260a6e8b3107d) (.leaf 0x995c8580c6 0x6086987acca5341d0e36b108ec24e77a33accea8bfa374ad9f88bd) (.leaf 0x47f35924b701830cf8d93174102af67a98fe1577 0x24166fcaac3832b3e4ca008d6473d4873346c646fbbd01e8cef9a9ef3afc768c5b62388761a8f7ca2dcfdf986c8be970f7954b27c19eb7014b8de98b0465f04a885cd67f7ea4dce8b3107d)) (.leaf 0x2093148b53ecba61f9dbfb3f772e6f3fd77f684762d355fbf7e8b1d048754b147b3e50d0f29fa6d37 0x37bd4aba0573ec2fdcf03f2027914ccb84396773e65807272086a0ff75260a6e8b3107d))) (.leaf 0x25ac34f3165f577 0x1df916a1a957ed31e3004ef4a8671030876fa757dbee107f538fbdb2994ca1eea6954dfaa9292e3808b03b6a32c228da143f00e6f410e08e47a73baa40f5c7ca36134435)) (.leaf 0x8726112b25f577 0xa42734b8549cc0f3f22d1afbcb711b779a867ad4369c14185580e8bab1c4514fca36134435))) (.three (.leaf 0xa8b86bfe3d638e8d2ca9ae90a28b7d 0xcec15c44e1d71a2e34bc57ffd0ab25ca0e00348fec1dd969b0790ca36134435) (.leaf 0x1dc0b8a3204099d1cdaf9baa4ddf8e602f563332cdceb4712093065e354f9a0480782b7d57 0x24f9e11bce454838d04e7a2b523a4adccc6efe2813aed9bc4e2de389ec9ed256fb6837bf40a134435) (.leaf 0x8b20f99420bedf2a4b04040ebd33023ea20c47667d0e2dd3bc67535587f2c925f1744a78f81aa442b30f7 0x644c9c22af1d040a2432b32e00508ad364c12154344)) (.leaf 0x159fb567628d 0x6b37cee6efdf56765d)) (.leaf 0xbdd6a73f3e 0x8ff333a1ddbb4fe1bccf95c085a82d14e0d2b5cd0e914efcb1b152c11c6f04fb4) (.leaf 0x13d813717c4d 0x11b98a00160ddf7fffb54cbeab5a76d929d7e4ea4fec3277629c504823cb850fd04b1aef1c8194bc8b3df0d6f7ca36134435)) (.three (.three (.two (.leaf 0x73d44eb856e343c85a292985dfa79062054a867f0c52f255fc987be69e 0x57d4e2c409420c4bc7ee75af8a9910eddbd4cd044d7015118c0b7f4d0201ec4ad7e09a8f3648cc5d7ddda1c6eb095336b53100833c29027b4) (.leaf 0x941223fcb5c7be69e 0x4abd31ab51688f1e1a988bd3afa79)) (.leaf 0x3757e231bbe9d21d4e63382ab4737ce9a24ff25e5917f8f6fd5669f61ac8f81b9c5c27612405ed466399e4f7 0x1a7a598045f48046be4e3a2e13d233fb5eff4d37769321f5266e) (.leaf 0xf283604af4d4ce77b116bbe23981fd5f97ad6e6deec31263ef0676ec69b147c8118fc0fee9b7018c89cf3757 0x170c6a7d912ef777e81378541b2ac5be641a45a857e23b14c224d75fd4f6318ab06c7131dac4f7a2c701b0c6691a04e27c681dce765c5321bab81bdb5384894132886e106c)) (.leaf 0x4825b0e6bf1f787088c583756c3f449b943028c6 0x135a9471da7565c53bb02eaf11b79b30c12154344) (.two (.two (.leaf 0x1222a1495eb310255a5a7950b4af5e2bed1782e20581d35f5df8dc0601db741cd4d 0xac32119e7d6c9005a7a185f957844f8099d10b5c7b4) (.leaf 0x122f5f917e8b37 0x2218f6dc6f5c7b4)) (.leaf 0x16b9e471952af00f7d7ffe8d985741cd4d 0x1603a96ea0d204b91665511c9420f2e72262fa776710017768c44f8099d10b5c7b4))))))

theorem cover_ok : check cover 0 2 = true := by decide +kernel

/-- Subtree 1 of the 667-progression cover of row (3;2,5).  Stated in primitive terms only, so the
assembly file composes it without sharing any definition of this module. -/
theorem chunk (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (t u v : ℕ)
    (hk : 4 * u = 460 + 576 * (0 + 2 * t))
    (hv : 3 ^ 5 * u = 1 + 2 ^ 3 * v)
    (H224 : ∀ c a b : ℕ, 0 < c → c % 288 = 244 → c < 3641 * (4 * u) →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 2 * b → b % 2 = 1 → (P a ↔ P b))
    (H303 : ∀ c a b : ℕ, 0 < c → c % 144 = 91 → c < 3641 * (4 * u) →
      c = 2 ^ 0 * a → a % 2 = 1 → 3 ^ 3 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H314 : ∀ c a b : ℕ, 0 < c → c % 288 = 82 → c < 3641 * (4 * u) →
      c = 2 ^ 1 * a → a % 2 = 1 → 3 ^ 4 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b))
    (H325 : ∀ c a b : ℕ, 0 < c → c % 576 = 460 → c < 4 * u →
      c = 2 ^ 2 * a → a % 2 = 1 → 3 ^ 5 * a = 1 + 2 ^ 3 * b → b % 2 = 1 → (P a ↔ P b)) :
    (P u ↔ P v) :=
  check_sound hp H224 H303 H314 H325 cover 0 2 t v cover_ok hk hv

end TriplingRelCover325P1

end CollatzConjecture
