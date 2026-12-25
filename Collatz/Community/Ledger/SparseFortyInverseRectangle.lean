import Mathlib

/-!
# The 40-inverse first-contact rectangle at the actual-S mixed point

Lean replay of findings n-5e60212213 (@JulianJuan), at the mixed point of n-4df482a809:
`N₂ = -1`, `N₃ = 2^(-127) - 1`.

The note's state is `(e, y, x, b, a)`: ternary coordinate `y / 2^e`, binary (signed)
coordinate `x / 3^b`, `b` = number of `I` letters, `a` = number of `D` letters, seeded at
`y / 2^e = (1 - 2^127) / 2^127`, `x / 3^b = -1`. Both `y` and `x` stay negative along every
legal word, so we store their magnitudes `Y = -y > 0` and `X = -x > 0` (natural numbers).
In these variables the note's recurrence reads:

* `D`: needs `e > 0`; `e ← e - 1`, `Y` unchanged, `X ← 2X`, `a ← a + 1`.
* `I`: needs `e > 0` and `3 ∣ y - 2^(e-1)`, i.e. `3 ∣ Y + 2^(e-1)`;
  `e ← e - 1`, `Y ← (Y + 2^(e-1)) / 3`, `X ← 2X + 3^b`, `b ← b + 1`.

Screens of n-4df482a809, with slope `α = (27/4) 2^(a+b) / 3^b`:
* G: `α ≤ 1`, `x/3^b ≡ 10 (mod 16)` [`16 ∣ X + 10·3^b`], `y/2^e ≡ 1 (mod 9)` [`9 ∣ Y + 2^e`];
* R: `α ≤ 9`, `x/3^b ≡ 9 (mod 16)` [`16 ∣ X + 9·3^b`], `y/2^e ≡ 8 (mod 81)` [`81 ∣ Y + 8·2^e`].

Main result `census`: for EVERY word (any length, any interleaving of `D` and `I`) legal from
the seed with at most 40 `I` letters, the endpoint
* has `α ≤ 9` only at `(a, b) ∈ {(0,0), (1,1), (1,2), (1,3), (2,3)}`
  (the words `[]`, `DI`, `DII`, `DIII`, `DIIID` of the note);
* passes the R screen only for the word `DI`;
* never passes the G screen.

`DI_passes_R`: the R hit occurs. `DI_helper_is_B`: with `27B + 2 = 2^L`, `N = 2^(L-2) - 1`,
`I (D N) = 9B - 1`, i.e. the helper bought is `B` itself.
The kernel walk covers the rectangle `a ≤ 23`, `b ≤ 40` (58,321 word-tree nodes);
past `a = 23` the slope exceeds 9 for every `b ≤ 40` (`not_slopeNine`).
-/

namespace CollatzConjecture.SparseFortyInverseRectangle

inductive Letter
  | D
  | I
  deriving DecidableEq, Repr

open Letter

structure St where
  e : ℕ
  Y : ℕ
  X : ℕ
  b : ℕ
  a : ℕ
  deriving DecidableEq, Repr

/-- The seed: `y = 1 - 2^127` (so `Y = 2^127 - 1`), `e = 127`, `x = -1` (so `X = 1`). -/
def start : St := ⟨127, 2 ^ 127 - 1, 1, 0, 0⟩

def stD (s : St) : St := ⟨s.e - 1, s.Y, 2 * s.X, s.b, s.a + 1⟩

def stI (s : St) : St := ⟨s.e - 1, (s.Y + 2 ^ (s.e - 1)) / 3, 2 * s.X + 3 ^ s.b, s.b + 1, s.a⟩

/-- Legality of an `I` letter: `e > 0` and `3 ∣ y - 2^(e-1)`. -/
abbrev LegalI (s : St) : Prop := s.e ≠ 0 ∧ (s.Y + 2 ^ (s.e - 1)) % 3 = 0

/-- One letter (`none` = illegal). -/
def step (s : St) : Letter → Option St
  | D => if s.e = 0 then none else some (stD s)
  | I => if LegalI s then some (stI s) else none

/-- Run a word. -/
def run : St → List Letter → Option St
  | s, [] => some s
  | s, l :: w =>
    match step s l with
    | none => none
    | some t => run t w

/-- `α ≤ 9`. -/
abbrev SlopeNine (s : St) : Prop := 3 * 2 ^ (s.a + s.b) ≤ 4 * 3 ^ s.b

/-- `α ≤ 1`. -/
abbrev SlopeOne (s : St) : Prop := 27 * 2 ^ (s.a + s.b) ≤ 4 * 3 ^ s.b

/-- R screen. -/
abbrev ScreenR (s : St) : Prop :=
  SlopeNine s ∧ (s.X + 9 * 3 ^ s.b) % 16 = 0 ∧ (s.Y + 8 * 2 ^ s.e) % 81 = 0

/-- G screen. -/
abbrev ScreenG (s : St) : Prop :=
  SlopeOne s ∧ (s.X + 10 * 3 ^ s.b) % 16 = 0 ∧ (s.Y + 2 ^ s.e) % 9 = 0

/-- The five `(a, b)` with `α ≤ 9` (words `[]`, `DI`, `DII`, `DIII`, `DIIID`). -/
abbrev LowAB (s : St) : Prop :=
  (s.a = 0 ∧ s.b = 0) ∨ (s.a = 1 ∧ s.b = 1) ∨ (s.a = 1 ∧ s.b = 2) ∨ (s.a = 1 ∧ s.b = 3) ∨
    (s.a = 2 ∧ s.b = 3)

/-- Per-state verdict. -/
abbrev Good (s : St) : Prop :=
  SlopeNine s → (LowAB s ∧ (ScreenR s → s.a = 1 ∧ s.b = 1) ∧ ¬ ScreenG s)

/-- Walk over the rectangle `a ≤ 23`, `b ≤ 40`. -/
def chk : ℕ → St → Bool
  | 0, _ => false
  | n + 1, s =>
    decide (Good s) &&
      (if s.e = 0 then true else
        (if s.a < 23 then chk n (stD s) else true) &&
          (if s.b < 40 ∧ LegalI s then chk n (stI s) else true))

def cD : List Letter → ℕ
  | [] => 0
  | D :: w => cD w + 1
  | I :: w => cD w

def cI : List Letter → ℕ
  | [] => 0
  | D :: w => cI w
  | I :: w => cI w + 1

theorem cD_add_cI : ∀ w : List Letter, cD w + cI w = w.length
  | [] => rfl
  | D :: w => by have := cD_add_cI w; simp only [cD, cI, List.length_cons]; omega
  | I :: w => by have := cD_add_cI w; simp only [cD, cI, List.length_cons]; omega

theorem run_D {s : St} (he : s.e ≠ 0) (w : List Letter) : run s (D :: w) = run (stD s) w := by
  have h1 : step s D = some (stD s) := if_neg he
  simp only [run, h1]

theorem run_D_none {s : St} (he : s.e = 0) (w : List Letter) : run s (D :: w) = none := by
  have h1 : step s D = none := if_pos he
  simp only [run, h1]

theorem run_I {s : St} (hl : LegalI s) (w : List Letter) : run s (I :: w) = run (stI s) w := by
  have h1 : step s I = some (stI s) := if_pos hl
  simp only [run, h1]

theorem run_I_none {s : St} (hl : ¬ LegalI s) (w : List Letter) : run s (I :: w) = none := by
  have h1 : step s I = none := if_neg hl
  simp only [run, h1]

theorem run_count : ∀ (w : List Letter) (s t : St), run s w = some t →
    t.a = s.a + cD w ∧ t.b = s.b + cI w
  | [], s, t, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    simp [cD, cI]
  | l :: w, s, t, h => by
    cases l with
    | D =>
      by_cases he : s.e = 0
      · rw [run_D_none he] at h; exact absurd h (by simp)
      · rw [run_D he] at h
        have := run_count w (stD s) t h
        simp only [stD] at this
        simp only [cD, cI]
        omega
    | I =>
      by_cases hl : LegalI s
      · rw [run_I hl] at h
        have := run_count w (stI s) t h
        simp only [stI] at this
        simp only [cD, cI]
        omega
      · rw [run_I_none hl] at h; exact absurd h (by simp)

theorem pow_bound : ∀ b, b < 41 → 4 * 3 ^ b < 3 * 2 ^ (24 + b) := by
  decide +kernel

/-- Past 23 doublings, with at most 40 inverses, the slope exceeds 9. -/
theorem not_slopeNine {t : St} (ha : 24 ≤ t.a) (hb : t.b ≤ 40) : ¬ SlopeNine t := by
  intro h
  have h1 : 2 ^ (24 + t.b) ≤ 2 ^ (t.a + t.b) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := pow_bound t.b (by omega)
  unfold SlopeNine at h
  omega

/-- Soundness of the walk for every continuation word (no length bound). -/
theorem chk_sound : ∀ (w : List Letter) (n : ℕ) (s t : St),
    chk n s = true → run s w = some t → t.b ≤ 40 → Good t
  | [], n, s, t, hd, hr, _ => by
    simp only [run, Option.some.injEq] at hr
    subst hr
    cases n with
    | zero => simp [chk] at hd
    | succ n =>
      simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hd
      exact hd.1
  | l :: w, n, s, t, hd, hr, hb => by
    cases n with
    | zero => simp [chk] at hd
    | succ n =>
      unfold chk at hd
      rw [Bool.and_eq_true] at hd
      obtain ⟨_, hrest⟩ := hd
      cases l with
      | D =>
        by_cases he : s.e = 0
        · rw [run_D_none he] at hr; exact absurd hr (by simp)
        · rw [run_D he] at hr
          rw [if_neg he, Bool.and_eq_true] at hrest
          by_cases ha : s.a < 23
          · rw [if_pos ha] at hrest
            exact chk_sound w n (stD s) t hrest.1 hr hb
          · intro hs
            have hc := run_count w (stD s) t hr
            simp only [stD] at hc
            exact absurd hs (not_slopeNine (by omega) hb)
      | I =>
        by_cases hl : LegalI s
        · rw [run_I hl] at hr
          rw [if_neg hl.1, Bool.and_eq_true] at hrest
          by_cases hb' : s.b < 40
          · rw [if_pos (show s.b < 40 ∧ LegalI s from ⟨hb', hl⟩)] at hrest
            exact chk_sound w n (stI s) t hrest.2 hr hb
          · exfalso
            have hc := run_count w (stI s) t hr
            simp only [stI] at hc
            omega
        · rw [run_I_none hl] at hr; exact absurd hr (by simp)

/-- The kernel walk over the rectangle (58,321 nodes). -/
theorem chk_start : chk 64 start = true := by
  decide +kernel

theorem stepI_start : step start I = none := by
  decide +kernel

/-- The only legal word with one `D` and one `I` is `DI`. -/
theorem word_of_one_one (w : List Letter) (s : St) (h : run start w = some s)
    (ha : s.a = 1) (hb : s.b = 1) : w = [D, I] := by
  have hc := run_count w start s h
  have hl := cD_add_cI w
  simp only [start] at hc
  have hlen : w.length = 2 := by omega
  match w, hlen, hc, h with
  | [D, D], _, hc, _ => simp [cI] at hc; omega
  | [D, I], _, _, _ => rfl
  | [I, D], _, _, h => simp [run, stepI_start] at h
  | [I, I], _, _, h => simp [run, stepI_start] at h

/-- **Main result.** Every legal mixed `D`/`I` word from the actual-S mixed point
`N₂ = -1`, `N₃ = 2^(-127) - 1` with at most 40 `I` letters (any number of `D` letters, any
interleaving) ends at a state with slope `α ≤ 9` only at the five `(a, b)` of `LowAB`;
it passes the in-family R screen only for the word `DI`, and never the in-family G screen. -/
theorem census (w : List Letter) (s : St) (h : run start w = some s) (hb : s.b ≤ 40) :
    (SlopeNine s → LowAB s) ∧ (ScreenR s → w = [D, I]) ∧ ¬ ScreenG s := by
  have hg := chk_sound w 64 start s chk_start h hb
  refine ⟨fun h9 => (hg h9).1, fun hR => ?_, fun hG => ?_⟩
  · obtain ⟨ha, hb1⟩ := (hg hR.1).2.1 hR
    exact word_of_one_one w s h ha hb1
  · have h9 : SlopeNine s := by
      have := hG.1
      unfold SlopeOne at this
      unfold SlopeNine
      omega
    exact (hg h9).2.2 hG

/-- The R hit is real: `DI` is legal and its endpoint passes the R screen. -/
theorem DI_passes_R : ∃ s, run start [D, I] = some s ∧ ScreenR s :=
  ⟨⟨125, 70892159775195513221536376548285044053, 5, 1, 1⟩, by decide +kernel, by decide +kernel⟩

/-- The affine identity behind the R hit: with `27 B + 2 = 2^L` and `N = 2^(L-2) - 1`,
the ordinary odd inverse of `D N = 2N` is `9B - 1`, i.e. `3 (9B - 1) + 1 = 2 (2N)`. -/
theorem DI_helper_is_B (L B : ℕ) (hL : 2 ≤ L) (hB : 27 * B + 2 = 2 ^ L) :
    3 * (9 * B - 1) + 1 = 2 * (2 * (2 ^ (L - 2) - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ] at hB ⊢
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

end CollatzConjecture.SparseFortyInverseRectangle
