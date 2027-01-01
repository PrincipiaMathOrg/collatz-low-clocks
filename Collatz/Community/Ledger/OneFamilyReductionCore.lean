import Mathlib.Tactic

/-! # The one-family reduction: certificate checker

Source: `Collatz_One_Family_Certificate.zip` ("Collatz reduces to one profile", Theorem 1), ZIP SHA-256
`97e2c265183cfca8ef666a8cce2a2dc2272774dbd3344aa2bf8fc7a322895088`. The certificate and its Python and
JavaScript checkers are by the author of that ZIP. This file is a Lean 4.36 checker for it, with the grammar
and the residue tree of the packed certificate. The word stream and the theorems are in `OneFamilyReduction`.

`Laws P` is shortcut invariance. `Gate P X` is the comparison `P B ↔ P (9 B - 1)` at the parents
`B = 144 k + 10 ≤ X` of profile (2;1,4). A certificate row `(r, h, w)` covers `n = 4 (r + h j) + 3` for every
`j ≥ 0`: the word `w` takes the affine form `4 r + 3 + 4 h j` to a form `a + s j` with `0 < a < 4 r + 3` and
`s ≤ 4 h`, and every comparison parent on the way is an affine form `c + e j` with `c < 196609 (4 r + 3)` and
`e ≤ 196609 (4 h)` (`leafOK`). So `P n ↔ P m` for a positive `m < n`, from the comparisons at parents below
`196609 n` alone (`AtRow`). (The ZIP treats `j = 0` by a separate orbit to 1. Every one of its 12,188 words
also passes at `j = 0`, with the same bound, so this checker does not need those orbits.)

The eight letters are affine laws `x = m k + d → M k + D` with a comparison parent bounded by `q + p k`
(`letter`): 1 `H` (2,0,1,0), 2 `D` (1,0,2,0), 3 `O` (2,1,3,2), 4 `I` (3,2,2,1), 5 `G` (144,10,1296,89) the
comparison, with parent `10 + 144 k`, 6 `R` its inverse, 7 `A` (2,1,8,5) `x → 4 x + 1` on odd `x`, 8 `J` its
inverse.

Packing. Words are written in a straight-line grammar. Symbol `9 + i` is rule `i`, a pair of earlier symbols
`(l, r)` with a source class `d mod m`. The composite of two laws is one law. `mkTable` computes a table of
192-bit entries (six 32-bit fields `m, d, M, D, p, q`), and `ver` then tests every entry against its two
children (`goodAt`), so every table entry is a law for `P` (`valid_of_ver`); how the table was computed needs no
proof. The word stream holds the symbol strings of the distinct words, each ended by the symbol 0. The
residue tree over `k` is a preorder bit stream (`tree`): 2 and 3 split the stride, 0 is a leaf followed by the
address of its word, 1 is a subtree stored at another address of the stream. Soundness (`acceptL_sound`) holds
for every value of the literals. -/

namespace CollatzConjecture.OneFamilyReduction

/-- Shortcut invariance of `P`, in the two parities. -/
structure Laws (P : ℕ → Prop) : Prop where
  even : ∀ k, P (2 * k) ↔ P k
  odd : ∀ k, P (2 * k + 1) ↔ P (3 * k + 2)

/-- The comparisons of profile (2;1,4) at the parents `144 k + 10 ≤ X`. -/
def Gate (P : ℕ → Prop) (X : ℕ) : Prop :=
  ∀ k, 144 * k + 10 ≤ X → (P (144 * k + 10) ↔ P (1296 * k + 89))

theorem Gate.mono {P : ℕ → Prop} {X Y : ℕ} (g : Gate P Y) (h : X ≤ Y) : Gate P X :=
  fun k hk => g k (hk.trans h)

/-- `x ↔ 4 x + 1` on odd `x`: three shortcut steps from `4 x + 1` reach the shortcut step of `x`. -/
theorem Laws.four {P : ℕ → Prop} (L : Laws P) (k : ℕ) : P (2 * k + 1) ↔ P (8 * k + 5) := by
  have e1 : 8 * k + 5 = 2 * (4 * k + 2) + 1 := by ring
  have e2 : 3 * (4 * k + 2) + 2 = 2 * (2 * (3 * k + 2)) := by ring
  have a : P (2 * (4 * k + 2) + 1) ↔ P (2 * (2 * (3 * k + 2))) := by
    have := L.odd (4 * k + 2)
    rwa [e2] at this
  rw [e1]
  exact (L.odd k).trans ((L.even (3 * k + 2)).symm.trans ((L.even (2 * (3 * k + 2))).symm.trans a.symm))

/-! ## Affine laws on affine forms -/

/-- The form `a + s t` written as `m (u + v t) + d` goes to `M (u + v t) + D`. -/
def aff (m d M D a s : ℕ) : Option (ℕ × ℕ) :=
  match Nat.beq (Nat.mod a m) d && Nat.beq (Nat.mod s m) 0 with
  | true => some (Nat.add (Nat.mul M (Nat.div a m)) D, Nat.mul M (Nat.div s m))
  | false => none

theorem aff_sound {P : ℕ → Prop} {m d M D a s : ℕ} {y : ℕ × ℕ} (h : aff m d M D a s = some y) (t : ℕ)
    (law : P (m * (a / m + s / m * t) + d) ↔ P (M * (a / m + s / m * t) + D)) :
    P (a + s * t) ↔ P (y.1 + y.2 * t) := by
  unfold aff at h
  split at h
  · rename_i c
    rw [Bool.and_eq_true] at c
    have h1 : a % m = d := Nat.eq_of_beq_eq_true c.1
    have h2 : s % m = 0 := Nat.eq_of_beq_eq_true c.2
    have hy := Option.some.inj h
    subst hy
    have ea : a + s * t = m * (a / m + s / m * t) + d := by
      have e1 := Nat.div_add_mod a m
      have e2 := Nat.div_add_mod s m
      rw [h1] at e1
      rw [h2] at e2
      calc a + s * t = (m * (a / m) + d) + (m * (s / m) + 0) * t := by rw [e1, e2]
        _ = m * (a / m + s / m * t) + d := by ring
    have eb : M * (a / m) + D + M * (s / m) * t = M * (a / m + s / m * t) + D := by ring
    show P (a + s * t) ↔ P (M * (a / m) + D + M * (s / m) * t)
    rw [ea, eb]
    exact law
  · exact absurd h (by simp)

/-- A law `x = m k + d → M k + D` whose comparison parents are at most `q + p k`. -/
structure Lw where
  m : ℕ
  d : ℕ
  M : ℕ
  D : ℕ
  p : ℕ
  q : ℕ

def Lw.Ok (P : ℕ → Prop) (x : Lw) : Prop :=
  ∀ k, Gate P (x.q + x.p * k) → (P (x.m * k + x.d) ↔ P (x.M * k + x.D))

/-- Apply a law to the form `a + s t`: the new form, and the form `A + B t` bounding its comparison parents. -/
def Lw.app (x : Lw) (a s : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  match aff x.m x.d x.M x.D a s with
  | none => none
  | some y => some (y.1, y.2, Nat.add x.q (Nat.mul x.p (Nat.div a x.m)), Nat.mul x.p (Nat.div s x.m))

theorem Lw.app_sound {P : ℕ → Prop} {x : Lw} {a s : ℕ} {w : ℕ × ℕ × ℕ × ℕ} (ok : x.Ok P)
    (h : x.app a s = some w) (t : ℕ) (g : Gate P (w.2.2.1 + w.2.2.2 * t)) :
    P (a + s * t) ↔ P (w.1 + w.2.1 * t) := by
  unfold Lw.app at h
  split at h
  · exact absurd h (by simp)
  · rename_i y hy
    have hw := Option.some.inj h
    subst hw
    have g' : Gate P (x.q + x.p * (a / x.m) + x.p * (s / x.m) * t) := g
    have e : x.q + x.p * (a / x.m + s / x.m * t) = x.q + x.p * (a / x.m) + x.p * (s / x.m) * t := by ring
    have g'' : Gate P (x.q + x.p * (a / x.m + s / x.m * t)) := by
      rw [e]
      exact g'
    show P (a + s * t) ↔ P (y.1 + y.2 * t)
    exact aff_sound hy t (ok _ g'')

/-- The eight letters; every other index below 9 is the law `0 → 0`. -/
def letter (i : ℕ) : Lw :=
  match i with
  | 1 => ⟨2, 0, 1, 0, 0, 0⟩
  | 2 => ⟨1, 0, 2, 0, 0, 0⟩
  | 3 => ⟨2, 1, 3, 2, 0, 0⟩
  | 4 => ⟨3, 2, 2, 1, 0, 0⟩
  | 5 => ⟨144, 10, 1296, 89, 144, 10⟩
  | 6 => ⟨1296, 89, 144, 10, 144, 10⟩
  | 7 => ⟨2, 1, 8, 5, 0, 0⟩
  | 8 => ⟨8, 5, 2, 1, 0, 0⟩
  | _ => ⟨0, 0, 0, 0, 0, 0⟩

theorem zero_ok {P : ℕ → Prop} : Lw.Ok P ⟨0, 0, 0, 0, 0, 0⟩ := fun _ _ => Iff.rfl

theorem letter_ok {P : ℕ → Prop} (L : Laws P) (i : ℕ) : (letter i).Ok P := by
  unfold letter
  split
  · exact fun k _ => by simpa using L.even k
  · exact fun k _ => by simpa using (L.even k).symm
  · exact fun k _ => L.odd k
  · exact fun k _ => (L.odd k).symm
  · exact fun k g => g k (by show 144 * k + 10 ≤ 10 + 144 * k; omega)
  · exact fun k g => (g k (by show 144 * k + 10 ≤ 10 + 144 * k; omega)).symm
  · exact fun k _ => L.four k
  · exact fun k _ => (L.four k).symm
  · exact zero_ok

/-! ## The law table -/

/-- Entry `i` of a table of 192-bit entries, six 32-bit fields. -/
def ent (T i : ℕ) : Lw :=
  ⟨Nat.mod (Nat.mod (Nat.shiftRight T (Nat.mul 192 i)) 0x1000000000000000000000000000000000000000000000000) 0x100000000,
    Nat.mod (Nat.div (Nat.mod (Nat.shiftRight T (Nat.mul 192 i)) 0x1000000000000000000000000000000000000000000000000) 0x100000000) 0x100000000,
    Nat.mod (Nat.div (Nat.mod (Nat.shiftRight T (Nat.mul 192 i)) 0x1000000000000000000000000000000000000000000000000) 0x10000000000000000) 0x100000000,
    Nat.mod (Nat.div (Nat.mod (Nat.shiftRight T (Nat.mul 192 i)) 0x1000000000000000000000000000000000000000000000000) 0x1000000000000000000000000) 0x100000000,
    Nat.mod (Nat.div (Nat.mod (Nat.shiftRight T (Nat.mul 192 i)) 0x1000000000000000000000000000000000000000000000000) 0x100000000000000000000000000000000) 0x100000000,
    Nat.div (Nat.mod (Nat.shiftRight T (Nat.mul 192 i)) 0x1000000000000000000000000000000000000000000000000) 0x10000000000000000000000000000000000000000⟩

/-- The law of symbol `i` in a table with entries `9 ≤ i < n`. -/
def look (T n i : ℕ) : Lw :=
  match Nat.ble 9 i with
  | false => letter i
  | true =>
    match Nat.ble (Nat.succ i) n with
    | true => ent T i
    | false => ⟨0, 0, 0, 0, 0, 0⟩

theorem look_ok {P : ℕ → Prop} (L : Laws P) {T n : ℕ} (v : ∀ j, 9 ≤ j → j < n → (ent T j).Ok P) (i : ℕ) :
    (look T n i).Ok P := by
  unfold look
  split
  · exact letter_ok L i
  · rename_i c9
    split
    · rename_i cn
      exact v i (Nat.le_of_ble_eq_true c9) (Nat.le_of_ble_eq_true cn)
    · exact zero_ok

/-- Rule `i - 9` of the grammar `g`, 65 bits: children `l`, `r` (10 bits each), source class `d` mod `m`. -/
def ruleL (g i : ℕ) : ℕ := (g >>> (65 * (i - 9))) % 1024
def ruleR (g i : ℕ) : ℕ := (g >>> (65 * (i - 9))) / 1024 % 1024
def ruleD (g i : ℕ) : ℕ := (g >>> (65 * (i - 9))) / 1048576 % 4194304
def ruleM (g i : ℕ) : ℕ := (g >>> (65 * (i - 9))) / 4398046511104 % 8388608

def mx (a b : ℕ) : ℕ :=
  match Nat.ble a b with
  | true => b
  | false => a

theorem le_mx_left (a b : ℕ) : a ≤ mx a b := by
  unfold mx
  split
  · rename_i c
    exact Nat.le_of_ble_eq_true c
  · exact le_refl a

theorem le_mx_right (a b : ℕ) : b ≤ mx a b := by
  unfold mx
  split
  · exact le_refl b
  · rename_i c
    rcases Nat.le_total a b with h | h
    · rw [Nat.ble_eq_true_of_le h] at c
      exact absurd c (by simp)
    · exact h

/-- Entry `i` is the composite of its two children on the source class of rule `i - 9`, with a parent bound
at least theirs. -/
def goodAt (g T i : ℕ) : Bool :=
  match (look T i (ruleL g i)).app (ruleD g i) (ruleM g i) with
  | none => false
  | some y =>
    match (look T i (ruleR g i)).app y.1 y.2.1 with
    | none => false
    | some z =>
      Nat.beq (ent T i).m (ruleM g i) && Nat.beq (ent T i).d (ruleD g i) && Nat.beq (ent T i).M z.2.1 &&
        Nat.beq (ent T i).D z.1 && Nat.ble y.2.2.1 (ent T i).q && Nat.ble z.2.2.1 (ent T i).q &&
        Nat.ble y.2.2.2 (ent T i).p && Nat.ble z.2.2.2 (ent T i).p

theorem goodAt_sound {P : ℕ → Prop} {g T i : ℕ} (hl : ∀ l, (look T i l).Ok P) (h : goodAt g T i = true) :
    (ent T i).Ok P := by
  unfold goodAt at h
  split at h
  · exact absurd h (by simp)
  · rename_i y hy
    split at h
    · exact absurd h (by simp)
    · rename_i z hz
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, b1⟩, b2⟩, b3⟩, b4⟩ := h
      have e1' : (ent T i).m = ruleM g i := Nat.eq_of_beq_eq_true e1
      have e2' : (ent T i).d = ruleD g i := Nat.eq_of_beq_eq_true e2
      have e3' : (ent T i).M = z.2.1 := Nat.eq_of_beq_eq_true e3
      have e4' : (ent T i).D = z.1 := Nat.eq_of_beq_eq_true e4
      have b1' : y.2.2.1 ≤ (ent T i).q := Nat.le_of_ble_eq_true b1
      have b2' : z.2.2.1 ≤ (ent T i).q := Nat.le_of_ble_eq_true b2
      have b3' : y.2.2.2 ≤ (ent T i).p := Nat.le_of_ble_eq_true b3
      have b4' : z.2.2.2 ≤ (ent T i).p := Nat.le_of_ble_eq_true b4
      show ∀ k, Gate P ((ent T i).q + (ent T i).p * k) →
        (P ((ent T i).m * k + (ent T i).d) ↔ P ((ent T i).M * k + (ent T i).D))
      intro k gk
      have a := Lw.app_sound (hl _) hy k (gk.mono (Nat.add_le_add b1' (Nat.mul_le_mul_right k b3')))
      have b := Lw.app_sound (hl _) hz k (gk.mono (Nat.add_le_add b2' (Nat.mul_le_mul_right k b4')))
      rw [e1', e2', e3', e4', show ruleM g i * k + ruleD g i = ruleD g i + ruleM g i * k by ring,
        show z.2.1 * k + z.1 = z.1 + z.2.1 * k by ring]
      exact a.trans b

/-- Test the entries `i, i + 1, ...`, `f` of them. -/
def ver (g T : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, i => goodAt g T i && ver g T f (i + 1)

theorem ver_spec {g T : ℕ} : ∀ (f i : ℕ), ver g T f i = true → ∀ j, i ≤ j → j < i + f → goodAt g T j = true
  | 0, i, _, j, h1, h2 => absurd h2 (by omega)
  | f + 1, i, h, j, h1, h2 => by
    simp only [ver, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | lt
    · rw [← e]
      exact h.1
    · exact ver_spec f (i + 1) h.2 j lt (by omega)

theorem valid_of_ver {P : ℕ → Prop} (L : Laws P) {g T nr : ℕ} (h : ver g T nr 9 = true) :
    ∀ j, 9 ≤ j → j < 9 + nr → (ent T j).Ok P := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro h9 hn
    exact goodAt_sound (look_ok L (fun l l9 lj => ih l lj l9 (lj.trans hn))) (ver_spec nr 9 h j h9 hn)

/-- Candidate entry `i`: the composite of its two children. Not trusted; `ver` tests the result. -/
def mkE (g T i : ℕ) : ℕ :=
  ruleM g i + ruleD g i * 0x100000000 +
    (look T i (ruleR g i)).M * ((look T i (ruleL g i)).M * (ruleM g i / (look T i (ruleL g i)).m) /
      (look T i (ruleR g i)).m) * 0x10000000000000000 +
    ((look T i (ruleR g i)).M * (((look T i (ruleL g i)).M * (ruleD g i / (look T i (ruleL g i)).m) +
      (look T i (ruleL g i)).D) / (look T i (ruleR g i)).m) + (look T i (ruleR g i)).D) *
      0x1000000000000000000000000 +
    mx ((look T i (ruleL g i)).p * (ruleM g i / (look T i (ruleL g i)).m))
      ((look T i (ruleR g i)).p * ((look T i (ruleL g i)).M * (ruleM g i / (look T i (ruleL g i)).m) /
        (look T i (ruleR g i)).m)) * 0x100000000000000000000000000000000 +
    mx ((look T i (ruleL g i)).q + (look T i (ruleL g i)).p * (ruleD g i / (look T i (ruleL g i)).m))
      ((look T i (ruleR g i)).q + (look T i (ruleR g i)).p * (((look T i (ruleL g i)).M *
        (ruleD g i / (look T i (ruleL g i)).m) + (look T i (ruleL g i)).D) / (look T i (ruleR g i)).m)) *
      0x10000000000000000000000000000000000000000

/-- Candidate table: entries `i, i + 1, ...`, `f` of them, appended to `T`. Not trusted. -/
def mkTable (g : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, T => T
  | f + 1, i, T => mkTable g f (i + 1) (T + mkE g T i * 2 ^ (192 * i))

/-! ## Words -/

/-- Entry `i` of a list of literals, 0 outside. -/
def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nth xs i

/-- Run a packed word on the form `a + s t`: symbols of 10 bits, least significant first, ended by 0.
`A + B t` bounds the comparison parents so far. -/
def word (T n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | 0, _, _, _, _, _ => none
  | f + 1, w, a, s, A, B =>
    match Nat.mod w 1024 with
    | 0 => some (a, s, A, B)
    | _ + 1 =>
      match (look T n (Nat.mod w 1024)).app a s with
      | none => none
      | some y => word T n f (Nat.div w 1024) y.1 y.2.1 (mx A y.2.2.1) (mx B y.2.2.2)

theorem word_sound {P : ℕ → Prop} {T n : ℕ} (ok : ∀ i, (look T n i).Ok P) :
    ∀ (f w a s A B : ℕ) (y : ℕ × ℕ × ℕ × ℕ), word T n f w a s A B = some y →
      A ≤ y.2.2.1 ∧ B ≤ y.2.2.2 ∧ ∀ t, Gate P (y.2.2.1 + y.2.2.2 * t) → (P (a + s * t) ↔ P (y.1 + y.2.1 * t))
  | 0, _, _, _, _, _, _, h => by simp [word] at h
  | f + 1, w, a, s, A, B, y, h => by
    simp only [word] at h
    split at h
    · have e := Option.some.inj h
      subst e
      exact ⟨le_refl _, le_refl _, fun _ _ => Iff.rfl⟩
    · split at h
      · exact absurd h (by simp)
      · rename_i z hz
        obtain ⟨hA, hB, hP⟩ := word_sound ok f _ _ _ _ _ y h
        refine ⟨(le_mx_left _ _).trans hA, (le_mx_left _ _).trans hB, fun t g => ?_⟩
        have gz : Gate P (z.2.2.1 + z.2.2.2 * t) :=
          g.mono (Nat.add_le_add ((le_mx_right _ _).trans hA) (Nat.mul_le_mul_right t ((le_mx_right _ _).trans hB)))
        exact (Lw.app_sound (ok _) hz t gz).trans (hP t g)

/-! ## Rows -/

def Smaller (P : ℕ → Prop) (n : ℕ) : Prop := ∃ m, 0 < m ∧ m < n ∧ (P n ↔ P m)

/-- The comparisons of profile (2;1,4) at the parents below `196609 n`. -/
def GateBelow (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ k, 144 * k + 10 < 196609 * n → (P (144 * k + 10) ↔ P (1296 * k + 89))

/-- Every `n = 4 k + 3` with `k ≡ r (mod h)`, `k ≥ r`, has a smaller positive companion, from the comparisons
at parents below `196609 n`. -/
def AtRow (P : ℕ → Prop) (r h : ℕ) : Prop :=
  ∀ j, GateBelow P (4 * (r + h * j) + 3) → Smaller P (4 * (r + h * j) + 3)

/-- A leaf: the word at symbol address `off` of the word stream `ws` (chunks of 2048 symbols) certifies the
row `(r, h)`. -/
def leafOK (T n : ℕ) (ws : List ℕ) (off r h : ℕ) : Bool :=
  match word T n 64 ((nth ws (off / 2048) >>> (10 * (off % 2048))) % 2 ^ 280) (4 * r + 3) (4 * h) 0 0 with
  | none => false
  | some y =>
    decide (0 < y.1) && decide (y.1 < 4 * r + 3) && decide (y.2.1 ≤ 4 * h) &&
      decide (y.2.2.1 < 196609 * (4 * r + 3)) && decide (y.2.2.2 ≤ 196609 * (4 * h))

theorem leaf_sound {P : ℕ → Prop} {T n : ℕ} {ws : List ℕ} {off r h : ℕ} (ok : ∀ i, (look T n i).Ok P)
    (c : leafOK T n ws off r h = true) : AtRow P r h := by
  unfold leafOK at c
  intro j gb
  split at c
  · exact absurd c (by simp)
  · rename_i y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨⟨⟨p0, p1⟩, p2⟩, p3⟩, p4⟩ := c
    obtain ⟨_, _, hP⟩ := word_sound ok 64 _ _ _ _ _ y hy
    have he : 4 * (r + h * j) + 3 = 4 * r + 3 + 4 * h * j := by ring
    have hk : 196609 * (4 * (r + h * j) + 3) = 196609 * (4 * r + 3) + 196609 * (4 * h) * j := by ring
    have hs : y.2.1 * j ≤ 4 * h * j := Nat.mul_le_mul_right j p2
    have hB : y.2.2.2 * j ≤ 196609 * (4 * h) * j := Nat.mul_le_mul_right j p4
    have gy : Gate P (y.2.2.1 + y.2.2.2 * j) := by
      intro k hk'
      apply gb k
      rw [hk]
      omega
    have e := hP j gy
    rw [he]
    exact ⟨y.1 + y.2.1 * j, by omega, by omega, e⟩

/-! ## The residue tree -/

theorem splitTwo {P : ℕ → Prop} {r h : ℕ} (a : AtRow P r (2 * h)) (b : AtRow P (r + h) (2 * h)) :
    AtRow P r h := by
  intro j
  obtain ⟨i, hi | hi⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
  · have := a i
    rwa [show r + 2 * h * i = r + h * j by rw [hi]; ring] at this
  · have := b i
    rwa [show r + h + 2 * h * i = r + h * j by rw [hi]; ring] at this

theorem splitThree {P : ℕ → Prop} {r h : ℕ} (a : AtRow P r (3 * h)) (b : AtRow P (r + h) (3 * h))
    (c : AtRow P (r + 2 * h) (3 * h)) : AtRow P r h := by
  intro j
  obtain ⟨i, hi | hi | hi⟩ : ∃ i, j = 3 * i ∨ j = 3 * i + 1 ∨ j = 3 * i + 2 := ⟨j / 3, by omega⟩
  · have := a i
    rwa [show r + 3 * h * i = r + h * j by rw [hi]; ring] at this
  · have := b i
    rwa [show r + h + 3 * h * i = r + h * j by rw [hi]; ring] at this
  · have := c i
    rwa [show r + 2 * h + 3 * h * i = r + h * j by rw [hi]; ring] at this

/-- Check a preorder tree stream at the class `r mod h`; returns the rest of the stream. Two bits give the
node: 2 and 3 split the stride, 1 is a subtree stored at a bit address (18 bits; chunks of 8192 bits) of the
tree stream `ts`, 0 is a leaf with a word address (15 bits). -/
def tree (T n : ℕ) (ws ts : List ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | f + 1, st, r, h =>
    if st % 4 = 2 then
      match tree T n ws ts f (st / 4) r (2 * h) with
      | none => none
      | some s1 => tree T n ws ts f s1 (r + h) (2 * h)
    else if st % 4 = 3 then
      match tree T n ws ts f (st / 4) r (3 * h) with
      | none => none
      | some s1 =>
        match tree T n ws ts f s1 (r + h) (3 * h) with
        | none => none
        | some s2 => tree T n ws ts f s2 (r + 2 * h) (3 * h)
    else if st % 4 = 1 then
      match tree T n ws ts f (nth ts (st / 4 % 262144 / 8192) >>> (st / 4 % 262144 % 8192)) r h with
      | none => none
      | some _ => some (st / 1048576)
    else if leafOK T n ws (st / 4 % 32768) r h = true then some (st / 131072) else none

theorem tree_sound {P : ℕ → Prop} {T n : ℕ} (ok : ∀ i, (look T n i).Ok P) (ws ts : List ℕ) :
    ∀ (f st r h s' : ℕ), tree T n ws ts f st r h = some s' → AtRow P r h
  | 0, _, _, _, _, c => by simp [tree] at c
  | f + 1, st, r, h, s', c => by
    simp only [tree] at c
    split_ifs at c with c2 c3 c1 cl
    · split at c
      · exact absurd c (by simp)
      · rename_i s1 h1
        exact splitTwo (tree_sound ok ws ts f _ r _ s1 h1) (tree_sound ok ws ts f s1 _ _ s' c)
    · split at c
      · exact absurd c (by simp)
      · rename_i s1 h1
        split at c
        · exact absurd c (by simp)
        · rename_i s2 h2
          exact splitThree (tree_sound ok ws ts f _ r _ s1 h1)
            (tree_sound ok ws ts f s1 _ _ s2 h2) (tree_sound ok ws ts f s2 _ _ s' c)
    · split at c
      · exact absurd c (by simp)
      · rename_i s1 h1
        exact tree_sound ok ws ts f _ r h s1 h1
    · exact leaf_sound ok cl

/-- Compute the law table of the grammar `g` (`nr` rules), test it, then check the subtrees at the listed
`(address, r, h)` of the tree stream. -/
def acceptL (g nr : ℕ) (ws ts : List ℕ) (l : List (ℕ × ℕ × ℕ)) : Bool :=
  ver g (mkTable g nr 9 0) nr 9 &&
    l.all (fun x => (tree (mkTable g nr 9 0) (9 + nr) ws ts 64 (1 + 4 * x.1) x.2.1 x.2.2).isSome)

theorem acceptL_sound {P : ℕ → Prop} (L : Laws P) {g nr : ℕ} {ws ts : List ℕ} {l : List (ℕ × ℕ × ℕ)}
    (c : acceptL g nr ws ts l = true) (a r h : ℕ) (hx : (a, r, h) ∈ l) : AtRow P r h := by
  unfold acceptL at c
  rw [Bool.and_eq_true] at c
  have hall : (tree (mkTable g nr 9 0) (9 + nr) ws ts 64 (1 + 4 * a) r h).isSome = true :=
    List.all_eq_true.mp c.2 (a, r, h) hx
  obtain ⟨s', hs⟩ := Option.isSome_iff_exists.mp hall
  exact tree_sound (look_ok L (valid_of_ver L c.1)) ws ts 64 _ r h s' hs

/-! ## From the root row to every positive integer -/

/-- The root row gives the bounded cover: `n ≡ 3 (mod 4)` has a smaller positive companion, from the
comparisons at parents below `196609 n`. -/
theorem smaller_of_root {P : ℕ → Prop} (root : AtRow P 0 1) (n : ℕ) (hn : n % 4 = 3)
    (g : GateBelow P n) : Smaller P n := by
  have ha := root (n / 4)
  rw [show 4 * (0 + 1 * (n / 4)) + 3 = n by omega] at ha
  exact ha g

/-- Strong induction below `N`, from the comparisons at parents below `196609 N`. -/
theorem all_below {P : ℕ → Prop} (L : Laws P) (root : AtRow P 0 1) (N : ℕ) (g : GateBelow P N) :
    ∀ n, 0 < n → n ≤ N → (P n ↔ P 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos hN
    by_cases first : n = 1
    · rw [first]
    have small : Smaller P n := by
      by_cases he : n % 2 = 0
      · have hnk : n = 2 * (n / 2) := by omega
        refine ⟨n / 2, by omega, by omega, ?_⟩
        calc P n ↔ P (2 * (n / 2)) := by rw [← hnk]
          _ ↔ P (n / 2) := L.even _
      · have hc : n = 4 * (n / 4) + 1 ∨ n = 4 * (n / 4) + 3 := by omega
        rcases hc with h1 | h3
        · have hodd : n = 2 * (2 * (n / 4)) + 1 := by omega
          have hend : 3 * (2 * (n / 4)) + 2 = 2 * (3 * (n / 4) + 1) := by ring
          refine ⟨3 * (n / 4) + 1, by omega, by omega, ?_⟩
          calc P n ↔ P (2 * (2 * (n / 4)) + 1) := by rw [← hodd]
            _ ↔ P (3 * (2 * (n / 4)) + 2) := L.odd _
            _ ↔ P (2 * (3 * (n / 4) + 1)) := by rw [hend]
            _ ↔ P (3 * (n / 4) + 1) := L.even _
        · exact smaller_of_root root n (by omega)
            (fun k hk => g k (lt_of_lt_of_le hk (Nat.mul_le_mul_left 196609 hN)))
    obtain ⟨m, hm, hmn, heq⟩ := small
    exact heq.trans (ih m hmn hm (hmn.le.trans hN))

/-! ## Data: the grammar and the tree stream -/

/-- 1015 grammar rules of 65 bits. -/
def grammar : ℕ := 0x3cc000e1eb1ad4159fd8175f5cf24e000798000971feab0000120000283e0f800300000556090c402671802c7eea124000800000ed2e8200000600001198c1280014400011cce2cc0735481a294360bc0001800002722cde003600006fb850bc001440002ca5932841116002569a6c89a039aa40a7a72ac1a0001000003dad10280000c00001c2f1900002400000a0e1fa0024000053594027000900000278a2da000800000aac331f40222c00447e30ebc000400000d90b409000510000dd82e740001440002aca3f540001000003e07462002000006ef2d0290000a20000507005000400000c540f074003600002ea1a14e0000d8000012c807000400000e88724a8002000001ec08124000040000061b01a00079800169162e900002400000a4ab6801116001f854d18c004000008ae6002000004800001264e20567f60d1800ea7c00003000008c1f4ac0005100003e998e0000510000ab8643c01cd5205e358a25f8000400000b4353d000400000a360e42e0222c0008b12342e099c6003cb09509f0000d80000954938c0000480000e0a894000798001d5993920004000000584a4b04458004915773b7c000a20001a23b210000b64001f47e86d0002400007587c13800400000a0c4605c000d80000f6fc976000510000a36b8c1000400000808c21980e6a900639428994000798000981c01c000800001d908809000b6400034f57d5000d800035545c1380445800d5a60794800006c0000114c0a000800001f78aa148019a1002d4cac030026718061c46106c000f30002590d24000222c0033d8ba0380024000009c08430000400000761c81a001b00003e70b4bd0002000003382ce500010000019d5907803600007b9edc2fa00001800005044700000240000689e01801116001e4d5e18c000f300038a829a00010000020318417001000001c686210003600007cce5129c0001b0000669a0b400cd0802bdb53474000f30001839971f000051000004253040735480eec70b5680000480000115c5700445801017852618008000018d41d0a0002000000ae078f4066840113f5518ac0000a20002001472819a10030104d1a4d9a1003766821145a003cc000cab1399e0000a20000b0a60700288000104c0b5d00000d80001a130b21338c031a3352af2001000003d98681c8019a1004648660d8001b00002f62a8ce00000400000050140000d80002d8586e00288000153780dfc000798001c423ef60000240000101c2f0002000007decd7d00010000004408254002000007965281a039aa408c0045c8b0008000011588c460002d9000ab47e178000798001d1a81220007980008548ccd003342005aea4c180001e600075c67274099c6003f3abe37a000100000310a8090003cc000a6bf44300900000278d459dc004458003707d028000180000170e0550088b00019b8690080288000153749af40000d80002007094000d80003551701600006c000128583180000900000474028088b001539a078cc039aa40ca739227f0001000000db9e780019a100337dc10bc0445800b61eecbc6000798001bb9ae1400036000003be6a700cd0800db46a48b80080000071a4204000051000047760b3000008000018ae1e0267180241547d9f4004000004ee0e91a0004000004737050000100000288204a8334200432d4f1530002d90000ca0c808000480000e7384de00006c0001287a03800200000334081fc000480000d66601a000400000410a83302671803cb08509f0001e6000395380b00012000011a1c46000445800f190643500002400007922038002000001c44e02400445800026208140111600066d020750004000000d87c0680005100005cfb07c07354807b58242880008000017318439000798000a382ccf00010000021c2a078000f30002ae583960008000012d200200002000007d8f6248000a200006438054099c600ae56141c8000048000050d4230006c000188ba6258000a20001ff34068000f300019a1be32000200000630242d0001e60005788a050000a200009c6a01c00400000d8a041700000c00000b0b00d0020000005f8c70400080000096c65288000288000642b102006000001a36a0420001e60001a3ea1b00040000039c5007804ce301176224198033420059bd20a2f0001000002f81c9700002400002d0d6000044580004c0d804001e6000157559cb000080000079e63980048000013c196d00005100008ea588a000b64002b04e0440001b000027caed48000800001142003c01000001c6a18850001000003af058290006c0001528e225800800001afc33270002000001aa1289c00006c0000213c3f0000a20002314e0d000360000afc5819c000800001fe1b86e00445800e6f534230002400004383b3100002400004c5e1900006c00009e1cb16002880008f50e21200001000003a38080000a20000b56201c000f30001025e93a0000240000202830000798000e1c6f80000080000164170240100000060204342000800001fb034490000360000281c088002000001fc042b4006c00001969207a0002000001b3393f0001e600000ddc178000060000055400c0222c0072da2a4f6000798000cd19ce90001b000017b9e70801440001bf59155c000900000fe7684e0000480000b125800008000011385a0f0004800011541c1380001b00002aaa8b4073548198312a89900222c0069b9812f8001000001163d29400cd0802d4c2409e0088b0000130cc87000100000378f6148002880000f461448000400000be2225c00001800001128630000400000fa381b800a20002854980580735481a314f604c0000480000301c9d0000200000186c128019a10058410b204000020000060d0c80006c0000bf1e84b0001e6000685d00500008000003c580400001b0000521c046019a10013ab0e4be0002000001a840140001000000540907400010000036041e0000200000650340f0001e60000cd1c1b00001000002c112ec01e6000352a3b3460000480000d1dc070006c0000659001e8000a200004c1e588026718032aa611020002400001f542270001000002db607804ce3001fe358e818000360000022c074001000000971500300020000002866150001e6000325ed40004ce3008b862e93a0003cc000768302f000144000399c60a80004000003c0a1cc00cd0800efed906000028800067074a10004000003f83856803342005f5dcc15c0002880004d319d0000800000ef564290005100011bb78080088b0004bd4b43e800400000f663904a00080000155180310006c0001379f225800012000004263bc06684015eda07a2e0000400000d08c2000222c000a2cc0c0804ce300cef8be068000798000bc7b07001338c0387a3440e0002000006c8840480028800079c08354001b0000076a281a0000480000103863000400000e282c078000060000140a168000040000020a812001000000ab0207d0000360000981aed0000510000f81c1dc000400000ba12840002000003a71f41e00020000007884080000510000582f0380002000005e03934000800000ff0a437000800000e283a078000f30000b84c028002d90000320407600020000003024170002000002588c068019a1005ae9260d8000010000020a006000a200003d0804c000024000008b6038000120000043518c000f30000f20e0580006c00014311025003342004031480880002000007c230dc0000d8000280f84c000030000034c4100000360000d0143b800360000afc0f1f80002400006a070100002880009d0246a0001000001381a0f0003600007647f0f4008000011c60096000222c00535119470003600006daa45d8000f300025c6a068000a2000236449ea01338c03191750770008000013b85a2a80008000007c350f80003600000e0f16c0000300000714c6401cd5201ed6032a20000120000344a1d0000020000060a8780000d80000d494850099c60138b1c80a00080000187d3c4240004000003694906001440003f50e47c0000200000783e1b80001000002c071940001b00004a1c0c6000b640016c070440000120000086c050000120000140e08c0006c00013a0794e00006c0000e0bc110010000036382c2800222c005594102900008000006a04050000800000710d009000080000058400680001200000cb200c0028800042a70210003cc000a0f24d5c00006c0000086a2b800400000fbd530a40020000046a140500000480000b0bc230002000006285415001440003a3c821cc000a20000266b0c8000800000230942d003342007028ea0d0001e60001d4429740020000073e1c87c004458008471980700080000082900078000090000141107c00009000002072da01338c04372104380000600000d8143280088b0018ad42110002000004560b1180004000008302017000400000e08209400040000078c091d80010000008e068a0001000002770a08d000b6400273a3c6600079800007d9081c000798001d81e84c00222c0028a7a1420088b0018cb84489800510000dc42011404ce300b6c62c3cc026718014e1211fb01116004025918170099c60230754b0b0004000003fefa35a0000d800007710c50003cc000788d40a8000a200002cb43ac000d800018e271c6039aa4018e52ac590002000003284a150002d90007287c0700009000010f2383c0001000002f07d1f088b000514e8fa2e8011160034dc413dc000800000021986600079800075358070222c008490872268002000005941703c0016c800560bb87000006c000070bc1a000024000008142b80012000035c441540007980002e260220001000000f03873001440000f382c6a8002880008dcf20400008000015e04052001000000710c4090004000009d85a068000900001ec4548800cd08024f428964099c601b0d31a0880002000003b8404680088b000ef8461e00006c0000deb595c01338c01210231bb019a10008d683a358001e60003944c2a4000400000f63a092222c004a3c51c85d0000360000c8f20a00e6a9018e50ab0d802671801832360a6000798001d50e4d60001e6000399f65c8000060000048101c0007980005c5e85e000030000030d43c006684009d583c560019a10026e44d04400028800014220180004000004103c330001e6000428550e0004000008d42d058000048000080f814001800005c5070c00003cc0009db15098000f30002bc0e0e0000400000de080520000800001f3dc370000800000684a040044580055940d2900000400000201812019a10011ad0a06b0003cc000c9b4c0a80040000097422080000a20000ce1a14200cd08013d30758d00222c003c9a163800002400007c2419000cd08026e42e8140000d80001b1bc070002000002d86a5100334200001c41264000798001a0f293e01338c00524144f801116002a2f908218000510000b8fb0680007980005c3f0a6000048000090f4030001e600042af425000009000004920500000d800020089220003cc000e526c3800400000aaa8027300080000146c5220c044580022525d10e01116003f8b03c820001e60006436c458001e60004ed37218000300000aa0f82c00445800847454740001e600048992178001000002fc1c33c0016c80027e2201c000100000270401e00006c000178107080008000006c370340002000003212812000024000040c00a0010000005f81e4e0001e600007c670d402671806554610b20002000007b0544900111600315a3c5f8002d90009dd0514c002000001c6300a800222c00337468380000400000b80e870002d9000640c91e4000480000f6070ca0004800007f1e82700800000aaa81673004ce30053846b07c00510000de20e8d40002880002f08908002d900055789c4a0cd0800e8d54d462400051000126ca13a000288000890a0b70005b20016c0384c00010000003c2d0400040000073e0b87c002000005e302076000200000158c2068000800001c4460240088b001ed60ba260006c000087094bd003342006da8a22e0004000001fc500dc00cd08026e426814000048000070980701cd520448a9d42780010000038c1c1d804ce300b6c6208580006c00016d0a03d0004000008a8400e80000800001c7004000cd08017a46b860001000000d502034000020000058e80680010000007c090f80000480000e0886c0004000009b2288300668400e07892b70002000001fc5c2b40000d8000265b029338c03338d52a1210005b20009f9129380004000003c381cc00001000002118460001440000d0980e04458009e318403600008000017c010f8003600000ee28988000c00002e3070720008000014182c2c005b20004fd444360000510000b6238ae0016c8001b13a8ef00222c0078c86e618000f30001905f27c0002000004e3d83c000f30000430180a00006c000048bc038000800000cc250940004000001e0b8200000480000d0c015003600003aa8503480020000045408074002000001363881a002d9000019024410000120000083e0d004ce300292048110002000005fe9021401338c01f9d37c3f000b640027e88c4a004ce30048404d244019a100204202154000048000071281500090000027832398000510000141c16c00360000b1a2a0be0003cc0005e3480e000080000078c0148000360000942f15c088b0005cea401040000100000302864000240000228581500010000017417080000400000061984a002000001ff23c3700004000003a060f0000060000043001c0000400000e118200000d800019021760006c00001da04068000800000d4090a0001440003561894200006c000100e014000d800003b890620000f3000004890bc00798000eb6332440010000030120033001000003f78f41480088b0000990f008000f300028e7b2280001b00001105c5f0000180000181c3200088b001df04610c000090000122980e0010000039f0943e0004000004b808638001800005541c0d00010000030e0b03c00006c0000b028260000900000986e13800800001c542807400002000006180200008000005d1082000010000025854068000400000140903c0004000006604072006684013d31d41f0001e60002f2661b000036000064561c00024000009e240e606684006f351ad43000400000e288c078005b20004fd1518c0088b00156e2082a0000400000f0f010000400000d39180f001116001564da15c00445800a6a1428e000048000014d8070000240000584e118001200004541c05800001800004180280006c00010f09467000400000c683a1000010000026c290340002880007a04a240000600000502808000d800003b832620000d80002fc8d12c0001b000032238c60000d8000190d415001440002098164500000400000c770400001b00004a1792000222c001df0589700000c00002814118005b2000b7cda01c019a100381e2e8ae00004800001214270001e60005e0980f8000f30002140f53c000400000ba1c8400000400000312825000036000070a608800200000504280cc000800000fe0f06e0008000015b1400d0000360000801c0d000200000354090d0000288000268e8280004000008302058000200000718c01100445800401c3110c00445800cda2089400080000141118330001e600048a462f0019a1005a985113c0004000003e0e11e0002400001f3607b000010000038ee8c00005100001c690d8010000031c6059600003600007d1085f0000120000104c1f80002000005c0a15400028800016081d6000048000090bc070008000007182c168000f30002144c0680001b00000e1382a0222c005e450945d003342006358cc088002d90003947c038000800000961401a000100000050242a0001000000681e1000088b0014d4620500004000000e0403c000f300004312085001116000ef88c4b8088b001bcd4ee0b80000d80000401896000400000bf170cf0004000003f9305680008000006cb320c026718058fc360b60003cc000761a80a000b64000d8882710002000002fc71040000800001061002e0088b0008d70741b0001200003f8aa138000a20000f4670540002400000a699fa00080000141058330000360000584c08800a20001f5428130000180000460704a00006c0000813c14000024000008da0380008000012c0f034000400000be0406e00222c000130248700006c000088722f80001000000c0a094001000002aa0b02c0005100004700445000100000208401980001b000058a6050088b001a6ea140ea00006c0000d0440e0002000003883a0480004800006c0826c000080000160381a02671802a172e9060001e6000790b80e0000400000bc350a40012000033e4984e0002880008e0044c00000c0000282a11803342000db4ff0b000028800002448140002000001f0108f00001000003806080019a100569cd707c000800001ce0f03c016c8004fd50584100006c000018700380088b001b80b10500002880007a238940004000008d0a020000080000008121980088b0001300806c0001000002e070aa0002000003b0940d0004800001382408011160034dd4461d4002000005fe2906e0010000021f0cc3e0000a2000178be088000480000dc4c2b80267180542e26916000a200012b0d0b7000300000aa808270000120000341f054001e60000860c90a000024000010680a0000240000186a03801e6000103c25120002880008260091400012000005014020000060000086c0a0000d80000742912c004458003be1412e00020000017108030000a20000a038130000060000144a08c0002400006e0f04e000030000070bc3c00004000006812100000090000100e0fc002d90009fa0b128000200000450200f0000400000d8f6068000120000044f2bc0001000003e2d06e000100000170a8100000120000205e0a00005100002c4b0440445800338e0b85c00004800007054150000a2000130ac180002000007142803c00800000aaa058d000006c0000a0e00c0099c6005240a222000036000094321d0000090000021604e0000d80002f11c23000800000718022a004ce30060c86c0980001000000e1a83c0004000009708803000008000018141e00010000038c041c800b640016fa0408200008000019034090002400006a81c0b0088b001791420134000798001c42283400014400001160c1001000002aa8023400000900002007070000360000a60f0960088b0010070d04300000c000018b6018001000002fc520400000d80002c130140000d800019038150001440003c80816000080000104080cc000800000960b01a0001b0000290803d000100000388500480020000025c4e040000048000080881400000800001204030000400000b8c00f001116003c64480d419a1001bd6a188d60001440000109c2f000400000e282c150000f30001e40411000cd0802756288700000d80001b11c07000080000068101000001000002c15034000200000321c812000024000070681a0002000006281e078000510000e03d0440000d80000e1906c0001440004c0380e000080000078021480014400011c601140000d80000a2781800222c0077c0a043001000000718162a0000120000040309c0000400000e2d0200008000007f1b837003342009d58901c0099c601f51c31220019a10020425002a0000180000107c070001000002a8081a00001b000058492780000d8000020505e000200000450202a00111600227840470000800001c416024000400000b60f01a000144000161a4590088b00158189c0d800009000004110680000d80002c1202800004800003038070001000001f852080000120000243208c0002000005e020a400004800007028150000a2000280380e00088b00077c2e0fc000200000160401a0000800001108009000b640027e8821180008000005c160400000480000e07028000024000070281a00000c000008220380008000007c2c0f80044580089e17018000080000170041e000040000058120680000900000811044001440003160588a0001b00000105c240099c6018320360700088b00004c21030000030000060500e0000080000101003000400000aa8021880002000006c100340044580077c140f000000c0000207c140000800001881e04800040000034200800001b0000021c8480002000002b0cc0d0000a2000148de0880002400007c470f00002000002e0b80600006c000160280e001116001df0421f80000900002026050000800001c60084400222c0066d03c6200000c000008460a80004000003c25040000800001c60405a0002000002f0242900000400000860018000d80001b4420900001000000e1603c00002400005028110088b0015818680d8019a10046b44d068000288000982b06c0003600009503c3d000800000aa81618800036000004250e80088b00200e0e8860000400000b0d40d0000080000183e080000020000040708c00445800cda10828000080000110200900000c000020080080001b000044320c00000d80001407014004458008d70581b0000360000d0080e00000900001426030000010000020f80600000c0000106814000040000018121280000600000407054001b00005ea00856000080000170201000040000071816110000090000040e0300002000005e16052000f300004308019000080000038120f00001b00005004098000400000aa0402c004458008d7004210000a20001e8560d00001b0000081804400001800002038140001000003b0340d000798000218100c8000d80001b42d0e8000300000aa0202c000288000471001f0000a2000140380700088b001df02e050000200000460082e0016c8000190a83b000d800017a816158000010000000c0500002000003e0f02000006c0000e0c81f00000800001846018005b2000064190540000d80000213814000040000030040d000036000068080700001000003c1004000001800002050280000480000d010150001000002a8020e800010000004090240004800000a068300004000005502c1d000006000010220a0000090000040a0280044580004c10804000100000230580300006c000068380a8001b0000514220900000800000a048100000800000f034100000400000a802078000120000041801c00004800004070040000400000302003000036000008300d0000020000040701c000400000c60582e00222c0004c03c1b0000100000280204800003000008110300000800000e068060001000001502c0f000012000040080200088b000130190380000180000205018000f30000430480a000090000028260100002000000c0b0340001000002a040100000180000101007000002000000180600009000002809014002880000b20080c00000c000020280200000800001806018000100000140b0240000480000802014000020000030240300000200000004010000040000000100400001800002020040000100000100403

/-- The residue tree, 12,188 leaf classes, in chunks of 8192 bits; repeated subtrees are stored once. -/
def treeStream : List ℕ := [0x29dd40fc36674433a237609b3a219d11ac10e2ea0ce881d2e782d9016c90e9722ea1eec1016c80b64f58200b6405b27c0be2283c0dd8251ab318a035b22d60860183a594125222ea1f5b110cc4e634d19ed18d34ec69a634d19ed1ee6a2b73518d34c69a39583b31398d3472b0634d3ac18217d4e05a762ebb17590d7305432cafb7144b4e6f413e583906259914ede8a4869143a9ea702cb226bea85cba41303538179090d5e851b91c7407ef0e41891f803d4e05a9c0d7282f47289a1486ce4189144c3bd9d10ce88c84860ca62ce88674433a23ea5a2155f33cc9c12032120eec0ed3b0ac84cc8a6d6c89ad9121a450ea6f453b2c89e0be2340be220be23b9a8dcd46e6a3c17796b7c15be0adf075be0c06c60303c10055301098084c0460aefbc6910c8707838c788044a48d30794c8ca6465323f813db6040058aac18dc22ab1c63d231e98f00c0e9970552d35286a702d86166438568a469132252469807881f9108d4e0467308d066d12836186a703221179108c88464423d4e06a7035381df5f2c234886438f28019400ca0076a9822104ab53956a5aa608841c095e211b408da046d38d4a1e6c30de48453322999c5333792114cce6894767b070a052df362e162b409bec6c601037104a0bd74751033acf60e140ed10e688238d064100200c077c0d8b85c0202d0fa781d32c55622ab06370f1e0118f48c7a7e07b7a0221a000038022a8022a8022ae0583b63661a2518d98f1b316c00c6cc78d98371c46833e2b2115908ac8715583370455634b1a258d31e01e3c407ea02dd600d8675f41d1a60c0cdf77759ae20b5c41bbac8fb61d1112263046913fae5c572e2b971afa123489b0f095405c698078812a80d8785e6e38c6cc63663c6cc63661a251e36631b316c00f4b1a63c012c69b5aa1ad50d6a8e2ab1155833707f4ad8256c1ba68f74d004d73ab40ca1477c80a2e317dd0a2ca68b436d617c20b971398135cc5c637759acb0bbb52816ee80093959b90cdc866e476a502c01156bfa15fd0cd2079a6810000349311b01846380780408b79846076711c583258664b01d9c47163846c1e6902bfa15fd0c1a499a6810007d63c519fd03320d4090a0484a3075d905b9a68a52c5a0be60412c50c4382305eb2c3775968a02c5a1dee5c0307857703aee039700c1e1c3380b16839781cbc1d5d90c38f18f1467f474b0c954e50ee0a31152ae2bb51da3d4822045a33954e5f0022ad8022a8e8c321203a30c74609b8c1d1863a301d180e8c3c3e901f480fa461f480fa4642430fa407d213719f43a5c8ba8252a34a54252a37609a52a12951ac10f8e3a4b5d320d1e41a238e92d74ed60852bc3a56a0e9722ea1eec124af12578fb5281a940d4a076a5031a698d3472d06e5a0c69a634d3ad8886a5019ed11d008e8071d0067b447403af, 0x8c50214220fe630800086f9c86426f8f00969e4b4f38e64473223991d8ae2c5716b70f35b420a0379b1a12c1c2411a60ebc715e38af1c7d6682299914ccde487344a2b34114cc8a665d3a3b5eb25afa099719268109111a0cfc31654316543167779b114408a20618b3bf0647aeee837338cdc866e458a83ac540cdc866e471440b15045103a8a204510374d1ee9a2b341ab40ca146ea31fb017075c4c5c60d771ba8cbacd05db99cd0f068eb374d1d61c1ab6bb8ae98574c3a0625aee2ba61d948c29f86452822942e303c2dba6ae98574c32919df14375197c68b0001d668240a064a628c797cf89ac67ba8ca8cb1d6682f33e0cf2867947862cee523228811440c31677ac2dba7294194a0ca506cfe850a23fe836241d8a22b1445f5c345506e1037086006395a25c6c80cd90015c5a15d7bd8f14e2d199a04367c68550928c15da8b1444ad125490a9247c4068732e04870122bad4419860e96ac72d58aed40575ef7c18b3a18b3b14408a2033fa3f1e28cfe8dba0759a0a53246cf88b4666813acd049460dc2c1ba8c417c549bca24c5a7c255e16bd0ed7a169f0957877ba8cbacd0559a0aee06ea31ffc0bd40d1cc768af38a731f4170ba150db062cee8910316770c5950c59d0c59d8a20451022881f99220c9106488f20d1a26cdd464dd329500be3ce04e4dc52a2d850d23bbacd056ba0729076b581d2e45d43f20a9905467b479054c82a1b7a30b60dd58314a9cbe706ea328c18759a0ab34017623abd0dd4666222edb95159a0a3026f4524349d9658d5878834896907f05b7485b74ee6737339b99cfc7d063e831f41b9501ca8143f0e94586de8c82a79dbe106412d20d3881183072806e2a0d72865a03d5e8528428d20e3a0dc18138302873935a85d1477eefa2b8b15716377d16af437280271023061e5a01c541ae50fa949196586e547d8e42c7216390ed740e52042bc2f742e87a91750b5ac7f049e2838b882c50ecf28d1f433ca31000403036ec1984620140b77ca3645aac32531de0be234a4c040003350d4168a0b48c230ed20c28277679433ca19e51dca4252602000d0b403b388e2c7a9c0b53816ab0c94c648338c231f410003b9a8024e5809376dd34650a32419ab40f53816a70026416d43f1920c8b8c77e60b74d0b7a0edcd46e9a201c06e60db7040582fc90b41cb7e7051718e2e306e60bf1857fa2eeb7741e44fc227e25183aec8183c04421b3fa04b418f14f12d063c519fd1e4fb327d993ecc44215d9030787c2210aec857701cb017d58cc1e15dc072c0778f1467f4045649b2a2d8319874b7d206c4814289d7fa2aff45f5017de14b60db6068c31ef81dc6ca8edcc415da8aff45f862ed4419860d87038782d86852a4870f06c382d8685d0152ef93139882bb51db160510e45a338b466c5814439c9460f05f11a, 0xbee68df36c3e9223da62381d38bda887f86c2f5522f6c22f6c3babcdd5e6eaf3e179b115c798600045b264575c715d7981501155205c1ae39235689cf4dfdc041b8506c7906e141b0162cda110d08822aa69cf4684446ad3e1720dcf9634421a210d108e31b118d88c6c7798ec7f502f112bfe47b720cce46ec13b19840c81c301ed08870c0342236844663b1a111eec12918199c8fbb20f8b854c98862600b5340980314bcdc57f8430015e209bde62a802f063c403e3958e2208e5660d5cb32457823721039081c881fd9922bc100d5ce06c0e4405dec71cac8e5638883c52f372621907c6b746d6e86b745a9a3d05505e0c7f90718bc8c5e462f381a034322bc41fc2bb022bb03b9e4dcf26e793e1538d12c3912019c50af530a149304c286e24071202e423af04204604ba1f9310c83e26143507e283f28bd1ccfa319a18cd0f5e6a17830bc19b43202f995e20de1c02a502f067e249a2249a2249a3d0a43ad7881a190d0c8c5252772000f31079883cc4b12e857821c781a5f912fc897e4fddb2151d2708038f8314bcddecc641f376c903c0bfc6686334319a1e41f29111bd98dc7c084607080797830bc185e0cda290d14868a46d0c8af1034323ec6f16378b1bc72cb035507021291f141507d40777f8096581aa839c800bcf8dc7817f98af047f0926889da8cd5c14360a1b0d7961ace077207d5a00d67056803682434123584189b32e32f0ddb21b70236e06ed92dc1c0e0e0d6707ac20682434123eb23c8bc68ca0a7bb64133018dae0121cc7c483e241f12789b32d680323c95a00eb4015a00ad007c249a283e8ca0a6479336b8048735ce121188b467168cd73848463bb5a040e82d681f5bba066e433722d4a1da9419b90cdc8e024e5dcc856e6423921ba68a27675261376c94724374d1ee9a2b4015a00ebc42f977320641032081904399ed1494c40f07b990a88f9d25a24311bb04d05a0fdc08e3a210e320d1d6348d50996360bed0789268db990dcc86e6435d0208ccaca292945208b12da10417918d7a8e356996306e4435c236b84658c1b911d9e50fba68086cd0ac6c03a5ce4311bb04b5946b878366856348b198788668d6982b4c0cf68c436978d5a1a082cd81b938325f992e86b94735f212e191830dc9c12848350c635ea37b19feed912e1918306be472848376c992e86b9464bf3b6bd46f6314319d9b0235686820fb1a458cc238e97de8e03c57470ba4474620b20d1eed92c74b99dd8b1b076b2890c46ec13eb4c15a60ad3078f78c7bc63de367b456982b4c1fc1fc2a2144221443bac8dd646eb23e0f29daf1c600c2bc71d10a379b06b68dc24085008e722e782f0ae2d7fe05d3438e72467308d066d128a4ec214a3b5f43c78281c11ce4be39c9b670a8ce98f00f009084d88e64762b8b5b840f83f0b6e1a, 0x3fb422fa4b03ef01f780fbcc7ef3617ec51fbdd1fbdddd586eac37561f0f9a4e339319c98ce4d6dd8cf68813078ce4c6723f403cbb78bb6c2ede682082ede176f390a851ff0bb79fbb042ede520631cfe520e91f8800061daa51cd611cd611cd61c73f94bb7902402ede75dd8d9f8176f3c73f9721e85dbc2ede65dbc2ede469f3cbb79bee82ede65dbc0e70176f31e585faaeec59e601f198eea0c53322998e260dc4c114cc8a66719ae35c6114cc4b74696e8d71845333bed5915fb88d3e63b57a4478223c643d3f21c18de8c6f4796d035a04afb31e2a9f35a04afb32da1b43a1a1d0d0e8c69597335c6ec42299896e8d71874533106e114ccf76217bb105dc86c5428ee1d5dd8b3cc66050302818143e565190f4959471a7cb56457ee38c34461a230d1fc3adb2bb48de36566e31d455c73586acdc566e378d98ea2aeb302b37159b8facdc566e35981ef1b2b37159b8eb37159b8acdc7d0e8648e864a440321489100fc8522440122018e864a440122009100f8bb785dbc2ede65dbc19d8642932ede15330bb79fb9d8dcec6e763adcec337219b917d88e024dd9a791acd0b59a0d3c8b5681ead0140d8439ca2ae515e1f3814e380955c7b710a5929d2c0871603f68350365d1a98dd347ba682a7c6ad028a812c9421ce701825570823071c0777bb10a3531db9d82ede46a6374d1d6ee83c6a5e469eb46fb546fb5776b1bb58ddac7c34f4bda82376817d2854800cf83b4460f9e070b07bb40b99bc64291c341ca8b096012c5cd8a04ff53dda05fbe28a39c4fe716f89d7a88bf7871734a2e69b1407c604b173a54599b522d4106d48dc3410180c8527c34f6b0735374d055248d4c71a98dd346ed00fe81bc9c5c064b021c581dab40eeb77401cd4024e5bf84337219b91d635a835b68adb456da3adb46f1b2b6d1fbc6cb8f42eb736bc435e21af11cb09359812c24f869ed6c63cf469ed469ed439a81cd40e6a7d2b0c8b9a5173495864b7e8f1bd190e0c6f46bab88b9a5260495324adf37c512c4070504ae63b8b9a5f47a8aeec6bec37f4045cd28d14502a35d8038d01c681f1a7cb90c57ee36ba435d21ae91e43d3237991bcfec6316318b18c791bcc8de643d3afdc469f2fd51f260470504ae625881ef27295324adf3dda05478cc3959bb40df7a51c737939a348bd985d883b90731a3707f007bc9cb5f4147e0f768178de8c6f464383e03c1bb405d9251a28f5f61b15078e0468a3dda055dd8e345102208d147f2eff14120121cdc8c0e460966670280725050bd202817c06cb96040c02e5b1d4070725076505323c9f7d10090e3f7814121cb33259d12ce8f857606dcf20126ed6a388e486e9a3dd345a8e23921db9e4b7741c58722c39ac20c60bd62c39161c8b0e7dfda17769ace0f5840d048d1c26bc202a2407113e15d81b, 0x298e9278d98a2c147cd271a9190cc3e3878d48c6a42c263c6a463522bbe1f8d48c6a463523c6a463521ea41e35231a917638f290c1e89de549899607de13b76c500023f7bb4838241c120e0cd7c0398035f074a7d253e83980f73b15b9d836901b4810321cff809f0a35da36bb435da0fac1d70483ca286514328a1937289372c9372cea6c35361a9b0faaebc6f6f1bcd1379a37b797bb109e705fa432879d5d78dd884db0346694754eedcec575e0f8912bb4ca1e4db7290696cc42f871f0152deb813b58a5769943ceeb7c096af84ad238c8371905abe12b49d1f848fc247e13dcec57930de912f6c4c22a46d1312a9a91b98c008aa44d0ac9403f13ac9465f52b251e6a92b2515928fac94564a33549d64a089a15928eb2515928cbea7d70483528159281cc0348236904564a07301d564a0c4111670e2ce15928310476a502c0115495534955549555718b18c58c62c7d64a8238e9cc74e63a73c74e030331d39e0be235f9e2d3806c58cd81053c406066a24042e459a425a08f620d8c05bf5833571271c27d252b961dec10100e4e3966ae27a10759a425a09c7b80c8479108f12ef097784bbc779239ae5373538128903362c3f482d38183030d811a9c0ca6e5f448aaa48aab6e6a35481aa40d520753d341efc2c02174990f4731e8e0f7e102d1d80901e8e0f7e3dcd457b9a8d1903db022ce1d16707f30188233104459c2e7c17e00a1b2663135cc138702a2926b983318938702eccf1599e1fc8075688090750e03bd4e05d704807300d2085f667b9a89a410e6001cc063980690439803af10a212269588d5967aa1b99cdee45e67722df916fcd3d9116fccd16716fc358c45bf3cd630d1e868f46d1e8ccee347a3cd1627b21a3d1f43980b5405aa038b7e0e6022df9cbd88277a0e603dcce56e6708b0162ce16780932c5cb0e0acd0682d28b38716705f0c13393ae090763a8b1d458ea30b6e9889ab489ad489ad718898c44c6227d62f6c243f8b6fdb373c8e480de545bca872405bdecf7bd91edc8f6e75c120dcf247b707300ff40ca83979381cc07590ea48aec0d90900c249a243aa310ea890eac90eace2fd317e98bf4fa21999ccbc636131b09b93031b0999b4fc6c2666d1c981d71c2b8e15c70f1b099978c6c27c249a3ade0d6f06b783a8a82454117259ee642c6c2636131b09ac7731b098d84e884e16310918848c4276d5022a091504f73215c120fe0940ff66ce300dd823fd831df46c40077d190748e5e842f4217a131df438c037609c068077d1b100fa42a12054be6451182ea61ce2e0c8281573312054714058878258f198b0f963c662c043c021e0d5e87bb10b71704854376217f20b6b84514226ed1eec42cf1e6dc02fdb14850f76217d8ce4c67233da367b46339319c9da258c6721ae4319c9e339319c86b90ef, 0x1919c98a46c5fb5a0e6c8bf444845948c5197e12f04a234c017dbe93c18e5f5aa54c0317d16963c6c5f30a5e31b085109791ac60003ac30d6186b0c3dfc86b0c328f1ac30f307adbb7c6edc293e998364ed5a8c7442e6f17b596bdf4b5c42bb12e791d8d0cdfd466088be16dc345ce725906b16b1882f84e30c31861a424f2968fec0ddb8721dc90ee48773cb59265b212d90c686650ac9c326db41676180a8ea380601e20841ed0c2f9f6c35fa34821cfaf347f9a3c0c9fa16b9036ea1ca0d2506921c0fe8b6c34b68e731b1bb70ca5a7b75a1b690dd28cc2818e884c167a9c059fc25f02c391d8d0cd800790a513ef921c0dafd19900d7f87ae40d4e0603c29f7a6a702ff3201aff06bf466a0035006b90390e010a513ef9fbb70ca5a663638c26461323099e30c318618c30fc6866c002c39041084be0697c0b0e410423b6e94375a1b691a60b0c2818e88fe03e15ac94564a376e19656ce30c335218c30fda20564a31a19d64a1d8415928cc2818e88ac947b8801c4019a54cb2156b2519a7ccfdc7e590ab9a7cac94564a3cd2a564a2b251f9a90c618630c3ddb8564a2b251d7282b9415ca0fc744564a0c281e3432b2515928eb2515928ac947f458dca2f6c315c769534ec2bb02ff002fce5d9432fce17e71d881e34337f3948dcfd5506aa831a199610ceaa835541aaa0fadfc26e792914991f8d6787acf02fce647e3a2be9dc7c663e331f19db9e4b15d8181c015542fea1ef2a2de545ac437c696f8d2d6216c4c3a41f997e70bf385f9cebfd8156f2956f2dd94db241f9a1b8cab79733415f10af887d85a31a196168caad84db30a1683f147e47e359e07bd0cac8473319216c90b67f18a08c50462832108108433319c85b323f1acf0faf8857c433341ca842542120fcf1ab98d5cc6ae7a85a205806d98ec2d0b710c68666000300018003f8a9d471a199fccbff0715049bfa45413ec36161b0b0d8654ea315048a8245413a48a78a9ced152ac83ef21fbdd27ee9869eb4a8e54a8e5754a1aa50d5287d77c35301a980f530190ccd4c065356394d5894d58ea6035300b074ff5301a98080e077ec0d4c06a60329ab1f46b9a980d4c07b6f0d4c068be3909a484d24269fa980d4c06a603d4c0577c35301ea603530190ccfe9c6c19950aef8790cc32304af432a50642e32171f993ccfb458c02c6016300e5d4a0e55c8e5a4f9f7cb28b1db570258412c21e521839486494864ea6835341a9a0fc85c642e32171d77c1c6c19950e57a190cc323019182f4b0825842d5c1945fce64f376219964b49b224d9126c9fc4c61bbe040e6a49ab24d5895a4d2b499928cc94749bf8aebc3f88345c9702004dfc575e3839a97c120dac80e6028f89bb40b5ca84f0007301c1cd4839a8ba705c180bc03b17458ba2c5d1d64dca39464ca3265193869ed6e, 0x1bf369af7ac6fa826f9331c790eec737639bb1ce37ac5372298dec94dec977429ba14dd0a79c000c6f2a26f2a3ba20dd106e883ecf90d468cb90376a26ed465c82e2b6e59f2250a095c8095c76c45c2b5819543d2c666d7026d55a6d8ab9b94c9b94ca49a124d09268fe360218dc2d4dc2d75441aa20d5107995404c60e7e0cd80e63f411fa08fd079b556b39219c91ac50cdae07d9c91ac5067246ce48672433923d4f06a78353c1f5bc8ade456f23613260fc31fb9649736d9436ca29ab1f8fdcc7ee63f738fde422036f0177e8e942825723d00a538e3027012b83a6471fbcb6a3430a223f7812b8a7fc53b83be73f0195404c61c64b23259192cfe35e4ddc026e0137009c696f2671bb349a1a4d0d268da4d0d268c0f07194a0ca506528c1f715b1c0b43859f829ce1ce042d0e167e0e07dc2ba8212014ec4eb353a9352d548da246d354c1e697231a96aea981236891b4d85a091b448da7a46d1236891b4d9f90cfc867e46067c033e019f3ead1415958acac66954b1bb0911846ec3e44611bb08dd875958b4505656334aa5e34aa5acac5656244619a552e0fb807dc03ee3aeb2b15958acac75958cd9856563acac565632dc9f5958cb7256563acac42382b2b1d6562b2b19b30f8ce3b6dd041be81d0019fe09e480e800b3433d37d028d837531751b248d9246c93c1a446c923649dba08b6381e6d11104046888df91a8cf08d114e5444243b20349d8f460c1745cef80e518c7a528f2a819540caa066fc8cda230bd375316a318519e0a7c3edd046e8237411d99b8a9f242dd6a6eb5375a997f9adb1b0aca056502f1b1edfd232a1132a11a3338533385ab5515aa8ad547b7f4acc9754c2d15940aca078288739039c8332ffded53056502b281d65035fc06168eb280d448aca07b5122b2815940eb281aa60aca066168aca06bf83e876195940aca075940aca056503aca065782b281f95e0aca056503aca00ec32b281a5a812d4096a0fb6fe9b7f4dbfa75940aca00ec33aca0565030571d6502f1e15940faedb318dac83f0663d7add886ec40ec33f1b583b0cc6d678dacb6cc636b3c6d6636b31b59f18a4ed5e5c31b3131c05ad8d857971a2d0d16868b4718148c0a46053aecff1afd030b4619d46a245b603ddbe39e0273c06edf2d5307c1e8354c14c24cc2d167f8d7e876d8083c035123eaf2e57972bcb9decdc20041ba8ca1231d66826ad463a23acd067b7375190000afe71d6b8856c067bc3acd058d0cf26991f14de727cfa8166d19a18f6e617338bb58759a0a8b999478cc070730adda4d04a7637519759a0ab3410040dd465b130269e76edc3306c9c6186ba031861fd6a42b5215a90f5d018c30c6187bb708b5445aa3e3e29bce4c9a678e888b54356a3c68645aa22d51f5c88ae4457223cd0c028f22d51e51e22d5116a8fe, 0x1100b50e83637d4942ec5909f07f9831fe0c9a600e9da73fb713d2a18feb24fe886421bd35efd8fe5e4f98a6400013e6d199f1190408eb871d7067c464103b74296e852c0c05f4cb03076060b03017d33ade7e7ba143f36d8fcdd75321a990d4c876e852e09079bbcd56009983b71466ea1b8513a24ee7f11e683cb8646b432e19f1ad054ec28fc05da16960b33074fc09cf41b9e8147e16960b3300ba83bc005d899833779aac0f2f58f0c0939c72738cbd63ed03adc5136a4cdd4370a29f482fc0bbe37b25b3d33d37d498e74965ff12ff859007aac0b6fc5914397624bb12c8d1f35021a8116468e9a09b01094c267608b2286ab03ec8a1aac0b6fc764686a043502394c205e636021f59158c8ac4bb8397706456322b1cc360a6ba64563dd1c56f3f32738460497e072fc0c9ce11813b7471939c59903cf83ade580c3843ac87ba388f4d7672193b0443ac75c120dd1c1ea18d17c08be045f03d5c06ae035701d79f240f47e63c6953376da3611911c4a7871b08c8986c1c30aae579a23611f5e688400055734a7846c232239ec1c236119130f8c5276af2e1e594e3d931ec98f64e8ee0371b818dc0610e757972dfe6678e935e5cabcb878ea21ee80f7407ba3ae09079dbf6c750236768b3b4579a384206447129e1c5fe3226117f8fc89845fe22ff1d79a2be515f28d29e15f28c88e7c94f0607e644738bfc45fe32261e07203af95e68f325d5a325d56c2436121b091eff62c4216210b1087c771c27701a6f283af05b423ebe516d083794693d049e824f43c6e0637031b81f5b7aa25c012efcdc0064b0349619e00d2626e0428fb436023ab0f0779decb6081ec101bd51be6497004bbf325811f686c044d0f275614daca6c877b7e0b6fa158783b0f064b033c51b7f0a3ed0d808f4a0167852eeec0d865e113d012ea8e5d5197844f4077b7f48ea086e0906dfd131c098e04c7071d414ea8035401aa00eb37f15338419ce0070407410645acb6a8116b321346a98145e9faa60517a109a3741039c00e081dcd4186796d50f8e7494e8254e82552488924449227d634833b6161f8db1d0d8e86c74764084cee63483f7471ba38dd1c7634831a418d20f1a4164084cee78d20c690587e3f1a4161f8c69078d20b8d0634834cee63482c811f5a5508df446fa32711ee8e251c264e225fb9cbf7147099388e933709dcc3460378a37a7138b879405dc43b57745dd023460378a3ba7c45dca24cdc27733a37d11be84cdc7ba38af51d4338a19c51b38a14750ce28e6714338a12b91a57219c50ce28e6714338a1a8d1b51a19c50ce28e621c6687034384eb33b4af1d6f20cd215bc8eb9a1925cae686a3ccae686c683eb9a1b1a051e675bc8ade419a43ae685734324b9f1b556b38a358a0ce28ce04f768c434621a3119b556b38a19c51ac50fb, 0x4fbb147c8d94c3e51f5e6500014e6654d085d1ef95165378229a3d9ea3cf6c985528f52b253849bea4c6bdfa8f28b24000a34b4d9b80c0c0118c3231866e0298b9dba08b74108ebc319108c8846443ad4e86671da99284c94264a36c54362a1b151ef4837a41bd20e98240444cf1f918fc8380c67018c7e463f239b9918fc8de30357a36af463f2378c1da36a0f19648cb24659322264be9375316ea625f496d5e8a6206f183dd4c5ba98c1b04dcc8fa459f5dde418150d2447bcb4a6e617b90f75316b1831bf915acd6007ba98bba8030ab306314d20c28b166b810ff16ca8cd7a61458bde5a58fb455c4422829d51ef2d2f75316ea629d19ac40a63c6f2d2ef3729ba98b75319b94abd31ec090af4c30123d600637f22b59c56b358018dfce43706b1834ca6265313299f19c76c8b14a8856322bfe9af7ec8a10a886b36eee1142951429607dc22852d22a1483ee2dd3a6a4c35261ea4c374e9a930eb4509534b914509da4509d34b9191427514295142975261a930d4987d6671da886f2886f38c1cc19863073e454122a0915072e7097386090344bed60a26ea62dbc17d6e9d306f1ba98982d1e307374e98c1cedd045bbb844379ca96654b32a59dba08b338ed8310301b2118190210aec04084e4509228491427a21bca21bce307318398c1cfacffbc4ff92644035dddc21b64ee852dd0a21e3eda1cb29bd92da1cb2a1c0e9bca8d1bca8a1c0ec872cb6a3c374e9a8f0f51e1a8f0dd3a76e9d351e1a8f0f74415bbb8436c9dd1021804d7a1c0ea1c0ec73a4a860128601286013d21804ee8e24300943009add3a58f6351e1ea3c374e963d8eb1ec6a3c374e9ee8e2b7771a179aa1804a1804e86013a8f0ca826a3c343009edc106a3c351e1a8f0f2a09a8f0d47879ce92d685b438e10c70863843b22898e10c70878e10c8a263843b060199c76c671dacf88b6d85b723426798e105e7823841fb5c08e1047083b6e433e22db61a506128309418fae0906e8219d51bdf867546cea867546f7e3a97c44bdb2f3f1ed7425f112f6cedd045e820b303ee107ff641ffd675433aa19d51d5333123209190d2320919048c8703ee2b700f200adc075c120e76415c10c8a26835a35c10ae0857043d05d372288cec86764682e9bc69722cec8c8a233b23676433b219d91e0ea3aadc017d32b701d6e0349b15b80eb7015b8067c479a5c8dbfc02fa630c612321a4640be989190e67c4246412321a46419f109190eecfcdd774411f9b6dc120dd101f9bac7e6db680f429e388d6835923d5606bdc25ca9faf70972a6ab03407a16b24278e235a1f35920f3911ad0f07b1aac01a80715e48af245793cde546b79f87efa390408eb833e23b7441096067c464103a2fa660f02c7e1ee882c7ee61022b1f817d332fa66b242d9806988cd311ac90b660758fc3af, 0x203a90fd332a39eaa128a9e5ae9f9ba46283fdadd09f08fe3327d309f240f9207c90e3376d3376d3376dd1f9c6b1e0489313e6988f022b9115c8e3aa91d548eaa7c208305a11d54d3e6963c09126715c811e045723e325d5912660a82c781c57222b9115c8d320899044c827d27616eb4412638931cd45a12f18971c28a2336b1e6d625c70a288ef325d592639ad10498e7b7a051684bc638e8e350a2c031ed428b00c47473a64a24c735a21e55532aa99554fadeba6dfd0418020c0106074d6686b34359a3dbfa5bd74b53a1e64bab9b08cd8441b03af40159634231c1a0299614e1cdf3254dc8ebaf86f24181b1c19824a667d1948d790253334dd098ca446522bd01f1948af40465234a66465235e41eadc356e1ab70fa1f28493b07ca1e58207ca196bcebca093f449fa7a6accc89a244d124ecf2d79960891347c64baba514232e11973b21059082c841a4fd127e95e50fab6b4269e0a69e0c9124489224493dbfa56dfd018880c440622721ea1da8196a8f2d5034a0439875e95d43bc84d4e86f2134cc3d1a984b7913e21a5d36e8708486e243731d5a0ead07569a7c40ac582c60f8dec9637b25d5685b842da4046b4b6306b464b22ec1bc0363a1db2408d69ac40e99d106341cf81e2ba073e01457358816c90f61417b0a018b85aad0b7087b1d022ec1bc03ebb799841e460c6690dc1a20243734b83584c045684513279ab2144c995688f7c64b53c7ee5acbf3799841e4d0f0090dc486e7c6f2a32de4291c6f333486e2437121b99ab21cd81a53c44744d163b25a995688f7c6e6c0bea9fb898bcd568655d4d2d05302357e18dfc8ad6762b70843014993cde5464b0696854342a1a151b42a13179aad0f4c5e6ab41a151981e0c0f06078da150d0a83b547d6f2137909a9d0f491cddbc853d42da702690c1086c3f0444c5d5e282d9bd38bada702690e3ba42437121b9a437121b890dcb6661d9ce92a5394a539497b50bda85ed4fae12818fb4a78c24a8ed9fc62bd086ce03d568590e0dea19580130e9957cf4c3a655f125b371bf915acd5f877b190849041b829df9e08a2b63c76c78d8c86f4e29a79730f3188298fb47bf0265c1332922bceecd8e66f50d568590e3e44603f302f81150b629e69ef4b2b6305b483b55a16438f2af9abf0c6fe53db38ad66afc31bf9c9874f4ac98fb44cca48af132e1ef4b2de965b2a335e88870d87513ef0335c1dd9b1cdbd879ce92d2482ca482ce39831cc18e60f37f81bfc069a1b9b820d40e6e0db110d8886c447d83901f540faa07d5199400ca006500f34b91a34b9145bc9466558c9b1ac60d21786bd30c0244c4c7d5e98600026263326c6b1804661a42f0e5eac2f5617ab34c4c57a601ff988cc0c9b1ac60fad4e803ee1b190d8c8789072409cc90282cf08678433c2381f7076306c645d0a3af, 0xcf8aabfd1b2bebceeb337599bacce6297d57bd997d625800057832757b3154f6995e8e55e5065d4015bac959ff5d5de6557ff5544f758001577a9566295662956629eb51c116c4d4706ae84aac293ab0a4ea38351c116c4e296114b08a587d9c708a58452c38ec634aa373f90d60dd523a40274806ea92ed8cf1b9fca2d888a28f8b62612003c31c52c338e114b0ea3a91d8c69547d3532149488a00e61093084139069a004d0026803e3b50ad032acf13ab40cb5321494989c8236b9b9fcb73f91b5cbe56629561495614956149eb51c1a8e0dd7c7baf8d4706a3839a511baf8694476fa8b7d46ebe3ade3c2b0a4ea38351c1a8e0e5601d48a4245212291d7aad96b5421aa51b9fcb52e1b54a1aa50d528f73f9b9fcdcfe7674a0632a6e1c36734339a19cd1ea5c337a19bd0f954536d5706c8831ce98e74c73a742bd0c2ac6ea934c31615c3dcfe50c20f64416ab82d4e86aa462cde8d320337a3b294594a2ca51eaa462aa462cde866f4337a3ed5706ab8355c1daa7e4aa7e4eeb8375c1bae0f4fe65b75f184c8d4607b9f0b5181a8c0dd7c7baf8d4606a303ade3c2a1fcaa182da9e66ea30351810a40d4f3554f357951656540dd53cd5c2586a3035181a9e6af2a276daa276aa06ea9e66d29e66aa06eca799aa799b4a860bb9f053cd5ad4e829e6aa9e6aca79abb9f0af540dd540dddcf86e7c373e1ea799aa799aa79ab0ca053cd5f94f3154f3354f3354f3554f3575181a8c0d4607f4a368aa162a6293aa73f2a7402a74038c6cc636631b3eb77715e5c692434921a491b02d0ae118198e83a91ba7483206d24869246e9d3abcb975e5c5343d8e9c6edf25ea171aec8d7646bb3a8d7646bb08269904d25e692f34eaf2e5be4cfcc5275ddc18fb451565b3c3b67863ed14559dbe586c346546329e1ca5223be58b5881eb10329e0d868ca8c79518ca78361a3b7a11ae001f3e63e7cde846b803bb4ec2d4f149d47786b5560d8286c14360a3abcb96a741ce810720cb36609c33d414ba339746659b34209c0b4b6ca1753793b02d17548cfa06e740b4939ebd42d7a8538036f80ac60e83a07aab0abcb966293baab0d5586aac3970e4b870ee41c1d8304b17560e0f8115c88ae47d76030b0186be43af283090303f10700b66c41801bf51b7ea2d9b087d0ec604179b6c1a3815cd3d83a8a1c239b6cf5f216030b01876900af285a403e3149dabcb89a92b1bde13a306f78c6820a1c229d18eaf2e56d68d4316776f960489cec15e80c291894ccb0246edf2f4a66306c02919ead8356c1ab60ebd00c1f873b07c6293b6a0043b7f4941956dd3a4517228b9c517374e9145ce8a2e4517374e9edfd2b7771a8010a8010db7f450021adf26474e228b9145ce28b91d388a2e74517228b91d38f6fe95992eaa800cca0032a0042a0043145c8a2e45173eb, 0xc91d2c8adac56a3b095aaf070af070af070f5b9899e656e6345a030b16c8e7362ac30b16965c3d59e10520b26464790855011e432fba4c0c26061f15748aba63ac3b0cc455d22ae9a2b22b9d15ce8fe95625764612ac4aee702b73801320099004c83ac96164b0b2587b230ad4e86bd6c364e085f05d7034ca9a93225264316826f098510a8a45daf61aebc1c329172c9c0a45cf1fe18ff0c7f876f0074505bc63d79e84bc685e34b2707adf0d6f86b7c3ea47005e34d4b865e342f1a178d32f1a178d1b251e71086c941c423d4b848e0114f1d4602a0985868f8c320619030c86d92830c82294391c01864352e1fb9c0dce06e703ad77b443e311da80f8c61f180f8c07c63d677666a54352a23b51b53212a289514e3b891dc4d9207c771364811dc4e3b50d4a86a54695146a64254512a297d6f1e1580756778656015b75f0d288239c64738dd7c42b839a510d288dd7c7baf8d4906a483ad7073759de1d49045b135a41aba12f14b0c324452c3acf45b9c30b716e88e2c1e34aa3d690567a26098c4ecd928292037cf95be7c52405b250aa489d0da0b24c7a5c8b0b41d16c4fb5a419f048b626ae84b1d8c6954679e3da5516e7086f05ba23d50851d8ce2d89ad20982659262c121ad309d241ba482c9311788d5d059b62acdb1aba0a2f112fc53b93c5d0dc0f54216ae84bd6e2416f6f645e8cde8dc406aa463aceecdb200917a337a35523166f46bac19bd1faeb066f4337a366f46c80245e9c2b019bd1b350fa5ace9d1361b1f055b26ab65ad508cf466a5c3f54219c8486c067033b52e0d508d8f3043f4a6029b210f54216a8430d218660c29410fd2ed8f86ab65bcab65ba9706a84567a3390952b4ce06763680c2e8619e3acf45b860c2102aeb1de01511078d061383a9685d3014d908759e8bd677669654375d419bf8aeb066258cdf236da3c758295f2dd41eb41d2628031406708359cfdda9d0cee82fba6cee892f433ba35a4e9f92f433ba19dd1eabc355e1aaf0d6315752be5ba831d61d75835d419bf8db710db88cdf27ace7ec66723339199cee460628031407f4b3bb2b3bb2b3bc2b3bc3a920d4906a483f2f7e17bf0bdf9cc2f261798618d8ea159e8b384140fcfd5786abc30c61b3ba0bee8d4e8eec10cee8677479de62bac1aea0f70a0db68312c750bc74a054363acf458498c7587f189634bb96ed0f1d610a2045dc7a5f0aeb0698b3c3ef01f780fbc751f0983407de30fbc07de33891eb1c1b8ec4c76267173c76263b131d89f9688338b8cee8cbee8d4e867746cee867741dfa3ebac1b9fc634e59590cac865643dd526ea937549db9fcbb7681896373f90d00b1b286e7f2c7586ea9215011db41d281ee7f2f38ac67120e2b1eea926141431018e11ee7f2dcfe1fda26141baa498d81c59f4f73f9520ca16013068fe, 0xe6612e3822e2003b3ea6b68f6b6120edc18ad8493351c8b4900b3584e0bd4de1857523536029b00b969cc8332329320cfc8ca557115291d752017a9bc30d1db18960d9b03bd03b7db9259447d06fae2b8947712892ca6d983576177cccb5aee20665adf4ff13f2cc8ca6cab0de1857523f78615d4805ea651e029066ea0224c1791941b7032eb375017d32c68ef601936a5936a68816040b027bc73e8426041d0a3b7b016a743f7ab9a154b509156f8f75011d9601ce9b55a1aad1a970f5069ba808cf01a820dd405fb3b07c10005d002e9755fcd40669f93d4b8355a1aad1f6a5c08059351cd67189b449dd006780d97a023904da25c4409080f900ef11c85c440908155a8d97e96a1706f4171180d4b8100b080017098ee1315634200076f160b85819c2339f9e73f2e1615714eabb419c238151bb982fad4806a40352e1b189ab189af65b8b2dc596e3d4b82a012e551be0026a71b3a0f98adc58adc717718bb8d4b87e2ee352e18bb8d8adc58adc7a636214e0e27070e801b189ad6a7418adc556398bb8c5dc73189ad6c82b6415b20ebdc704fc4323299717378615d48ddc00eb2053722032347443ac814dc9c1a70f6312d98ad86d8ada768218bb8c5dc6c56e2c56e3b15b4ec56d2c56d2c56d3cc76db31896b1896b1896e61e0475807a03658e01810b9c184d5282683860f1ba032be2c001d69205141176ccddb18cf8376c7e3d431ea18f50f7d284160534e6a69cdf4a10583969e84b58d22d8916c49107f247f123f891fce234191807bc0755e07670626a3d8c4b662b61b7d418be0c5f062f836313598adc58adc6b77118bb8c5dc78bb8ddc462ee38b860edc0ddc47bb88d4806a403ad8c4d58c4d75201a900d4807d8542c2a16150ee4c0df28cc1c27d634fac37ca33071c08d4dab90d5c86ae47cc56d2c56e2c56e38bb8c5dc62ee3eb629dd629ddcf1a678d33c69ec438b2be40b127cb11a4ea741888a588ae7d890958909589097623516235162351e6235162425b18118c08c6047b9b4dcda6e6d3b73698c08b1811b9b4b78f1fc470c08c004603615516162d91ce30b16f97dd1cc816918db9d164c8529a795a4cad265693d8a215ce8ae7471574c758455d3c23469812c331fe3ac22ae91574e2ae961988aba75ce82c60573a3e4738a4ec527661034238604600230175b98adcc56e63d154059182c4a769182fba39903529a373a2c991fc0a782ca20d883b7985bcc1b2d1d92011630c57cf5e0e19b2d19220c9106c0df36480606f9e170039d81af878e76073b039d8f2440d968c9106e860743059203e982196ba015d00dd7c76e702ba01baf8ae8075bc78136048b6073b039d8b853009b0245b1d22d823b211d93dce056bc1c3a690acb8565c36002160021e60021acb8565c37081b0010ec0042c00435970acb8565c3eb, 0x1ecc85bd5767a9417903575bdddd99d52680934049a0795b81cd60e6b3775d9e777d184f00a7bc6ac46d58813c029ef3b2b711e50b090584e3b09c47942c241dbc000a4d01268156040d451ecfddacfbeb451e365611478ebdf0a8dc4b2c71b9499a00e303e6680f9208dca714788a3c6cac34b2c57be1f301f37e237da0df88eb7603260dda664ffc9a7b977da1cd4533c0e4c2df80a0039606dc1ba0730c5a0177926e965544a5d0000bbc85de42ef2736ba1d7818e3c33a999d88fcea6676222741ca6f0724101cc253795570c594509a3b75e06d8807b41a8ac6678736ba3ed9a29589c89e0672c05a683e8038cf8467c233e1f6d84a27ea092a06a5c392ae6cf01d70180d4091882870f24620a1c006a1ea5c227c0b6c8a66480390c072158b8d0d20c2c34899d3324e92a06eb8092ae2ad03eb6581a950b52a1b2c0b53a1b6128a410365c15880c6521bbd0ae206dba823f4130d3c8fd077706dd46ec60dc906cb83ae204f9a377a1f582cb199980b2cd59519dc405966d9e3382cb016580b2cf19f00b2c05966d8b0b832d1c0400b2cf66019d7405967b2d00596598d3fceba1cec2823192f72cc69b2d0c22280cb47010789f802bf015f8c0c805d64295e6085c25d85eb43f5781abc0d5e075a481018080c31018633e04061fcd84a2d84a3a950d4a86a543e57f4d6c07d6c07ddb8a6dc536e29f633e08dc1961cccc306618330c7176cad2445db3da98d42b898f50afac77b60b864238e3d1e5061e0164860f5412b8018134bce25e712f39f895c00c0837d0c15e0fac088906a75053a818783eb491176c8bb67961cc67c11b8324365800090d9eda886d4436a2363b85afac057131ea1fcd5832922048b6125d300ba57d6002e9e098809aa2b33330f03ab81d5c1805d002e84b84f00ba005d319f1805d002e80174eb490017400ba7f65a0b2d0596838bb645db2b491e33e17f00ad38fafac63d431ea1c4502f6f170c8d22d8922048b678181031391160c5620094c09aa6028430f002083fa6a2996372163721aab28101637711eee2376995bb065a075730dda656ec3880b1c058c02c65bb8865c46ea02d996b5f641bb88eb7d41b4a0cd5d31da010fe106e218e002d35169a8c504734ac93641f34c84d90559b369419928449420b809f34aeeb4aa68fe134d90259f375016ea012cf96d2833c51e228f11478c7f0911e0656a60c7c063e031f3e9a00071138089c044e1a47f04f6091fcee1c19180b8707e4602adb9ba80b75005c88bce886ea02dd40674424730691fc48fe09ec3e88e0247f123f9e27c2ad4989d8eaf0929cb1f1c1abb0ae1f1dc3e14e59beb81c1823842ac31dd9180e8039558cc4e02d8e35b2e2a1c381818a20bf5761abb0d5d8719d6233ac5085202087a5b112d8896c4d8ea6723009b44c4c843770fa, 0xdfda2d80db3c724c79b2c211ad40e086e07ad20dba69340351424d036f78db090584e23ca1ca7e029484d58818886b44089b06ef126ac47656e3dbd81676b2989700e6b073598e6b0735839acf74c95c5e66b5431799ba64af1fb2076c863489f44112a0e946e5686315c0c4803eec6d802b0c9c49f8e18d05686224e66634831a418d231db20ed9076c9d6ed03b349094ee986c009c404e2328825eb54228f11478f8a3c451e35aa1c94924a4928dcc27101ba814205c5033a49ca774fadc783a64aba64aba64afaf00b30c18c83dde8571010141d8902c4816240f8a6280b9c7dc0560b377894c98264f9dd9860c641af00eb88001b8dde87806e377a15c40d57e93260993e734748a6800b9c05ce5ebc02cc30632031905f4e8e33bad8266104370c58862be31531b5e0eeb43080f0a66104370e01a87a970244c597a241508028e270165e890547491f1e301a17c24150fbe0b2f475a18a48f9d833b35dc0d348fd77034d2019d980d41d6c1423089802cd10ba71bbc4bb766033062d4b812263ec5e66a5c31799b4d2317998bccf17998bccc5e67e85a006a0035096d49d7b8314d112c0d0c87491f16be14188ebdc16a5c3d77034d2315918a80191875ee0beb52c1b2f09d15975461aa30d51875a9d0d9786a58278a0290535461ea8c35460a414eb01646aa42f5410000373df923de04ef35e81e13bcd7a011ef31d700eb8075c1eae435721ab90f9c41a6b2189090dcb875c409f266ef4316005c920b4f1f5b950dcc0334e301a80cb00c73198e6352e06398f710699a650035069946d3289a806a5c3cbfe1d1e1a651e74501d7065ff312a00950006a1ea5c075c134e4fada7d15a4869f46e840c942633e369f434fa2c001f62588de647a9349106b5c35ac190632cc68418cfc938038122dc1b9604c5b822dc116e0fc5020281013f06076c947c01903948a649c25229e1ad8b00021a4396d64b6b2b491e33e1d0819284fb31a46f323799c7a92c4b11bccdc84e7e71061c67c089032509ebc435e21af10c44815a4811207eb5812441ad70f72c09bb0b31a762584dd847a93e7f7128880a6033573b72802ae0e51f006400120792705ab01fee3fae07e31b90f0422b7617bc0900e0f7324071dbb4cf76995bb0901c480707b998f7324071201cee02c67c51e228f1b930d13115ef85a44639508dca563c3d20d007e4903872498924c492632ec8336000a21fb8834b8834ea58352c1a960f9c0006037a46e5007a1b4a0cd7be281189658f097604bb025d9be68240e030e001865cbc1f281d804b2cd50012c00965e3c141e0a492d36372199ae2cb637c81fb1b90816337c81335ce49683c141e0a7ad2b12cb15ef8c07a006f48dca6d2833d9aa00258012cf55200070c5b862e83b6c20dae800387aa9081221801c00f512070fe, 0x40e22c0e22c0e26c0e26ea34351a1bda4fe0713751a1bda4d46870389bc0e22c0e22f42462d03c239c9810306c98322d9ba44b7489916cbdd165ba2cdd226e9137489e45b322d9916ceb9fd166d4e840818e726281c4d81c4dae047c7800017cc717b4f5dee4775221a970d4886f723b9c740e3a1ad80cc5a062d031687ae90b38459bc3aa803a8812a71c8001d4402090f851a08c80d4b87c0d9498a46a5c39aaa6b602625985b22f7e0fce9316e012a70eac0dd58142bc4a9c779205041212000ecde1ae90b38469538aa9c23523f1c718e38c71c76a5c01b293148e62580450d6c07d1bac35b419694df5c9730498e38d3e846eb0fc79456c22b611e38931c498e24df59272fe2477f23bf9b6821b410da08c341188a046187eea4075203ea83d9f01c7e0e3f1c77f0bf891dfcf7d70219a33049e5a503b61ada0cc14060a030507d6c22b6115b08e67298f28ad847ad90d6c86b643f81568c96cc4986eda07d3063ca32dec638931c49e2ab01b582d463462c34ea0bf89b4ea1a750d3a8fb2c459622cb11ef723af723ba910d6d06a443dee455ee457a7b91dc4a462f8317c1cd453322443765187b0f76997008653478e38b1c707d88886032a33b7651dbb28d4886a44338346eca0e0d1d6f5437be5131e036720e49016940d5278e38b09284c4431c7131803924068f3be62203f581fac41250def9447eb063c06ce47cf722acfa867d433ea36ce415f90c7819c880e4401250fa640256742b3a1bdb5ee9ef2b3a159d0f7b91d7b91dd4886a4435221f3db5ec778236f11de0dedaf7ace856742b3a1d67430f3159d0e3bc11de08dbc7d6f6702f6703a9f0d4f86a7c3dbf76679755d7e0633e0af71bcc209e041a4515a48f48b65c8012441e57335de16600c7121b6802e86786d02bdc02ff0845a1859835130f8a0e264133b00c347eecceae992b8bccd7e062f3374c95dd99d7a116808c00c4613d358eeb40078e4ca63311808c02ba5c188c25a9e7bcc20d6921a450d228c99198cf8521c7d98032b99aef0cc5f062f88a3692968d22d8a00049107e62f894b418be350002488122d9ebbc2cc0195ccf353c1fe40d4f1ca22029811280c306908b410c818ab053f048fc8d57a17329875a000363f19f0a43856ae7aa80d5406aa03691456921a451fcdf652d4532c6e42e992b5bcc0c5e662f331cd66f3007359cf227b57bc92031bcc0f7981bb4cadd836aa36d546ed32b761c058ceb8199bb3d8f57d8d6a0479b2c211d84235a811e6cead0c56862b431def60a5d1b630e78a411ed04a303995a3c520cc913c81657e22afc4640b21ab07ada036641a870de0c3f002de065ccc3c7e5016041e15a778196f031c101bc18aee5181b640de0c66042de065b900cc086f062de065c3da0e648932b4a14250a8378316f032aaaa500e3beb, 0x13fd761f28687df187d49a1b4065bbc695ca1944d1a1efe61ed466c07d937d9a1e9961e456dfa443cdec8000f23353218bb3d9c0c3a98db050877addd2e6e97374b9d4f46360a10ebe260283014180a3ae1d1162c427872c1e09043878f1ad2bb530d4422a88374c95a8c2c974c95554657b827bb050703a86f1d77ecda03a901d480ea70dceb43650c2cb2d0da030da03baecdd766ebb3e1aea6898898800185a0de19ae5217090b874f078f28485c242e3e19ae619ae4bf8890b8485c7c335cc335ca42e1217090b8ff6800114c2bc670c05a114c08a641403c2298114cc79470c05ae9e008a604533c2298114c2fe26114c08a6038f308a6045302299fd53cc8a4a4525385ba985ba9e16ea616ea616ea785ba98a4a452521e81c525229291494fe16896168977399b9ccdce67d42c36bf97ccff5ab0700afe7e3ba980b549ba2cd3c06e911924931ef2f6017b18f748976d9e82fe2367a1b3d171e188f0c10f23e3c3043c88f0c6df08753037c23cc2666130bf89f638931c498750c20d88d70c4446684813a83b5836522524d0c7947c93431e51ba2c34241cf6380602750f74896e911db0176fbe1265f032f8197c3eb2ac59562cab1e738814b043f8384085d3842734139a1fba2cc480623411b81c2930dd164a53374896e912529961ce3bdd223a60274c06e9121ac87ba2c8b6a8c900da390d1c868e47d0387b415aeef541fd16717c18be0b82877050c5f062f83ab4985a4c37651eeca374590fa0dda65c023aa8410fc0dd225ed22f745976a3437651a8d0f51a1a8d0dd9475f0387a35c07dd0673037d105bacbb39d05028d4c1862a8315469a6c64a4269b134d97c3b8374591020b7488ea807550672b3ce563aa01d541d1060d3ca7550f31051ee8b2f745905a5b2444dd224ca20e46cc6e912488967303dd1659ce8cc550a60c31547d6a34352e1a8d0e071360713781c4dd4686a34352e1c0e26f35521aa90d548f5d218870b9846e912f10b104e0dd2249538f0ed0c9d8b990690e21cc1ee912f81331b745865c832e419723b52e1ba2cc36c5516193f9dfa970541416b436aa469c736721c918248c12460fa81c4581c4d81c4dd4686a34351a1f40d22dc0e1a050d028da050d02868147e3cf37459ba2ce4818da68184078f3c6d34369a21828623a3edd22685f2cfaa201e33b405524367a1ba44bc4204c3d378c1fba2cdd166e8b3858617038dd1644002fad4e840818c0818d8d70c6b8635c37b91da7b91d7750081809659d8e38c3c06c982a5d9d31b88870510a087402a2e398dc574a0f1c710818310305d162ea31d63c6ccf8c588a3a98404fc21c41e3cf263a8251092067240c98ea0944382509e95ec094263cf3b1140f1b12bd9a57b12bd813f0fb1230b5cc31684df68c25098f3c6fb463c6c9b7c588a3dee4569f8bf7, 0x47f56b603ed2fad34117b47eaec7e5acf6703400034eb90cdddad1f6e301d4a3eb263e1e69a5ad8f921a3e606071160711607117a6594698dc186d019c000a96c69b46b2b48f4447a223d11dbb3449586e060b39c496c1ccc16750db61136c22d08197482790775e601c0c117973d536843449fc04f8c34259de662d6b51179720b019f4e17f913c1cdd9a7da9608bcb8e6a0c9d8793b02f2e39a8390d709e5cd3cb82a20c9d817973d5485aa90dd9a24ac27b81dd6f121d7c1b984f7309bc4875f07336927bf1bc48f52c15c120f20095a189b285bbdcf56404e9cc7267b490ad0c4b24859127bc202e7316858b13865e63cbcc5a162c4e1deef732008aab058283bf029dba73da4bb9c07639335640bfa417985e7ad1532178c0f7e790560dbb8778a8b138681e3f5b81adc0d6e0764012edc0efa0b77b9f3634ddee6401389a06ef12c7266ac83da4074d3683e886918266304b723dde24dee8d2561bbc493724a0636541dbb34cf5219e5e14049280908688f6009ec45a3a32eb96fc0ab7e065d72b4745ad612e2f2e6dee869b43d2837d894b721f9017920dc884ecf2ac245efb12f41197bb3449586ca824dc92818e83b97d32ecd06429e62dd9a24ac3b6ae132ec53cc59ce32058e660b3a8496c3ad081974876504d78368a0b14cf81b15e40b2e7b3017973bb3a716630ce9c622a0df926da4378006d540f751eecceb5e0634078b194ee8215a18af061a050e11503d901e0817968d94877b5a0d7b02be736e24598c1b891f6630400022583da586ca41e0c191d0d6d85dadb0bc246b6c3c8e86474323a1d6180b0c05860384541c5a4cdde8360416810bda604dec8b6246ef1199096709038482c6e3dac04dec8b62476bd83eb7aa18be0c5f069cc3dce64d45336eca121709a90d3521bb2889f85ec3f026a437651ee732b85a25875031f8119f1c3e0356018708d370196838cb41318032d07ab00bdc68458e22c71f45254d7b214c615ec8ebd915ec8af647c335cc58e22c711638d217090b853187d242e121711b78d2170a654485c690b806e659503c1b99654089f85e36f0cf48b054560a867a45ba801d400a654fa168961e010f20c3fc7ab00a36f0c894c7e583f2c1f967bc00de006f003c80c640632031dab00aca817ab8fae25c861ec119d48cea46753e16896485c5e8a26339b4ba1a5d0d2e8d217090b8c79e7a3341dbc08ca8d9e9163cf191b8cf48b98ce5d6a2a648c870d9e9133d2261e9bc60a12676d2e869746cd03e9a610d308698471149ad30869846a5c3d2171a970485c77440485c242e3306418320c191f26ad135689ab4f4ed90ec0190044270d4fa3d5805eac030de1109c3a6f4ea9ca6ac02a809b8b0c80c6f002ef85a25ad4e86be024b998dd4c6ea76e7331ba98dd492e67510043b9ccb5f018dd4c6ea63753af, 0x512c6b15b4ed4018adc58adc762b69d91736b56610cd736e731b8d0dc689b3675be10b8105c083dce65ab30df08242e12171d7048385a256df40ea2273a1cea51e0409c64d54881764a9d87dab30d5986acc34e32242e12171c335cb6fa0751090b8fad3a26e7322a79153cd84076c2022a79153cf56615ab3096f11b7399153c8a9e454f3af877ad8b2a6c2422ca9c59522ca95f70f8b2a57dc22ca9c3bd6c59522ca9b090facae16570b2b87551c7b91d7b91de9ee474cff067f89eee76f872dfe05afcee6d1be1cb7f875c12094a217b91da52866c3f509ad80fd4793601d443a6838bee45f708581f17dc216045f730fd407ea135b1ba681dfc03a88f9ee45535b04e180fd407ea2c75119360c9b0717dcaa7245f73eb6e040ea213911a78513c28a9fcee0d0c990533c5e1e39d3817068b7ec5e180d2c06960f7d11648d3bdd381ba2cc91a5bf629731ba44ba97a0aa68533c7ba2cb4e443702075118860043002180fb51a17908d46870389b0389bc0e22d3fa2ced6c351a1a8d0e07136c45c70ef5b27547a2049a43afb865dc32ee1f9374c9ba57dc3877ad934849d5326e9f5294438ca8c654632a39fd16681c4de0126a34351a1d8e4cc390552b3dd1649eec1e4c441007931ee8b2ef7503c984f7675c120f928d5def06ea0224010f5231ea46f781cd004aa8c7266ac83bb7849704802148e6809e2a527fce4ff9b4707af076f092f7849bc24de1264a7cdf986ea024f016ad81bd5cd8605deac4360c019a0e0b402900449c7c9c8ca4be125f092f8d25f1ab10d8307d6fd5398ad858c4b64d5049ce1ab10496a692d4496a24b53e93d4927a875806eb004f5249ea385c213ae8e1deb712f13a40bce47b1896cc56d3add0d6e86b743a63621631357b704d7137669cf0e2abd013d33a1ea44f5b37ad13c707a70415038d2719a4e07f603fb0e1fd86ac8277218e4ced8c4d663621b8241e955c2ef25923433d4667a89de4648d389c897170e73d993d85fae739b4a0fc450033f285e24340c9a474e0781f9e2ba5340f840df86506927411df1ec08f6047b039ba5952ab8955c4aae755bf8c77626f534dea56fe31dd9d9d9cd2b01ab10de2a782cb378a80b2cee2e00b2c059679d9c059602cb3e6c251a43316448a645f96b6715b38ad9c763bb241195bf8e45626ded87d6fe31dd9208cf55216f6c2b6708050ad9c7aa90bd5886f1512b01d6d42b6a15b50fb16b15b50ada871420afa057d00d3619a6c2be815f40eadfc63bb1c081b8102b7f18eecef78a89580d5887b8834d4731cf048352a0d9e324318dd9a24ac32ef20b782bcd8177922f2e6f70069b438003deb0092b0218c6ecd32f2e4eeb277c9f56ef7320085de49a105cd8624f19a00093c676ef732009dbc48c7266ac80cfa199f431c99ab20ec16580b2cde2476a542e, 0x28c0055de869fb6154fc9950fc5509a550c16da886a81bb854053cd553cd5e544ed9518f79f9cd87f4134c073f24b1f83347faac7f02d57f4acc456623dd285d9a1ba115a18ab430dd0895c69d5a18793053f4847f877698b332019900cc8106c33e2f4917a48bd262150b2e806f734baa25d512ea9f3d8cadac86d6436b233334199a0ccd1fe7b20a0a9b460578659abc01131b280eba315d18ae8c7ce511bf90dfc8eb3115988acc4678d89c4e5ba5057087bd50314a04d68dea0117a48bd261c1010a859743f9b0946726073ac19d604a427bcf0c76c0eef3db3c65b3c6529080b2c05967d02cb01659ba50c1658736005967bc3c05965c623eb3115988de1e7ba5059ea37521ba904d10e167863d741eba0f5d3e6c251b52a0cca875d03ae83059602cb0e621d5c56016580b2cc0b90de4802e4605c802e437923ae2b005c8ed4a85bdd4f286c090803271807f003f82420ed4b001241e64158d4eb7ba804d014c8054a30a940a7005b61cec0076001cba3d4b056e20d33930294847bd0358231dde6f3c31db1f0eef03c998ed8c0aa005503e1061d146b0425213dac109484c5c46aa42f1db03bbcde786055002a801543eb2491bc3cacc469d3c16906e94318e8053d0a101aa90bc29e89fc4931e470f38e1e27f124c79c55a8eb3119248de1e7ba503c301e223e71069de1e5662324919e2c374a09d3cc5f211c3c4fd01ca63394c470f13f41d0918c35447a21e7007a687e104d7f36d84576c8ec1dc97d6f722af722af722bc420135f954c8f56a0da286834733a33d8362c1b160d8f25583b90d3d471f4cb06c6e943c79e1316498b26d2c8ae14570a39a9f9f842403cf0109008482ce300d2c8ae14697306b1436923da0d1ab506d14733a3360f04d7e583c3eb4f192ac1dc87ba508fa6569e39aba9f8fa6569e374a1d69e2b4f15a78c77215a78c9567b58a1b4909730cd13068981e7875c2838c034b23d35f960f0b0786da2868346ad43da10632531929fd4e4a37459bf0079d01d463a4c418ee4339a8f360c47e1ba503dac2b7b11bd1ee8b2f9973dae14570a1a591b2130f20138d4f6414341a356a1cce8ccce22fe325319298c94e337119b88cdc7ab5064da341a3f74a0ada411f87262094364a1b3b39059c8339a9f1fd88fec551d349d624eb12759b4b223fb02cc0fe85a1d9214490a24851ee942c1819f90ec18160c0b0607e9d6371815c28c81b8c8b8206e78810f192976807b90787c83c9454de3d5a86ac01bb9139606ee47341a3fa600061270242e1217185091217090b8d21702f60485c7a42e374a090b8e19ae4b65090b8485c7cc3b4f30ee330ee2ce08670433823f56a10e4067a44d068f192824e0c64a671a80a121c6a3cf3e0af30a9ae4e3c27ec9b3d22d9e904dc0ae371ba50ea6808618848c6cf489f6c08d20fe, 0x568fcd5a02cc53bb52d5353e8ceeb32a7c71a5901a9ea158a776624f962229d33e31114ec49f3d35b0d4b352bc1c34e0eb4e68a70e008f41c38391b212940f2a1c300023d1dc26f084e022da246c98779208f4719808cc036523a7345eb5815ac0ad60611e808f4426f0ddfa42682a2c92364edb29119808cc07d53770d3770d5ad8ad6c56b63dce056e702477123b891dc71160319018c80f19004580c64075a668f56e41c4c0e26196f8e919634023af5857ac2bd6196721d10173b0385c54210e171dba380f5c0e8c0d8991ef511f0c150a07d807544b2f4e1a77c37a896f5113be13a20374603a3816c29f661b8a60e130dc186e2da011bbf4630665be30211d232cebd615eb0399c7c3ed41f6a0fb53573e16672f4b150689cbe68af0a1781c4d94625273848919634023d78386a961667fa66a4cf19ff41b5d80a5e832bc74979b9324b8e834023e368024803a787492930c80986c37823f5da006b8b75c746aeb4897bf46aeb4897b6eb8d76801ae3f2670d00826f666578d760297a3a4bcde61b063e831f4663e88da009203a4949fa90f4659dd1ad7856bc2b5e1b402326499338f5d80f34032bc7c58022c011600dbc10c72c44ec71b40c2f447cc0f661b6a0cfd21ec23da505d67a2fa3575d5386a9c354e1ebb407e015228fe45c85bba219c1a758363c03f00f19018c8063187924714ab0d688e47e123f091f86d0086b4435a23f2e684a24107847cc3a36819c34f4051519c45f079734848a07a40d34909a484d247e2450dcfe3ca834d98c6e4e10786d9a86cd4366a3ce1a6e7f21a811f301078746d03f19018c80c640668e8dcfe5b9fc347456ee8c7e009d60d8f07e4c932670d008f73f8a5c494b89b9fc94ab1d9442ca216510fea1d0917385ac70cd66696d2a0291100e9d3c3d20341e1e6b325f9c6b02cdeb45a0a2b4146f5a2ee84e2663e18ed898f87cf55aee94359402d80f5941aca0d6507d136497c90be485f24cbe498a382f927ec88eb6fde23c691e34075671e348f1a1e863a43f121f890fc648f06de436f23aa1f0d1d02470107409c3a041d02470138e020e8107409d6dde80ac837a2379805c20364e09d84ed6383cf037d593228a6451beacaeeb1dd09c4f42712de886ef405643dd4023d4204e26b1c3e7e3023c020b986b1c3a138934881c9c31db1e7270c76c1a443d6381efe11ef1e32f319798cbcfadd2855a232be9d04d8d662323515988fa08ddcafa6e9414e10df48d5d85e902d96c8a7086fa47741363d413635988acc4646a3dd286d7c05aa1e1904dd4044902ef111220edd2875a30ad18568c3c8d456622b311f5cf37ced3c1d3256cba0196c10a8745e922f48f220dd3256dd99d6b311b520acc47382c9c406e94310d8086c04361f6ca00d5e0fc40d36d09b684db4732d099686fc63dd99d6e, 0x5756697f4cd5d3c29faf3118a2ba246ba4e78704957e21ab9e967e9d6ae70934c053ee0f5ccc3baccab85269f976a7f0554fc9e09049f835181a8c0f518127e0d460769a935181a8c0f73e14a974baa276aa2cadbf60e9d2c1b9fcb73f8e9609ed41a96814b418450e56149d4706a38341b9d70481ee8042ecb7b076f60dcfe5ddc2217672b0a0dd6368e4f11a710d388eb0436d3216990b7bc7ac47ed7e82bf415fa0edcfe56f78d6482bf92bf41baa4bdcfe5b4e232788d388eb0437958525585277fe1ea38351c193c4d5852558527ad5988773f9a6b8b4a4540c3a0bc1b9fcdd526c2c2d8586ea928690772214b7c861622d1a10a00f75497b9fcade912770ec0f0d4886a447b5221a9116078f5c21ae10d70872770b7c85a340b498f560f714148853866056f48faac10d7b40567a308713a5cab099da685d527ce79f82e4059487aceecc9a244d1226893ddca5bb948a90454822a41dbfe4eddca12b537f69b560e59de1dd9a52ed2aeb57acf4552603d5c7555bfb575abb030ea37155bfb8e4cf428114e848ec50c60facf4567a2b3d1cb3bc36ee5354213998593645e22da702c413d5f0526c8e4d90c774a9dbded8181d6e38f9308c08eb8241d55eeeb3bb359e8ab24d48ec2476123b1ddee3ab0998a74453a229d114e8fab4a44da230c01d67a2557c67ce8acf42476229d148852a531c7540d395960784e567d555636ee537729bb94ea625634ec70030d3b1ea84155a8b128aa0ad57bc750f4aa18958b873c8c9e542bf03f57c1abe0d5f071f302c09076bcc2d17197c0f2f81af30b45c754ede9ba224e01c9c0357c15416b1788a2f11ac80d5d053d3038dd11d0e00f5421581e3797064f637ce1eb4c2c1215a5e24ce9ac2f253413cc4fbbe86f9c15ea993d8e4ce8f400b4bc7daa1098a68f0a0bca86e0c3d5085ec4452c4573c120d893e588d27a8001b800123d491ea48f5391a4682821741ebc1c35b902d11024b0ea03f64691501fbdb9614a2197e8f528865fa2dcb1892c2dc816888deb40d9889b31109e0d648613e3a4691f5c120a8b7ddce04d1a89188346a368d4346a24621d49f10b1d8d908db21127c462f475444ca4e2127109388e6c8431713dce056bc1c35004364f8b27c593e34ed4276a38031f42d820b810b4027646d988a97d9d4010d4110e943c4a1e250f3a80fd85906b40377e96928c494624a33eb]

end CollatzConjecture.OneFamilyReduction
