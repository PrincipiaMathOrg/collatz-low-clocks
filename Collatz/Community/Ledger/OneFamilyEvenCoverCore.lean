import Mathlib.Tactic

/-! # The even-index one-family cover: certificate checker

A copy of the generic part of `OneFamilyReductionCore` (by the authors of that file) with the comparison
letters read at even parent index: `G` is `288 k + 10 → 2592 k + 89` and `R` its inverse, so `Gate P X` only
asks for the comparisons `P B ↔ P (9 B - 1)` at the parents `B = 288 k + 10 ≤ X` (the parents `10 + 144 k`
with `k` even). The law table is data (chunks of 32 entries of six 32-bit fields), tested once against the
grammar (20-bit rules: the two children) by `ver`; words are 10-bit symbols and the residue tree is a preorder
list of 16-bit tokens. Soundness (`tree_ok`) holds for every value of the data. Data and kernel checks:
`OneFamilyEvenCover`. -/

namespace CollatzConjecture.OneFamilyEvenCover

/-- Shortcut invariance of `P`, in the two parities. -/
structure Laws (P : ℕ → Prop) : Prop where
  even : ∀ k, P (2 * k) ↔ P k
  odd : ∀ k, P (2 * k + 1) ↔ P (3 * k + 2)

/-- The comparisons of profile (2;1,4) at the even-index parents `288 k + 10 ≤ X`. -/
def Gate (P : ℕ → Prop) (X : ℕ) : Prop :=
  ∀ k, 288 * k + 10 ≤ X → (P (288 * k + 10) ↔ P (2592 * k + 89))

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
  | 5 => ⟨288, 10, 2592, 89, 288, 10⟩
  | 6 => ⟨2592, 89, 288, 10, 288, 10⟩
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
  · exact fun k g => g k (by show 288 * k + 10 ≤ 10 + 288 * k; omega)
  · exact fun k g => (g k (by show 288 * k + 10 ≤ 10 + 288 * k; omega)).symm
  · exact fun k _ => L.four k
  · exact fun k _ => (L.four k).symm
  · exact zero_ok

/-! ## The law table -/

/-- Entry `i` of a list of literals, 0 outside. -/
def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nth xs i

/-- Entry `i` of a law table: chunks of 32 entries of 192 bits, six 32-bit fields `m, d, M, D, p, q`. -/
def ent (T : List ℕ) (i : ℕ) : Lw :=
  ⟨Nat.mod (Nat.shiftRight (nth T (Nat.div i 32)) (Nat.mul 192 (Nat.mod i 32))) 0x100000000,
    Nat.mod (Nat.shiftRight (nth T (Nat.div i 32)) (Nat.add (Nat.mul 192 (Nat.mod i 32)) 32)) 0x100000000,
    Nat.mod (Nat.shiftRight (nth T (Nat.div i 32)) (Nat.add (Nat.mul 192 (Nat.mod i 32)) 64)) 0x100000000,
    Nat.mod (Nat.shiftRight (nth T (Nat.div i 32)) (Nat.add (Nat.mul 192 (Nat.mod i 32)) 96)) 0x100000000,
    Nat.mod (Nat.shiftRight (nth T (Nat.div i 32)) (Nat.add (Nat.mul 192 (Nat.mod i 32)) 128)) 0x100000000,
    Nat.mod (Nat.shiftRight (nth T (Nat.div i 32)) (Nat.add (Nat.mul 192 (Nat.mod i 32)) 160)) 0x100000000⟩

/-- The law of symbol `i` in a table with entries `9 ≤ i < n`. -/
def look (T : List ℕ) (n i : ℕ) : Lw :=
  match Nat.ble 9 i with
  | false => letter i
  | true =>
    match Nat.ble (Nat.succ i) n with
    | true => ent T i
    | false => ⟨0, 0, 0, 0, 0, 0⟩

theorem look_ok {P : ℕ → Prop} (L : Laws P) {T : List ℕ} {n : ℕ} (v : ∀ j, 9 ≤ j → j < n → (ent T j).Ok P) (i : ℕ) :
    (look T n i).Ok P := by
  unfold look
  split
  · exact letter_ok L i
  · rename_i c9
    split
    · rename_i cn
      exact v i (Nat.le_of_ble_eq_true c9) (Nat.le_of_ble_eq_true cn)
    · exact zero_ok

/-- Rule `i - 9` of the grammar `g`: children `l`, `r`, 10 bits each. -/
def ruleL (g i : ℕ) : ℕ := (g >>> (20 * (i - 9))) % 1024
def ruleR (g i : ℕ) : ℕ := (g >>> (20 * (i - 9) + 10)) % 1024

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

/-- Entry `i` is the composite of its two children on its own source class, with a parent bound at least
theirs. -/
def goodAt (g : ℕ) (T : List ℕ) (i : ℕ) : Bool :=
  match (look T i (ruleL g i)).app (ent T i).d (ent T i).m with
  | none => false
  | some y =>
    match (look T i (ruleR g i)).app y.1 y.2.1 with
    | none => false
    | some z =>
      Nat.beq (ent T i).M z.2.1 && Nat.beq (ent T i).D z.1 && Nat.ble y.2.2.1 (ent T i).q &&
        Nat.ble z.2.2.1 (ent T i).q && Nat.ble y.2.2.2 (ent T i).p && Nat.ble z.2.2.2 (ent T i).p

theorem goodAt_sound {P : ℕ → Prop} {g : ℕ} {T : List ℕ} {i : ℕ} (hl : ∀ l, (look T i l).Ok P)
    (h : goodAt g T i = true) : (ent T i).Ok P := by
  unfold goodAt at h
  split at h
  · exact absurd h (by simp)
  · rename_i y hy
    split at h
    · exact absurd h (by simp)
    · rename_i z hz
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨e3, e4⟩, b1⟩, b2⟩, b3⟩, b4⟩ := h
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
      rw [e3', e4', show (ent T i).m * k + (ent T i).d = (ent T i).d + (ent T i).m * k by ring,
        show z.2.1 * k + z.1 = z.1 + z.2.1 * k by ring]
      exact a.trans b

/-- Test the entries `i, i + 1, ...`, `f` of them. -/
def ver (g : ℕ) (T : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, i => goodAt g T i && ver g T f (i + 1)

theorem ver_spec {g : ℕ} {T : List ℕ} : ∀ (f i : ℕ), ver g T f i = true → ∀ j, i ≤ j → j < i + f → goodAt g T j = true
  | 0, i, _, j, h1, h2 => absurd h2 (by omega)
  | f + 1, i, h, j, h1, h2 => by
    simp only [ver, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | lt
    · rw [← e]
      exact h.1
    · exact ver_spec f (i + 1) h.2 j lt (by omega)

theorem valid_of_ver {P : ℕ → Prop} (L : Laws P) {g : ℕ} {T : List ℕ} {nr : ℕ} (h : ver g T nr 9 = true) :
    ∀ j, 9 ≤ j → j < 9 + nr → (ent T j).Ok P := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro h9 hn
    exact goodAt_sound (look_ok L (fun l l9 lj => ih l lj l9 (lj.trans hn))) (ver_spec nr 9 h j h9 hn)

/-! ## Words -/

/-- Run a packed word on the form `a + s t`: symbols of 10 bits, least significant first, ended by 0.
`A + B t` bounds the comparison parents so far. -/
def word (T : List ℕ) (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | 0, _, _, _, _, _ => none
  | f + 1, w, a, s, A, B =>
    match Nat.mod w 1024 with
    | 0 => some (a, s, A, B)
    | _ + 1 =>
      match (look T n (Nat.mod w 1024)).app a s with
      | none => none
      | some y => word T n f (Nat.div w 1024) y.1 y.2.1 (mx A y.2.2.1) (mx B y.2.2.2)

theorem word_sound {P : ℕ → Prop} {T : List ℕ} {n : ℕ} (ok : ∀ i, (look T n i).Ok P) :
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

/-- The comparisons of profile (2;1,4) at the even-index parents below `196609 n`. -/
def GateBelow (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ k, 288 * k + 10 < 196609 * n → (P (288 * k + 10) ↔ P (2592 * k + 89))

/-- Every `n = 4 k + 3` with `k ≡ r (mod h)`, `k ≥ r`, has a smaller positive companion, from the comparisons
at parents below `196609 n`. -/
def AtRow (P : ℕ → Prop) (r h : ℕ) : Prop :=
  ∀ j, GateBelow P (4 * (r + h * j) + 3) → Smaller P (4 * (r + h * j) + 3)

/-- A leaf: the word at symbol address `off` of the word stream `ws` (chunks of 2048 symbols) certifies the
row `(r, h)`. -/
def leafOK (T : List ℕ) (n : ℕ) (ws : List ℕ) (off r h : ℕ) : Bool :=
  match word T n 64 ((nth ws (off / 2048) >>> (10 * (off % 2048))) % 2 ^ 320) (4 * r + 3) (4 * h) 0 0 with
  | none => false
  | some y =>
    decide (0 < y.1) && decide (y.1 < 4 * r + 3) && decide (y.2.1 ≤ 4 * h) &&
      decide (y.2.2.1 < 196609 * (4 * r + 3)) && decide (y.2.2.2 ≤ 196609 * (4 * h))

theorem leaf_sound {P : ℕ → Prop} {T : List ℕ} {n : ℕ} {ws : List ℕ} {off r h : ℕ} (ok : ∀ i, (look T n i).Ok P)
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

/-- Unpack `f` tokens of 16 bits from a chunk, least significant first. -/
def unpack (c : ℕ) : ℕ → List ℕ
  | 0 => []
  | f + 1 => Nat.mod c 65536 :: unpack (Nat.div c 65536) f

/-- The token list of a chunked tree stream (4096 tokens per chunk). Not trusted. -/
def toks : List ℕ → List ℕ
  | [] => []
  | c :: cs => unpack c 4096 ++ toks cs

/-- Check a preorder token list at the class `r mod h`; returns the rest of the list. Token 0 splits the
stride by 2, token 1 by 3, and token `k + 2` is a leaf whose word starts at symbol address `k`. -/
def tree (T : List ℕ) (n : ℕ) (ws : List ℕ) : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | f + 1, t :: rest, r, h =>
    match t with
    | 0 =>
      match tree T n ws f rest r (2 * h) with
      | none => none
      | some s1 => tree T n ws f s1 (r + h) (2 * h)
    | 1 =>
      match tree T n ws f rest r (3 * h) with
      | none => none
      | some s1 =>
        match tree T n ws f s1 (r + h) (3 * h) with
        | none => none
        | some s2 => tree T n ws f s2 (r + 2 * h) (3 * h)
    | k + 2 => if leafOK T n ws k r h = true then some rest else none

theorem tree_sound {P : ℕ → Prop} {T : List ℕ} {n : ℕ} (ok : ∀ i, (look T n i).Ok P) (ws : List ℕ) :
    ∀ (f : ℕ) (st : List ℕ) (r h : ℕ) (s' : List ℕ), tree T n ws f st r h = some s' → AtRow P r h
  | 0, _, _, _, _, c => by simp [tree] at c
  | _ + 1, [], _, _, _, c => by simp [tree] at c
  | f + 1, t :: rest, r, h, s', c => by
    simp only [tree] at c
    split at c
    · split at c
      · exact absurd c (by simp)
      · rename_i s1 h1
        exact splitTwo (tree_sound ok ws f _ r _ s1 h1) (tree_sound ok ws f s1 _ _ s' c)
    · split at c
      · exact absurd c (by simp)
      · rename_i s1 h1
        split at c
        · exact absurd c (by simp)
        · rename_i s2 h2
          exact splitThree (tree_sound ok ws f _ r _ s1 h1)
            (tree_sound ok ws f s1 _ _ s2 h2) (tree_sound ok ws f s2 _ _ s' c)
    · split_ifs at c with cl
      exact leaf_sound ok cl

/-- A verified table and a checked tree stream certify the class `r mod h`. -/
theorem tree_ok {P : ℕ → Prop} (L : Laws P) {g nr : ℕ} {T ws tk : List ℕ} {r h : ℕ}
    (v : ver g T nr 9 = true) (c : (tree T (9 + nr) ws 64 (toks tk) r h).isSome = true) : AtRow P r h := by
  obtain ⟨s', hs⟩ := Option.isSome_iff_exists.mp c
  exact tree_sound (look_ok L (valid_of_ver L v)) ws 64 _ r h s' hs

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

end CollatzConjecture.OneFamilyEvenCover
