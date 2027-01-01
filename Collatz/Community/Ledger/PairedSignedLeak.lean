import Collatz.Community.Ledger.PairedHalfMerge

/-!
# At most three backward `Y` moves at a signed leak

Label core of anton's note n-766c6f45cd, for any predicate `P` with
`P n ↔ P (shortcutStep n)`. Write `Y t = 9t + 2`.

* `triple`: for odd `m`, `P m` agrees with `P (m/2)` or with `P (2m+1)`.
  With `m + 1 = 2^k y` the odd run sends `m/2, m, 2m+1` to `z-1, 3z-1, 9z-1`, `z = 3^(k-1) y`.
  Halving `z` multiplies it by `3/2` (`three_double`), and at odd `z` the class of `z` mod 4 decides
  (`three_odd`).
* A leak at odd `r` (`Leak`) is `P r` with `(3r-1)/2` and `3r` rejected. A positive discrepancy
  `P v, ¬P (Y v)` with `(3v-1)/2` rejected is a leak (`start`).
* `move`: a leak at `Y r` with `9r+1` rejected and `r` paid is a leak at `r`.
* `excl`: then `r` avoids `3 mod 8`, `9 mod 16` and `13 mod 32`, where `9r+1` and `9r+2` merge
  after 3, 4 and 5 steps.
* `three_moves`: the rungs `4v+1 = 9^j (4 r_j + 1)` of a leak at `v` stop after at most three moves,
  at `P (r_j - 1)` or at the last rung. A stop after two moves has `r ≡ 5 (mod 8)`, after three
  moves `v ≡ 3 (mod 8)` and `r ≡ 29 (mod 32)`.
* `stop`: at a stop `r = 4w+1`, `w > 0`, and `D = 4r+1 = 16w+5` one has `P w`, `¬P (Y w)`, `P (D-5)`,
  `¬P (2D-5)`, `¬P (3D-5)` and `¬P (9D-5)`.

The payments of the rungs are hypotheses (`pay`). In anton's setting they come from
`4 r_j ~ 2^(H-2j) c - 1 < m`.
-/

namespace CollatzConjecture.PairedSignedLeak

variable {P : ℕ → Prop}

/-- The label property. -/
def Inv (P : ℕ → Prop) : Prop := ∀ n, P n ↔ P (shortcutStep n)

theorem ev (i : Inv P) {a b : ℕ} (e : a = 2 * b) : P a ↔ P b := by
  rw [i a, PairedHalfMerge.step_even (by omega)]
  have : a / 2 = b := by omega
  rw [this]

theorem od (i : Inv P) {a b : ℕ} (h : a % 2 = 1) (e : 3 * a + 1 = 2 * b) : P a ↔ P b := by
  rw [i a, PairedHalfMerge.step_odd h]
  have : (3 * a + 1) / 2 = b := by omega
  rw [this]

theorem od2 (i : Inv P) {a b k : ℕ} (e : a = 2 * k + 1) (e' : b = 3 * k + 2) : P a ↔ P b :=
  od i (by omega) (by omega)

/-- `P (3x-1)` agrees with `P (x-1)` or with `P (9x-1)`. -/
def Three (P : ℕ → Prop) (x : ℕ) : Prop :=
  (P (3 * x - 1) ↔ P (x - 1)) ∨ (P (3 * x - 1) ↔ P (9 * x - 1))

theorem three_odd (i : Inv P) {x : ℕ} (o : x % 2 = 1) : Three P x := by
  rcases (by omega : x % 4 = 3 ∨ x % 4 = 1) with h | h
  · left
    obtain ⟨t, rfl⟩ : ∃ t, x = 4 * t + 3 := ⟨x / 4, by omega⟩
    have a : P (3 * (4 * t + 3) - 1) ↔ P (3 * t + 2) :=
      (ev i (show 3 * (4 * t + 3) - 1 = 2 * (6 * t + 4) by omega)).trans
        (ev i (show 6 * t + 4 = 2 * (3 * t + 2) by ring))
    have b : P (4 * t + 3 - 1) ↔ P (3 * t + 2) :=
      (ev i (show 4 * t + 3 - 1 = 2 * (2 * t + 1) by omega)).trans
        (od2 i (k := t) (b := 3 * t + 2) rfl rfl)
    exact a.trans b.symm
  · right
    obtain ⟨t, rfl⟩ : ∃ t, x = 4 * t + 1 := ⟨x / 4, by omega⟩
    have a : P (3 * (4 * t + 1) - 1) ↔ P (9 * t + 2) :=
      (ev i (show 3 * (4 * t + 1) - 1 = 2 * (6 * t + 1) by omega)).trans
        (od2 i (k := 3 * t) (b := 9 * t + 2) (by ring) (by ring))
    have b : P (9 * (4 * t + 1) - 1) ↔ P (9 * t + 2) :=
      (ev i (show 9 * (4 * t + 1) - 1 = 2 * (18 * t + 4) by omega)).trans
        (ev i (show 18 * t + 4 = 2 * (9 * t + 2) by ring))
    exact a.trans b.symm

theorem three_double (i : Inv P) {y : ℕ} (p : 0 < y) : Three P (2 * y) ↔ Three P (3 * y) := by
  unfold Three
  have a : P (3 * (2 * y) - 1) ↔ P (3 * (3 * y) - 1) :=
    od2 i (k := 3 * y - 1) (by omega) (by omega)
  have b : P (2 * y - 1) ↔ P (3 * y - 1) := od2 i (k := y - 1) (by omega) (by omega)
  have c : P (9 * (2 * y) - 1) ↔ P (9 * (3 * y) - 1) :=
    od2 i (k := 9 * y - 1) (by omega) (by omega)
  rw [a, b, c]

theorem three_pow (i : Inv P) : ∀ k y, y % 2 = 1 → Three P (2 ^ k * y)
  | 0, y, o => by simpa using three_odd i o
  | k + 1, y, o => by
    have h := three_pow i k (3 * y) (by omega)
    have p : 0 < 2 ^ k * y := Nat.mul_pos (by positivity) (by omega)
    rw [show 2 ^ (k + 1) * y = 2 * (2 ^ k * y) by ring, three_double i p]
    rwa [show 3 * (2 ^ k * y) = 2 ^ k * (3 * y) by ring]

theorem three_all (i : Inv P) {x : ℕ} (p : 0 < x) : Three P x := by
  obtain ⟨k, y, o, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := x) (by omega)
  exact three_pow i k y (Nat.odd_iff.mp o)

/-- For odd `m` the label of `m` is that of `m/2` or that of `2m+1`. -/
theorem triple (i : Inv P) {m : ℕ} (o : m % 2 = 1) :
    (P m ↔ P (m / 2)) ∨ (P m ↔ P (2 * m + 1)) := by
  have t := three_all i (x := (m + 1) / 2) (by omega)
  unfold Three at t
  rw [show (m + 1) / 2 - 1 = m / 2 by omega] at t
  have a : P m ↔ P (3 * ((m + 1) / 2) - 1) := od2 i (k := m / 2) (by omega) (by omega)
  have b : P (2 * m + 1) ↔ P (9 * ((m + 1) / 2) - 1) :=
    (od2 i (k := m) (b := 3 * m + 2) rfl rfl).trans
      (od2 i (k := 3 * ((m + 1) / 2) - 1) (by omega) (by omega))
  rw [a, b]
  exact t

/-- A signed leak at odd `r`: `r` paid, `(3r-1)/2` and `3r` rejected. -/
structure Leak (P : ℕ → Prop) (r : ℕ) : Prop where
  odd : r % 2 = 1
  paid : P r
  low : ¬P ((3 * r - 1) / 2)
  three : ¬P (3 * r)

/-- A positive discrepancy `P v, ¬P (9v+2)` at odd `v` with `(3v-1)/2` rejected is a leak. -/
theorem start (i : Inv P) {v : ℕ} (o : v % 2 = 1) (p : P v) (k : ¬P ((3 * v - 1) / 2))
    (x : ¬P (9 * v + 2)) : Leak P v := by
  refine ⟨o, p, k, fun h => ?_⟩
  have s : P (6 * v + 1) ↔ P (9 * v + 2) := od2 i (k := 3 * v) (by ring) (by ring)
  rcases triple i (m := 3 * v) (by omega) with t | t
  · rw [show 3 * v / 2 = (3 * v - 1) / 2 by omega] at t
    exact k (t.mp h)
  · rw [show 2 * (3 * v) + 1 = 6 * v + 1 by ring] at t
    exact x (s.mp (t.mp h))

/-- One backward `Y` move. -/
theorem move (i : Inv P) {r : ℕ} (l : Leak P (9 * r + 2)) (s : ¬P (9 * r + 1)) (p : P r) :
    Leak P r := by
  have o : r % 2 = 1 := by have := l.odd; omega
  have a : P (3 * r) ↔ P (9 * r + 1) :=
    (od i (b := (9 * r + 1) / 2) (by omega) (by omega)).trans
      (ev i (show 9 * r + 1 = 2 * ((9 * r + 1) / 2) by omega)).symm
  have b : P (6 * r + 1) ↔ P (9 * r + 2) := od2 i (k := 3 * r) (by ring) (by ring)
  have n3 : ¬P (3 * r) := fun h => s (a.mp h)
  have low : ¬P ((3 * r - 1) / 2) := by
    rcases triple i (m := 3 * r) (by omega) with t | t
    · rw [show 3 * r / 2 = (3 * r - 1) / 2 by omega] at t
      exact fun h => n3 (t.mpr h)
    · rw [show 2 * (3 * r) + 1 = 6 * r + 1 by ring] at t
      exact absurd (t.mpr (b.mpr l.paid)) n3
  exact ⟨o, p, low, n3⟩

/-- `9r+1` and `9r+2` merge after three steps at `r ≡ 3 (mod 8)`. -/
theorem merge_three (i : Inv P) {r : ℕ} (h : r % 8 = 3) : P (9 * r + 1) ↔ P (9 * r + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 8 * k + 3 := ⟨r / 8, by omega⟩
  have a : P (9 * (8 * k + 3) + 1) ↔ P (27 * k + 11) :=
    (ev i (show 9 * (8 * k + 3) + 1 = 2 * (36 * k + 14) by ring)).trans
      ((ev i (show 36 * k + 14 = 2 * (18 * k + 7) by ring)).trans
        (od2 i (k := 9 * k + 3) (b := 27 * k + 11) (by ring) (by ring)))
  have b : P (9 * (8 * k + 3) + 2) ↔ P (27 * k + 11) :=
    (od2 i (k := 36 * k + 14) (b := 108 * k + 44) (by ring) (by ring)).trans
      ((ev i (show 108 * k + 44 = 2 * (54 * k + 22) by ring)).trans
        (ev i (show 54 * k + 22 = 2 * (27 * k + 11) by ring)))
  exact a.trans b.symm

/-- `9r+1` and `9r+2` merge after four steps at `r ≡ 9 (mod 16)`. -/
theorem merge_four (i : Inv P) {r : ℕ} (h : r % 16 = 9) : P (9 * r + 1) ↔ P (9 * r + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 16 * k + 9 := ⟨r / 16, by omega⟩
  have a : P (9 * (16 * k + 9) + 1) ↔ P (81 * k + 47) :=
    (ev i (show 9 * (16 * k + 9) + 1 = 2 * (72 * k + 41) by ring)).trans
      ((od2 i (k := 36 * k + 20) (b := 108 * k + 62) (by ring) (by ring)).trans
        ((ev i (show 108 * k + 62 = 2 * (54 * k + 31) by ring)).trans
          (od2 i (k := 27 * k + 15) (b := 81 * k + 47) (by ring) (by ring))))
  have b : P (9 * (16 * k + 9) + 2) ↔ P (81 * k + 47) :=
    (od2 i (k := 72 * k + 41) (b := 216 * k + 125) (by ring) (by ring)).trans
      ((od2 i (k := 108 * k + 62) (b := 324 * k + 188) (by ring) (by ring)).trans
        ((ev i (show 324 * k + 188 = 2 * (162 * k + 94) by ring)).trans
          (ev i (show 162 * k + 94 = 2 * (81 * k + 47) by ring))))
  exact a.trans b.symm

/-- `9r+1` and `9r+2` merge after five steps at `r ≡ 13 (mod 32)`. -/
theorem merge_five (i : Inv P) {r : ℕ} (h : r % 32 = 13) : P (9 * r + 1) ↔ P (9 * r + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = 32 * k + 13 := ⟨r / 32, by omega⟩
  have a : P (9 * (32 * k + 13) + 1) ↔ P (243 * k + 101) :=
    (ev i (show 9 * (32 * k + 13) + 1 = 2 * (144 * k + 59) by ring)).trans
      ((od2 i (k := 72 * k + 29) (b := 216 * k + 89) (by ring) (by ring)).trans
        ((od2 i (k := 108 * k + 44) (b := 324 * k + 134) (by ring) (by ring)).trans
          ((ev i (show 324 * k + 134 = 2 * (162 * k + 67) by ring)).trans
            (od2 i (k := 81 * k + 33) (b := 243 * k + 101) (by ring) (by ring)))))
  have b : P (9 * (32 * k + 13) + 2) ↔ P (243 * k + 101) :=
    (od2 i (k := 144 * k + 59) (b := 432 * k + 179) (by ring) (by ring)).trans
      ((od2 i (k := 216 * k + 89) (b := 648 * k + 269) (by ring) (by ring)).trans
        ((od2 i (k := 324 * k + 134) (b := 972 * k + 404) (by ring) (by ring)).trans
          ((ev i (show 972 * k + 404 = 2 * (486 * k + 202) by ring)).trans
            (ev i (show 486 * k + 202 = 2 * (243 * k + 101) by ring)))))
  exact a.trans b.symm

/-- A rejected `9r+1` with a paid `9r+2` excludes three residue classes of `r`. -/
theorem excl (i : Inv P) {r : ℕ} (s : ¬P (9 * r + 1)) (p : P (9 * r + 2)) :
    r % 8 ≠ 3 ∧ r % 16 ≠ 9 ∧ r % 32 ≠ 13 :=
  ⟨fun h => s ((merge_three i h).mpr p), fun h => s ((merge_four i h).mpr p),
    fun h => s ((merge_five i h).mpr p)⟩

/-- A leak with `P (r-1)` has `r ≡ 1 (mod 4)`. -/
theorem stop_mod (i : Inv P) {r : ℕ} (l : Leak P r) (s : P (r - 1)) : r % 4 = 1 := by
  have o := l.odd
  by_contra h
  obtain ⟨t, rfl⟩ : ∃ t, r = 4 * t + 3 := ⟨r / 4, by omega⟩
  have a : P (4 * t + 3 - 1) ↔ P (3 * t + 2) :=
    (ev i (show 4 * t + 3 - 1 = 2 * (2 * t + 1) by omega)).trans
      (od2 i (k := t) (b := 3 * t + 2) rfl rfl)
  have b : P ((3 * (4 * t + 3) - 1) / 2) ↔ P (3 * t + 2) :=
    ev i (show (3 * (4 * t + 3) - 1) / 2 = 2 * (3 * t + 2) by omega)
  exact l.low (b.mpr (a.mp s))

/-- The labels at a stop `r = 4w+1`, `D = 16w+5`. -/
theorem stop_labels (i : Inv P) {w : ℕ} (l : Leak P (4 * w + 1)) (s : P (4 * w)) :
    P w ∧ ¬P (9 * w + 2) ∧ P (16 * w) ∧ ¬P (32 * w + 5) ∧ ¬P (48 * w + 10) ∧
      ¬P (144 * w + 40) := by
  have lo : ¬P (6 * w + 1) := by
    have := l.low
    rwa [show (3 * (4 * w + 1) - 1) / 2 = 6 * w + 1 by omega] at this
  have y : P (6 * w + 1) ↔ P (9 * w + 2) := od2 i (k := 3 * w) (by ring) (by ring)
  have pw : P (4 * w) ↔ P w :=
    (ev i (show 4 * w = 2 * (2 * w) by ring)).trans (ev i (a := 2 * w) (b := w) rfl)
  have p16 : P (16 * w) ↔ P (4 * w) :=
    (ev i (show 16 * w = 2 * (8 * w) by ring)).trans (ev i (show 8 * w = 2 * (4 * w) by ring))
  have p32 : P (32 * w + 5) ↔ P (6 * w + 1) :=
    (od2 i (k := 16 * w + 2) (b := 48 * w + 8) (by ring) (by ring)).trans
      ((ev i (show 48 * w + 8 = 2 * (24 * w + 4) by ring)).trans
        ((ev i (show 24 * w + 4 = 2 * (12 * w + 2) by ring)).trans
          (ev i (show 12 * w + 2 = 2 * (6 * w + 1) by ring))))
  have p48 : P (48 * w + 10) ↔ P (9 * w + 2) :=
    (ev i (show 48 * w + 10 = 2 * (24 * w + 5) by ring)).trans
      ((od2 i (k := 12 * w + 2) (b := 36 * w + 8) (by ring) (by ring)).trans
        ((ev i (show 36 * w + 8 = 2 * (18 * w + 4) by ring)).trans
          (ev i (show 18 * w + 4 = 2 * (9 * w + 2) by ring))))
  have p144 : P (144 * w + 40) ↔ P (3 * (4 * w + 1)) :=
    ((ev i (show 144 * w + 40 = 2 * (72 * w + 20) by ring)).trans
      ((ev i (show 72 * w + 20 = 2 * (36 * w + 10) by ring)).trans
        (ev i (show 36 * w + 10 = 2 * (18 * w + 5) by ring)))).trans
      (od2 i (k := 6 * w + 1) (b := 18 * w + 5) (by ring) (by ring)).symm
  exact ⟨pw.mp s, fun h => lo (y.mpr h), p16.mpr s, fun h => lo (p32.mp h),
    fun h => lo (y.mpr (p48.mp h)), fun h => l.three (p144.mp h)⟩

/-- No leak sits at `1`: it would need both `P 1` and `¬P 1`. -/
theorem not_one (l : Leak P 1) : False := l.low l.paid

/-- At a stop the leak sits at `r = 4w+1`, `w > 0`, with the six labels of `stop_labels`. -/
theorem stop (i : Inv P) {r : ℕ} (l : Leak P r) (s : P (r - 1)) :
    ∃ w, 0 < w ∧ r = 4 * w + 1 ∧ P w ∧ ¬P (9 * w + 2) ∧ P (16 * w) ∧ ¬P (32 * w + 5) ∧
      ¬P (48 * w + 10) ∧ ¬P (144 * w + 40) := by
  have m := stop_mod i l s
  obtain ⟨w, rfl⟩ : ∃ w, r = 4 * w + 1 := ⟨r / 4, by omega⟩
  rcases Nat.eq_zero_or_pos w with h | h
  · subst h
    exact (not_one l).elim
  exact ⟨w, h, rfl, stop_labels i l (by simpa using s)⟩

/-- One level of the descent along the rungs. -/
theorem level (i : Inv P) {r : ℕ} (l : Leak P r) (s : ¬P (r - 1)) (d : (4 * r + 1) % 9 = 0)
    (pay : ∀ r', r = 9 * r' + 2 → P r') :
    ∃ r', r = 9 * r' + 2 ∧ Leak P r' ∧ r' % 8 ≠ 3 ∧ r' % 16 ≠ 9 ∧ r' % 32 ≠ 13 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = 9 * r' + 2 := ⟨r / 9, by omega⟩
  have s' : ¬P (9 * r' + 1) := by rwa [show 9 * r' + 2 - 1 = 9 * r' + 1 by omega] at s
  exact ⟨r', rfl, move i l s' (pay r' rfl), excl i s' l.paid⟩

/-- Residue after two moves. -/
theorem two_res {r1 r2 : ℕ} (e2 : r1 = 9 * r2 + 2) (m : r2 % 4 = 1) (a1 : r1 % 8 ≠ 3) :
    r2 % 8 = 5 := by
  omega

/-- Residues after three moves. -/
theorem three_res {v r1 r2 r3 : ℕ} (e1 : v = 9 * r1 + 2) (e2 : r1 = 9 * r2 + 2)
    (e3 : r2 = 9 * r3 + 2) (m : r3 % 4 = 1) (a2 : r2 % 8 ≠ 3) (b1 : r1 % 16 ≠ 9)
    (f3 : r3 % 32 ≠ 13) : v % 8 = 3 ∧ r3 % 32 = 29 := by
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 32 ∧ r3 = 32 * q + t :=
    ⟨r3 / 32, r3 % 32, Nat.mod_lt _ (by norm_num), by omega⟩
  subst e3
  subst e2
  subst e1
  interval_cases t <;> omega

/-- Four moves are impossible. -/
theorem no_four {r1 r2 r3 r4 : ℕ} (e2 : r1 = 9 * r2 + 2) (e3 : r2 = 9 * r3 + 2)
    (e4 : r3 = 9 * r4 + 2) (o : r1 % 2 = 1) (a1 : r1 % 8 ≠ 3) (a2 : r2 % 8 ≠ 3)
    (a3 : r3 % 8 ≠ 3) (a4 : r4 % 8 ≠ 3) : False := by
  obtain ⟨q, t, ht, rfl⟩ : ∃ q t, t < 8 ∧ r4 = 8 * q + t :=
    ⟨r4 / 8, r4 % 8, Nat.mod_lt _ (by norm_num), by omega⟩
  subst e4
  subst e3
  subst e2
  interval_cases t <;> omega

/-- **At most three backward moves.** The rungs of `v` are the `r` with `4v+1 = 9^j (4r+1)`.
Starting from a positive discrepancy at odd `v` with `(3v-1)/2` rejected, and with the rungs
`1 ≤ j ≤ 4` paid, the leak stops at a rung `j ≤ 3`: either `P (r-1)`, with the stated residues,
or the rung is the last one. -/
theorem three_moves (i : Inv P) {v : ℕ} (o : v % 2 = 1) (p : P v) (k : ¬P ((3 * v - 1) / 2))
    (x : ¬P (9 * v + 2)) (pay : ∀ j r, 1 ≤ j → j ≤ 4 → 4 * v + 1 = 9 ^ j * (4 * r + 1) → P r) :
    ∃ j r, j ≤ 3 ∧ 4 * v + 1 = 9 ^ j * (4 * r + 1) ∧ Leak P r ∧
      ((P (r - 1) ∧ r % 4 = 1 ∧ (2 ≤ j → r % 8 = 5) ∧ (j = 3 → v % 8 = 3 ∧ r % 32 = 29)) ∨
        (4 * r + 1) % 9 ≠ 0) := by
  have l0 := start i o p k x
  by_cases c0 : P (v - 1) ∨ (4 * v + 1) % 9 ≠ 0
  · refine ⟨0, v, by norm_num, by ring, l0, ?_⟩
    rcases c0 with c | c
    · exact .inl ⟨c, stop_mod i l0 c, fun h => absurd h (by norm_num),
        fun h => absurd h (by norm_num)⟩
    · exact .inr c
  obtain ⟨s0, d0⟩ := not_or.mp c0
  obtain ⟨r1, e1, l1, a1, b1, -⟩ := level i l0 s0 (by omega)
    (fun r e => pay 1 r le_rfl (by norm_num) (by rw [e]; ring))
  by_cases c1 : P (r1 - 1) ∨ (4 * r1 + 1) % 9 ≠ 0
  · refine ⟨1, r1, by norm_num, by rw [e1]; ring, l1, ?_⟩
    rcases c1 with c | c
    · exact .inl ⟨c, stop_mod i l1 c, fun h => absurd h (by norm_num),
        fun h => absurd h (by norm_num)⟩
    · exact .inr c
  obtain ⟨s1, d1⟩ := not_or.mp c1
  obtain ⟨r2, e2, l2, a2, b2, -⟩ := level i l1 s1 (by omega)
    (fun r e => pay 2 r (by norm_num) (by norm_num) (by rw [e1, e]; ring))
  by_cases c2 : P (r2 - 1) ∨ (4 * r2 + 1) % 9 ≠ 0
  · refine ⟨2, r2, by norm_num, by rw [e1, e2]; ring, l2, ?_⟩
    rcases c2 with c | c
    · have m := stop_mod i l2 c
      exact .inl ⟨c, m, fun _ => two_res e2 m a1, fun h => absurd h (by norm_num)⟩
    · exact .inr c
  obtain ⟨s2, d2⟩ := not_or.mp c2
  obtain ⟨r3, e3, l3, a3, -, f3⟩ := level i l2 s2 (by omega)
    (fun r e => pay 3 r (by norm_num) (by norm_num) (by rw [e1, e2, e]; ring))
  by_cases c3 : P (r3 - 1) ∨ (4 * r3 + 1) % 9 ≠ 0
  · refine ⟨3, r3, le_rfl, by rw [e1, e2, e3]; ring, l3, ?_⟩
    rcases c3 with c | c
    · have m := stop_mod i l3 c
      exact .inl ⟨c, m, fun _ => two_res e3 m a2, fun _ => three_res e1 e2 e3 m a2 b1 f3⟩
    · exact .inr c
  obtain ⟨s3, d3⟩ := not_or.mp c3
  obtain ⟨r4, e4, -, a4, -, -⟩ := level i l3 s3 (by omega)
    (fun r e => pay 4 r (by norm_num) le_rfl (by rw [e1, e2, e3, e]; ring))
  exact (no_four e2 e3 e4 l1.odd a1 a2 a3 a4).elim

#print axioms triple
#print axioms start
#print axioms move
#print axioms merge_three
#print axioms merge_four
#print axioms merge_five
#print axioms excl
#print axioms stop_mod
#print axioms stop_labels
#print axioms not_one
#print axioms stop
#print axioms two_res
#print axioms three_res
#print axioms no_four
#print axioms three_moves

end CollatzConjecture.PairedSignedLeak
