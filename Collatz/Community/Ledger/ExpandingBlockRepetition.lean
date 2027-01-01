import Mathlib

/-! # Expanding blocks: integrality and the exact repetition criterion

Note n-c6ee1b34a0. A height `m ≥ 5` acts by the partial map
`x ↦ (a x + c) / b` (defined when `b ∣ a x + c`), with `a = 3^(m+2)`,
`b = 2^(m+6)`, `c = 2a - b/4`. A block `W` (a list of heights) folds to a
triple `(A, B, C)` from `(1, 1, 0)` by `(A, B, C) ↦ (aA, bB, aC + cB)`.

* `applies`: `W` applies to `x` iff `B ∣ A x + C`.
* `copies_applies`: for nonempty `W` with heights `≥ 5`, `k` consecutive
  copies apply iff `B^k ∣ (A - B) x + C`.
* `no_periodic`: no eventually periodic infinite run of expanding returns.

This is a local arithmetic lemma, not a proof that changing blocks terminate.
-/

namespace CollatzConjecture.ExpandingBlockRepetition

def a (m : ℕ) : ℕ := 3 ^ (m + 2)
def b (m : ℕ) : ℕ := 2 ^ (m + 6)
def c (m : ℕ) : ℕ := 2 * a m - b m / 4

/-- The triple `(A, B, C)` of the map `x ↦ (A x + C) / B`. -/
structure Tri where
  A : ℕ
  B : ℕ
  C : ℕ

def Tri.step (m : ℕ) (T : Tri) : Tri := ⟨a m * T.A, b m * T.B, a m * T.C + c m * T.B⟩

/-- `X.comp T`: first `T`, then `X`. -/
def Tri.comp (X T : Tri) : Tri := ⟨X.A * T.A, X.B * T.B, X.A * T.C + X.C * T.B⟩

def foldFrom (W : List ℕ) (T : Tri) : Tri := W.foldl (fun T m => T.step m) T

def fold (W : List ℕ) : Tri := foldFrom W ⟨1, 1, 0⟩

/-- One elementary expanding return. -/
def elem (m x : ℕ) : Option ℕ :=
  if b m ∣ a m * x + c m then some ((a m * x + c m) / b m) else none

/-- Apply the heights of a block in order. -/
def run : List ℕ → ℕ → Option ℕ
  | [], x => some x
  | m :: W, x => (elem m x).bind (run W)

theorem coprime_step {m : ℕ} {T : Tri} (h : Nat.Coprime T.B 3) : Nat.Coprime (T.step m).B 3 :=
  Nat.coprime_mul_iff_left.mpr ⟨Nat.Coprime.pow_left _ (by norm_num), h⟩

theorem mono (x : ℕ) : ∀ (W : List ℕ) (T : Tri), Nat.Coprime T.B 3 →
    (foldFrom W T).B ∣ (foldFrom W T).A * x + (foldFrom W T).C → T.B ∣ T.A * x + T.C
  | [], _, _, h => h
  | m :: W, T, hT, h => by
    have h1 : b m * T.B ∣ a m * T.A * x + (a m * T.C + c m * T.B) :=
      mono x W (T.step m) (coprime_step hT) h
    have h2 : T.B ∣ a m * (T.A * x + T.C) + c m * T.B := by
      rw [show a m * (T.A * x + T.C) + c m * T.B = a m * T.A * x + (a m * T.C + c m * T.B) by ring]
      exact (dvd_mul_left _ _).trans h1
    exact (Nat.Coprime.dvd_mul_left (Nat.Coprime.pow_right _ hT)).mp
      ((Nat.dvd_add_left (dvd_mul_left _ _)).mp h2)

theorem gen (x : ℕ) : ∀ (W : List ℕ) (T : Tri) (y : ℕ), Nat.Coprime T.B 3 →
    T.B * y = T.A * x + T.C →
    (run W y ≠ none ↔ (foldFrom W T).B ∣ (foldFrom W T).A * x + (foldFrom W T).C)
  | [], T, y, _, hy => ⟨fun _ => Dvd.intro y hy, fun _ => Option.some_ne_none y⟩
  | m :: W, T, y, hT, hy => by
    have pos : 0 < T.B := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hT; norm_num at hT
    have key : a m * T.A * x + (a m * T.C + c m * T.B) = T.B * (a m * y + c m) := by
      calc _ = a m * (T.A * x + T.C) + c m * T.B := by ring
        _ = _ := by rw [← hy]; ring
    change (elem m y).bind (run W) ≠ none ↔ _
    unfold elem
    split_ifs with h
    · change run W ((a m * y + c m) / b m) ≠ none ↔ _
      apply gen x W (T.step m) _ (coprime_step hT)
      obtain ⟨q, hq⟩ := h
      rw [hq, Nat.mul_div_cancel_left _ (by unfold b; positivity)]
      change b m * T.B * q = a m * T.A * x + (a m * T.C + c m * T.B)
      rw [key, hq]; ring
    · refine ⟨fun h' => absurd rfl h', fun hd => absurd ?_ h⟩
      have hm : b m * T.B ∣ a m * T.A * x + (a m * T.C + c m * T.B) :=
        mono x W (T.step m) (coprime_step hT) hd
      rw [key, Nat.mul_comm (b m)] at hm
      exact Nat.dvd_of_mul_dvd_mul_left pos hm

/-- **Integrality**: a block applies exactly when `B ∣ A x + C`. -/
theorem applies (W : List ℕ) (x : ℕ) :
    run W x ≠ none ↔ (fold W).B ∣ (fold W).A * x + (fold W).C :=
  gen x W ⟨1, 1, 0⟩ x (by norm_num) (by simp)

theorem foldFrom_comp : ∀ (W : List ℕ) (T : Tri), foldFrom W T = (fold W).comp T
  | [], T => by cases T; simp [foldFrom, fold, Tri.comp]
  | m :: W, T => by
    change foldFrom W (T.step m) = (foldFrom W (Tri.step m ⟨1, 1, 0⟩)).comp T
    rw [foldFrom_comp W, foldFrom_comp W (Tri.step m _)]
    generalize fold W = X
    cases X; cases T
    simp only [Tri.comp, Tri.step, Tri.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩

/-- `k` consecutive copies of a block. -/
def copies (W : List ℕ) (k : ℕ) : List ℕ := (List.replicate k W).flatten

theorem fold_copies_succ (W : List ℕ) (k : ℕ) :
    fold (copies W (k + 1)) = (fold (copies W k)).comp (fold W) := by
  simp only [copies, List.replicate_succ, List.flatten_cons, fold, foldFrom, List.foldl_append]
  exact foldFrom_comp _ _

/-- Powers of the folded triple (`hd = A - B`). -/
theorem fold_copies (W : List ℕ) {B D : ℕ} (hd : (fold W).A = B + D) (hB : (fold W).B = B)
    (k : ℕ) : (fold (copies W k)).A = (B + D) ^ k ∧ (fold (copies W k)).B = B ^ k ∧
      (fold (copies W k)).C * D + (fold W).C * B ^ k = (fold W).C * (B + D) ^ k := by
  induction k with
  | zero => simp [copies, fold, foldFrom]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [fold_copies_succ]
    simp only [Tri.comp, h1, h2, hd, hB, pow_succ]
    refine ⟨trivial, trivial, ?_⟩
    calc ((B + D) ^ k * (fold W).C + (fold (copies W k)).C * B) * D + (fold W).C * (B ^ k * B)
        = (B + D) ^ k * (fold W).C * D +
          B * ((fold (copies W k)).C * D + (fold W).C * B ^ k) := by ring
      _ = _ := by rw [h3]; ring

theorem fold_pow : ∀ (W : List ℕ) (T : Tri),
    (foldFrom W T).A = 3 ^ (W.map (· + 2)).sum * T.A ∧
      (foldFrom W T).B = 2 ^ (W.map (· + 6)).sum * T.B
  | [], T => by simp [foldFrom]
  | m :: W, T => by
    obtain ⟨h1, h2⟩ := fold_pow W (T.step m)
    change (foldFrom W (T.step m)).A = _ ∧ (foldFrom W (T.step m)).B = _
    rw [h1, h2]
    simp only [List.map_cons, List.sum_cons, Tri.step, a, b, pow_add]
    constructor <;> ring

theorem height_le {m : ℕ} (h : 5 ≤ m) : b m ≤ a m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  have := Nat.pow_le_pow_left (show 2 ≤ 3 by norm_num) n
  unfold a b
  rw [show 5 + n + 6 = n + 11 by ring, show 5 + n + 2 = n + 7 by ring, pow_add, pow_add]
  exact Nat.mul_le_mul this (by norm_num)

theorem sum_le : ∀ (W : List ℕ), (∀ m ∈ W, 5 ≤ m) →
    2 ^ (W.map (· + 6)).sum ≤ 3 ^ (W.map (· + 2)).sum
  | [], _ => by simp
  | m :: W, h => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, pow_add 2 (m + 6), pow_add 3 (m + 2)]
    exact Nat.mul_le_mul (height_le (h m (by simp))) (sum_le W fun k hk => h k (by simp [hk]))

theorem C_pos : ∀ (W : List ℕ) (T : Tri), 0 < T.C → 0 < (foldFrom W T).C
  | [], _, h => h
  | m :: W, T, h => C_pos W (T.step m) (by
      change 0 < a m * T.C + c m * T.B
      have : 0 < a m := by unfold a; positivity
      positivity)

theorem fold_C_pos {W : List ℕ} (hW : W ≠ []) (h5 : ∀ m ∈ W, 5 ≤ m) : 0 < (fold W).C := by
  obtain ⟨m, V, rfl⟩ := List.exists_cons_of_ne_nil hW
  apply C_pos V
  change 0 < a m * 0 + c m * 1
  have hle := height_le (h5 m (by simp))
  have := Nat.div_le_self (b m) 4
  have : 0 < a m := by unfold a; positivity
  unfold c; omega

/-- **Repetition criterion**: `k` copies apply iff `B^k ∣ (A - B) x + C`. -/
theorem copies_applies {W : List ℕ} (hW : W ≠ []) (h5 : ∀ m ∈ W, 5 ≤ m) (k x : ℕ) :
    run (copies W k) x ≠ none ↔
      (fold W).B ^ k ∣ ((fold W).A - (fold W).B) * x + (fold W).C := by
  obtain ⟨hA, hB⟩ := fold_pow W ⟨1, 1, 0⟩
  simp only [mul_one] at hA hB
  change (fold W).A = _ at hA
  change (fold W).B = _ at hB
  set e := (W.map (· + 6)).sum
  set f := (W.map (· + 2)).sum
  have hle : (fold W).B ≤ (fold W).A := by rw [hA, hB]; exact sum_le W h5
  obtain ⟨D, hD⟩ := Nat.exists_eq_add_of_le hle
  have hsub : (fold W).A - (fold W).B = D := by omega
  obtain ⟨h1, h2, h3⟩ := fold_copies W hD rfl k
  rw [applies, h1, h2, hsub]
  set B := (fold W).B
  set C := (fold W).C
  set Ck := (fold (copies W k)).C
  have he : 0 < e := by
    obtain ⟨m, V, hmV⟩ := List.exists_cons_of_ne_nil hW
    simp only [e, hmV, List.map_cons, List.sum_cons]; omega
  have hDodd : Odd D := by
    have hAodd : Odd (B + D) := by rw [← hD, hA]; exact Odd.pow (by decide)
    have hBeven : Even B := by
      rw [hB]; exact (Nat.even_pow' he.ne').mpr (by decide)
    rcases Nat.even_or_odd D with hDe | hDo
    · exact absurd hAodd (Nat.not_odd_iff_even.mpr (hBeven.add hDe))
    · exact hDo
  have copD : Nat.Coprime (B ^ k) D := by
    rw [hB, ← pow_mul]; exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hDodd)
  have copA : Nat.Coprime (B ^ k) ((B + D) ^ k) := by
    rw [← hD, hA, hB]; exact Nat.Coprime.pow _ _ (Nat.Coprime.pow _ _ (by norm_num))
  have ident : D * ((B + D) ^ k * x + Ck) + C * B ^ k = (B + D) ^ k * (D * x + C) := by
    calc _ = D * (B + D) ^ k * x + (Ck * D + C * B ^ k) := by ring
      _ = _ := by rw [h3]; ring
  rw [← copD.dvd_mul_left, ← Nat.dvd_add_left (dvd_mul_left (B ^ k) C), ident,
    copA.dvd_mul_left]

/-- **No eventually periodic run**: after any prefix `V`, some finite number of
copies of a nonempty block of heights `≥ 5` fails to apply. -/
theorem no_periodic (V : List ℕ) {W : List ℕ} (hW : W ≠ []) (h5 : ∀ m ∈ W, 5 ≤ m) (x : ℕ) :
    ∃ k, run (V ++ copies W k) x = none := by
  have run_append : ∀ (V U : List ℕ) (x : ℕ), run (V ++ U) x = (run V x).bind (run U) := by
    intro V U
    induction V with
    | nil => intro x; rfl
    | cons m V ih =>
      intro x
      change (elem m x).bind (run (V ++ U)) = ((elem m x).bind (run V)).bind (run U)
      cases elem m x <;> simp [ih]
  cases hV : run V x with
  | none => exact ⟨0, by rw [run_append, hV]; rfl⟩
  | some y =>
    set Y := ((fold W).A - (fold W).B) * y + (fold W).C
    refine ⟨Y, ?_⟩
    rw [run_append, hV]
    change run (copies W Y) y = none
    by_contra hne
    have hd := (copies_applies hW h5 Y y).mp hne
    have hYpos : 0 < Y := by have := fold_C_pos hW h5; omega
    have hB2 : 2 ≤ (fold W).B := by
      obtain ⟨_, hB⟩ := fold_pow W ⟨1, 1, 0⟩
      change (fold W).B = _ at hB
      rw [hB, mul_one]
      obtain ⟨m, V', hmV⟩ := List.exists_cons_of_ne_nil hW
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by simp [hmV]; omega)
    have h1 := Nat.le_of_dvd hYpos hd
    have h2 : 2 ^ Y ≤ (fold W).B ^ Y := Nat.pow_le_pow_left hB2 Y
    have h3 : Y < 2 ^ Y := Nat.lt_two_pow_self
    omega

end CollatzConjecture.ExpandingBlockRepetition
