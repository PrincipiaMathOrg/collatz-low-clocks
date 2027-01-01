import Collatz.Community.Ledger.FewEvenBlockRecursion

/-!
# The two-word class {110, 101} as the chain z ↦ ⌈9z/8⌉ on {0, 7} mod 8 (valueset §2.2)

`T = Td 1` (`x ↦ x/2` for even `x`, `(3x+1)/2` for odd `x`) on `ℤ`; words are `List Bool`
(`true` = odd step). For odd `x` put `z = (x + 5)/2` (so `x = 2z − 5`) and
`g z = ⌈9z/8⌉` (`g z := −((−9z)/8)`, `g_eq_ceil`).

* One cell (`cell_110_iff`, `cell_101_iff`, `cell_iff_mod4`, `step_iff`, `step_val`):
  for odd `x`, the first three letters are `110` ⇔ `z ≡ 0 (mod 4)`, `101` ⇔ `z ≡ 3 (mod 4)`;
  the cell is in `{110, 101}` **and** `T³x` is odd ⇔ `z ≡ 0` or `7 (mod 8)`; then
  `(T³x + 5)/2 = g z`. (`z ≡ 0 (mod 8)` ↔ `110`, `z ≡ 7 (mod 8)` ↔ `101`.)
* Iterated (`chain_iff`, `chain_val`): with `Conf z n` (`z, g z, …, g^{n−1} z` all `≡ 0, 7`
  mod 8) and `Cls x n` (cells `0, …, n−1` of `x` in `{110, 101}`), for odd `x`:
  `Conf z n ↔ Cls x n ∧ T^{3n}x odd`, and then `(T^{3n}x + 5)/2 = g^n z`.
  Corollaries `cls_of_conf` (`Conf n → Cls n`), `conf_of_cls` (`Cls (n+1) → Conf n`),
  `exact_count` (`Conf` exactly `n` ⇒ `Cls n ∧ ¬ Cls (n+2)`: the number of class cells is
  the number of confined chain steps or one more). `pw_cells`: `pw 1 x (3n)` is the
  concatenation of the `n` cells.
* Symmetry (`g_symm_iff`, `conf_symm`, `L_symm`): `g(−1−z) = −1 − g z ↔ z ≡ 0, 7 (mod 8)`
  (it FAILS off these residues, e.g. `z = 1`); `Conf (−1−z) n ↔ Conf z n`, with
  `g^n(−1−z) = −1 − g^n z` on confined orbits; hence `L(−1−z) = L z` for
  `L z = sup {n | Conf z n} ∈ ℕ∞`.
* Fixed points (`g_zero`, `g_neg_one`, `g_fix_iff`, `conf_fix_iff`): `g 0 = 0`, `g (−1) = −1`,
  `0 ≡ 0`, `−1 ≡ 7 (mod 8)`; `g z = z ↔ −7 ≤ z ≤ 0`, and the confined fixed points are
  exactly `0, −1` (i.e. `x = −5, −7`); `L 0 = L (−1) = ⊤`; `g z > z` for `z ≥ 1`.
-/

namespace CollatzConjecture.Ledger.TwoLetterNineEighths

open CollatzConjecture.Ledger.OffCoherentDecay (Td pw)
open CollatzConjecture.Ledger.FewEvenBlockRecursion (pw_add)

/-- `g z = ⌈9z/8⌉`. -/
def g (z : ℤ) : ℤ := -((-9 * z) / 8)

lemma g_eq_ceil (z : ℤ) : g z = ⌈(9 * z : ℚ) / 8⌉ := by
  have h1 : 9 * z ≤ 8 * g z := by unfold g; omega
  have h2 : 8 * (g z - 1) < 9 * z := by unfold g; omega
  have h1' : (9 * z : ℚ) ≤ 8 * g z := by exact_mod_cast h1
  have h2' : (8 * (g z - 1) : ℚ) < 9 * z := by exact_mod_cast h2
  symm
  rw [Int.ceil_eq_iff]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- A cell in the class `{110, 101}`. -/
def InCls (w : List Bool) : Prop := w = [true, true, false] ∨ w = [true, false, true]

/-- `z` lies in `{0, 7} mod 8`. -/
def P (z : ℤ) : Prop := z % 8 = 0 ∨ z % 8 = 7

lemma Td_spec (x : ℤ) : (x % 2 = 0 ∧ 2 * Td 1 x = x) ∨ (x % 2 = 1 ∧ 2 * Td 1 x = 3 * x + 1) := by
  unfold Td; split_ifs with h <;> omega

lemma pw_three (x : ℤ) :
    pw 1 x 3 = [decide (x % 2 = 1), decide (Td 1 x % 2 = 1), decide (Td 1 (Td 1 x) % 2 = 1)] :=
  rfl

lemma iter_three (x : ℤ) : (Td 1)^[3] x = Td 1 (Td 1 (Td 1 x)) := rfl

theorem cell_110_iff (x : ℤ) (hx : x % 2 = 1) :
    pw 1 x 3 = [true, true, false] ↔ (x + 5) / 2 % 4 = 0 := by
  rw [pw_three]
  rcases Td_spec x with ⟨h0, h0'⟩ | ⟨h0, h0'⟩ <;>
  rcases Td_spec (Td 1 x) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  simp only [List.cons.injEq, decide_eq_true_eq, decide_eq_false_iff_not, and_true] <;> omega

theorem cell_101_iff (x : ℤ) (hx : x % 2 = 1) :
    pw 1 x 3 = [true, false, true] ↔ (x + 5) / 2 % 4 = 3 := by
  rw [pw_three]
  rcases Td_spec x with ⟨h0, h0'⟩ | ⟨h0, h0'⟩ <;>
  rcases Td_spec (Td 1 x) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  simp only [List.cons.injEq, decide_eq_true_eq, decide_eq_false_iff_not, and_true] <;> omega

theorem cell_iff_mod4 (x : ℤ) (hx : x % 2 = 1) :
    InCls (pw 1 x 3) ↔ (x + 5) / 2 % 4 = 0 ∨ (x + 5) / 2 % 4 = 3 := by
  unfold InCls; rw [cell_110_iff x hx, cell_101_iff x hx]

lemma odd_of_inCls {x : ℤ} (h : InCls (pw 1 x 3)) : x % 2 = 1 := by
  rw [pw_three] at h
  rcases h with h | h <;> simp only [List.cons.injEq, decide_eq_true_eq] at h <;> exact h.1

/-- One cell: `{110, 101}` followed by an odd point ⇔ `z ≡ 0, 7 (mod 8)`. -/
theorem step_iff (x : ℤ) (hx : x % 2 = 1) :
    (InCls (pw 1 x 3) ∧ (Td 1)^[3] x % 2 = 1) ↔ P ((x + 5) / 2) := by
  unfold InCls P
  rw [pw_three, iter_three]
  rcases Td_spec x with ⟨h0, h0'⟩ | ⟨h0, h0'⟩ <;>
  rcases Td_spec (Td 1 x) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases Td_spec (Td 1 (Td 1 x)) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  simp only [List.cons.injEq, decide_eq_true_eq, decide_eq_false_iff_not, and_true] <;> omega

/-- `z ≡ 0 (mod 8)` is the cell `110`, `z ≡ 7 (mod 8)` the cell `101`. -/
theorem step_word (x : ℤ) (hx : x % 2 = 1) :
    ((x + 5) / 2 % 8 = 0 → pw 1 x 3 = [true, true, false]) ∧
    ((x + 5) / 2 % 8 = 7 → pw 1 x 3 = [true, false, true]) := by
  rw [cell_110_iff x hx, cell_101_iff x hx]; omega

/-- On `z ≡ 0, 7 (mod 8)`: `(T³x + 5)/2 = ⌈9z/8⌉`. -/
theorem step_val (x : ℤ) (hx : x % 2 = 1) (h : P ((x + 5) / 2)) :
    ((Td 1)^[3] x + 5) / 2 = g ((x + 5) / 2) := by
  unfold P at h; unfold g
  rw [iter_three]
  rcases Td_spec x with ⟨h0, h0'⟩ | ⟨h0, h0'⟩ <;>
  rcases Td_spec (Td 1 x) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases Td_spec (Td 1 (Td 1 x)) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> omega

/-! ## Iteration -/

/-- `z, g z, …, g^{n−1} z` all lie in `{0, 7} mod 8`. -/
def Conf (z : ℤ) (n : ℕ) : Prop := ∀ j < n, P (g^[j] z)

/-- Cells `0, …, n−1` of `x` (steps `3j, 3j+1, 3j+2`) are in `{110, 101}`. -/
def Cls (x : ℤ) (n : ℕ) : Prop := ∀ j < n, InCls (pw 1 ((Td 1)^[3 * j] x) 3)

lemma conf_succ (z : ℤ) (n : ℕ) : Conf z (n + 1) ↔ P z ∧ Conf (g z) n := by
  constructor
  · intro h
    refine ⟨h 0 (by omega), fun j hj => ?_⟩
    have := h (j + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this
  · rintro ⟨h0, h⟩ j hj
    cases j with
    | zero => simpa using h0
    | succ j => rw [Function.iterate_succ_apply]; exact h j (by omega)

lemma iter_mul_succ (x : ℤ) (j : ℕ) : (Td 1)^[3 * (j + 1)] x = (Td 1)^[3 * j] ((Td 1)^[3] x) := by
  rw [show 3 * (j + 1) = 3 * j + 3 by ring, Function.iterate_add_apply]

lemma cls_succ (x : ℤ) (n : ℕ) : Cls x (n + 1) ↔ InCls (pw 1 x 3) ∧ Cls ((Td 1)^[3] x) n := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
    have := h (j + 1) (by omega)
    rwa [iter_mul_succ] at this
  · rintro ⟨h0, h⟩ j hj
    cases j with
    | zero => simpa using h0
    | succ j => rw [iter_mul_succ]; exact h j (by omega)

lemma odd_of_cls {x : ℤ} {n : ℕ} (h : Cls x n) (ho : (Td 1)^[3 * n] x % 2 = 1) : x % 2 = 1 := by
  cases n with
  | zero => simpa using ho
  | succ n => exact odd_of_inCls (by simpa using h 0 (by omega))

/-- **Iterated Proposition 1.** For odd `x` and `z = (x+5)/2`:
`z, …, g^{n−1} z ∈ {0,7} mod 8` ⇔ the first `n` cells are in `{110,101}` and `T^{3n}x` is odd;
and then `(T^{3n}x + 5)/2 = g^n z`. -/
theorem chain (n : ℕ) : ∀ x : ℤ, x % 2 = 1 →
    (Conf ((x + 5) / 2) n ↔ Cls x n ∧ (Td 1)^[3 * n] x % 2 = 1) ∧
    (Conf ((x + 5) / 2) n → ((Td 1)^[3 * n] x + 5) / 2 = g^[n] ((x + 5) / 2)) := by
  induction n with
  | zero =>
    intro x hx
    refine ⟨⟨fun _ => ⟨fun j hj => absurd hj (by omega), by simpa using hx⟩,
      fun _ j hj => absurd hj (by omega)⟩, fun _ => by simp⟩
  | succ n ih =>
    intro x hx
    rw [conf_succ, cls_succ, iter_mul_succ]
    by_cases hP : P ((x + 5) / 2)
    · obtain ⟨hc, hodd⟩ := (step_iff x hx).2 hP
      have hv := step_val x hx hP
      obtain ⟨ih1, ih2⟩ := ih _ hodd
      rw [hv] at ih1 ih2
      refine ⟨⟨fun h => ⟨⟨hc, (ih1.1 h.2).1⟩, (ih1.1 h.2).2⟩,
        fun h => ⟨hP, ih1.2 ⟨h.1.2, h.2⟩⟩⟩, fun h => ?_⟩
      rw [Function.iterate_succ_apply]; exact ih2 h.2
    · refine ⟨⟨fun h => absurd h.1 hP, fun h => ?_⟩, fun h => absurd h.1 hP⟩
      exact absurd ((step_iff x hx).1 ⟨h.1.1, odd_of_cls h.1.2 h.2⟩) hP

theorem chain_iff (x : ℤ) (hx : x % 2 = 1) (n : ℕ) :
    Conf ((x + 5) / 2) n ↔ Cls x n ∧ (Td 1)^[3 * n] x % 2 = 1 := (chain n x hx).1

theorem chain_val (x : ℤ) (hx : x % 2 = 1) (n : ℕ) (h : Conf ((x + 5) / 2) n) :
    ((Td 1)^[3 * n] x + 5) / 2 = g^[n] ((x + 5) / 2) := (chain n x hx).2 h

theorem cls_of_conf (x : ℤ) (hx : x % 2 = 1) (n : ℕ) (h : Conf ((x + 5) / 2) n) : Cls x n :=
  ((chain_iff x hx n).1 h).1

lemma cls_mono {x : ℤ} {n m : ℕ} (hnm : n ≤ m) (h : Cls x m) : Cls x n :=
  fun j hj => h j (by omega)

/-- `n + 1` class cells give `n` confined chain steps. -/
theorem conf_of_cls (x : ℤ) (hx : x % 2 = 1) (n : ℕ) (h : Cls x (n + 1)) :
    Conf ((x + 5) / 2) n :=
  (chain_iff x hx n).2 ⟨cls_mono (by omega) h, odd_of_inCls (h n (by omega))⟩

/-- If the chain is confined for exactly `n` steps, then `x` has at least `n` and at most
`n + 1` class cells. -/
theorem exact_count (x : ℤ) (hx : x % 2 = 1) (n : ℕ)
    (h : Conf ((x + 5) / 2) n) (h' : ¬ Conf ((x + 5) / 2) (n + 1)) :
    Cls x n ∧ ¬ Cls x (n + 2) :=
  ⟨cls_of_conf x hx n h, fun hc => h' (conf_of_cls x hx (n + 1) hc)⟩

/-- `pw 1 x (3n)` is the concatenation of the `n` cells `pw 1 (T^{3j} x) 3`, `j < n`. -/
theorem pw_cells (x : ℤ) (n : ℕ) :
    pw 1 x (3 * n) = (List.range n).flatMap (fun j => pw 1 ((Td 1)^[3 * j] x) 3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 3 by ring, pw_add, ih, List.range_succ, List.flatMap_append]
    simp

/-! ## Symmetry and fixed points -/

theorem g_symm_iff (z : ℤ) : g (-1 - z) = -1 - g z ↔ P z := by
  unfold g P
  have : z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨ z % 8 = 4 ∨ z % 8 = 5 ∨ z % 8 = 6 ∨
    z % 8 = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> omega

lemma P_symm (z : ℤ) : P (-1 - z) ↔ P z := by unfold P; omega

theorem conf_symm (n : ℕ) : ∀ z : ℤ, (Conf (-1 - z) n ↔ Conf z n) ∧
    (Conf z n → g^[n] (-1 - z) = -1 - g^[n] z) := by
  induction n with
  | zero => intro z; exact ⟨⟨fun _ j hj => absurd hj (by omega), fun _ j hj => absurd hj (by omega)⟩,
      fun _ => rfl⟩
  | succ n ih =>
    intro z
    rw [conf_succ, conf_succ, P_symm]
    by_cases hP : P z
    · have hg := (g_symm_iff z).2 hP
      obtain ⟨ih1, ih2⟩ := ih (g z)
      rw [hg]
      refine ⟨⟨fun h => ⟨h.1, ih1.1 h.2⟩, fun h => ⟨h.1, ih1.2 h.2⟩⟩, fun h => ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hg]; exact ih2 h.2
    · exact ⟨⟨fun h => absurd h.1 hP, fun h => absurd h.1 hP⟩, fun h => absurd h.1 hP⟩

/-- The number of confined steps, in `ℕ∞` (`⊤` if confined forever). -/
noncomputable def L (z : ℤ) : ℕ∞ := sSup ((fun k : ℕ => (k : ℕ∞)) '' {k : ℕ | Conf z k})

theorem L_symm (z : ℤ) : L (-1 - z) = L z := by
  unfold L
  congr 2
  ext k
  exact (conf_symm k z).1

theorem g_zero : g 0 = 0 := by decide
theorem g_neg_one : g (-1) = -1 := by decide
theorem P_zero : P 0 := by unfold P; decide
theorem P_neg_one : P (-1) ∧ (-1 : ℤ) % 8 = 7 := by unfold P; decide

theorem g_fix_iff (z : ℤ) : g z = z ↔ -7 ≤ z ∧ z ≤ 0 := by unfold g; omega

theorem conf_fix_iff (z : ℤ) : (g z = z ∧ P z) ↔ z = 0 ∨ z = -1 := by unfold g P; omega

theorem g_gt (z : ℤ) (hz : 1 ≤ z) : z < g z := by unfold g; omega

lemma conf_of_fix {z : ℤ} (hg : g z = z) (hP : P z) (n : ℕ) : Conf z n := by
  intro j _
  rw [Function.iterate_fixed hg]; exact hP

lemma L_eq_top_of_fix {z : ℤ} (hg : g z = z) (hP : P z) : L z = ⊤ := by
  unfold L
  have : {k : ℕ | Conf z k} = Set.univ := Set.eq_univ_of_forall (conf_of_fix hg hP)
  rw [this, Set.image_univ, sSup_range]
  exact ENat.iSup_natCast

theorem L_zero : L 0 = ⊤ := L_eq_top_of_fix g_zero P_zero
theorem L_neg_one : L (-1) = ⊤ := L_eq_top_of_fix g_neg_one P_neg_one.1

/-- The fixed points correspond to `x = −5` (`z = 0`) and `x = −7` (`z = −1`). -/
theorem fix_x : ((-5 : ℤ) + 5) / 2 = 0 ∧ ((-7 : ℤ) + 5) / 2 = -1 := by decide

end CollatzConjecture.Ledger.TwoLetterNineEighths
