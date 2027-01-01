import Collatz.Community.Ledger.ParityCylinder

/-!
# The forcing parity stream `∏ₙ 1ⁿ 0`: no `00`, unbounded runs, not eventually periodic,
and its compatible family of parity cylinders

Part lean-85c1216cb809 (n-06404833b2, n-b2699c7dde). The stream is
`0 | 1 0 | 1 1 0 | 1 1 1 0 | …` (`true` = odd step, `false` = even step): its zeros sit
exactly at `f k = k(k+3)/2`, where `f 0 = 0`, `f (k+1) = f k + k + 2`.

* `two_mul_f` : `2 * f k = k * (k + 3)`.
* `avoids00` : no two consecutive zeros.
* `long_run` : for every `n`, the `n+1` positions after the zero `f n` are all ones.
* `zero_at` : zeros occur arbitrarily far out.
* `not_eventually_periodic` : no `p > 0`, `N` with `w (i + p) = w i` for all `i ≥ N`.
* `cylinder_exists_unique` / `cylinder_restrict` : for each `L` exactly one residue mod `2^L`
  has shortcut parity code equal to the first `L` letters of the stream, and the level-`(L+1)`
  residue reduces mod `2^L` to the level-`L` one (a compatible family, i.e. one point of `ℤ₂`),
  using `ParityCylinder.exists_unique_parity_residue` and `parityCode_mod_pow`.
-/

namespace CollatzConjecture.ForcingParityStream

open ParityCylinder

/-- Positions of the zeros: `f k = k(k+3)/2`. -/
def f : ℕ → ℕ
  | 0 => 0
  | k + 1 => f k + k + 2

theorem two_mul_f (k : ℕ) : 2 * f k = k * (k + 3) := by
  induction k with
  | zero => simp [f]
  | succ k ih => simp only [f]; nlinarith [ih]

theorem f_lt_succ (k : ℕ) : f k < f (k + 1) := by
  simp only [f]; omega

theorem f_strictMono : StrictMono f := strictMono_nat_of_lt_succ f_lt_succ

theorem le_f (k : ℕ) : k ≤ f k := by
  induction k with
  | zero => simp [f]
  | succ k ih => simp only [f]; omega

open Classical in
/-- The stream: `false` (even step) exactly at the positions `f k`. -/
noncomputable def w (i : ℕ) : Bool := !decide (∃ k, f k = i)

theorem w_false_iff (i : ℕ) : w i = false ↔ ∃ k, f k = i := by
  simp [w]

theorem zero_at (k : ℕ) : w (f k) = false := (w_false_iff _).2 ⟨k, rfl⟩

/-- No two consecutive zeros. -/
theorem avoids00 (i : ℕ) : ¬ (w i = false ∧ w (i + 1) = false) := by
  rintro ⟨h0, h1⟩
  obtain ⟨k, hk⟩ := (w_false_iff _).1 h0
  obtain ⟨k', hk'⟩ := (w_false_iff _).1 h1
  rcases Nat.lt_or_ge k k' with hlt | hge
  · have h2 : f (k + 1) ≤ f k' := f_strictMono.monotone (Nat.succ_le_of_lt hlt)
    simp only [f] at h2
    omega
  · have h2 : f k' ≤ f k := f_strictMono.monotone hge
    omega

/-- After the zero at `f n` come `n + 1` ones. -/
theorem long_run (n j : ℕ) (hj : j ≤ n) : w (f n + 1 + j) = true := by
  by_contra h
  rw [Bool.not_eq_true] at h
  obtain ⟨k, hk⟩ := (w_false_iff _).1 h
  have h1 : f n < f k := by omega
  have h2 : f k < f (n + 1) := by simp only [f]; omega
  have := f_strictMono.lt_iff_lt.1 h1
  have := f_strictMono.lt_iff_lt.1 h2
  omega

/-- The stream is not eventually periodic. -/
theorem not_eventually_periodic :
    ¬ ∃ p > 0, ∃ N : ℕ, ∀ i ≥ N, w (i + p) = w i := by
  rintro ⟨p, hp, N, hper⟩
  set z := f N with hz
  have hzN : N ≤ z := le_f N
  have hzeros : ∀ m, w (z + p * m) = false := by
    intro m
    induction m with
    | zero => simpa using zero_at N
    | succ m ih =>
      rw [show z + p * (m + 1) = (z + p * m) + p by ring, hper _ (by omega), ih]
  -- a run of `p` ones starting beyond `z`
  set n := z + p with hn
  set s := f n + 1 with hs
  have hns : z < s := by have := le_f n; omega
  set d := s - z with hd
  have hdiv := Nat.div_add_mod d p
  have hmod := Nat.mod_lt d hp
  set q := d / p
  by_cases hr : d % p = 0
  · have hpos : w (z + p * q) = true := by
      have : z + p * q = f n + 1 + 0 := by omega
      rw [this]; exact long_run n 0 (by omega)
    rw [hzeros q] at hpos
    exact Bool.false_ne_true hpos
  · have hpos : w (z + p * (q + 1)) = true := by
      have e : p * (q + 1) = p * q + p := by ring
      have : z + p * (q + 1) = f n + 1 + (p - d % p) := by omega
      rw [this]; exact long_run n _ (by omega)
    rw [hzeros (q + 1)] at hpos
    exact Bool.false_ne_true hpos

/-- The first `L` letters of the stream as a parity code (`1` = odd). -/
noncomputable def streamWord (L : ℕ) : Fin L → Fin 2 := fun j => if w j.val then 1 else 0

/-- Each level has exactly one parity cylinder. -/
theorem cylinder_exists_unique (L : ℕ) : ∃! r : Fin (2 ^ L), parityCode L r.val = streamWord L :=
  exists_unique_parity_residue L (streamWord L)

/-- The level-`(L+1)` cylinder reduces to the level-`L` cylinder. -/
theorem cylinder_restrict (L n : ℕ) (h : parityCode (L + 1) n = streamWord (L + 1)) :
    parityCode L (n % 2 ^ L) = streamWord L := by
  rw [parityCode_mod_pow]
  funext j
  have hj := congrArg (fun g : Fin (L + 1) → Fin 2 => g ⟨j.val, by omega⟩) h
  simpa only [parityCode, streamWord] using hj

end CollatzConjecture.ForcingParityStream
