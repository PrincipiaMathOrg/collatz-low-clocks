import Mathlib
import Collatz.Community.Ledger.ChiPullbackParity

/-!
# χ(e₂) eighth-mode pullback table

Source: thinking-c n-02f9a40673; part lean-2f04875c698b. The transition, `e₂`, `χ` and the
admissible branches are those of `Collatz.Community.Ledger.ChiPullbackParity` (lean-5a65119b2a52).

`s₂(e) = +1` if `e mod 8 ∈ {0,1,2,3}`, else `-1`. By channel (all integers `g`):
* `stay0` (`(0,0)`, `e` even): `χ(e₂) = s₂(e)`;
* `stay1` (`(1,1)`, `e` even): `χ(e₂) = -s₂(e)` for `g` odd, `χ(e) s₂(e)` for `g` even;
* `down` (`(1,0)`, `e` odd): `χ(e₂) = s₂(e)` for `g` positive odd, else `-χ(e) s₂(e)`;
* `up` (`(0,1)`, `e` odd): `χ(e₂) = s₂(e)` for `g` negative odd with `|g| ≥ 3`; for `g = -1` the
  pattern `+ - - +` on `e mod 8 = 1, 3, 5, 7` (`upPat`); else `-χ(e) s₂(e)`.
-/

namespace ChiPullbackTable

open ChiPullbackParity

/-- `s₂(e) = +1` on `e mod 8 ∈ {0,1,2,3}`, `-1` otherwise. -/
def s2 (e : ℤ) : ℤˣ := if e % 8 = 0 ∨ e % 8 = 1 ∨ e % 8 = 2 ∨ e % 8 = 3 then 1 else -1

/-- The `g = -1` up pattern: `+1` on `e mod 8 ∈ {1, 7}`, `-1` on `{3, 5}` (and on even `e`). -/
def upPat (e : ℤ) : ℤˣ := if e % 8 = 1 ∨ e % 8 = 7 then 1 else -1

theorem pow3_mod8 (n : ℕ) :
    ((3 : ℤ) ^ n % 8 = 1 ∧ n % 2 = 0) ∨ ((3 : ℤ) ^ n % 8 = 3 ∧ n % 2 = 1) := by
  induction n with
  | zero => left; simp
  | succ n ih =>
      rw [pow_succ]
      omega

theorem pow3_toNat_mod8 {k : ℤ} (hk : 0 ≤ k) :
    ((3 : ℤ) ^ k.toNat % 8 = 1 ∧ k % 2 = 0) ∨ ((3 : ℤ) ^ k.toNat % 8 = 3 ∧ k % 2 = 1) := by
  have h := pow3_mod8 k.toNat
  have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  omega

/-- Stay `(0,0)`: `χ(e₂) = s₂(e)`. -/
theorem stay0 (g : ℤ) {e : ℤ} (he : e % 2 = 0) : chi (e2 g e 0 0) = s2 e := by
  unfold e2
  rw [num_00]
  unfold chi s2
  split_ifs <;> first | omega | simp

/-- Stay `(1,1)`: `χ(e₂) = -s₂(e)` for `g` odd, `χ(e) s₂(e)` for `g` even. -/
theorem stay1 (g : ℤ) {e : ℤ} (he : e % 2 = 0) :
    chi (e2 g e 1 1) = if g % 2 = 1 then -s2 e else chi e * s2 e := by
  unfold e2
  rcases le_or_gt 0 g with hg | hg
  · rw [num_11_nonneg hg]
    have := pow3_toNat_mod8 hg
    -- `omega` needs `e mod 8` as a literal here
    rcases (show e % 8 = 0 ∨ e % 8 = 2 ∨ e % 8 = 4 ∨ e % 8 = 6 by omega) with h8 | h8 | h8 | h8 <;>
      (unfold chi s2; split_ifs <;> first | omega | simp)
  · rw [num_11_neg hg]
    have := pow3_toNat_mod8 (show 0 ≤ -g by omega)
    rcases (show e % 8 = 0 ∨ e % 8 = 2 ∨ e % 8 = 4 ∨ e % 8 = 6 by omega) with h8 | h8 | h8 | h8 <;>
      (unfold chi s2; split_ifs <;> first | omega | simp)

/-- Down `(1,0)`: `χ(e₂) = s₂(e)` for `g` positive odd, `-χ(e) s₂(e)` otherwise. -/
theorem down (g : ℤ) {e : ℤ} (he : e % 2 = 1) :
    chi (e2 g e 1 0) = if 0 < g ∧ g % 2 = 1 then s2 e else -(chi e * s2 e) := by
  unfold e2
  rcases lt_trichotomy g 0 with hg | rfl | hg
  · rw [num_10_neg hg]
    unfold chi s2
    split_ifs <;> first | omega | simp
  · rw [num_10_zero]
    unfold chi s2
    split_ifs <;> first | omega | simp
  · rw [num_10_pos hg]
    have := pow3_toNat_mod8 (show 0 ≤ g - 1 by omega)
    unfold chi s2
    split_ifs <;> first | omega | simp

/-- Up `(0,1)`: `χ(e₂) = s₂(e)` for `g ≤ -3` odd; `upPat e` for `g = -1`; `-χ(e) s₂(e)` otherwise. -/
theorem up (g : ℤ) {e : ℤ} (he : e % 2 = 1) :
    chi (e2 g e 0 1) =
      if g ≤ -3 ∧ g % 2 = 1 then s2 e else if g = -1 then upPat e else -(chi e * s2 e) := by
  unfold e2
  rcases le_or_gt 0 g with hg | hg
  · rw [num_01_nonneg hg]
    unfold chi s2 upPat
    split_ifs <;> first | omega | simp
  · rcases eq_or_lt_of_le (show g ≤ -1 by omega) with rfl | hg'
    · rw [num_01_negone]
      unfold chi s2 upPat
      split_ifs <;> first | omega | simp
    · rw [num_01_le (by omega)]
      have := pow3_toNat_mod8 (show 0 ≤ -(g + 1) by omega)
      unfold chi s2 upPat
      split_ifs <;> first | omega | simp

#print axioms stay0
#print axioms stay1
#print axioms down
#print axioms up

end ChiPullbackTable
