import Collatz.Community.Ledger.Row314CommonRank

/-!
# The delta72 chart interface

Spec: findings note n-76f97d6257. The chart buyers `B v` and `O v` are literal
row-314 parents, `2 O = 9 B + 2`, and both upper arms reach the same affine
point `Y v` for every `v`: `T^[27] (9 B v - 1) = Y v` and
`T^[26] (9 O v - 1) = Y v`.

The receiver inequality `T^[n] (Y v) ≤ B v` gives only a one-arm descent
`Meets (9 B v - 1) r` with `r ≤ B v`. It is not a disjunct of
`Row314CommonRank.Paid`. `Paid` follows once a crossed witness `c` is supplied
(third disjunct). Neither row-314 callback is discharged here.
-/

namespace CollatzConjecture.Delta72Interface

open Row314CommonRank (parent Paid)
open Row314SmallerTransfers (Meets)

/-- Affine iterate data: `aff k a = (A, M)` with
`T^[k] (a + 2^k w) = A + M w` for every `w` (see `iter_aff`). -/
def aff : ℕ → ℕ → ℕ × ℕ
  | 0, a => (a, 1)
  | k+1, a =>
    if a % 2 = 0 then aff k (a/2)
    else ((aff k ((3*a+1)/2)).1, 3*(aff k ((3*a+1)/2)).2)

theorem step_aff (k a w : ℕ) :
    shortcutStep (a + 2^(k+1)*w) =
      if a % 2 = 0 then a/2 + 2^k*w else (3*a+1)/2 + 2^k*(3*w) := by
  have e1 : 2^(k+1)*w = 2*(2^k*w) := by ring
  have e2 : 2^k*(3*w) = 3*(2^k*w) := by ring
  rw [e1, e2]
  generalize 2^k*w = s
  unfold shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem iter_aff (k : ℕ) : ∀ a w : ℕ,
    shortcutStep^[k] (a + 2^k*w) = (aff k a).1 + (aff k a).2 * w := by
  induction k with
  | zero => intro a w; simp [aff]
  | succ k ih =>
    intro a w
    rw [Function.iterate_succ_apply, step_aff]
    by_cases ha : a % 2 = 0
    · rw [if_pos ha, ih]; simp [aff, ha]
    · rw [if_neg ha, ih]; simp [aff, ha]; ring

/-- The chart buyer. -/
def B (v : ℕ) : ℕ := 31006714834 + 32614907904*v
/-- The sister owner. -/
def O (v : ℕ) : ℕ := 139530216754 + 146767085568*v
/-- The common upper-arm point. -/
def Y (v : ℕ) : ℕ := 2416530168341 + 3^26*v
/-- Row-314 indices of the two buyers. -/
def hB (v : ℕ) : ℕ := 107662204 + 113246208*v
def hO (v : ℕ) : ℕ := 484479919 + 509607936*v

theorem B_parent (v : ℕ) : B v = parent (hB v) := by
  unfold B parent hB; omega

theorem O_parent (v : ℕ) : O v = parent (hO v) := by
  unfold O parent hO; omega

theorem two_O (v : ℕ) : 2*O v = 9*B v + 2 := by
  unfold O B; omega

theorem B_mod (v : ℕ) : B v % 288 = 82 := by
  rw [B_parent]; unfold parent; omega

theorem O_mod (v : ℕ) : O v % 288 = 82 := by
  rw [O_parent]; unfold parent; omega

theorem aff_B : aff 27 279060433505 = (2416530168341, 3^19) := by decide

theorem aff_O : aff 26 1255771950785 = (2416530168341, 3^17) := by decide

/-- `T^[27] (9 B v - 1) = Y v` for every `v`. -/
theorem upper_B (v : ℕ) : shortcutStep^[27] (9*B v - 1) = Y v := by
  have e : 9*B v - 1 = 279060433505 + 2^27*(3^7*v) := by
    unfold B; norm_num; omega
  rw [e, iter_aff, aff_B]; unfold Y; ring

/-- `T^[26] (9 O v - 1) = Y v` for every `v`. -/
theorem upper_O (v : ℕ) : shortcutStep^[26] (9*O v - 1) = Y v := by
  have e : 9*O v - 1 = 1255771950785 + 2^26*(3^9*v) := by
    unfold O; norm_num; omega
  rw [e, iter_aff, aff_O]; unfold Y; ring

/-- The two upper arms meet: `Meets (9 B v - 1) (9 O v - 1)`. -/
theorem upper_meets (v : ℕ) : Meets (9*B v - 1) (9*O v - 1) :=
  ⟨27, 26, by rw [upper_B, upper_O]⟩

/-- Receiver inequality gives only a one-arm descent of the upper arm. -/
theorem receiver_B {v n : ℕ} (h : shortcutStep^[n] (Y v) ≤ B v) :
    ∃ r, r ≤ B v ∧ Meets (9*B v - 1) r :=
  ⟨_, h, n+27, 0, by rw [Function.iterate_add_apply, upper_B]; rfl⟩

theorem receiver_O {v n : ℕ} (h : shortcutStep^[n] (Y v) ≤ O v) :
    ∃ r, r ≤ O v ∧ Meets (9*O v - 1) r :=
  ⟨_, h, n+26, 0, by rw [Function.iterate_add_apply, upper_O]; rfl⟩

/-- Crossed conversion: a crossed witness gives `Paid` at `hB v` (third disjunct). -/
theorem paid_B_of_crossed {W : ℕ → ℕ} {v c : ℕ} (c0 : 0 < c) (c9 : c % 9 = 1)
    (cw : W c < W (B v)) (m1 : Meets (B v) c) (m2 : Meets (9*B v - 1) (9*c - 1)) :
    Paid W (hB v) := by
  rw [B_parent] at cw m1 m2
  exact Or.inr (Or.inr (Or.inl ⟨c, c0, c9, cw, m1, m2⟩))

theorem paid_O_of_crossed {W : ℕ → ℕ} {v c : ℕ} (c0 : 0 < c) (c9 : c % 9 = 1)
    (cw : W c < W (O v)) (m1 : Meets (O v) c) (m2 : Meets (9*O v - 1) (9*c - 1)) :
    Paid W (hO v) := by
  rw [O_parent] at cw m1 m2
  exact Or.inr (Or.inr (Or.inl ⟨c, c0, c9, cw, m1, m2⟩))

end CollatzConjecture.Delta72Interface
