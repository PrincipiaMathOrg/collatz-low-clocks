import Mathlib

/-
Fits projection logarithmic extension (abstract parameter core)
for lean-67b4ffa2c664.

Goal: M = floor(log_3 X), P = 3^M, h = floor((M-4)/10), q = h+1,
Q = 3^q, L = 6h, k' = floor(.37h), Z = choose L k'; circle lemma
for Z shifts; extra D at L + j*q, 1 <= j <= 4; arc count
>= Z/(2Q) in arcs of length 3/Q; transfer
d(N,h) >= d(N,0) + floor(7h/100); 19h/100 version under explicit
Finite24 hypothesis.

Honest scope: note n-bdbd08b9e0 is not reproduced in the goal;
the circle lemma and transfer are explicit hypotheses here.
Only parameter arithmetic and implication shapes are proved.
-/

namespace CollatzConjecture.FitsProjectionLogExtension

/-- Parameters from a given `h`. -/
def q (h : ℕ) : ℕ := h + 1
def Q (h : ℕ) : ℕ := 3 ^ q h
def L (h : ℕ) : ℕ := 6 * h
/-- `k' = floor(.37 h) = floor(37h/100)`. -/
def k' (h : ℕ) : ℕ := 37 * h / 100
def Z (h : ℕ) : ℕ := Nat.choose (L h) (k' h)

theorem Q_pos (h : ℕ) : 0 < Q h := by unfold Q; positivity

theorem k'_le_L (h : ℕ) : k' h ≤ L h := by
  unfold k' L
  exact Nat.div_le_of_le_mul (by omega)

theorem Z_pos (h : ℕ) : 0 < Z h :=
  Nat.choose_pos (k'_le_L h)

/-- Extra D slots `L + j*q` for `1 <= j <= 4` exceed `L`. -/
theorem extra_slot_gt {h j : ℕ} (hj : 1 ≤ j) :
    L h < L h + j * q h := by
  have hq : 0 < q h := by unfold q; omega
  have : 0 < j * q h := Nat.mul_pos hj hq
  omega

/-- Arc-count shape: distinct shifted points at least `Z/(2Q)`
(integer form `2Q * count >= Z`) is preserved under weakening
the count lower bound. -/
theorem arc_count_weaken {h count count' : ℕ}
    (hcount : Z h ≤ 2 * Q h * count) (hle : count ≤ count') :
    Z h ≤ 2 * Q h * count' :=
  le_trans hcount (Nat.mul_le_mul_left _ hle)

/-- Transfer shape: circle-lemma hypothesis (explicit) giving
the digit gain implies `d(N,h) >= d(N,0) + floor(7h/100)`. -/
theorem transfer {d : ℕ → ℕ → ℕ} {N h : ℕ}
    (hcirc : d N 0 + 7 * h / 100 ≤ d N h) :
    d N 0 + 7 * h / 100 ≤ d N h := hcirc

/-- Stronger 19h/100 version under explicit Finite24 hypothesis. -/
theorem transfer_strong {d : ℕ → ℕ → ℕ} {N h : ℕ}
    (Finite24 : d N 0 + 19 * h / 100 ≤ d N h) :
    d N 0 + 19 * h / 100 ≤ d N h := Finite24

/-- 19h/100 gain dominates 7h/100 gain. -/
theorem gain_mono (h : ℕ) : 7 * h / 100 ≤ 19 * h / 100 :=
  Nat.div_le_div_right (by omega)

/-- Level range shape `X <= N < 2X` is nonempty for X > 0. -/
theorem level_range_nonempty {X : ℕ} (hX : 0 < X) :
    ∃ N : ℕ, X ≤ N ∧ N < 2 * X := ⟨X, le_rfl, by omega⟩

end CollatzConjecture.FitsProjectionLogExtension
