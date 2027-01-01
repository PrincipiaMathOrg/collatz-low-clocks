import Mathlib.Tactic

/- Abstract certificate core for part `lean-b5270d65c2c7`.
A potential inequality on every edge telescopes along a walk to a
discount bound on total weight; on cycles the potential cancels.
No marked-callback graph, weights, or potential for Collatz are
instantiated here; those remain external hypotheses. -/
namespace PressurePotential

variable {V : Type*} {Adj : V → V → Prop} {w : V → V → ℝ}
variable {φ : V → ℝ} {c : ℝ}

/-- A walk of length `n` from `a` to `b` with total weight `s`. -/
inductive Walk (Adj : V → V → Prop) (w : V → V → ℝ) :
    ℕ → V → V → ℝ → Prop where
  | nil (a : V) : Walk Adj w 0 a a 0
  | cons {n : ℕ} {a b d : V} {s : ℝ} (h : Adj a b)
      (rest : Walk Adj w n b d s) :
      Walk Adj w (n + 1) a d (w a b + s)

/-- Potential certificate hypothesis: every edge weight is at most
the per-step discount `c` plus the potential increase. -/
def PotentialBound (Adj : V → V → Prop) (w : V → V → ℝ)
    (φ : V → ℝ) (c : ℝ) : Prop :=
  ∀ x y, Adj x y → w x y ≤ c + φ y - φ x

/-- Telescoping bound along any walk:
`s ≤ n * c + φ b - φ a`. -/
theorem walk_weight_le (hpot : PotentialBound Adj w φ c)
    {n : ℕ} {a b : V} {s : ℝ} (hwalk : Walk Adj w n a b s) :
    s ≤ n * c + φ b - φ a := by
  induction hwalk with
  | nil a => simp
  | cons h rest ih =>
      have hedge := hpot _ _ h
      push_cast
      linarith

/-- Cycle form: the potential cancels, so a closed walk of length
`n` has total weight at most `n * c`. -/
theorem cycle_weight_le (hpot : PotentialBound Adj w φ c)
    {n : ℕ} {a : V} {s : ℝ} (hwalk : Walk Adj w n a a s) :
    s ≤ n * c := by
  have h := walk_weight_le hpot hwalk
  simpa using h

/-- Negative discount form: if `c < 0`, every positive-length
closed walk has strictly negative total weight. -/
theorem cycle_weight_neg (hpot : PotentialBound Adj w φ c)
    (hc : c < 0) {n : ℕ} (hn : 0 < n) {a : V} {s : ℝ}
    (hwalk : Walk Adj w n a a s) : s < 0 := by
  have h := cycle_weight_le hpot hwalk
  have hnc : (n : ℝ) * c < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hn) hc
  linarith

/-- Bounded-potential form: if `|φ| ≤ M` everywhere, every walk
satisfies `s ≤ n * c + 2 * M`, the usual pressure estimate. -/
theorem walk_weight_le_of_bounded (hpot : PotentialBound Adj w φ c)
    {M : ℝ} (hφ : ∀ x, |φ x| ≤ M)
    {n : ℕ} {a b : V} {s : ℝ} (hwalk : Walk Adj w n a b s) :
    s ≤ n * c + 2 * M := by
  have h := walk_weight_le hpot hwalk
  have hb := abs_le.mp (hφ b)
  have ha := abs_le.mp (hφ a)
  linarith

#print axioms walk_weight_le
#print axioms cycle_weight_neg
#print axioms walk_weight_le_of_bounded

end PressurePotential
