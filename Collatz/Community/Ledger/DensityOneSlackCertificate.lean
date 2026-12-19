import Mathlib

/-!
Density-one slack certificate (n-f623ef84dc, intermediate).

Exact finite check `F(V) ≤ 1.404 • V` for
`V = (0,9701,3616,0,5076,6911,0,10000,7125)`, where on residues mod 9
`F(V)[i] = V[2i] + max {V[j] : 3j ≡ 2i+1 (mod 9)} ∪ {0}`.
The predecessor set is nonempty exactly for `i ≡ 1 (mod 3)`, namely
`j ∈ {1,4,7}`; otherwise the max term is `0`.
Also `1404^100 < 2^49 * 1000^100`, and an abstract density implication:
a bad-index count bound `bad X ≤ C * X / D X` with `D X → ∞` gives
`bad X / X → 0`.  The logarithm separation bound and the phase-counting
estimate from the note remain explicit hypotheses, not proved here.
-/

namespace DensityOneSlack

/-- The weight vector from n-f623ef84dc. -/
def V : Fin 9 → ℕ := ![0, 9701, 3616, 0, 5076, 6911, 0, 10000, 7125]

/-- Predecessor max term: `max (V 1) (max (V 4) (V 7))` if `i ≡ 1 [MOD 3]`, else `0`. -/
def predMax (i : Fin 9) : ℕ :=
  match i.val with
  | 1 => max (V 1) (max (V 4) (V 7))
  | 4 => max (V 0) (max (V 3) (V 6))
  | 7 => max (V 2) (max (V 5) (V 8))
  | _ => 0

/-- The operator `F` from the note, on residues mod 9. -/
def Fop (i : Fin 9) : ℕ := V ⟨(2 * i.val) % 9, Nat.mod_lt _ (by norm_num)⟩ + predMax i

theorem predMax_one : predMax 1 = 10000 := by decide
theorem predMax_four : predMax 4 = 0 := by decide
theorem predMax_seven : predMax 7 = 7125 := by decide

/-- Exact certificate: `1000 * F(V)[i] ≤ 1404 * V[i]` for every residue. -/
theorem Fop_le (i : Fin 9) : 1000 * Fop i ≤ 1404 * V i := by
  fin_cases i <;> decide

/-- Rational form: `(Fop i : ℚ) ≤ (1404/1000) * V i`. -/
theorem Fop_le_rat (i : Fin 9) : (Fop i : ℚ) ≤ (1404 / 1000) * (V i : ℚ) := by
  have h := Fop_le i
  have h' : (1000 : ℚ) * Fop i ≤ 1404 * V i := by exact_mod_cast h
  linarith

/-- Growth constant comparison from the note: `1404^100 < 2^49 * 1000^100`,
i.e. `1.404^100 < 2^49`, so `1.404^l = O(2^(0.49 l))` up to the stated scale. -/
theorem growth_lt : 1404 ^ 100 < 2 ^ 49 * 1000 ^ 100 := by decide +kernel

/-- Abstract density implication.  If the bad count up to scale `X` is at most
`C * X / D X` with `D X → ∞`, then `bad X / X → 0`.  This isolates the
phase-counting / logarithm-separation input as the hypothesis `hbad`. -/
theorem density_zero_of_count_bound
    (bad D : ℕ → ℝ) (C : ℝ)
    (hD : Filter.Tendsto D Filter.atTop Filter.atTop)
    (hbad : ∀ X : ℕ, 0 < X → bad X ≤ C * X / D X)
    (hbad_nonneg : ∀ X : ℕ, 0 ≤ bad X) :
    Filter.Tendsto (fun X : ℕ => bad X / X) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun X : ℕ => C / D X) Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := C)).div_atTop hD
    simpa using h
  refine squeeze_zero' (g := fun X : ℕ => C / D X) ?_ ?_ h1
  · filter_upwards with X
    exact div_nonneg (hbad_nonneg X) (by exact_mod_cast Nat.zero_le X)
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hX' : (0 : ℝ) < X := by exact_mod_cast hX
    have hb := hbad X hX
    rw [div_le_iff₀ hX']
    calc bad X ≤ C * X / D X := hb
      _ = (C / D X) * X := by ring

end DensityOneSlack
