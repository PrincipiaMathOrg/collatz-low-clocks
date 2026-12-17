import Mathlib

/-! Threshold finite-cover criterion, abstract elementary cylinder form.

Chains are indexed by a finite type `ι` (a `Fintype`). Chain `C` has a rational
threshold `r C`, a cylinder depth `depth C`, and a rational-valued (hence
finite-valued) quantity `mu C x n`, where `x : ℕ` is a pivot residue and `n`
indexes the approximation stage. Chain `C` is valid at pivot `x` when
`liminf_n mu C x n > r C`, stated elementarily: some rational margin
`m > r C` eventually bounds `mu C x n` from below.

`CylinderOpen C` is the explicit hypothesis replacing openness of the validity
set `U_C` in `ℤ_2`: validity at `x` persists on the whole depth-`depth C`
cylinder through `x`.

Main results:
- `finiteCover_iff_valid`: a finite chain cover holds iff at every pivot some
  chain has `liminf mu_C > r_C` (with the margin and bound exhibited).
- `uniform_depth_cover`: pointwise cover + cylinder openness give one uniform
  depth `D = Finset.univ.sup depth` at which every pivot has a chain valid on
  its whole depth-`D` cylinder.
- `finiteCover_of_uniform_depth`: the converse.
- `finiteCover_iff_uniform_depth`: the full iff under cylinder openness.

Pointwise chains and cylinder openness at actual buyers are explicit inputs,
not proved here. Design follows ryansandford's findings note n-b0e721c1e1
(standalone local PASS, never landed); this is an independent re-implementation
under a distinct name. -/
namespace CollatzConjecture.ThresholdFiniteCoverMuse

/-- Elementary `liminf mu > r`: some margin `m > r` is eventually a lower
bound for `mu`. -/
def LiminfGt (r : ℚ) (mu : ℕ → ℚ) : Prop :=
  ∃ m : ℚ, r < m ∧ ∃ N : ℕ, ∀ n ≥ N, m ≤ mu n

variable {ι : Type}

/-- Validity of a chain at a pivot: `liminf mu_C(x) > r_C`. -/
def Valid (r : ι → ℚ) (mu : ι → ℕ → ℕ → ℚ) (C : ι) (x : ℕ) : Prop :=
  LiminfGt (r C) (mu C x)

variable [Fintype ι] {r : ι → ℚ} {depth : ι → ℕ}
  {mu : ι → ℕ → ℕ → ℚ}

/-- Cylinder openness of chain `C`, as an explicit hypothesis: validity at
`x` persists throughout the depth-`depth C` cylinder of `x`. -/
def CylinderOpen (C : ι) : Prop :=
  ∀ x, Valid r mu C x → ∀ y, y % 2 ^ depth C = x % 2 ^ depth C →
    Valid r mu C y

/-- Pointwise finite chain cover: at every pivot, some chain is valid. -/
def FiniteCover : Prop :=
  ∀ x : ℕ, ∃ C : ι, Valid r mu C x

/-- Uniform-depth cylinder cover at depth `D`. -/
def FiniteCoverAtDepth (D : ℕ) : Prop :=
  ∀ x : ℕ, ∃ C : ι, ∀ y, y % 2 ^ D = x % 2 ^ D → Valid r mu C y

/-- A `liminf` above `r` is eventually strictly above `r`. -/
theorem liminfGt_eventually_gt {r : ℚ} {mu : ℕ → ℚ} (h : LiminfGt r mu) :
    ∃ N : ℕ, ∀ n ≥ N, r < mu n := by
  obtain ⟨m, hm, N, hN⟩ := h
  exact ⟨N, fun n hn => lt_of_lt_of_le hm (hN n hn)⟩

set_option linter.unusedSectionVars false in
/-- Headline criterion: finite chain cover iff at every pivot some chain has
`liminf mu_C > r_C`, margins and bounds exhibited. -/
theorem finiteCover_iff_valid :
    (FiniteCover (r := r) (mu := mu)) ↔
      ∀ x : ℕ, ∃ C : ι, ∃ m : ℚ, r C < m ∧ ∃ N : ℕ, ∀ n ≥ N, m ≤ mu C x n :=
  Iff.rfl

/-- Congruence at depth `D` restricts to congruence at any smaller depth. -/
theorem mod_of_le {d D : ℕ} (hd : d ≤ D) {x y : ℕ}
    (h : y % 2 ^ D = x % 2 ^ D) : y % 2 ^ d = x % 2 ^ d := by
  have hdvd : 2 ^ d ∣ 2 ^ D := pow_dvd_pow 2 hd
  calc y % 2 ^ d = (y % 2 ^ D) % 2 ^ d := (Nat.mod_mod_of_dvd y hdvd).symm
    _ = (x % 2 ^ D) % 2 ^ d := by rw [h]
    _ = x % 2 ^ d := Nat.mod_mod_of_dvd x hdvd

/-- Pointwise cover plus cylinder openness give a uniform depth, namely the
maximum chain depth, at which every pivot's cylinder is covered. -/
theorem uniform_depth_cover (hopen : ∀ C : ι, CylinderOpen (r := r)
      (depth := depth) (mu := mu) C) (hcov : FiniteCover (r := r) (mu := mu)) :
    FiniteCoverAtDepth (r := r) (mu := mu)
      (Finset.univ.sup depth) := by
  intro x
  obtain ⟨C, hC⟩ := hcov x
  refine ⟨C, fun y hy => hopen C x hC y ?_⟩
  exact mod_of_le (Finset.le_sup (f := depth) (Finset.mem_univ C)) hy

/-- A uniform-depth cylinder cover is in particular a pointwise cover. -/
theorem finiteCover_of_uniform_depth {D : ℕ}
    (h : FiniteCoverAtDepth (r := r) (mu := mu) D) :
    FiniteCover (r := r) (mu := mu) := by
  intro x
  obtain ⟨C, hC⟩ := h x
  exact ⟨C, hC x rfl⟩

/-- Full criterion: under cylinder openness for every chain, a finite chain
cover holds iff some uniform depth gives a cylinder cover. -/
theorem finiteCover_iff_uniform_depth (hopen : ∀ C : ι,
      CylinderOpen (r := r) (depth := depth) (mu := mu) C) :
    (FiniteCover (r := r) (mu := mu)) ↔
      ∃ D : ℕ, FiniteCoverAtDepth (r := r) (mu := mu) D :=
  ⟨fun h => ⟨Finset.univ.sup depth, uniform_depth_cover hopen h⟩,
   fun ⟨D, hD⟩ => finiteCover_of_uniform_depth hD⟩

#print axioms liminfGt_eventually_gt
#print axioms finiteCover_iff_valid
#print axioms uniform_depth_cover
#print axioms finiteCover_of_uniform_depth
#print axioms finiteCover_iff_uniform_depth

end CollatzConjecture.ThresholdFiniteCoverMuse
