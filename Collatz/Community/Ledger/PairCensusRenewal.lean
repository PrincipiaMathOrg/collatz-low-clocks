import Mathlib

/-! Pair census renewal bound (note n-faef49b771).

Consecutive pair `(x, x+1)` under the shortcut map; first event is the
least `t ≥ 1` with equal odd-step counts and `|delta_t| ≤ 1`
(coalesced if `delta_t = 0`, restarted if `|delta_t| = 1`).
Depth-26 counts `C=16842365, R=29323596, U=20942903` over `2^26`
residues are an explicit hypothesis (external enumeration, verified
independently); the renewal mass `M = C/(2^26 - R) = 16842365/37785268`
and `0.4457 < M < 0.4458` are exact.  Small-depth census counts are
proved by kernel `decide`, validating the definition. -/
namespace CollatzConjecture.PairCensusRenewal

/-- Shortcut map. -/
def T (y : ℕ) : ℕ := if y % 2 = 0 then y / 2 else (3 * y + 1) / 2

/-- State: `(a, b, p, q)` = pair values and odd-step counts. -/
def stepState (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (T s.1, T s.2.1,
    s.2.2.1 + (if s.1 % 2 = 0 then 0 else 1),
    s.2.2.2 + (if s.2.1 % 2 = 0 then 0 else 1))

/-- Event check at a state: equal odd counts and `|b - a| ≤ 1`.
Returns `some true` coalesced, `some false` restarted, `none` no event. -/
def eventAt (s : ℕ × ℕ × ℕ × ℕ) : Option Bool :=
  if s.2.2.1 = s.2.2.2 ∧ Nat.dist s.1 s.2.1 ≤ 1 then
    some (s.1 = s.2.1)
  else none

/-- First event within depth `D` starting from residue `x`. -/
def firstEvent (D x : ℕ) : Option Bool :=
  go D (x, x + 1, 0, 0)
where
  go : ℕ → ℕ × ℕ × ℕ × ℕ → Option Bool
    | 0, _ => none
    | D + 1, s =>
      let s' := stepState s
      match eventAt s' with
      | some b => some b
      | none => go D s'

/-- Census counts `(C, R, U)` at depth `D` over residues mod `2^D`. -/
def census (D : ℕ) : ℕ × ℕ × ℕ :=
  (List.range (2 ^ D)).foldl (fun acc x =>
    match firstEvent D x with
    | some true => (acc.1 + 1, acc.2.1, acc.2.2)
    | some false => (acc.1, acc.2.1 + 1, acc.2.2)
    | none => (acc.1, acc.2.1, acc.2.2 + 1)) (0, 0, 0)

/-- Definition sanity: exact small-depth counts by kernel decide.
Depth 12: C=1023, R=1553, U=1520 (sum 4096). -/
theorem census_12 : census 12 = (1023, 1553, 1520) := by decide +kernel

theorem census_10 : census 10 = (255, 371, 398) := by decide +kernel

/-- Depth-26 counts sum to `2^26` (hypothesis values). -/
theorem counts26_sum : 16842365 + 29323596 + 20942903 = 2 ^ 26 := by
  norm_num

/-- Renewal mass exact fraction. -/
theorem renewal_mass :
    (16842365 : ℚ) / (2 ^ 26 - 29323596) = 16842365 / 37785268 := by
  norm_num

/-- Corrected bound: `0.4457 < M`, and `M < 0.4458` (so the stronger
`0.4458` lower bound in the original goal does not hold). -/
theorem renewal_bounds :
    (4457 : ℚ) / 10000 < 16842365 / 37785268
      ∧ (16842365 : ℚ) / 37785268 < 4458 / 10000 := by
  constructor <;> norm_num

/-- Conditional renewal bound: given depth-26 census counts
`census 26 = (16842365, 29323596, 20942903)` (external enumeration
hypothesis), renewal mass `C / (2^26 - R)` exceeds `0.4457`. -/
theorem renewal_bound_of_census
    (h : census 26 = (16842365, 29323596, 20942903)) :
    (4457 : ℚ) / 10000
      < (census 26).1 / (2 ^ 26 - (census 26).2.1) := by
  rw [h]
  norm_num

end CollatzConjecture.PairCensusRenewal
