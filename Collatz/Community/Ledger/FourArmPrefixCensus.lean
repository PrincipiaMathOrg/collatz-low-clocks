/-!
Four-arm prefix census by first digit, depth `d <= 12`, `m = 3`
(n-76d3a6574d, think-fa244d63b273, building on kelvinleung
n-25ef728037 and ryanflynn's threshold work).

Arms in variable `z`: `A z - 1`, `B z - 10`, `A (z+108) - 1`,
`B (z+108) - 10`, where `A = 3^(773+432*3) * K`,
`B = 3^(521+288*3) * K`, `K = 23698162860765431943225`.
A prefix at depth `d` is `z mod 4^d` with all four arms Good at
clock `2d` (score `2*(odd steps) - h`, `|score k| <= 3` for
`k <= 2d`, `|score (2d)| <= 2`, allowance 2).

Standalone arithmetic core, no imports.  The exact enumeration
(tree pruning, independently replayed with exact big-integer arms
and Good checks at every node to depth 12: identical counts)
enters only as the explicit hypothesis of `census_of_enumeration`;
this file formalizes the census table, its internal consistency,
digit-3 extinction in the table, and the growth/share arithmetic.

Plain significance: verification/formalization, not a new
mechanism.  Digits 0, 1, 2 do not go extinct to depth 12 (total
10436 prefixes, growing roughly 2.1x per level); digit 3 is
extinct from depth 2.  Survival to infinite depth is neither
proved nor refuted here, and no callback is discharged alone.
-/

namespace FourArmPrefixCensus

/-- Slope exponents at `m = 3`: `A = 3^aExp * K`, `B = 3^bExp * K`. -/
def aExp : Nat := 773 + 432 * 3
def bExp : Nat := 521 + 288 * 3
def K : Nat := 23698162860765431943225

theorem aExp_eq : aExp = 2069 := by unfold aExp; omega
theorem bExp_eq : bExp = 1385 := by unfold bExp; omega

/-- `K` is `1 mod 4`, so both slopes `3^odd * K` are `3 mod 4`
    (recorded as the residue fact used by the digit-3 extinction
    in the source note; the census itself is the hypothesis of
    `census_of_enumeration`). -/
theorem K_mod4 : K % 4 = 1 := rfl

/-- Census rows `(total, [digit0, digit1, digit2, digit3])` for
    depths `d = 1, ..., 12` at `m = 3` (n-76d3a6574d). -/
def rows : List (Nat × Nat × Nat × Nat × Nat) :=
  [ (4,     1,    1,    1,    1)
  , (8,     2,    4,    2,    0)
  , (14,    2,    8,    4,    0)
  , (28,    4,    16,   8,    0)
  , (57,    8,    31,   18,   0)
  , (116,   16,   62,   38,   0)
  , (242,   37,   127,  78,   0)
  , (510,   80,   264,  166,  0)
  , (1123,  178,  571,  374,  0)
  , (2321,  360,  1176, 785,  0)
  , (4934,  783,  2480, 1671, 0)
  , (10436, 1658, 5206, 3572, 0) ]

theorem rows_length : rows.length = 12 := rfl

/-- Every row's total is the sum of its four digit counts. -/
theorem rows_sum :
    rows.all (fun r => r.1 == r.2.1 + r.2.2.1 + r.2.2.2.1 + r.2.2.2.2)
      = true := rfl

/-- Digit 3 is extinct in every row from depth 2 on. -/
theorem digit3_extinct :
    (rows.drop 1).all (fun r => r.2.2.2.2 == 0) = true := rfl

/-- Totals strictly increase with depth. -/
theorem totals_strictMono :
    [4, 8, 14, 28, 57, 116, 242, 510, 1123, 2321, 4934, 10436]
      = rows.map (fun r => r.1) ∧
    4 < 8 ∧ 8 < 14 ∧ 14 < 28 ∧ 28 < 57 ∧ 57 < 116 ∧ 116 < 242 ∧
    242 < 510 ∧ 510 < 1123 ∧ 1123 < 2321 ∧ 2321 < 4934 ∧
    4934 < 10436 := by
  refine ⟨rfl, ?_⟩
  omega

/-- Depth-12 headline counts. -/
theorem depth12 : rows.getLast? = some (10436, 1658, 5206, 3572, 0) := rfl

/-- Digits 0, 1, 2 all survive to depth 12 with substantial counts;
    digit 3 does not. -/
theorem digits_survive_depth12 :
    0 < 1658 ∧ 0 < 5206 ∧ 0 < 3572 ∧ (0 : Nat) = 0 := by omega

/-- Growth at the last step is between 2x and 2.2x:
    `2 * 4934 < 10436` and `10 * 10436 < 22 * 4934`. -/
theorem growth_depth12 :
    2 * 4934 < 10436 ∧ 10 * 10436 < 22 * 4934 := by omega

/-- Depth-12 digit shares, cross-multiplied: digit 1 is just under
    half (`2*5206 = 10436 - 24`), digit 2 is over a third,
    digit 0 is between a seventh and a sixth. -/
theorem shares_depth12 :
    2 * 5206 + 24 = 10436 ∧ 3 * 3572 > 10436 ∧ 6 * 1658 < 10436 ∧
    7 * 1658 > 10436 := by omega

/-- Packaging: if an enumeration `count d` of Good prefixes by
    first digit agrees with the table at every depth `1 <= d <= 12`
    (the exact tree-pruning enumeration of n-76d3a6574d, replayed
    independently with exact big-integer arms), then in particular
    the depth-12 counts are `10436 = 1658 + 5206 + 3572 + 0`, with
    digits 0, 1, 2 positive and digit 3 extinct.  Infinite-depth
    survival does not follow and is not claimed. -/
theorem census_of_enumeration
    (count : Nat → Nat × Nat × Nat × Nat × Nat)
    (h : ∀ d, 1 ≤ d → d ≤ 12 →
      count d = rows.getD (d - 1) (0, 0, 0, 0, 0)) :
    count 12 = (10436, 1658, 5206, 3572, 0) ∧
    count 2 = (8, 2, 4, 2, 0) ∧
    (count 12).1 =
      (count 12).2.1 + (count 12).2.2.1 + (count 12).2.2.2.1 +
        (count 12).2.2.2.2 := by
  have h12 := h 12 (by omega) (by omega)
  have h2 := h 2 (by omega) (by omega)
  have e12 : rows.getD (12 - 1) (0, 0, 0, 0, 0) =
      (10436, 1658, 5206, 3572, 0) := rfl
  have e2 : rows.getD (2 - 1) (0, 0, 0, 0, 0) = (8, 2, 4, 2, 0) := rfl
  rw [e12] at h12
  rw [e2] at h2
  refine ⟨h12, h2, ?_⟩
  rw [h12]
  rfl

end FourArmPrefixCensus

#print axioms FourArmPrefixCensus.rows_sum
#print axioms FourArmPrefixCensus.digit3_extinct
#print axioms FourArmPrefixCensus.census_of_enumeration
