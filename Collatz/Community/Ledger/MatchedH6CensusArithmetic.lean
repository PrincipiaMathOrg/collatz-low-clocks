/-!
Matched H=6 census arithmetic m12--m20 and martingale multipliers
(standalone, no imports). Findings n-97767855e0
(think-57639b93e7da), building on n-d04093ee7a / n-8061be3d4c /
n-84d42add19 (tcejvan19 sparse gates; representative matched
contacts n-e4694788c5).

Plain significance: verification/formalization of exact census
arithmetic and the inverse-branching multiplier obstruction, not a
new mechanism. Enumeration completeness is an explicit hypothesis:
this file does not reprove that the census visited every class.
Price at a named rank and the splice inputs (oor/S/PairSmall-or-cash/
Qc) are likewise explicit; no callback is discharged alone and no
transfer spectral bound `< 2/3` or pointwise closure is proved.

Exact matched counts at clock bound K=24, modulus 2^m:
m=12: 8/4096, m=14: 59/16384, m=16: 491/65536,
m=18: 3372/262144, m=20: 19997/1048576 (about 1.9071%).
Density ratios per +2 bits are 59/32, 491/236, 843/491,
19997/13488. Increments are 27/16384, 255/65536, 11/2048,
6509/1048576, with increment ratios 85/36, 352/255, 6509/5632:
all > 1 (still convex, so a geometric saturation fit is invalid)
but strictly decreasing (convexity weakening).

Buyer arithmetic: writing the slope ratio as
`rho = 2^a * 3^(c-6)` with `c = b+6 >= 0` (buyer condition
`b >= -6`), the density factor `2^a * 3^c` equals `729 * rho`,
since 729 = 3^6; in particular it is `<= 729 * rho`, and `< 729`
when `rho < 1`.

Martingale multipliers: inverse branching conserves the
`rho^(-1)` sum, multiplier `1/2 + (1/3)*(3/2) = 1`, but buyer
density is `O(rho)` and the `rho` sum has multiplier
`2 + (1/3)*(2/3) = 20/9 > 1`. Hence a single-helper martingale
in `rho` alone cannot bound matched density; intercept residues
correlated through `l0` must enter the transfer state.
-/

namespace MatchedH6CensusArithmetic

/-- Matched density at modulus `2^m` from an enumerated count. -/
def density (count m : Nat) : Rat := (count : Rat) / (2 ^ m : Nat)

/-- The exact census table (K=24), as rational densities. -/
theorem census_table :
    density 8 12 = 1 / 512 ∧
    density 59 14 = 59 / 16384 ∧
    density 491 16 = 491 / 65536 ∧
    density 3372 18 = 843 / 65536 ∧
    density 19997 20 = 19997 / 1048576 := by
  unfold density
  decide +kernel

/-- Percentages: m20 density is between 1.907% and 1.908%, and the
whole table is below 2%. -/
theorem census_percent_bounds :
    (1907 : Rat) / 100000 < density 19997 20 ∧
    density 19997 20 < 1908 / 100000 ∧
    density 19997 20 < 2 / 100 := by
  unfold density
  decide +kernel

/-- Density ratios per +2 bits, exactly. -/
theorem density_ratios :
    density 59 14 / density 8 12 = 59 / 32 ∧
    density 491 16 / density 59 14 = 491 / 236 ∧
    density 3372 18 / density 491 16 = 843 / 491 ∧
    density 19997 20 / density 3372 18 = 19997 / 13488 := by
  unfold density
  decide +kernel

/-- Densities strictly increase along the table. -/
theorem density_strictMono :
    density 8 12 < density 59 14 ∧
    density 59 14 < density 491 16 ∧
    density 491 16 < density 3372 18 ∧
    density 3372 18 < density 19997 20 := by
  unfold density
  decide +kernel

/-- Increments between successive table densities, exactly. -/
theorem increments :
    density 59 14 - density 8 12 = 27 / 16384 ∧
    density 491 16 - density 59 14 = 255 / 65536 ∧
    density 3372 18 - density 491 16 = 11 / 2048 ∧
    density 19997 20 - density 3372 18 = 6509 / 1048576 := by
  unfold density
  decide +kernel

/-- Increment ratios, exactly: all `> 1` (still convex) and strictly
decreasing (convexity weakening). A geometric saturation fit with
ratio `< 1` is therefore invalid on this range. -/
theorem increment_ratios :
    (255 : Rat) / 65536 / (27 / 16384) = 85 / 36 ∧
    (11 : Rat) / 2048 / (255 / 65536) = 352 / 255 ∧
    (6509 : Rat) / 1048576 / (11 / 2048) = 6509 / 5632 ∧
    (1 : Rat) < 6509 / 5632 ∧
    (6509 : Rat) / 5632 < 352 / 255 ∧
    (352 : Rat) / 255 < 85 / 36 := by
  decide +kernel

/-- Increments themselves strictly increase (convexity). -/
theorem increments_strictMono :
    (27 : Rat) / 16384 < 255 / 65536 ∧
    (255 : Rat) / 65536 < 11 / 2048 ∧
    (11 : Rat) / 2048 < 6509 / 1048576 := by
  decide +kernel

/-- m20 helper-class counts: matched 19997, upper-helper classes
180632, lower-helper classes 168278, out of 1048576. Matched/upper
is between 11.07% and 11.08%; upper density between 17.22% and
17.23%; lower between 16.04% and 16.05%. -/
theorem m20_helper_counts :
    density 180632 20 = 180632 / 1048576 ∧
    density 168278 20 = 168278 / 1048576 ∧
    (1107 : Rat) / 10000 < 19997 / 180632 ∧
    (19997 : Rat) / 180632 < 1108 / 10000 ∧
    (1722 : Rat) / 10000 < density 180632 20 ∧
    density 180632 20 < 1723 / 10000 ∧
    (1604 : Rat) / 10000 < density 168278 20 ∧
    density 168278 20 < 1605 / 10000 := by
  unfold density
  decide +kernel

/-- Lifts from m18 cover `4 * 3372 = 13488` of the m20 classes;
6509 covered m20 classes are new beyond lifts. -/
theorem lift_new_classes :
    4 * 3372 = 13488 ∧ 19997 - 4 * 3372 = 6509 ∧
    13488 + 6509 = 19997 := by
  decide +kernel

/-- Packaging with enumeration completeness explicit: if an
enumeration returns the stated matched counts at m12..m20 (K=24),
then the density table, ratios and convexity conclusions hold.
The enumeration itself is not reproved here. -/
theorem census_of_enumeration
    {c12 c14 c16 c18 c20 : Nat}
    (h12 : c12 = 8) (h14 : c14 = 59) (h16 : c16 = 491)
    (h18 : c18 = 3372) (h20 : c20 = 19997) :
    density c20 20 = 19997 / 1048576 ∧
    density c12 12 < density c14 14 ∧
    density c14 14 < density c16 16 ∧
    density c16 16 < density c18 18 ∧
    density c18 18 < density c20 20 ∧
    density c20 20 / density c18 18 = 19997 / 13488 := by
  subst h12; subst h14; subst h16; subst h18; subst h20
  unfold density
  decide +kernel

/-- Slope ratio `rho = 2^a * 3^(c-6)`, written with `c = b + 6`
so the buyer condition `b >= -6` is `c >= 0`, automatic for
`c : Nat`. -/
def rho (a c : Nat) : Rat := (2 ^ a * 3 ^ c : Nat) / 729

/-- The buyer density factor `2^a * 3^c`. -/
def buyerFactor (a c : Nat) : Rat := (2 ^ a * 3 ^ c : Nat)

/-- Buyer arithmetic: the density factor equals `729 * rho`
(729 = 3^6), hence is `<= 729 * rho`. -/
theorem buyerFactor_eq (a c : Nat) :
    buyerFactor a c = 729 * rho a c ∧
    buyerFactor a c ≤ 729 * rho a c := by
  unfold buyerFactor rho
  constructor <;> grind

/-- If `rho < 1` (buyer slope below caller), the density factor
is `< 729`. -/
theorem buyerFactor_lt_of_rho_lt {a c : Nat} (h : rho a c < 1) :
    buyerFactor a c < 729 := by
  have heq := (buyerFactor_eq a c).1
  rw [heq]
  grind

/-- Martingale multipliers, exactly: the `rho^(-1)` sum is
conserved (multiplier 1), while the `rho` sum grows by `20/9`. -/
theorem martingale_multipliers :
    (1 : Rat) / 2 + (1 / 3) * (3 / 2) = 1 ∧
    (2 : Rat) + (1 / 3) * (2 / 3) = 20 / 9 ∧
    (1 : Rat) < 20 / 9 := by
  decide +kernel

/-- Abstract step form: for any weight `x`, the inverse-weight
children sum back to `x`, while the `rho`-weight children sum to
`(20/9) * x`, strictly larger when `x > 0`. This is why a
single-helper martingale in `rho` alone cannot bound a buyer
density that is `O(rho)`. -/
theorem martingale_step (x : Rat) :
    x / 2 + (x / 3) * (3 / 2) = x ∧
    2 * x + (x / 3) * (2 / 3) = 20 / 9 * x := by
  constructor <;> grind

theorem rho_sum_grows {x : Rat} (hx : 0 < x) :
    x < 2 * x + (x / 3) * (2 / 3) := by
  rw [(martingale_step x).2]
  grind

/-- Price/splice packaging, all explicit: census arithmetic alone
does not pay anything. A payment conclusion needs, in addition, a
price comparison at a named rank and the splice inputs; both are
hypotheses here, not proved. -/
theorem paid_of_census_price_splice
    {Census Price Splice Paid : Prop}
    (hCensus : Census)
    (hPrice : Census → Price)
    (hSplice : Census → Price → Splice)
    (hPaid : Census → Price → Splice → Paid) : Paid :=
  hPaid hCensus (hPrice hCensus) (hSplice hCensus (hPrice hCensus))

end MatchedH6CensusArithmetic

#print axioms MatchedH6CensusArithmetic.census_table
#print axioms MatchedH6CensusArithmetic.increment_ratios
#print axioms MatchedH6CensusArithmetic.census_of_enumeration
#print axioms MatchedH6CensusArithmetic.buyerFactor_eq
#print axioms MatchedH6CensusArithmetic.martingale_step
#print axioms MatchedH6CensusArithmetic.rho_sum_grows
