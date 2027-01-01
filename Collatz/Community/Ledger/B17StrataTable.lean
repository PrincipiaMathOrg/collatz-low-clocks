import Mathlib

/-! B17 58-strata finite table: endpoint inequalities
(delegate lean-0fa526f775e4; source thinking-d n-7ec91daf1c,
script audit/verify_thinking_d_b17_58strata_certificate.py).

Second file for this delegate (lean-h), companion to
B17StrataAffine.lean. Each row is (low, j, o, word, u) where
r0 = 230 + 256*low, B0 = 3111415570 + 9663676416*r0,
j <= 27 is the forward index, o is the odd count among
a_0..a_{j-1} at t = 0, word is the backward f-word, and
u = u_d(0) is the backward node value at t = 0.
The theorem below checks, for every one of the 58 rows, the two
endpoint inequalities of the affine certificate exactly:
  (i)  C * u < 4 * B0            (intercept ratio C*u_d(0)/B(0) < 4)
  (ii) C * 3^(5+o-d) < 4 * 2^(19+j-F)
       (slope ratio L = C*2^(F-j-19)*3^(5+o-d) < 4, cross-multiplied;
        here F = sum (f+1) <= 19+j in every row, checked too)
with C = 393218, d = word.length, F = sum over word of (f+1).
Together with affine_ratio_lt_four in B17StrataAffine.lean these
give C*u_d(t)/B(t) < 4 for all t >= 0 once u_d(t) and B(t) are
identified with the affine forms.

The identification section below additionally checks exactly
that o is the forward odd count from a0 = A + M*r0 and u is
obtained from a_j by the backward word, with every non-root
path node satisfying both endpoint bounds (visit-prune form).
Guards: this file does NOT prove the affine-in-t formulas,
match these definitions to the arm_category C code, or prove
the 58-strata / c1<=3 claim; that assembly (coordinated with
lean-1e1c71772646) remains.
Row data was generated from the exact script output and
re-verified by an exact mirror (forward orbit, odd count,
backward word, L fraction, both endpoints) before submission. -/

namespace B17StrataTable

/-- The 58 certified rows (low, j, o, word, u_d(0)). -/
def rows : List (Nat × Nat × Nat × List Nat × Nat) :=
  [
    (0, 25, 12, [0], 10892511),
    (5, 26, 12, [0, 0], 23808987),
    (8, 27, 13, [0, 1, 0], 71831755),
    (12, 27, 12, [], 58565698),
    (24, 25, 11, [0, 0], 66990639),
    (34, 26, 13, [0], 633790171),
    (35, 27, 13, [0, 0], 217316835),
    (37, 24, 12, [0], 917694903),
    (40, 27, 12, [], 185688046),
    (42, 27, 13, [0, 0, 1, 1, 0, 0], 205187911),
    (44, 24, 12, [0], 1087191367),
    (48, 26, 13, [0], 888034867),
    (50, 25, 12, [0, 0], 410824683),
    (56, 24, 11, [], 688878367),
    (64, 26, 12, [], 589300117),
    (65, 26, 13, [0, 0], 797840379),
    (69, 25, 12, [], 1269401911),
    (72, 23, 11, [0], 1176784815),
    (76, 25, 12, [], 1396524259),
    (88, 27, 11, [0], 89691571),
    (101, 24, 12, [0], 2467376859),
    (104, 23, 11, [0], 1693345467),
    (108, 24, 12, [0], 2636873323),
    (110, 26, 13, [0], 2013975663),
    (114, 25, 12, [0, 0], 927385335),
    (117, 26, 13, [0], 2141098011),
    (120, 26, 12, [], 1097789509),
    (124, 26, 13, [0], 2268220359),
    (125, 27, 13, [0], 1143190347),
    (128, 25, 12, [0], 1560574467),
    (132, 27, 13, [0], 1206751521),
    (133, 26, 12, [0, 0], 540369639),
    (136, 23, 11, [0], 2209906119),
    (140, 26, 12, [0], 852928575),
    (146, 27, 13, [0], 1333873869),
    (152, 25, 11, [0, 0], 411364407),
    (160, 27, 13, [0], 1460996217),
    (162, 27, 13, [], 2218734829),
    (165, 24, 12, [0], 4017058815),
    (168, 26, 12, [0], 1022425039),
    (172, 24, 12, [0], 4186555279),
    (176, 27, 13, [], 2409418351),
    (178, 27, 12, [0, 1, 1, 0, 0], 427835847),
    (184, 24, 11, [], 2238560323),
    (192, 27, 12, [0, 0], 389235907),
    (193, 26, 13, [0, 0], 2347522335),
    (197, 27, 13, [], 2695443634),
    (200, 23, 11, [0], 3243027423),
    (204, 27, 13, [], 2790785395),
    (216, 25, 11, [0, 0], 583551291),
    (229, 27, 13, [0], 2087527789),
    (232, 27, 13, [], 3172152439),
    (236, 27, 13, [0], 2151088963),
    (238, 27, 13, [], 3253873948),
    (242, 25, 12, [0, 0], 1960506639),
    (245, 27, 13, [], 3349215709),
    (248, 27, 12, [0], 753350325),
    (252, 27, 13, [], 3444557470),
  ]

/-- There are exactly 58 rows. -/
theorem rows_length : rows.length = 58 := by decide

/-- The lows are exactly the 58 certified strata, in order. -/
theorem rows_lows :
    rows.map (fun r => r.1) =
      [0, 5, 8, 12, 24, 34, 35, 37, 40, 42, 44, 48, 50, 56, 64, 65, 69,
       72, 76, 88, 101, 104, 108, 110, 114, 117, 120, 124, 125, 128, 132,
       133, 136, 140, 146, 152, 160, 162, 165, 168, 172, 176, 178, 184,
       192, 193, 197, 200, 204, 216, 229, 232, 236, 238, 242, 245, 248,
       252] := by decide

/-- Endpoint check for one row, as a decidable predicate:
j <= 27, d <= 7 + o, F <= 19 + j, intercept ratio < 4 and
slope ratio L < 4 (both cross-multiplied to Nat inequalities). -/
def rowOk (r : Nat × Nat × Nat × List Nat × Nat) : Bool :=
  let low := r.1
  let j := r.2.1
  let o := r.2.2.1
  let word := r.2.2.2.1
  let u := r.2.2.2.2
  let d := word.length
  let F := (word.map (fun f => f + 1)).sum
  let B0 := 3111415570 + 9663676416 * (230 + 256 * low)
  decide (j ≤ 27) && decide (d ≤ 7 + o) && decide (F ≤ 19 + j) &&
    decide (393218 * u < 4 * B0) &&
    decide (393218 * 3 ^ (5 + o - d) < 4 * 2 ^ (19 + j - F))

/-- Every one of the 58 rows passes the endpoint check. -/
theorem all_rows_ok : rows.all rowOk = true := by decide


/-- Forward T-step as in the certificate script:
`T(x) = (3x+1)/2` for odd `x`, `x/2` for even `x`. -/
def tStep (x : Nat) : Nat := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Forward orbit with odd count: starting from `a`, apply `j`
T-steps, counting odd values among the starting points
`a_0, ..., a_{j-1}`. Returns `(a_j, o_j)`. -/
def fwd (a j : Nat) : Nat × Nat :=
  (List.range j).foldl
    (fun p _ => (tStep p.1, p.2 + (if p.1 % 2 = 1 then 1 else 0))) (a, 0)

/-- Backward word application: `u |-> ((u * 2^(f+1)) - 1) / 3`
for each `f` in the word, in order. -/
def back (u : Nat) (word : List Nat) : Nat :=
  word.foldl (fun u f => (u * 2 ^ (f + 1) - 1) / 3) u

/-- Recursive path check: every backward step from `u`
(depth `k`, accumulated `Fk = sum (f+1)` so far) is legitimate
(`u % 3 != 0`, `f` even iff `u % 3 = 2`, division exact:
`3 * child + 1 = u * 2^(f+1)`) and every non-root path node
satisfies both endpoint bounds `C * child < 4 * B0` and
`C * 3^(5+o-(k+1)) < 4 * 2^(19+j-Fk')` (visit-prune form,
uniform in `t` by affinity). Recursive form so exactness
extracts by induction (see `identPath_backExact`). -/
def identPath (B0 j o u k Fk : Nat) : List Nat → Bool
  | [] => true
  | f :: rest =>
      let child := (u * 2 ^ (f + 1) - 1) / 3
      (decide (u % 3 ≠ 0) && ((f % 2 == 0) == (u % 3 == 2)) &&
        decide (3 * child + 1 = u * 2 ^ (f + 1)) &&
        decide (393218 * child < 4 * B0) &&
        decide (Fk + (f + 1) ≤ 19 + j) &&
        decide (393218 * 3 ^ (5 + o - (k + 1))
          < 4 * 2 ^ (19 + j - (Fk + (f + 1))))) &&
        identPath B0 j o child (k + 1) (Fk + (f + 1)) rest

/-- Every backward step from `u` along `word` is exact. -/
def backExact (u : Nat) : List Nat → Prop
  | [] => True
  | f :: rest =>
      3 * ((u * 2 ^ (f + 1) - 1) / 3) + 1 = 2 ^ (f + 1) * u ∧
        backExact ((u * 2 ^ (f + 1) - 1) / 3) rest

/-- Exactness extracts from the recursive path check. -/
theorem identPath_backExact {B0 j o : Nat} :
    ∀ {word : List Nat} {u k Fk : Nat},
      identPath B0 j o u k Fk word = true → backExact u word := by
  intro word
  induction word with
  | nil => intro u k Fk _; trivial
  | cons f rest ih =>
    intro u k Fk h
    simp only [identPath, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨?_, ih h.2⟩
    linear_combination h.1.1.1.1.2

/-- Identification check for one row: forward odd count is
exactly `o`, the backward path from `a_j` passes `identPath`,
and the final node is exactly the table value `u`. -/
def identOk (r : Nat × Nat × Nat × List Nat × Nat) : Bool :=
  let low := r.1
  let j := r.2.1
  let o := r.2.2.1
  let word := r.2.2.2.1
  let u := r.2.2.2.2
  let B0 := 3111415570 + 9663676416 * (230 + 256 * low)
  let start := fwd (1442098 + 4478976 * (230 + 256 * low)) j
  decide (start.2 = o) && identPath B0 j o start.1 0 0 word &&
    decide (back start.1 word = u)

/-- Every one of the 58 rows is identified: forward odd count,
backward word legitimacy, path-node endpoint bounds, and the
final table value all check exactly. -/
theorem all_rows_identified : rows.all identOk = true := by decide

end B17StrataTable
