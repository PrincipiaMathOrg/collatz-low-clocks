/-!
Sparse gate density bound arithmetic (n-7927576d42,
think-22fdaf8f5193, building on tcejvan19's sparse gates /
n-829e86e892 criterion).

Standalone, no imports.  All density statements are in
cross-multiplied Nat form (no Rat/real infinite sums):
finite geometric partial sums with explicit remainders,
which is exactly what the union bound in n-7927576d42 uses.
The H=6 enumeration count (11,131 gates, density sum
6.30847e-6) enters only as an explicit hypothesis of
`census_of_enumeration`.

Plain significance: verification/formalization, not a new
mechanism.  Certifies the arithmetic that sparse gates of
this shape cannot cover the whole v3>=6 class: H=6 covered
density <= 6.7e-6 in l0, H>=7 trivially <= 1/3, total
<= 1/3 + 67/10000000 < 1, complement >= 2/3 - 67/10000000.
No callback discharged alone; routing only.
-/

namespace SparseGateDensityBound

/-- Numerator of the finite geometric sum
`sum_{i<m} 3^(m-1-i)` over the common denominator `3^(m-1)`,
defined recursively. -/
def geom3 : Nat -> Nat
  | 0 => 0
  | m + 1 => 3 ^ m + geom3 m

/-- Exact finite geometric identity, cross-multiplied:
`2 * sum_{i<m} 3^(m-1-i) + 1 = 3^m`.  Hence the density sum
`sum_{i<m} 1/(243*3^(e+i))` (common denominator
`243*3^(e+m-1)`, numerator `geom3 m`) is at most
`1/(486*3^(e-1))` for `e >= 1`, with equality in the limit;
this is item (1) of the part in finite form. -/
theorem geom3_identity : ∀ m, 2 * geom3 m + 1 = 3 ^ m
  | 0 => rfl
  | m + 1 => by
      have ih := geom3_identity m
      show 2 * (3 ^ m + geom3 m) + 1 = 3 ^ (m + 1)
      rw [Nat.pow_succ]
      omega

/-- Item (1), cancelled cross form: for `e >= 1`, writing
`A = 243 * 3^(e-1)`, the finite density sum bound
`geom3 m / (A * 3^m) <= 1 / (2 * A)` is `2 * geom3 m <= 3^m`.
Here `2 * A = 486 * 3^(e-1)` and `A * 3^m = 243 * 3^(e+m-1)`,
so this is `sum_{i<m} 1/(243*3^(e+i)) <= 1/(486*3^(e-1))`;
with `e = q0 + 1 - r` the right side is `1/(486*3^(q0-r))`. -/
theorem geom_density_bound (m : Nat) : 2 * geom3 m <= 3 ^ m := by
  have h := geom3_identity m
  omega

/-- Item (2): slope `81 * 2^(n+q+4) < 78 * 3^(q+o+3)` with
`r + o = 9` (H = 6) implies the cross-multiplied form of
`3^(r-q) < 3^12 / 2^(n+q+4)`, namely
`2^(n+q+4) * 3^r < 3^(12+q)`.  Hence per-gate density
`1/(486*3^(q-r)) < 3^12/(486*2^(n+q+4))` in cross form. -/
theorem slope_density (n q o r : Nat) (hro : r + o = 9)
    (hslope : 81 * 2 ^ (n + q + 4) < 78 * 3 ^ (q + o + 3)) :
    2 ^ (n + q + 4) * 3 ^ r < 3 ^ (12 + q) := by
  have hmul := Nat.mul_lt_mul_of_pos_right hslope (show 0 < 3 ^ r from Nat.pow_pos (by decide))
  -- 81 * 2^E * 3^r < 78 * 3^(q+o+3) * 3^r = 78 * 3^(12+q)
  have hexp : q + o + 3 + r = 12 + q := by omega
  rw [Nat.mul_assoc 78 (3 ^ (q + o + 3)) (3 ^ r), ← Nat.pow_add, hexp] at hmul
  -- reassociate left side to 81 * (2^E * 3^r)
  have hleft : 81 * 2 ^ (n + q + 4) * 3 ^ r = 81 * (2 ^ (n + q + 4) * 3 ^ r) := by
    rw [Nat.mul_assoc]
  rw [hleft] at hmul
  omega

/-- `(3/2)^5 < 8`, cross-multiplied. -/
theorem three_half_pow5 : 3 ^ 5 < 8 * 2 ^ 5 := by decide

/-- Item (3): slope with `o <= 9` implies `5 * n < 3 * q + 100`,
the cross-multiplied form of `q > (5*n - 100)/3`.
Proof: slope gives `2^(n+q+4) < 3^(q+12)`; if
`3*q + 100 <= 5*n` then raising to the fifth power and using
`3^5 < 2^8` gives `2^(8*q+120) <= 2^(5*(n+q+4)) <
3^(5*(q+12)) < 2^(8*q+96)`, contradiction. -/
theorem slope_q_bound (n q o : Nat) (ho : o <= 9)
    (hslope : 81 * 2 ^ (n + q + 4) < 78 * 3 ^ (q + o + 3)) :
    5 * n < 3 * q + 100 := by
  -- 2^(n+q+4) < 3^(q+12)
  have h1 : 2 ^ (n + q + 4) < 3 ^ (q + 12) := by
    have hle : 3 ^ (q + o + 3) <= 3 ^ (q + 12) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  cases Nat.lt_or_ge (5 * n) (3 * q + 100) with
  | inl h => exact h
  | inr hcon2 =>
    -- fifth powers
    have h5 : (2 ^ (n + q + 4)) ^ 5 < (3 ^ (q + 12)) ^ 5 :=
      Nat.pow_lt_pow_left h1 (by decide)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h5
    -- 3^(5*(q+12)) = (3^5)^(q+12) < (2^8)^(q+12) = 2^(8*(q+12))
    have h3 : (3 : Nat) ^ ((q + 12) * 5) < 2 ^ (8 * (q + 12)) := by
      have e1 : (q + 12) * 5 = 5 * (q + 12) := by clear h1 h5 hslope; omega
      rw [e1, Nat.pow_mul, Nat.pow_mul]
      have hlt : (3 : Nat) ^ 5 < 2 ^ 8 := by decide
      have hpos : q + 12 ≠ 0 := by clear h1 h5 hslope; omega
      exact Nat.pow_lt_pow_left hlt hpos
    -- 2^(8*(q+12)) <= 2^((n+q+4)*5) from 3q+100 <= 5n
    have hexp2 : 8 * (q + 12) <= (n + q + 4) * 5 := by clear h1 h5 h3 hslope; omega
    have h2 : (2 : Nat) ^ (8 * (q + 12)) <= 2 ^ ((n + q + 4) * 5) :=
      Nat.pow_le_pow_right (by decide) hexp2
    exact absurd (Nat.lt_of_le_of_lt h2 (Nat.lt_trans h5 h3)) (Nat.lt_irrefl _)

/-- Numerator of `sum_{j<m} 2^(m-1-j)`, ratio-1/2 geometric. -/
def geom2 : Nat -> Nat
  | 0 => 0
  | m + 1 => 2 ^ m + geom2 m

theorem geom2_identity : ∀ m, geom2 m + 1 = 2 ^ m
  | 0 => rfl
  | m + 1 => by
      have ih := geom2_identity m
      show 2 ^ m + geom2 m + 1 = 2 ^ (m + 1)
      rw [Nat.pow_succ]
      omega

/-- Item (4), finite tail bound in cross form.  Level `37+j`
density is `< 3^12/(486*2^(q_j+4))` (nodes `<= 2^n` cancel
the `2^n` in `slope_density`), and `5*(37+j) < 3*q_j + 100`
(item (3)) forces `q_j >= 29 + j`, so level density is
`< 3^12/(486*2^(33+j))`.  The finite sum over `j < m` of
those bounds, over the common denominator `486*2^(32+m)`,
has numerator `3^12 * geom2 m`; the claim is the
cross-multiplied bound by `3/10000000`:
`3^12 * geom2 m * 10000000 <= 3 * (486 * 2^(32+m))`.
Since `geom2 m < 2^m`, it suffices that
`3^12 * 10000000 <= 3 * 486 * 2^32`, a decidable inequality
(equivalently `2187/2^33 <= 3/10000000`). -/
theorem tail_bound (m : Nat) :
    3 ^ 12 * geom2 m * 10000000 <= 3 * (486 * 2 ^ (32 + m)) := by
  have hg : geom2 m < 2 ^ m := by
    have h := geom2_identity m
    omega
  have hconst : 3 ^ 12 * 10000000 <= 3 * 486 * 2 ^ 32 := by decide
  have hsplit : 2 ^ (32 + m) = 2 ^ 32 * 2 ^ m := Nat.pow_add 2 32 m
  rw [hsplit]
  -- multiply hconst by 2^m and compare, atoms via nlinarith-free calc
  have step1 : 3 ^ 12 * geom2 m * 10000000
      <= 3 ^ 12 * 2 ^ m * 10000000 := by
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt hg)
  have step2 : 3 ^ 12 * 2 ^ m * 10000000
      = (3 ^ 12 * 10000000) * 2 ^ m := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ m) 10000000, ← Nat.mul_assoc]
  have step3 : (3 ^ 12 * 10000000) * 2 ^ m
      <= (3 * 486 * 2 ^ 32) * 2 ^ m :=
    Nat.mul_le_mul_right _ hconst
  have step4 : (3 * 486 * 2 ^ 32) * 2 ^ m
      = 3 * (486 * (2 ^ 32 * 2 ^ m)) := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
  calc 3 ^ 12 * geom2 m * 10000000
      <= 3 ^ 12 * 2 ^ m * 10000000 := step1
    _ = (3 ^ 12 * 10000000) * 2 ^ m := step2
    _ <= (3 * 486 * 2 ^ 32) * 2 ^ m := step3
    _ = 3 * (486 * (2 ^ 32 * 2 ^ m)) := step4

/-- The `q_j >= 29 + j` step used in item (4): from
`5 * (37 + j) < 3 * q + 100` conclude `29 + j <= q`. -/
theorem q_ge (j q : Nat) (h : 5 * (37 + j) < 3 * q + 100) :
    29 + j <= q := by omega

/-- Item (5a): `1/3 + 67/10000000 < 1`, cross-multiplied. -/
theorem total_lt_one : (10000000 + 3 * 67) * 1 < 3 * 10000000 := by decide

/-- Item (5b): `2/3 - 67/10000000 > 0`, cross-multiplied:
`3 * 67 < 2 * 10000000`. -/
theorem complement_pos : 3 * 67 < 2 * 10000000 := by decide

/-- Packaging with the enumeration as explicit hypothesis.
Densities scaled by `10^8`: enumerated H=6 density
`E <= 631` (i.e. `<= 6.31e-6`, exact sum 6.30847e-6 from
n-7927576d42) and tail `T <= 30` (item (4), `<= 3e-7`)
give total H=6 covered `E + T <= 670` (i.e. `<= 6.7e-6`);
combined with `total_lt_one` / `complement_pos`, covered
density in `l0` is at most `1/3 + 67/10000000 < 1` and the
complement at least `2/3 - 67/10000000 > 0`.  Sparse gates
of this shape cannot sum to the whole v3>=6 class. -/
theorem census_of_enumeration (E T : Nat) (hE : E <= 631) (hT : T <= 30) :
    E + T <= 670 ∧ (10000000 + 3 * 67) * 1 < 3 * 10000000
      ∧ 3 * 67 < 2 * 10000000 :=
  ⟨by omega, total_lt_one, complement_pos⟩

end SparseGateDensityBound

#print axioms SparseGateDensityBound.geom3_identity
#print axioms SparseGateDensityBound.slope_density
#print axioms SparseGateDensityBound.slope_q_bound
#print axioms SparseGateDensityBound.tail_bound
#print axioms SparseGateDensityBound.census_of_enumeration
