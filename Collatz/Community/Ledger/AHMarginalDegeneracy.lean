import Mathlib

/-!
# A/H marginal degeneracy for the uniform-residue S4 average
(lean-d lane; delegate `lean-24c538e73ffb`, note `n-9ef13cd1e7` §3)

Stage 1: the exact finite tree of
`audit/verify_compute_mod256_marginal_identity.py` (`s4only`,
4-differ tree, exit pruning, merger ignored), generalized to `r`
remaining steps, plus the parity/odd lemmas and the `r = 1` base
case of the marginal identity.  The induction step (average over
`xh` uniform mod `2^r` is independent of `xa, da, dh`, via the
`yh = T(xh + c·dh)` bijection on parity classes, and symmetrically
for `FH`, hence `FA = FH`) is stage 2 and is NOT claimed here.

Definitions match the script: at a step with `r` remaining, residues
are mod `2^r`; lift `c ∈ {0,1}` gives bits
`bita = (xa + c·da) mod 2`, `bith = (xh + c·dh) mod 2`; if no lift
differs the value is 0; at the last step (`r = 1`, script `i = 3`)
a differing pair contributes the leaf `lf(g, m)` regardless of exit
pruning; otherwise a lift contributes only if alive
(`ba + bita ≥ bmin[fa+20+t+1]`, `bh + bith ≥ bmin[fh+20+t+1]`,
`t` steps already taken), with weight factor
`(p or 1-p) · (m + bita - p)/m · (p/(1-p))^(min g' 0 - min g 0)`,
`g' = g + bith - bita`, next residues `T(x + c·d) mod 2^(r-1)`
(`T(y) = y/2` if even, `(3y+1)/2` if odd), next differences
`d·(3 if bit else 1) mod 2^(r-1)`, `m' = m + bita - p`.
The script's `S4_next` is `V 4` at `t = 0`, `bh = ba - d`,
`fh = fa - ss`, `m = ba - p(fa+20) + p`, weight 1; `[v ≤ 1]` is
the parity filter `(xa - xh) mod 2 = 1` in `FA`/`FH` below.
Nothing about `S`, `StepOnS`, callbacks or ChartAsk is claimed;
Collatz is not proved.
-/

namespace AHMarginal

/-- Tree parameters: grade `g`, one-counts `ba, bh`, forced lengths
`fa, fh`, steps taken `t`, mass `m`, tilt parameter `p`. -/
structure Params where
  g : ℤ
  ba : ℤ
  bh : ℤ
  fa : ℕ
  fh : ℕ
  t : ℕ
  m : ℚ
  p : ℚ

/-- `bmin[L]` of the script: least `b` with `2^L < 3^b`. -/
def bmin (L : ℕ) : ℕ :=
  Nat.find (p := fun b => 2 ^ L < 3 ^ b) ⟨2 ^ L, by
    calc 2 ^ L < 2 ^ (2 ^ L) := Nat.lt_two_pow_self
    _ ≤ 3 ^ (2 ^ L) := Nat.pow_le_pow_left (by norm_num) _⟩

theorem bmin_spec (L : ℕ) : 2 ^ L < 3 ^ bmin L := by
  unfold bmin
  exact Nat.find_spec (p := fun b => 2 ^ L < 3 ^ b) _

theorem bmin_min (L b : ℕ) (h : 2 ^ L < 3 ^ b) : bmin L ≤ b :=
  Nat.find_min' (p := fun b => 2 ^ L < 3 ^ b) _ h

/-- Leaf `lf(g, m)` at the last step. -/
def leaf (θ : Params) : ℚ :=
  if θ.g ≤ -1 then (2 * θ.p - 1) / θ.m
  else if θ.g = 0 then (2 * θ.p - 1) * (θ.m + 1 - θ.p) / θ.m
  else 0

/-- Exit-pruning (alive) condition for a lift with bits `bita, bith`. -/
def alive (θ : Params) (bita bith : ℤ) : Prop :=
  ¬ (θ.ba + bita < (bmin (θ.fa + 20 + θ.t + 1) : ℤ) ∨
     θ.bh + bith < (bmin (θ.fh + 20 + θ.t + 1) : ℤ))

instance (θ : Params) (bita bith : ℤ) : Decidable (alive θ bita bith) :=
  inferInstanceAs (Decidable (¬ (_ ∨ _)))

/-- Weight factor of a lift (script `cw / w`). -/
def factor (θ : Params) (bita bith : ℤ) : ℚ :=
  (if bita = 1 then θ.p else 1 - θ.p) *
    ((θ.m + bita - θ.p) / θ.m) *
    (θ.p / (1 - θ.p)) ^ (min (θ.g + bith - bita) 0 - min θ.g 0)

/-- Parameters after a lift with bits `bita, bith`. -/
def nextParams (θ : Params) (bita bith : ℤ) : Params :=
  ⟨θ.g + bith - bita, θ.ba + bita, θ.bh + bith, θ.fa, θ.fh,
   θ.t + 1, θ.m + bita - θ.p, θ.p⟩

/-- Residue step `T(y) = y/2` if even, `(3y+1)/2` if odd. -/
def stepResidue (y : ℤ) : ℤ :=
  if y % 2 = 1 then (3 * y + 1) / 2 else y / 2

/-- Bit of lift `c`: `(x + c·d) mod 2^(r+1) mod 2`. -/
def bitOf (x d : ℤ) (r c : ℕ) : ℤ :=
  ((x + c * d) % (2 ^ (r + 1) : ℤ)) % 2

/-- Next residue of lift `c`: `T((x + c·d) mod 2^(r+1)) mod 2^r`. -/
def nextResidue (x d : ℤ) (r c : ℕ) : ℤ :=
  stepResidue ((x + c * d) % (2 ^ (r + 1) : ℤ)) % (2 ^ r : ℤ)

/-- Next difference: `d·(3 if bit else 1) mod 2^r`. -/
def nextDiff (d b : ℤ) (r : ℕ) : ℤ :=
  (d * (if b = 1 then 3 else 1)) % (2 ^ r : ℤ)

/-- The `r`-step differ tree value (script `s4only` at `r = 4`). -/
def V : ℕ → Params → ℤ → ℤ → ℤ → ℤ → ℚ
  | 0, _, _, _, _, _ => 0
  | r + 1, θ, xa, xh, da, dh =>
      if xa % 2 = xh % 2 then 0
      else if r = 0 then leaf θ
      else ∑ c ∈ Finset.range 2,
        if alive θ (bitOf xa da r c) (bitOf xh dh r c) then
          factor θ (bitOf xa da r c) (bitOf xh dh r c) *
            V r (nextParams θ (bitOf xa da r c) (bitOf xh dh r c))
              (nextResidue xa da r c) (nextResidue xh dh r c)
              (nextDiff da (bitOf xa da r c) r)
              (nextDiff dh (bitOf xh dh r c) r)
        else 0

/-- Contribution of lift `c` at a step with `r + 1` remaining. -/
def term (r : ℕ) (θ : Params) (xa xh da dh : ℤ) (c : ℕ) : ℚ :=
  if alive θ (bitOf xa da r c) (bitOf xh dh r c) then
    factor θ (bitOf xa da r c) (bitOf xh dh r c) *
      V r (nextParams θ (bitOf xa da r c) (bitOf xh dh r c))
        (nextResidue xa da r c) (nextResidue xh dh r c)
        (nextDiff da (bitOf xa da r c) r)
        (nextDiff dh (bitOf xh dh r c) r)
  else 0

/-- One-step unfolding of `V` on a differing pair with `r ≥ 1`
steps remaining after this one. -/
theorem V_succ (r : ℕ) (hr : r ≠ 0) (θ : Params) (xa xh da dh : ℤ)
    (hpar : xa % 2 ≠ xh % 2) :
    V (r + 1) θ xa xh da dh = ∑ c ∈ Finset.range 2, term r θ xa xh da dh c := by
  simp [V, term, hpar, hr]

/-- `FA`: average over `xh` uniform mod `2^r` of `[v ≤ 1] · V`. -/
def FA (r : ℕ) (θ : Params) (xa da dh : ℤ) : ℚ :=
  (∑ xh ∈ Finset.range (2 ^ r),
    if (xa - xh) % 2 = 1 then V r θ xa xh da dh else 0) / 2 ^ r

/-- `FH`: average over `xa` uniform mod `2^r` of `[v ≤ 1] · V`. -/
def FH (r : ℕ) (θ : Params) (xh da dh : ℤ) : ℚ :=
  (∑ xa ∈ Finset.range (2 ^ r),
    if (xa - xh) % 2 = 1 then V r θ xa xh da dh else 0) / 2 ^ r

theorem bit_mem (x : ℤ) : x % 2 = 0 ∨ x % 2 = 1 := by omega

theorem V_eq_zero_of_parity_eq (r : ℕ) (θ : Params) (xa xh da dh : ℤ)
    (h : xa % 2 = xh % 2) : V (r + 1) θ xa xh da dh = 0 := by
  simp [V, h]

theorem V_one (θ : Params) (xa xh da dh : ℤ) :
    V 1 θ xa xh da dh = if xa % 2 = xh % 2 then 0 else leaf θ := by
  simp [V]

/-- Adding an odd difference flips the bit. -/
theorem bit_add_odd (x d : ℤ) (hd : Odd d) : (x + d) % 2 = 1 - x % 2 := by
  obtain ⟨k, hk⟩ := hd
  omega

/-- Bit of lift `c ∈ {0, 1}` with odd difference. -/
theorem bit_lift (x d : ℤ) (hd : Odd d) (c : ℕ) (hc : c < 2) :
    (x + c * d) % 2 = if c = 0 then x % 2 else 1 - x % 2 := by
  interval_cases c
  · simp
  · simp only [Nat.cast_one, one_mul, if_neg (by norm_num : ¬ (1 : ℕ) = 0)]
    exact bit_add_odd x d hd

/-- Reducing mod `2^(r+1)` does not change the bit. -/
theorem bit_emod_pow (x : ℤ) (r : ℕ) : (x % (2 ^ (r + 1) : ℤ)) % 2 = x % 2 :=
  Int.emod_emod_of_dvd x ⟨2 ^ r, by rw [pow_succ]; ring⟩

/-- On a differing pair with odd differences, every lift differs:
`bith = 1 - bita`. -/
theorem lift_bits_differ (r : ℕ) (xa xh da dh : ℤ)
    (hda : Odd da) (hdh : Odd dh) (hpar : xa % 2 ≠ xh % 2)
    (c : ℕ) (hc : c < 2) :
    ((xh + c * dh) % (2 ^ (r + 1) : ℤ)) % 2 =
      1 - ((xa + c * da) % (2 ^ (r + 1) : ℤ)) % 2 := by
  rw [bit_emod_pow, bit_emod_pow, bit_lift xh dh hdh c hc,
    bit_lift xa da hda c hc]
  rcases bit_mem xa with h | h <;> rcases bit_mem xh with h' | h' <;>
    simp [h, h'] at hpar ⊢ <;> omega

/-- Next difference stays odd (for `r ≥ 1`): `d·(3 or 1) mod 2^r`. -/
theorem odd_next_diff (d : ℤ) (hd : Odd d) (b : ℤ) (r : ℕ) (hr : 1 ≤ r) :
    Odd ((d * (if b = 1 then 3 else 1)) % (2 ^ r : ℤ)) := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Int.odd_iff]
  rw [bit_emod_pow]
  by_cases hb : b = 1 <;> simp [hb] <;> omega

/-- The `[v ≤ 1]` filter is redundant for `r ≥ 1`: `V` already
vanishes on equal parity. -/
theorem FA_eq_sum (r : ℕ) (θ : Params) (xa da dh : ℤ) :
    FA (r + 1) θ xa da dh =
      (∑ xh ∈ Finset.range (2 ^ (r + 1)), V (r + 1) θ xa xh da dh) /
        2 ^ (r + 1) := by
  unfold FA
  congr 1
  apply Finset.sum_congr rfl
  intro xh _
  by_cases h : (xa - xh) % 2 = 1
  · rw [if_pos h]
  · rw [if_neg h]
    exact (V_eq_zero_of_parity_eq r θ xa xh da dh (by omega)).symm

theorem FH_eq_sum (r : ℕ) (θ : Params) (xh da dh : ℤ) :
    FH (r + 1) θ xh da dh =
      (∑ xa ∈ Finset.range (2 ^ (r + 1)), V (r + 1) θ xa xh da dh) /
        2 ^ (r + 1) := by
  unfold FH
  congr 1
  apply Finset.sum_congr rfl
  intro xa _
  by_cases h : (xa - xh) % 2 = 1
  · rw [if_pos h]
  · rw [if_neg h]
    exact (V_eq_zero_of_parity_eq r θ xa xh da dh (by omega)).symm

/-- Base case `r = 1` of the marginal identity: `FA = lf(g, m)/2`,
independent of `xa, da, dh`. -/
theorem FA_one (θ : Params) (xa da dh : ℤ) : FA 1 θ xa da dh = leaf θ / 2 := by
  have h0 : (xa - (0 : ℤ)) % 2 = xa % 2 := by omega
  have h1 : (xa - (1 : ℤ)) % 2 = 1 - xa % 2 := by omega
  unfold FA
  norm_num [Finset.sum_range_succ, V_one, h0, h1]
  rcases bit_mem xa with h | h <;> simp [h] <;> ring

theorem FH_one (θ : Params) (xh da dh : ℤ) : FH 1 θ xh da dh = leaf θ / 2 := by
  have h0 : ((0 : ℤ) - xh) % 2 = xh % 2 := by omega
  have h1 : ((1 : ℤ) - xh) % 2 = 1 - xh % 2 := by omega
  unfold FH
  norm_num [Finset.sum_range_succ, V_one, h0, h1]
  rcases bit_mem xh with h | h <;> simp [h] <;> ring

theorem FA_one_eq_FH_one (θ : Params) (xa xh da dh da' dh' : ℤ) :
    FA 1 θ xa da dh = FH 1 θ xh da' dh' := by
  rw [FA_one, FH_one]

end AHMarginal
