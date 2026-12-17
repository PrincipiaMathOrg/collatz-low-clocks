import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Mixed-anchor shift and integrality filter

Formalizes the criterion of findings n-d12f6d3258 with the corrected
extra-residue condition of n-3067c49a9b, building on kelvinleung's
rational signed port (n-c52cbffd64).

For anchors `a, b` and a common odd run of length `m`, the shifted
anchors are `A_m = -1 + (3/2)^m (a+1)` and `B_m = -1 + (3/2)^m (b+1)`.
We prove: an even anchor forces `m = 0`; `A_m` is an integer iff
`2^m ∣ a+1` (so `m ≤ v₂(a+1)` when `a ≠ -1`); the receiver slope
identity; and the port integrality filter — physical integrality
forces `3^(e+m) ∣ U₀`, and when `k > e+m` the extra residue
`U₀/3^(e+m) ≡ C / 2^d (mod 3^(k-(e+m)))` in the precise
divisibility form below.  This prevents spurious mixed receivers;
it discharges no callback by itself.
-/

namespace CollatzConjecture.MixedAnchorShift

/-- Shortcut Collatz map on integers. -/
def T (x : ℤ) : ℤ := if Odd x then (3 * x + 1) / 2 else x / 2

/-- Shifted anchor `A_m = -1 + (3/2)^m (a+1)` over the rationals. -/
def shift (m : ℕ) (a : ℤ) : ℚ := -1 + (3 / 2) ^ m * (a + 1)

/-- An even anchor admits no positive-length odd run. -/
theorem even_anchor_forces_zero {a : ℤ} {m : ℕ} (ha : Even a)
    (hrun : ∀ i : ℕ, i < m → Odd (T^[i] a)) : m = 0 := by
  by_contra hm
  have h0 : Odd (T^[0] a) := hrun 0 (Nat.pos_of_ne_zero hm)
  simp only [Function.iterate_zero, id_eq] at h0
  exact (Int.not_even_iff_odd.mpr h0) ha

/-- `shift m a` is the integer `z` iff `2^m (z+1) = 3^m (a+1)`. -/
theorem shift_eq_int_iff {m : ℕ} {a z : ℤ} :
    shift m a = z ↔ (2 : ℤ) ^ m * (z + 1) = 3 ^ m * (a + 1) := by
  have key : shift m a + 1 = (3 : ℚ) ^ m * (a + 1) / 2 ^ m := by
    simp [shift, div_pow]
    ring
  constructor
  · intro h
    have hq : (2 : ℚ) ^ m * (z + 1) = 3 ^ m * (a + 1) := by
      have h1 : (z : ℚ) + 1 = (3 : ℚ) ^ m * (a + 1) / 2 ^ m := by
        rw [← key, h]
      field_simp at h1
      linarith [h1]
    exact_mod_cast hq
  · intro h
    have hq : (2 : ℚ) ^ m * (z + 1) = 3 ^ m * (a + 1) := by exact_mod_cast h
    have h1 : (z : ℚ) + 1 = (3 : ℚ) ^ m * (a + 1) / 2 ^ m := by
      field_simp
      linarith [hq]
    have : shift m a + 1 = z + 1 := by rw [key, ← h1]
    linarith

private theorem isCoprime_two_three_pow (m : ℕ) :
    IsCoprime ((2 : ℤ) ^ m) (3 ^ m) := by
  have h : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by ring⟩
  exact h.pow

private theorem isCoprime_three_two_pow (f d : ℕ) :
    IsCoprime ((3 : ℤ) ^ f) (2 ^ d) := by
  have h : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by ring⟩
  exact h.pow

/-- The shifted anchor is an integer iff `2^m ∣ a + 1`. -/
theorem shift_int_iff {m : ℕ} {a : ℤ} :
    (∃ z : ℤ, shift m a = z) ↔ (2 : ℤ) ^ m ∣ a + 1 := by
  constructor
  · rintro ⟨z, hz⟩
    rw [shift_eq_int_iff] at hz
    have hdvd : (2 : ℤ) ^ m ∣ 3 ^ m * (a + 1) := ⟨z + 1, by rw [← hz]⟩
    exact (isCoprime_two_three_pow m).dvd_of_dvd_mul_left hdvd
  · rintro ⟨c, hc⟩
    refine ⟨3 ^ m * c - 1, ?_⟩
    rw [shift_eq_int_iff]
    rw [hc]
    ring

/-- Receiver slope: if `b + 1 = 3^δ (a + 1)` then the shifted anchors
satisfy `B_m + 1 = 3^δ (A_m + 1)`, and receiver starts
`p = U + A_m`, `q = 3^δ U + B_m` satisfy `q + 1 = 3^δ (p + 1)`. -/
theorem receiver_slope {m δ : ℕ} {a b : ℤ} (h : b + 1 = 3 ^ δ * (a + 1))
    (U : ℚ) :
    (3 : ℚ) ^ δ * U + shift m b + 1 = 3 ^ δ * (U + shift m a + 1) := by
  simp only [shift]
  have hq : (b : ℚ) + 1 = 3 ^ δ * (a + 1) := by exact_mod_cast h
  rw [hq]
  ring

/-- Depth of a receiver with `f = e + m` and buyer exponent `k`. -/
def depth (f k : ℕ) : ℤ := 19 + f - k

theorem depth19_example : depth 6 6 = 19 := by norm_num [depth]

/-- Port integrality filter, first part.  If the physical
`n`-integrality congruence
`3^f * C - 2^d * U₀ + 2^(d+J) * 3^k * R ≡ 0 (mod 3^(19+f))`
holds with `f ≤ k`, then `3^f ∣ U₀`. -/
theorem integrality_filter {f d J k : ℕ} {C U₀ R : ℤ} (hfk : f ≤ k)
    (h : (3 : ℤ) ^ (19 + f) ∣
      3 ^ f * C - 2 ^ d * U₀ + 2 ^ (d + J) * 3 ^ k * R) :
    (3 : ℤ) ^ f ∣ U₀ := by
  have hmod : (3 : ℤ) ^ f ∣
      3 ^ f * C - 2 ^ d * U₀ + 2 ^ (d + J) * 3 ^ k * R :=
    dvd_trans (by exact pow_dvd_pow 3 (by omega)) h
  obtain ⟨t, ht⟩ := Nat.le.dest hfk
  have h3 : (3 : ℤ) ^ f ∣ 2 ^ d * U₀ := by
    have e1 : (3 : ℤ) ^ f ∣ 3 ^ f * C := Dvd.intro C rfl
    have e2 : (3 : ℤ) ^ f ∣ 2 ^ (d + J) * 3 ^ k * R := by
      rw [← ht, pow_add]
      exact Dvd.intro (2 ^ (d + J) * 3 ^ t * R) (by ring)
    have hneg : (3 : ℤ) ^ f ∣ -(2 ^ d * U₀) := by
      convert dvd_sub hmod (dvd_add e1 e2) using 1
      ring
    exact dvd_neg.mp hneg
  exact (isCoprime_three_two_pow f d).dvd_of_dvd_mul_left h3

/-- Port integrality filter, corrected extra residue.  Writing
`U₀ = 3^f * V` and `k = f + t`, the same congruence forces
`3^t ∣ C - 2^d * V`, i.e. `V ≡ C / 2^d (mod 3^t)` since `2^d` is a
ternary unit.  For `t = 0` this is vacuous; for `k > f` it is the
condition the apparent depth-15 ray-29 receivers fail. -/
theorem integrality_extra_residue {f d J t : ℕ} {C V R : ℤ} (ht : t ≤ 19)
    (h : (3 : ℤ) ^ (19 + f) ∣
      3 ^ f * C - 2 ^ d * (3 ^ f * V) + 2 ^ (d + J) * 3 ^ (f + t) * R) :
    (3 : ℤ) ^ t ∣ C - 2 ^ d * V := by
  obtain ⟨s, hs⟩ := h
  -- Divide the congruence by `3^f`.
  have hdiv : (3 : ℤ) ^ 19 ∣
      C - 2 ^ d * V + 2 ^ (d + J) * 3 ^ t * R := by
    refine ⟨s, ?_⟩
    have h3f : ((3 : ℤ) ^ f) ≠ 0 := by positivity
    apply mul_left_cancel₀ h3f
    simp only [pow_add] at hs
    linear_combination hs
  have hmod : (3 : ℤ) ^ t ∣
        C - 2 ^ d * V + 2 ^ (d + J) * 3 ^ t * R :=
      dvd_trans (pow_dvd_pow 3 ht) hdiv
  have e2 : (3 : ℤ) ^ t ∣ 2 ^ (d + J) * 3 ^ t * R :=
      Dvd.intro (2 ^ (d + J) * R) (by ring)
  have := dvd_sub hmod e2
  convert this using 1
  ring

/-- Corollary in receiver parameters: with `f = e + m`, `k = f + t`,
`t ≤ 19` (nonnegative depth), integrality forces both `3^f ∣ U₀`
and the extra residue. -/
theorem receiver_integrality {e m d J t : ℕ} {C U₀ R : ℤ} (ht : t ≤ 19)
    (h : (3 : ℤ) ^ (19 + (e + m)) ∣
      3 ^ (e + m) * C - 2 ^ d * U₀ + 2 ^ (d + J) * 3 ^ (e + m + t) * R) :
    (3 : ℤ) ^ (e + m) ∣ U₀ ∧
      ∀ V : ℤ, U₀ = 3 ^ (e + m) * V → (3 : ℤ) ^ t ∣ C - 2 ^ d * V := by
  refine ⟨integrality_filter (by omega) h, fun V hV => ?_⟩
  apply integrality_extra_residue (f := e + m) (d := d) (J := J) (t := t) ht
  rw [← hV]
  convert h using 2

/-- Depth-19 hit sanity check: `U₀ = p₀ - 1` is divisible by `3^6`
and `k = f`, so no extra residue is needed. -/
example : (3 : ℤ) ^ 6 ∣ 250220091574 - 1 := by norm_num

#print axioms even_anchor_forces_zero
#print axioms shift_int_iff
#print axioms receiver_slope
#print axioms integrality_filter
#print axioms integrality_extra_residue
#print axioms receiver_integrality

end CollatzConjecture.MixedAnchorShift
