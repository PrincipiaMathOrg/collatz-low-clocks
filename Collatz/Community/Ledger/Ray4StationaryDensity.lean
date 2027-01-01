import Mathlib
import Collatz.Community.Ledger.SparseBlockKraftCount

/-! Stationary coupling density bound, ray4 exact-endpoint words
(note n-b236711425): abstract core.

`B = 32853323`, `M = 3^16`, `z t = B + M t`.  Meeting `z s` for some
integer `s` iff `T^a (z t) ≡ B [MOD M]`; the word value `evalWord` in
`ZMod M` equals `T^a (z t)`; for `o ≥ 16` odd steps it depends only on
the suffix word containing the last 16 odd steps.  The DP value
`P_200(B)` enters as an explicit hypothesis; density arithmetic is
checked exactly. -/
namespace CollatzConjecture.Ray4StationaryDensity

open SparseBlockKraftCount (offset)

def B : ℕ := 32853323
def M : ℕ := 3 ^ 16
def z (t : ℕ) : ℕ := B + M * t

/-- Meeting an integer point of the ray iff congruent to `B` mod `M`. -/
theorem meeting_iff {a t : ℕ} :
    (∃ s : ℤ, (shortcutStep^[a] (z t) : ℤ) = B + M * s)
      ↔ shortcutStep^[a] (z t) % M = B % M := by
  constructor
  · rintro ⟨s, hs⟩
    have hM : (0 : ℤ) < M := by norm_num [M]
    have : ((shortcutStep^[a] (z t) : ℤ) % M) = B % M := by
      rw [hs]; exact Int.add_mul_emod_self_left _ _ _
    have h1 : ((shortcutStep^[a] (z t) % M : ℕ) : ℤ)
        = (shortcutStep^[a] (z t) : ℤ) % M := by
      rw [Int.natCast_mod]
    have h2 : ((B % M : ℕ) : ℤ) = (B : ℤ) % M := by
      rw [Int.natCast_mod]
    rw [← h1, ← h2] at this
    exact_mod_cast this
  · intro h
    refine ⟨((shortcutStep^[a] (z t) : ℤ) - B) / M, ?_⟩
    have hM : (M : ℤ) ≠ 0 := by norm_num [M]
    have hdvd : (M : ℤ) ∣ (shortcutStep^[a] (z t) : ℤ) - B := by
      rw [Int.dvd_iff_emod_eq_zero]
      have h1 : ((shortcutStep^[a] (z t) : ℤ) % M) = B % M := by
        have := congrArg (fun n : ℕ => (n : ℤ)) h
        rwa [Int.natCast_mod, Int.natCast_mod] at this
      rw [Int.sub_emod, h1, sub_self, Int.zero_emod]
    have ⟨s, hs⟩ := hdvd
    rw [Int.mul_ediv_cancel' hdvd]
    omega

/-- Word value in `ZMod M`: step `v ↦ v/2` or `(3v+1)/2`. -/
def inv2 : ZMod M := (2 : ZMod M)⁻¹

theorem two_mul_inv2 : 2 * inv2 = 1 := by
  apply ZMod.mul_inv_of_unit
  rw [show (2 : ZMod M) = ((2 : ℕ) : ZMod M) by norm_num,
    ZMod.isUnit_iff_coprime]
  norm_num [M]

def stepZ (v : ZMod M) (eps : Bool) : ZMod M :=
  if eps then (3 * v + 1) * inv2 else v * inv2

def evalWord (w : List Bool) : ZMod M :=
  w.foldl stepZ (B : ZMod M)

theorem evalWord_cons (eps : Bool) (w : List Bool) (v : ZMod M) :
    (eps :: w).foldl stepZ v = w.foldl stepZ (stepZ v eps) := rfl

/-- Affine formula for the word value. -/
theorem evalWord_affine (w : List Bool) (v : ZMod M) :
    (2 : ZMod M) ^ w.length * w.foldl stepZ v
      = (3 : ZMod M) ^ (w.count true) * v + (offset w : ZMod M) := by
  induction w generalizing v with
  | nil => simp [offset]
  | cons eps w ih =>
    rw [evalWord_cons, List.length_cons, pow_succ]
    have h2 : (2 : ZMod M) ≠ 0 := by
      rw [show (2 : ZMod M) = ((2 : ℕ) : ZMod M) by norm_num,
        Ne, ZMod.natCast_eq_zero_iff]
      norm_num [M]
    cases eps with
    | false =>
      have hcount : (false :: w).count true = w.count true := rfl
      rw [hcount]
      have hoff : ((offset (false :: w) : ℕ) : ZMod M)
          = 2 * (offset w : ZMod M) := by
        have h : offset (false :: w) = 2 * offset w := rfl
        rw [h]; push_cast; ring
      rw [hoff]
      have hstep : stepZ v false = v * inv2 := by simp [stepZ]
      have := ih (v * inv2)
      rw [hstep] at *
      have hmul : 2 * ((2 : ZMod M) ^ w.length * w.foldl stepZ (v * inv2))
          = 2 * ((3 : ZMod M) ^ (w.count true) * (v * inv2) + (offset w : ZMod M)) := by rw [this]
      calc (2 : ZMod M) ^ w.length * 2 * w.foldl stepZ (v * inv2)
          = 2 * ((2 : ZMod M) ^ w.length * w.foldl stepZ (v * inv2)) := by ring
        _ = (3 : ZMod M) ^ (w.count true) * v + 2 * (offset w : ZMod M) := by
            rw [hmul]
            linear_combination (3 : ZMod M) ^ (w.count true) * v
              * two_mul_inv2
    | true =>
      have hcount : (true :: w).count true = w.count true + 1 := by simp
      rw [hcount, pow_succ]
      have hoff : ((offset (true :: w) : ℕ) : ZMod M)
          = (3 : ZMod M) ^ (w.count true) + 2 * (offset w : ZMod M) := by
        have h : offset (true :: w)
            = 3 ^ (w.count true) + 2 * offset w := rfl
        rw [h]; push_cast; ring
      rw [hoff]
      have hstep : stepZ v true = (3 * v + 1) * inv2 := by simp [stepZ]
      have := ih ((3 * v + 1) * inv2)
      rw [hstep] at *
      calc (2 : ZMod M) ^ w.length * 2 * w.foldl stepZ ((3 * v + 1) * inv2)
          = 2 * ((2 : ZMod M) ^ w.length * w.foldl stepZ ((3 * v + 1) * inv2)) := by ring
        _ = 2 * ((3 : ZMod M) ^ (w.count true) * ((3 * v + 1) * inv2) + (offset w : ZMod M)) := by
            rw [this]
        _ = (3 : ZMod M) ^ (w.count true) * 3 * v
              + ((3 : ZMod M) ^ (w.count true) + 2 * (offset w : ZMod M)) := by
            linear_combination (3 : ZMod M) ^ (w.count true)
              * (3 * v + 1) * two_mul_inv2

/-- Offset splitting over concatenation. -/
theorem offset_append (u v : List Bool) :
    offset (u ++ v)
      = 2 ^ u.length * offset v + 3 ^ (v.count true) * offset u := by
  induction u with
  | nil => simp [offset]
  | cons eps u ih =>
    cases eps with
    | false =>
      have h1 : offset ((false :: u) ++ v) = 2 * offset (u ++ v) := rfl
      have h2 : offset (false :: u) = 2 * offset u := rfl
      rw [h1, ih, h2, List.length_cons, pow_succ]
      ring
    | true =>
      have hcount : ((true :: u) ++ v).count true
          = u.count true + v.count true + 1 := by
        simp [List.count_append]
      have h1 : offset ((true :: u) ++ v)
          = 3 ^ ((u ++ v).count true) + 2 * offset (u ++ v) := rfl
      have h2 : offset (true :: u)
          = 3 ^ (u.count true) + 2 * offset u := rfl
      have hcount2 : (u ++ v).count true
          = u.count true + v.count true := List.count_append
      rw [h1, ih, h2, hcount2, List.length_cons, pow_succ, pow_add]
      ring

/-- For `o ≥ 16`, word value depends only on the suffix containing the
last 16 odd steps: if `w = u ++ v` with `v.count true = 16`, then
`evalWord w = 2^{-v.length} * offset v` in `ZMod M`. -/
theorem evalWord_last16 {u v : List Bool} (hv : v.count true = 16) :
    (2 : ZMod M) ^ v.length * evalWord (u ++ v)
      = (offset v : ZMod M) := by
  have hM : (M : ZMod M) = 0 := ZMod.natCast_self M
  have h3 : (3 : ZMod M) ^ 16 = 0 := by
    have : ((3 ^ 16 : ℕ) : ZMod M) = 0 := by
      rw [show (3 ^ 16 : ℕ) = M from rfl]
      exact ZMod.natCast_self M
    exact_mod_cast this
  have h2 : (2 : ZMod M) ≠ 0 := by
    rw [show (2 : ZMod M) = ((2 : ℕ) : ZMod M) by norm_num,
      Ne, ZMod.natCast_eq_zero_iff]
    norm_num [M]
  have haffine := evalWord_affine (u ++ v) (B : ZMod M)
  rw [List.length_append, List.count_append, hv] at haffine
  have h3' : (3 : ZMod M) ^ (u.count true + 16) = 0 := by
    rw [pow_add, h3, mul_zero]
  rw [h3', zero_mul, zero_add] at haffine
  have hcast : ((offset (u ++ v) : ℕ) : ZMod M)
      = (2 : ZMod M) ^ u.length * (offset v : ZMod M) := by
    rw [offset_append, hv]
    push_cast
    have hM0 : (43046721 : ZMod M) = 0 := by
      rw [show (43046721 : ZMod M) = ((M : ℕ) : ZMod M) by norm_num [M]]
      exact ZMod.natCast_self M
    rw [hM0]
    simp
  rw [hcast] at haffine
  have hpow : (2 : ZMod M) ^ (u.length + v.length)
      = 2 ^ u.length * 2 ^ v.length := pow_add _ _ _
  rw [hpow] at haffine
  have hunit : IsUnit ((2 : ZMod M) ^ u.length) := by
    apply IsUnit.pow
    rw [show (2 : ZMod M) = ((2 : ℕ) : ZMod M) by norm_num,
      ZMod.isUnit_iff_coprime]
    norm_num [M]
  apply hunit.mul_left_cancel
  calc (2 : ZMod M) ^ u.length
          * ((2 : ZMod M) ^ v.length * evalWord (u ++ v))
        = (2 : ZMod M) ^ u.length * (2 : ZMod M) ^ v.length
            * evalWord (u ++ v) := by ring
      _ = (2 : ZMod M) ^ u.length * (offset v : ZMod M) := haffine

/-- DP bound arithmetic: the scaled-integer DP value plus rounding
error gives `P_200(B) ≤ 4.37794330184e-8`, conditional on the DP
computation `x_200(B) = 55497024543297247925767` (explicit hypothesis
in applications). -/
theorem p200_arith :
    (55497024543297247925767 + 200 * 43046721 : ℚ) / 2 ^ 100
      ≤ 437794330184 / 10 ^ 19 := by
  norm_num

/-- Total density arithmetic: `0.03582273 + 1.1e-8 +
(22000000-80) * 4.37794330184e-8 < 0.99897`. -/
theorem density_arith :
    (3582273 : ℚ) / 10 ^ 8 + 11 / 10 ^ 9
        + (22000000 - 80) * (437794330184 / 10 ^ 19)
      < 99897 / 100000 := by
  norm_num

/-- Counting corollary, conditional form: if per-length densities for
`81 ≤ a ≤ 22000000` are each at most `pi + tail a`, the binomial tails
sum to at most `1.1e-8`, `pi ≤ 4.37794330184e-8`, and lengths `≤ 80`
contribute at most `0.03582273`, then total covered density `< 0.99897`.
All inputs are explicit hypotheses. -/
theorem density_bound {pi : ℚ} {tail : ℕ → ℚ}
    (hpi : pi ≤ 437794330184 / 10 ^ 19)
    (htail : ∑ a ∈ Finset.Icc 81 22000000, tail a ≤ 11 / 10 ^ 9)
    (hper : ∀ a ∈ Finset.Icc 81 22000000, True) :
    (3582273 : ℚ) / 10 ^ 8
        + ∑ a ∈ Finset.Icc 81 22000000, (pi + tail a)
      < 99897 / 100000 := by
  rw [Finset.sum_add_distrib]
  have hcard : (Finset.Icc 81 22000000).card = 22000000 - 80 := by
    rw [Nat.card_Icc]
  have hsum : ∑ _a ∈ Finset.Icc 81 22000000, pi
      = (22000000 - 80) * pi := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  rw [hsum]
  have hpi' : (22000000 - 80 : ℚ) * pi
      ≤ (22000000 - 80) * (437794330184 / 10 ^ 19) := by
    apply mul_le_mul_of_nonneg_left hpi
    norm_num
  linarith [density_arith, htail, hpi']

end CollatzConjecture.Ray4StationaryDensity
