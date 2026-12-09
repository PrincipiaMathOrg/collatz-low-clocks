import Mathlib
import Collatz.Ledger.CycleSuffix

/-!
# Block-character units force surviving Collatz denominators

A supporting result for the existing Cycle denominator: Fourier route.
It concerns explicit legal block words, with no primitivity or rank-span
hypothesis and no external analytic estimate. Cantor column characters
are units modulo the entire homogeneous geometric factor, forcing
that factor to survive reduced-denominator cancellation up to the base
word numerator. The resulting denominator grows exponentially.

The Fourier parent remains open; this module creates no new route or
task and does not assert a global cycle exclusion or literature record.
-/

namespace CollatzConjecture.BlockUnit

def cantor : ℕ → List ℕ
  | 0 => [1]
  | J + 1 => cantor J ++ List.replicate (3 ^ J) 0 ++ cantor J

def height (J j : ℕ) : ℕ := (cantor J).getD (j % (3 ^ J)) 0

def base (u : List ℕ) (a : ℕ) : List ℕ := u ++ [a]

def block (u : List ℕ) (a h h' : ℕ) : List ℕ := u ++ [a + h' - h]

def prefixWord (u : List ℕ) (a : ℕ) (h : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => prefixWord u a h n ++ block u a (h n) (h (n + 1))

def word (u : List ℕ) (a J : ℕ) : List ℕ :=
  prefixWord u a (height J) (3 ^ J)

def geometric (A B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => B * geometric A B n + A ^ n

def weightedSum (A B : ℕ) (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => B * weightedSum A B h n + A ^ n * 2 ^ h n

def characterSum {R : Type*} [CommRing R] (J : ℕ) (z : R) : R :=
  ∑ j ∈ Finset.range (3 ^ J), (2 : R) ^ height J j * z ^ j

end CollatzConjecture.BlockUnit

namespace CollatzConjecture.BlockUnit

open Finset

theorem cantor_length (J : ℕ) : (cantor J).length = 3 ^ J := by
  induction J with
  | zero => simp [cantor]
  | succ J ih => simp [cantor, ih, pow_succ]; omega

theorem cantor_binary (J a : ℕ) (ha : a ∈ cantor J) : a = 0 ∨ a = 1 := by
  induction J with
  | zero => right; simpa [cantor] using ha
  | succ J ih =>
    simp only [cantor, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact ih ha
    · left
      simp only [List.mem_replicate] at ha
      omega
    · exact ih ha

theorem height_binary (J j : ℕ) : height J j = 0 ∨ height J j = 1 := by
  unfold height
  have hj : j % 3 ^ J < (cantor J).length := by
    rw [cantor_length]
    exact Nat.mod_lt _ (by positivity)
  rw [List.getD_eq_getElem _ _ hj]
  exact cantor_binary J _ (List.getElem_mem hj)

theorem height_le_one (J j : ℕ) : height J j ≤ 1 := by
  rcases height_binary J j with h | h <;> omega

private theorem cantor_getD_zero (J : ℕ) : (cantor J).getD 0 0 = 1 := by
  induction J with
  | zero => simp [cantor]
  | succ J ih =>
    rw [cantor, List.append_assoc,
      List.getD_append _ _ _ _ (by rw [cantor_length]; positivity)]
    exact ih

theorem height_zero (J : ℕ) : height J 0 = 1 := by
  simpa only [height, Nat.zero_mod] using cantor_getD_zero J

theorem height_final (J : ℕ) : height J (3 ^ J) = 1 := by
  simpa only [height, Nat.mod_self, Nat.zero_mod] using height_zero J

theorem height_periodic (J j : ℕ) : height J (j + 3 ^ J) = height J j := by
  simp [height]

private def listEval {R : Type*} [CommRing R] (z : R) : List ℕ → R
  | [] => 0
  | a :: u => (a : R) + z * listEval z u

private theorem listEval_append {R : Type*} [CommRing R] (z : R)
    (u v : List ℕ) : listEval z (u ++ v) = listEval z u + z ^ u.length * listEval z v := by
  induction u with
  | nil => simp [listEval]
  | cons a u ih => simp only [List.cons_append, listEval, ih, List.length_cons, pow_succ]; ring

private theorem listEval_replicate_zero {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    listEval z (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp [listEval]
  | succ n ih => simp [List.replicate_succ, listEval, ih]

private theorem listEval_eq_sum {R : Type*} [CommRing R] (z : R) (u : List ℕ) :
    listEval z u = ∑ i ∈ range u.length, (u.getD i 0 : R) * z ^ i := by
  induction u with
  | nil => simp [listEval]
  | cons a u ih =>
    simp only [List.length_cons, sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, pow_zero, mul_one, listEval, ih, pow_succ]
    simp only [mul_sum, add_comm]
    congr 1
    apply sum_congr rfl
    intros
    ring

private theorem cantor_eval_succ {R : Type*} [CommRing R] (z : R) (J : ℕ) :
    listEval z (cantor (J + 1)) = listEval z (cantor J) * (1 + z ^ (2 * 3 ^ J)) := by
  simp only [cantor, List.append_assoc, listEval_append, cantor_length,
    listEval_replicate_zero, List.length_replicate, zero_add]
  rw [show 2 * 3 ^ J = 3 ^ J + 3 ^ J by omega, pow_add]
  ring

private theorem one_add_isUnit_of_odd_power {R : Type*} [CommRing R]
    (n : ℕ) (hn : Odd n) (v : R) (hv : v ^ n = 1) (h2 : IsUnit (2 : R)) :
    IsUnit (1 + v) := by
  have hg := geom_sum_mul_neg (-v) n
  have he : (1 + v) * (∑ i ∈ range n, (-v) ^ i) = 2 := by
    calc
      _ = (∑ i ∈ range n, (-v) ^ i) * (1 - -v) := by ring
      _ = 1 - (-v) ^ n := hg
      _ = 2 := by rw [hn.neg_pow, hv]; ring
  apply isUnit_of_mul_isUnit_left
  rwa [he]

private theorem cantor_eval_isUnit {R : Type*} [CommRing R]
    (n : ℕ) (hn : Odd n) (z : R) (hz : z ^ n = 1) (h2 : IsUnit (2 : R))
    (J : ℕ) : IsUnit (listEval z (cantor J)) := by
  induction J with
  | zero => simp [cantor, listEval]
  | succ J ih =>
    rw [cantor_eval_succ]
    apply ih.mul
    apply one_add_isUnit_of_odd_power n hn _ _ h2
    rw [← pow_mul, Nat.mul_comm (2 * 3 ^ J) n, pow_mul, hz, one_pow]

/-- At a zero of the geometric sum, the binary-height character sum is the
Cantor polynomial. Every Cantor factor is a unit because its order divides
the odd number `3 ^ J` and 2 is invertible. -/
theorem characterSum_isUnit {R : Type*} [CommRing R] (J : ℕ) (z : R)
    (hz : z ^ (3 ^ J) = 1)
    (hgeo : ∑ j ∈ range (3 ^ J), z ^ j = 0) (h2 : IsUnit (2 : R)) :
    IsUnit (characterSum J z) := by
  have he : characterSum J z = listEval z (cantor J) := by
    unfold characterSum
    calc
      _ = ∑ j ∈ range (3 ^ J), (1 + ((cantor J).getD j 0 : R)) * z ^ j := by
        apply sum_congr rfl
        intro j hj
        have hget : height J j = (cantor J).getD j 0 := by
          rw [height, Nat.mod_eq_of_lt (mem_range.mp hj)]
        rw [← hget]
        rcases height_binary J j with h | h <;> rw [h] <;> norm_num
      _ = (∑ j ∈ range (3 ^ J), z ^ j) +
          ∑ j ∈ range (3 ^ J), ((cantor J).getD j 0 : R) * z ^ j := by
        simp_rw [add_mul, one_mul]
        exact sum_add_distrib
      _ = listEval z (cantor J) := by
        rw [hgeo, zero_add, listEval_eq_sum, cantor_length]
  rw [he]
  exact cantor_eval_isUnit (3 ^ J) (Odd.pow (by decide : Odd (3 : ℕ))) z hz h2 J

end CollatzConjecture.BlockUnit

namespace CollatzConjecture.BlockUnit

theorem block_length (u : List ℕ) (a s t : ℕ) :
    (block u a s t).length = u.length + 1 := by
  simp [block]

theorem block_sum (u : List ℕ) {a s t : ℕ} (ha : 2 ≤ a) (hs : s ≤ 1) :
    (block u a s t).sum + s = u.sum + a + t := by
  simp only [block, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

theorem block_positive {u : List ℕ} {a s t : ℕ}
    (hu : ∀ x ∈ u, 0 < x) (ha : 2 ≤ a) (hs : s ≤ 1) :
    ∀ x ∈ block u a s t, 0 < x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hu x hx
  · have he : x = a + t - s := List.mem_singleton.mp hx
    omega

/-- The last exponent of a block does not enter its affine numerator. -/
theorem block_wordNumerator (u : List ℕ) (a s t : ℕ) :
    wordNumerator (block u a s t) = wordNumerator (base u a) := by
  simp [block, base, wordNumerator_append, wordNumerator]

/-- The constructed word has the full number of entries of its blocks. -/
theorem prefixWord_length (u : List ℕ) (a : ℕ) (h : ℕ → ℕ) (n : ℕ) :
    (prefixWord u a h n).length = n * (u.length + 1) := by
  induction n with
  | zero => simp [prefixWord]
  | succ n ih =>
    simp only [prefixWord, List.length_append, block_length, ih, Nat.add_mul, Nat.one_mul]

/-- Height changes telescope exactly in the actual exponent sum. -/
theorem prefixWord_sum (u : List ℕ) {a : ℕ} {h : ℕ → ℕ}
    (ha : 2 ≤ a) (hh : ∀ j, h j ≤ 1) (n : ℕ) :
    (prefixWord u a h n).sum + h 0 = n * (u.sum + a) + h n := by
  induction n with
  | zero => simp [prefixWord]
  | succ n ih =>
    have hb := block_sum (t := h (n + 1)) u ha (hh n)
    simp only [prefixWord, List.sum_append, Nat.add_mul, Nat.one_mul]
    omega

/-- All exponents of the constructed word are positive. -/
theorem prefixWord_positive {u : List ℕ} {a : ℕ} {h : ℕ → ℕ}
    (hu : ∀ x ∈ u, 0 < x) (ha : 2 ≤ a) (hh : ∀ j, h j ≤ 1) (n : ℕ) :
    ∀ x ∈ prefixWord u a h n, 0 < x := by
  induction n with
  | zero => simp [prefixWord]
  | succ n ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · exact block_positive hu ha (hh n) x hx

/-- The accepted append formula identifies the numerator with the weighted
block sum.  The initial height factor and every intermediate height remain
explicit, so no different affine word or offset convention is substituted. -/
theorem prefixWord_wordNumerator (u : List ℕ) {a : ℕ} {h : ℕ → ℕ}
    (ha : 2 ≤ a) (hh : ∀ j, h j ≤ 1) (n : ℕ) :
    2 ^ h 0 * wordNumerator (prefixWord u a h n) =
      wordNumerator (base u a) * weightedSum (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) h n := by
  induction n with
  | zero => simp [prefixWord, wordNumerator, weightedSum]
  | succ n ih =>
    have hs := prefixWord_sum u ha hh n
    have hp : 2 ^ h 0 * 2 ^ (prefixWord u a h n).sum =
        (2 ^ (u.sum + a)) ^ n * 2 ^ h n := by
      rw [← pow_add, Nat.add_comm (h 0), hs, pow_add,
        Nat.mul_comm n (u.sum + a), pow_mul]
    simp only [prefixWord, wordNumerator_append, block_length, block_wordNumerator, weightedSum]
    calc
      _ = 3 ^ (u.length + 1) * (2 ^ h 0 * wordNumerator (prefixWord u a h n)) +
          wordNumerator (base u a) * (2 ^ h 0 * 2 ^ (prefixWord u a h n).sum) := by ring
      _ = _ := by rw [ih, hp]; ring

/-- Equal endpoint heights give the exact base-block exponent sum. -/
theorem prefixWord_sum_of_closed (u : List ℕ) {a : ℕ} {h : ℕ → ℕ}
    (ha : 2 ≤ a) (hh : ∀ j, h j ≤ 1) (n : ℕ) (hclosed : h n = h 0) :
    (prefixWord u a h n).sum = n * (u.sum + a) := by
  have hs := prefixWord_sum u ha hh n
  omega

/-- The signed denominator is the exact difference of the block powers. -/
theorem prefixWord_cycleDenominator (u : List ℕ) {a : ℕ} {h : ℕ → ℕ}
    (ha : 2 ≤ a) (hh : ∀ j, h j ≤ 1) (n : ℕ) (hclosed : h n = h 0) :
    cycleDenominator (prefixWord u a h n) =
      ((2 : ℤ) ^ (u.sum + a)) ^ n - ((3 : ℤ) ^ (u.length + 1)) ^ n := by
  simp only [cycleDenominator, prefixWord_length, prefixWord_sum_of_closed u ha hh n hclosed,
    Nat.mul_comm n (u.sum + a), Nat.mul_comm n (u.length + 1), pow_mul]

/-- The natural denominator uses the same actual exponent sum and length. -/
theorem prefixWord_cycleDenominatorNat (u : List ℕ) {a : ℕ} {h : ℕ → ℕ}
    (ha : 2 ≤ a) (hh : ∀ j, h j ≤ 1) (n : ℕ) (hclosed : h n = h 0) :
    cycleDenominatorNat (prefixWord u a h n) =
      (2 ^ (u.sum + a)) ^ n - (3 ^ (u.length + 1)) ^ n := by
  simp only [cycleDenominatorNat, prefixWord_length, prefixWord_sum_of_closed u ha hh n hclosed,
    Nat.mul_comm n (u.sum + a), Nat.mul_comm n (u.length + 1), pow_mul]

/-- For a nonempty closed height schedule, a contracting base multiplier
forces the signed denominator of this actual constructed word to be positive. -/
theorem prefixWord_cycleDenominator_pos (u : List ℕ) {a : ℕ} {h : ℕ → ℕ}
    (ha : 2 ≤ a) (hh : ∀ j, h j ≤ 1) (n : ℕ) (hn : 0 < n)
    (hclosed : h n = h 0) (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    0 < cycleDenominator (prefixWord u a h n) := by
  have hp := Nat.pow_lt_pow_left hgap hn.ne'
  have hp' : (3 : ℕ) ^ (n * (u.length + 1)) < 2 ^ (n * (u.sum + a)) := by
    simpa only [← pow_mul, Nat.mul_comm (u.length + 1) n, Nat.mul_comm (u.sum + a) n] using hp
  unfold cycleDenominator
  rw [prefixWord_length, prefixWord_sum_of_closed u ha hh n hclosed]
  apply sub_pos.mpr
  exact_mod_cast hp'

end CollatzConjecture.BlockUnit

namespace CollatzConjecture.BlockUnit

open Finset

/-- Homogeneous geometric telescoping in an arbitrary commutative ring. -/
theorem geometric_cast_mul_sub {R : Type*} [CommRing R] (A B n : ℕ) :
    ((A:R)-(B:R))*(geometric A B n:R) = (A:R)^n-(B:R)^n := by
  induction n with
  | zero => simp [geometric]
  | succ n ih =>
    simp only [geometric, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ]
    calc
      _ = (B:R)*(((A:R)-(B:R))*(geometric A B n:R)) +
          ((A:R)-(B:R))*(A:R)^n := by ring
      _ = _ := by rw [ih]; ring

/-- Multiplying by one extra power of B clears the common denominator of the
character evaluation. No inverse, nonzero or characteristic assumption is
needed in this polynomial identity. -/
theorem weightedSum_cast_mul {R : Type*} [CommRing R] (A B : ℕ) (h : ℕ → ℕ)
    (n : ℕ) (z : R) (hA : (A:R)=z*(B:R)) :
    (B:R)*(weightedSum A B h n:R) =
      (B:R)^n*∑ j ∈ range n, (2:R)^h j*z^j := by
  induction n with
  | zero => simp [weightedSum]
  | succ n ih =>
    simp only [weightedSum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      sum_range_succ, pow_succ]
    calc
      _ = (B:R)*((B:R)*(weightedSum A B h n:R)) +
          (B:R)*(A:R)^n*(2:R)^h n := by ring
      _ = (B:R)*((B:R)^n*∑ j ∈ range n, (2:R)^h j*z^j) +
          (B:R)*(z*(B:R))^n*(2:R)^h n := by rw [ih,hA]
      _ = _ := by rw [mul_pow]; ring

theorem weightedSum_zero_eq_geometric (A B n : ℕ) :
    weightedSum A B (fun _ => 0) n = geometric A B n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [weightedSum, geometric, ih]

theorem geometric_cast_mul {R : Type*} [CommRing R] (A B n : ℕ)
    (z : R) (hA : (A:R)=z*(B:R)) :
    (B:R)*(geometric A B n:R) = (B:R)^n*∑ j ∈ range n, z^j := by
  simpa [weightedSum_zero_eq_geometric] using
    weightedSum_cast_mul A B (fun _ => 0) n z hA

private theorem cancellation_of_unit_test (A B W N D b J : ℕ)
    (hGdiv : geometric A B (3^J) ∣ D)
    (h2 : Nat.Coprime (geometric A B (3^J)) 2)
    (hB : Nat.Coprime (geometric A B (3^J)) B)
    (hcancel : D ∣ b*N)
    (hnum : 2*N=W*weightedSum A B (height J) (3^J))
    (hunit : ∀ z : ZMod (geometric A B (3^J)), z^(3^J)=1 →
      (∑ j ∈ range (3^J), z^j)=0 → IsUnit (2:ZMod (geometric A B (3^J))) →
      IsUnit (characterSum J z)) :
    geometric A B (3^J) ∣ b*W := by
  let G := geometric A B (3^J)
  let R := ZMod G
  have hBunit : IsUnit (B:R) := (ZMod.isUnit_iff_coprime B G).mpr hB.symm
  have h2unit : IsUnit (2:R) := (ZMod.isUnit_iff_coprime 2 G).mpr h2.symm
  let β : Rˣ := ZMod.unitOfCoprime B hB.symm
  have hβ : (↑β:R)=(B:R) := ZMod.coe_unitOfCoprime B hB.symm
  let z : R := (A:R)*↑(β⁻¹)
  have hA : (A:R)=z*(B:R) := by
    dsimp [z]
    rw [← hβ]
    simp [mul_assoc]
  have hGzero : (G:R)=0 := (ZMod.natCast_eq_zero_iff G G).mpr (dvd_refl G)
  have htel := geometric_cast_mul_sub (R:=R) A B (3^J)
  change ((A:R)-(B:R))*(G:R)=(A:R)^(3^J)-(B:R)^(3^J) at htel
  rw [hGzero,mul_zero] at htel
  have hpow : (A:R)^(3^J)=(B:R)^(3^J) := sub_eq_zero.mp htel.symm
  have hz : z^(3^J)=1 := by
    apply (IsUnit.pow (3^J) hBunit).mul_left_cancel
    calc
      _ = (z*(B:R))^(3^J) := by rw [mul_pow]; ring
      _ = (A:R)^(3^J) := by rw [← hA]
      _ = (B:R)^(3^J)*1 := by rw [hpow,mul_one]
  have hgeom := geometric_cast_mul (R:=R) A B (3^J) z hA
  change (B:R)*(G:R)=(B:R)^(3^J)*∑ j ∈ range (3^J), z^j at hgeom
  rw [hGzero,mul_zero] at hgeom
  have hgeo : (∑ j ∈ range (3^J), z^j)=0 := by
    apply (IsUnit.pow (3^J) hBunit).mul_left_cancel
    simpa only [mul_zero] using hgeom.symm
  have hchar : IsUnit (characterSum J z) := hunit z hz hgeo h2unit
  have hw : (B:R)*(weightedSum A B (height J) (3^J):R) =
      (B:R)^(3^J)*characterSum J z := by
    simpa only [characterSum] using
      weightedSum_cast_mul A B (height J) (3^J) z hA
  have hnr : (2:R)*(N:R)=(W:R)*(weightedSum A B (height J) (3^J):R) := by
    have hncast := congrArg (fun x : ℕ => (x:R)) hnum
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hncast
  have hbN : (b:R)*(N:R)=0 := by
    have hdvd : G ∣ b*N := hGdiv.trans hcancel
    have hnzero := (ZMod.natCast_eq_zero_iff (b*N) G).mpr hdvd
    simpa only [Nat.cast_mul] using hnzero
  have hzero : ((b:R)*(W:R))*((B:R)^(3^J)*characterSum J z)=0 := by
    calc
      _ = (b:R)*(W:R)*((B:R)*(weightedSum A B (height J) (3^J):R)) := by rw [hw]
      _ = (B:R)*((b:R)*((W:R)*(weightedSum A B (height J) (3^J):R))) := by ring
      _ = (B:R)*((b:R)*((2:R)*(N:R))) := by rw [hnr]
      _ = (2:R)*(B:R)*((b:R)*(N:R)) := by ring
      _ = 0 := by rw [hbN,mul_zero]
  have hbW : (b:R)*(W:R)=0 :=
    ((IsUnit.pow (3^J) hBunit).mul hchar).mul_left_eq_zero.mp hzero
  apply (ZMod.natCast_eq_zero_iff (b*W) G).mp
  simpa only [Nat.cast_mul] using hbW

/-- The geometric block divisor cancels from the actual word numerator using
the universal unit property of the Cantor-height character sum.  The modulus
may be composite, and no field or prime-power assumption is used. -/
theorem geometric_dvd_mul_of_numerator (A B W N D b J : ℕ)
    (hGdiv : geometric A B (3^J) ∣ D)
    (h2 : Nat.Coprime (geometric A B (3^J)) 2)
    (hB : Nat.Coprime (geometric A B (3^J)) B)
    (hcancel : D ∣ b*N)
    (hnum : 2*N=W*weightedSum A B (height J) (3^J)) :
    geometric A B (3^J) ∣ b*W := by
  exact cancellation_of_unit_test A B W N D b J hGdiv h2 hB hcancel hnum
    (fun z hz hgeo h2unit => characterSum_isUnit J z hz hgeo h2unit)


end CollatzConjecture.BlockUnit

/-!
# Arithmetic size bounds for the block-unit Fourier family

The numerator construction and the block divisibility are separate inputs.
This file proves their exact geometric-factor and denominator consequences.
-/

namespace CollatzConjecture.BlockUnit

theorem geometric_mul_sub_add {A B : ℕ} (hBA : B ≤ A) (g : ℕ) :
    (A - B) * geometric A B g + B ^ g = A ^ g := by
  induction g with
  | zero => simp [geometric]
  | succ g ih =>
    calc
      (A - B) * geometric A B (g + 1) + B ^ (g + 1) =
          B * ((A - B) * geometric A B g + B ^ g) + (A - B) * A ^ g := by
        rw [geometric, pow_succ]
        ring
      _ = B * A ^ g + (A - B) * A ^ g := by rw [ih]
      _ = A ^ g * (A - B + B) := by ring
      _ = A ^ (g + 1) := by rw [Nat.sub_add_cancel hBA, pow_succ]

theorem geometric_mul_sub {A B : ℕ} (hBA : B ≤ A) (g : ℕ) :
    (A - B) * geometric A B g = A ^ g - B ^ g := by
  have h := geometric_mul_sub_add hBA g
  omega

theorem geometric_dvd_pow_sub {A B : ℕ} (hBA : B ≤ A) (g : ℕ) :
    geometric A B g ∣ A ^ g - B ^ g := by
  refine ⟨A - B, ?_⟩
  exact (geometric_mul_sub hBA g).symm.trans (Nat.mul_comm _ _)

theorem geometric_pos {A B g : ℕ} (hA : 0 < A) (hg : 0 < g) :
    0 < geometric A B g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  unfold geometric
  positivity

theorem geometric_gt_pow {A B g : ℕ} (hA : 0 < A) (hB : 0 < B) (hg : 2 ≤ g) :
    A ^ (g - 1) < geometric A B g := by
  have hp : 0 < B * geometric A B (g - 1) :=
    Nat.mul_pos hB (geometric_pos hA (by omega))
  have he : geometric A B g = B * geometric A B (g - 1) + A ^ (g - 1) := by
    calc
      geometric A B g = geometric A B ((g - 1) + 1) := by congr 1; omega
      _ = _ := rfl
  rw [he]
  omega

/-- The geometric divisor yields an exponential denominator bound. Positivity
of `b` is essential: every positive divisor also divides `0 * W`. -/
theorem denominator_exp_lower_strong {p q g W b : ℕ}
    (hpq : q ≤ p) (_hq : 0 < q) (hg : 3 ≤ g) (hW : 0 < W)
    (hWcap : W < 2 ^ (p - q) * 3 ^ q) (hcontract : (3 : ℕ) ^ q < 2 ^ p)
    (hb : 0 < b) (hdiv : geometric (2 ^ p) (3 ^ q) g ∣ b * W) :
    (2 : ℕ) ^ ((g - 3) * p + q) < b := by
  have hW2 : W * 2 ^ q < (2 ^ p) * (3 ^ q) := by
    calc
      W * 2 ^ q < (2 ^ (p - q) * 3 ^ q) * 2 ^ q :=
        Nat.mul_lt_mul_of_pos_right hWcap (by positivity)
      _ = (2 ^ (p - q) * 2 ^ q) * 3 ^ q := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hpq]
  have hWsq : W * 2 ^ q < (2 ^ p) * (2 ^ p) :=
    hW2.trans (Nat.mul_lt_mul_of_pos_left hcontract (by positivity))
  have hsmall : W * (2 : ℕ) ^ ((g - 3) * p + q) < (2 ^ p) ^ (g - 1) := by
    calc
      W * (2 : ℕ) ^ ((g - 3) * p + q) =
          (W * 2 ^ q) * (2 ^ p) ^ (g - 3) := by
        rw [pow_add, ← pow_mul]
        rw [Nat.mul_comm p (g - 3)]
        ring
      _ < ((2 ^ p) * (2 ^ p)) * (2 ^ p) ^ (g - 3) :=
        Nat.mul_lt_mul_of_pos_right hWsq (by positivity)
      _ = (2 ^ p) ^ (g - 1) := by
        rw [← pow_two, ← pow_add]
        congr 1
        omega
  have hgeom : (2 ^ p) ^ (g - 1) < geometric (2 ^ p) (3 ^ q) g :=
    geometric_gt_pow (by positivity) (by positivity) (by omega)
  have hdvd : geometric (2 ^ p) (3 ^ q) g ≤ b * W :=
    Nat.le_of_dvd (Nat.mul_pos hb hW) hdiv
  have hm : W * (2 : ℕ) ^ ((g - 3) * p + q) < W * b := by
    simpa only [Nat.mul_comm b W] using (hsmall.trans hgeom).trans_le hdvd
  exact (Nat.mul_lt_mul_left hW).mp hm

theorem denominator_exp_lower {p q g W b : ℕ}
    (hpq : q ≤ p) (hq : 0 < q) (hg : 3 ≤ g) (hW : 0 < W)
    (hWcap : W < 2 ^ (p - q) * 3 ^ q) (hcontract : (3 : ℕ) ^ q < 2 ^ p)
    (hb : 0 < b) (hdiv : geometric (2 ^ p) (3 ^ q) g ∣ b * W) :
    (2 : ℕ) ^ ((g - 2) * q) < b := by
  have hstrong := denominator_exp_lower_strong hpq hq hg hW hWcap hcontract hb hdiv
  have he : (g - 2) * q ≤ (g - 3) * p + q := by
    have hsplit : g - 2 = (g - 3) + 1 := by omega
    rw [hsplit]
    nlinarith
  exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he).trans_lt hstrong

/-- Clearing the actual reduced denominator always makes the cycle numerator
divisible by the full natural return denominator. No integrality premise is used. -/
theorem cycle_denominator_dvd_den_mul_numerator (w : List ℕ)
    (hd : 0 < cycleDenominator w) :
    cycleDenominatorNat w ∣ (cycleRoot w).den * wordNumerator w := by
  rw [cycleRoot_den w hd]
  obtain ⟨z, hz⟩ := Nat.gcd_dvd_right (cycleDenominatorNat w) (wordNumerator w)
  refine ⟨z, ?_⟩
  calc
    cycleDenominatorNat w / (cycleDenominatorNat w).gcd (wordNumerator w) *
        wordNumerator w =
      cycleDenominatorNat w / (cycleDenominatorNat w).gcd (wordNumerator w) *
        ((cycleDenominatorNat w).gcd (wordNumerator w) * z) :=
      congrArg (fun n =>
        cycleDenominatorNat w / (cycleDenominatorNat w).gcd (wordNumerator w) * n) hz
    _ = (cycleDenominatorNat w / (cycleDenominatorNat w).gcd (wordNumerator w) *
        (cycleDenominatorNat w).gcd (wordNumerator w)) * z := by ring
    _ = cycleDenominatorNat w * z := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]


end CollatzConjecture.BlockUnit

namespace CollatzConjecture.BlockUnit

theorem word_length (u : List ℕ) (a J : ℕ) :
    (word u a J).length = 3 ^ J * (u.length + 1) :=
  prefixWord_length u a (height J) (3 ^ J)

theorem word_sum (u : List ℕ) {a : ℕ} (J : ℕ) (ha : 2 ≤ a) :
    (word u a J).sum = 3 ^ J * (u.sum + a) := by
  have h := prefixWord_sum u ha (height_le_one J) (3 ^ J)
  rw [height_zero, height_final] at h
  exact Nat.add_right_cancel h

theorem word_positive {u : List ℕ} {a : ℕ} (J : ℕ)
    (hu : ∀ x ∈ u, 0 < x) (ha : 2 ≤ a) : ∀ x ∈ word u a J, 0 < x :=
  prefixWord_positive hu ha (height_le_one J) (3 ^ J)

theorem word_cycleDenominator_pos (u : List ℕ) {a : ℕ} (J : ℕ) (ha : 2 ≤ a)
    (hshape : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    0 < cycleDenominator (word u a J) := by
  apply prefixWord_cycleDenominator_pos u ha (height_le_one J) (3 ^ J)
    (by positivity) _ hshape
  rw [height_final, height_zero]

theorem word_cycleDenominatorNat (u : List ℕ) {a : ℕ} (J : ℕ) (ha : 2 ≤ a) :
    cycleDenominatorNat (word u a J) =
      (2 ^ (u.sum + a)) ^ (3 ^ J) - (3 ^ (u.length + 1)) ^ (3 ^ J) := by
  unfold cycleDenominatorNat
  rw [word_sum u J ha, word_length]
  simp only [← pow_mul, Nat.mul_comm]

theorem word_numerator_identity (u : List ℕ) {a : ℕ} (J : ℕ) (ha : 2 ≤ a) :
    2 * wordNumerator (word u a J) =
      wordNumerator (base u a) *
        weightedSum (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) (height J) (3 ^ J) := by
  simpa only [word, height_zero, pow_one] using
    prefixWord_wordNumerator u ha (height_le_one J) (3 ^ J)

/-- A complete geometric factor survives cancellation except for the actual
base-block numerator. No primitivity or coprimality of the shape is assumed. -/
theorem geometric_factor_dvd_den_mul_baseNumerator (u : List ℕ) {a : ℕ}
    (J : ℕ) (ha : 2 ≤ a)
    (hshape : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    geometric (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) (3 ^ J) ∣
      (cycleRoot (word u a J)).den * wordNumerator (base u a) := by
  let w := word u a J
  let G := geometric (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) (3 ^ J)
  have hd : 0 < cycleDenominator w := word_cycleDenominator_pos u J ha hshape
  have hGD : G ∣ cycleDenominatorNat w := by
    rw [word_cycleDenominatorNat u J ha]
    exact geometric_dvd_pow_sub hshape.le (3 ^ J)
  have hG2 : Nat.Coprime G 2 :=
    ((cycleDenominatorNat_coprime_two w hd).of_dvd_right hGD).symm
  have hG3 : Nat.Coprime G 3 :=
    ((cycleDenominatorNat_coprime_three w hd).of_dvd_right hGD).symm
  exact geometric_dvd_mul_of_numerator
    (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) (wordNumerator (base u a))
    (wordNumerator w) (cycleDenominatorNat w) (cycleRoot w).den J
    hGD hG2 (hG3.pow_right (u.length + 1))
    (cycle_denominator_dvd_den_mul_numerator w hd) (word_numerator_identity u J ha)

/-- An unconditional exponential lower bound for the actual reduced root
denominator of every word in the constructed family. -/
theorem denominator_exp_bound {u : List ℕ} {a J : ℕ}
    (hu : ∀ x ∈ u, 0 < x) (ha : 2 ≤ a) (hJ : 0 < J)
    (hshape : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    2 ^ ((3 ^ J - 2) * (u.length + 1)) < (cycleRoot (word u a J)).den := by
  have hbase : ∀ x ∈ base u a, 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hu x hx
    · have hx' := List.mem_singleton.mp hx
      omega
  have hqp : u.length + 1 ≤ u.sum + a := by
    by_contra! h
    have h2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h.le
    have h3 := Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) (u.length + 1)
    exact (not_le_of_gt hshape) (h2.trans h3)
  have hg : 3 ≤ 3 ^ J := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hJ : 3 ^ 1 ≤ 3 ^ J)
  have hW : 0 < wordNumerator (base u a) := wordNumerator_pos (by simp [base])
  have hcap := wordNumerator_lt_pow_excess (base u a) hbase
  simp only [base, List.length_append, List.length_singleton, List.sum_append,
    List.sum_singleton] at hcap
  exact denominator_exp_lower hqp (by omega) hg hW hcap hshape
    (cycleRoot (word u a J)).den_pos
    (geometric_factor_dvd_den_mul_baseNumerator u J ha hshape)

theorem denominator_gt_one {u : List ℕ} {a J : ℕ}
    (hu : ∀ x ∈ u, 0 < x) (ha : 2 ≤ a) (hJ : 0 < J)
    (hshape : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    1 < (cycleRoot (word u a J)).den := by
  have h := denominator_exp_bound hu ha hJ hshape
  exact lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) h

theorem no_integral_root {u : List ℕ} {a J : ℕ}
    (hu : ∀ x ∈ u, 0 < x) (ha : 2 ≤ a) (hJ : 0 < J)
    (hshape : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    (cycleRoot (word u a J)).den ≠ 1 := by
  exact ne_of_gt (denominator_gt_one hu ha hJ hshape)

/-- Every nontrivial character of the constructed column pattern is excited;
the denominator argument assumes no homogeneous or zero-forcing interval. -/
theorem characterSum_ne_zero (J : ℕ) (z : ℂ) (hz : z ^ (3 ^ J) = 1) (hne : z ≠ 1) :
    characterSum J z ≠ 0 := by
  have hgeo : ∑ j ∈ Finset.range (3 ^ J), z ^ j = 0 := by
    have h := mul_geom_sum z (3 ^ J)
    rw [hz, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  exact (characterSum_isUnit J z hz hgeo
    (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0))).ne_zero

/-- The constructed weighted block-forcing character is nonzero. -/
theorem forcing_character_ne_zero (u : List ℕ) (a J : ℕ) (z : ℂ)
    (hz : z ^ (3 ^ J) = 1) (hne : z ≠ 1) :
    (∑ j ∈ Finset.range (3 ^ J),
      (wordNumerator (block u a (height J j) (height J (j + 1))) : ℂ) *
        (2 : ℂ) ^ height J j * z ^ j) ≠ 0 := by
  have he : (∑ j ∈ Finset.range (3 ^ J),
      (wordNumerator (block u a (height J j) (height J (j + 1))) : ℂ) *
        (2 : ℂ) ^ height J j * z ^ j) =
      (wordNumerator (base u a) : ℂ) * characterSum J z := by
    simp only [block_wordNumerator, characterSum, Finset.mul_sum, mul_assoc]
  rw [he]
  apply mul_ne_zero _ (characterSum_ne_zero J z hz hne)
  exact_mod_cast (wordNumerator_pos (by simp [base]) : 0 < wordNumerator (base u a)).ne'

/-- Kernel-checked small examples validate the construction and actual
denominator convention. They are not a period-frontier contribution. -/
theorem sample_word : word [1, 2] 2 1 = [1, 2, 1, 1, 2, 3, 1, 2, 2] := by decide

theorem sample_denominator : (cycleRoot (word [1, 2] 2 1)).den = 2617 := by
  rw [cycleRoot_den _ (by decide)]
  decide

/-- An unbounded family lies inside the relevant mean-exponent range and
has the claimed noncoprime block count exactly. -/
theorem sample_shape (J : ℕ) :
    (word [1, 2] 2 J).length = 3 * 3 ^ J ∧
    (word [1, 2] 2 J).sum = 5 * 3 ^ J ∧
    Nat.gcd (word [1, 2] 2 J).length (word [1, 2] 2 J).sum = 3 ^ J ∧
    (word [1, 2] 2 J).length < (word [1, 2] 2 J).sum ∧
    (word [1, 2] 2 J).sum < 2 * (word [1, 2] 2 J).length := by
  rw [word_length, word_sum [1, 2] J (by decide)]
  norm_num only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
    Nat.reduceAdd]
  have hg : 0 < 3 ^ J := by positivity
  have hgc : Nat.gcd (3 ^ J * 3) (3 ^ J * 5) = 3 ^ J := by
    rw [Nat.gcd_mul_left]
    norm_num
  exact ⟨Nat.mul_comm _ _, Nat.mul_comm _ _, hgc, by omega, by omega⟩


end CollatzConjecture.BlockUnit
