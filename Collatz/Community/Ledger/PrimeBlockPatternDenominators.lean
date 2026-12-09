import Mathlib
import Collatz.Community.Ledger.BlockUnitDenominators

/-!
# Prime binary block patterns: a bounded nonunit cancellation loss

Supporting Cycle Arithmetic result, associated with explore-gcd-period.
The actual word has g blocks u ++ [a + eps(j+1) - eps(j)],
where every entry of u is positive, a >= 2, and eps is a cyclic binary pattern.
Put q = length(u)+1, p = sum(u)+a, A = 2^p, B = 3^q,
W = wordNumerator(u++[a]), G = sum(j<g) A^j B^(g-1-j),
and b = (cycleRoot(word)).den.

The integer certificate R is the determinant of C(i,j) = eps(i-j).
Adjugates over the possibly composite ring Z/G prove G divides b*W*|R|;
no modular-unit hypothesis is imposed on the pattern evaluation.
For a proper nonempty binary pattern and prime g, Frobenius in the
additive group algebra over F_g proves R != 0 internally (in fact g does
not divide R). The Leibniz bound gives |R| <= g! <= g^g.

With A > B, the actual reduced denominator satisfies
  2^((g-2)*q) < b*|R|.
For prime g >= 5 and g^4 <= 2^q this gives
  2^(g*q) < b^4,
hence b != 1, for every proper nonempty binary pattern and every rotation.

Connection to Collatz: this excludes actual integral cycle roots in the
stated family. Universal coverage of nontrivial cycle words by proved
exclusions remains UNPROVED. Such coverage would imply the existing
IntegralCycleWordExclusion and then noNontrivialCycle through CycleBridge.
Composite block counts and arbitrary varying internal block profiles remain
open. This supporting lemma does not establish noNontrivialCycle,
noDivergentOrbit, or the official Collatz conjecture.
-/


/-! Component: PrimeBlockDefs. -/
namespace CollatzConjecture.PrimeBlock

variable {g : ℕ} [NeZero g]

def Binary (eps : ZMod g → ℕ) : Prop := ∀ i, eps i = 0 ∨ eps i = 1

def circ (eps : ZMod g → ℕ) : Matrix (ZMod g) (ZMod g) ℤ :=
  Matrix.circulant (fun i => (eps i : ℤ))

def certificate (eps : ZMod g → ℕ) : ℤ := (circ eps).det

def height (eps : ZMod g → ℕ) (j : ℕ) : ℕ := eps (j : ZMod g)

def word (u : List ℕ) (a : ℕ) (eps : ZMod g → ℕ) : List ℕ :=
  BlockUnit.prefixWord u a (height eps) g

def eval {R : Type*} [CommRing R] (eps : ZMod g → ℕ) (z : R) : R :=
  ∑ i : ZMod g, (eps i : R) * z ^ i.val

end CollatzConjecture.PrimeBlock


/-! Component: PrimeBlockWord. -/
namespace CollatzConjecture.PrimeBlock

open Finset

variable {g : ℕ}

theorem height_binary {eps : ZMod g → ℕ} (hb : Binary eps) (j : ℕ) :
    height eps j = 0 ∨ height eps j = 1 := hb (j : ZMod g)

theorem height_le_one {eps : ZMod g → ℕ} (hb : Binary eps) (j : ℕ) :
    height eps j ≤ 1 := by
  rcases height_binary hb j with h | h <;> omega

theorem height_zero (eps : ZMod g → ℕ) : height eps 0 = eps 0 := by
  simp [height]

theorem height_closed (eps : ZMod g → ℕ) : height eps g = height eps 0 := by
  simp [height]

/-- The pattern word has one complete base block at every cyclic phase. -/
theorem word_length (u : List ℕ) (a : ℕ) (eps : ZMod g → ℕ) :
    (word u a eps).length = g * (u.length + 1) :=
  BlockUnit.prefixWord_length u a (height eps) g

theorem word_sum (u : List ℕ) {a : ℕ} (eps : ZMod g → ℕ)
    (ha : 2 ≤ a) (hb : Binary eps) :
    (word u a eps).sum = g * (u.sum + a) :=
  BlockUnit.prefixWord_sum_of_closed u ha (height_le_one hb) g (height_closed eps)

theorem word_positive {u : List ℕ} {a : ℕ} {eps : ZMod g → ℕ}
    (hu : ∀ x ∈ u, 0 < x) (ha : 2 ≤ a) (hb : Binary eps) :
    ∀ x ∈ word u a eps, 0 < x :=
  BlockUnit.prefixWord_positive hu ha (height_le_one hb) g

theorem word_cycleDenominator (u : List ℕ) {a : ℕ} (eps : ZMod g → ℕ)
    (ha : 2 ≤ a) (hb : Binary eps) :
    cycleDenominator (word u a eps) =
      ((2 : ℤ) ^ (u.sum + a)) ^ g - ((3 : ℤ) ^ (u.length + 1)) ^ g :=
  BlockUnit.prefixWord_cycleDenominator u ha (height_le_one hb) g (height_closed eps)

theorem word_cycleDenominatorNat (u : List ℕ) {a : ℕ} (eps : ZMod g → ℕ)
    (ha : 2 ≤ a) (hb : Binary eps) :
    cycleDenominatorNat (word u a eps) =
      (2 ^ (u.sum + a)) ^ g - (3 ^ (u.length + 1)) ^ g :=
  BlockUnit.prefixWord_cycleDenominatorNat u ha (height_le_one hb) g (height_closed eps)

theorem word_cycleDenominator_pos [NeZero g] (u : List ℕ) {a : ℕ} (eps : ZMod g → ℕ)
    (ha : 2 ≤ a) (hb : Binary eps) (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    0 < cycleDenominator (word u a eps) :=
  BlockUnit.prefixWord_cycleDenominator_pos u ha (height_le_one hb) g
    (Nat.pos_of_ne_zero (NeZero.ne g)) (height_closed eps) hgap

/-- The numerator is that of this actual word, with its general initial
binary height retained.  No assumption `eps 0 = 1` is imposed. -/
theorem word_numerator_identity (u : List ℕ) {a : ℕ} (eps : ZMod g → ℕ)
    (ha : 2 ≤ a) (hb : Binary eps) :
    2 ^ eps 0 * wordNumerator (word u a eps) =
      wordNumerator (BlockUnit.base u a) *
        BlockUnit.weightedSum (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) (height eps) g := by
  simpa only [word, height_zero] using
    BlockUnit.prefixWord_wordNumerator u ha (height_le_one hb) g

/-- Reindex the complete natural range by its canonical residue classes.
No equation on the evaluation point is needed. -/
theorem sum_range_eq_eval [NeZero g] {R : Type*} [CommRing R] (eps : ZMod g → ℕ) (z : R) :
    (∑ j ∈ range g, (eps (j : ZMod g) : R) * z ^ j) = eval eps z := by
  unfold eval
  apply sum_bij (fun (j : ℕ) _ => (j : ZMod g))
  · intro j hj
    exact mem_univ _
  · intro j hj k hk he
    have hv := congrArg ZMod.val he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hj),
      ZMod.val_natCast_of_lt (mem_range.mp hk)] using hv
  · intro i _
    exact ⟨i.val, mem_range.mpr i.val_lt, ZMod.natCast_zmod_val i⟩
  · intro j hj
    rw [ZMod.val_natCast_of_lt (mem_range.mp hj)]

theorem two_pow_height {R : Type*} [CommRing R] {eps : ZMod g → ℕ}
    (hb : Binary eps) (j : ℕ) : (2 : R) ^ height eps j = 1 + (eps (j : ZMod g) : R) := by
  rcases hb (j : ZMod g) with he | he <;> norm_num [height, he]

/-- Binary exponent weights are the geometric sum plus the pattern
evaluation in every coefficient ring, without a root-of-unity hypothesis. -/
theorem binary_height_sum [NeZero g] {R : Type*} [CommRing R] {eps : ZMod g → ℕ}
    (hb : Binary eps) (z : R) :
    (∑ j ∈ range g, (2 : R) ^ height eps j * z ^ j) =
      (∑ j ∈ range g, z ^ j) + eval eps z := by
  rw [← sum_range_eq_eval eps z, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [two_pow_height hb j]
  ring

end CollatzConjecture.PrimeBlock


/-! Component: PrimeBlockDetNonzero. -/
/-! A proper, nonempty binary circulant at prime length is invertible modulo
that same prime. The proof uses Frobenius in the finite additive group algebra;
no cyclotomic or resultant coprimality premise is supplied by the caller. -/

namespace CollatzConjecture.PrimeBlock

open Finset

variable {g : ℕ} [NeZero g]

/-- Every circulant over the prime field with nonzero augmentation is a unit.
In the group algebra its g-th power is the augmentation supported at zero. -/
theorem circulant_isUnit_of_sum_ne_zero (hp : g.Prime) (v : ZMod g → ZMod g)
    (hsum : (∑ i, v i) ≠ 0) : IsUnit (Matrix.circulant v) := by
  classical
  let : Fact g.Prime := ⟨hp⟩
  let : CharP (AddMonoidAlgebra (ZMod g) (ZMod g)) g :=
    charP_of_injective_algebraMap' (ZMod g) g
  let F : AddMonoidAlgebra (ZMod g) (ZMod g) :=
    ∑ i, AddMonoidAlgebra.single i (v i)
  have hnsmul (i : ZMod g) : g • i = 0 := by
    simp [nsmul_eq_mul]
  have hpow : F^g = AddMonoidAlgebra.single 0 (∑ i, v i) := by
    dsimp [F]
    rw [sum_pow_char]
    simp only [AddMonoidAlgebra.single_pow, hnsmul, ZMod.pow_card]
    exact
      (map_sum (AddMonoidAlgebra.singleZeroRingHom
        (R:=ZMod g) (M:=ZMod g)) v univ).symm
  have hunitpow : IsUnit (F^g) := by
    rw [hpow]
    exact (isUnit_iff_ne_zero.mpr hsum).map
      (AddMonoidAlgebra.singleZeroRingHom (R:=ZMod g) (M:=ZMod g))
  have hunit : IsUnit F := (isUnit_pow_iff hp.ne_zero).mp hunitpow
  let β := AddMonoidAlgebra.basis (ZMod g) (ZMod g)
  have hmatrix : Algebra.leftMulMatrix β F = Matrix.circulant v := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    change (F * AddMonoidAlgebra.single j 1).coeff i = v (i-j)
    simp [F, sub_eq_add_neg, Finsupp.single_apply]
  have hmUnit : IsUnit (Algebra.leftMulMatrix β F) :=
    hunit.map (Algebra.leftMulMatrix β)
  rwa [hmatrix] at hmUnit

/-- Proper, nonempty binary support has augmentation strictly between zero
and the size of its cyclic index set. -/
theorem binary_sum_pos_lt {eps : ZMod g → ℕ} (hbin : Binary eps)
    (hzero : ∃ i, eps i=0) (hone : ∃ i, eps i=1) :
    0 < ∑ i, eps i ∧ (∑ i, eps i) < g := by
  classical
  constructor
  · apply sum_pos' (fun i _ => Nat.zero_le (eps i))
    obtain ⟨i, hi⟩ := hone
    exact ⟨i, mem_univ i, by omega⟩
  · have hlt : (∑ i, eps i) < ∑ _i : ZMod g, (1:ℕ) := by
      apply sum_lt_sum
      · intro i _
        rcases hbin i with h | h <;> omega
      · obtain ⟨i, hi⟩ := hzero
        exact ⟨i, mem_univ i, by omega⟩
    simpa [ZMod.card] using hlt

/-- In fact the integer certificate is nonzero already modulo the prime
index length. This automatically implies it is a nonzero integer. -/
theorem certificate_cast_ne_zero {eps : ZMod g → ℕ} (hp : g.Prime)
    (hbin : Binary eps) (hzero : ∃ i, eps i=0) (hone : ∃ i, eps i=1) :
    (certificate eps : ZMod g) ≠ 0 := by
  classical
  let : Fact g.Prime := ⟨hp⟩
  obtain ⟨hpos, hlt⟩ := binary_sum_pos_lt hbin hzero hone
  have hsumNat : ((∑ i, eps i : ℕ) : ZMod g) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hpos hlt
  have hsum : (∑ i, (eps i : ZMod g)) ≠ 0 := by
    simpa only [Nat.cast_sum] using hsumNat
  have hunit := circulant_isUnit_of_sum_ne_zero hp (fun i => (eps i : ZMod g)) hsum
  have hdet : (Matrix.circulant (fun i => (eps i : ZMod g))).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have hmap : (certificate eps : ZMod g) =
      (Matrix.circulant (fun i => (eps i : ZMod g))).det := by
    unfold certificate
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [circ]
  rw [hmap]
  exact hdet

/-- The nonzero determinant needed for arbitrary proper prime-length binary
patterns is proved internally from the bits and their two witnesses. -/
theorem certificate_ne_zero {eps : ZMod g → ℕ} (hp : g.Prime)
    (hbin : Binary eps) (hzero : ∃ i, eps i=0) (hone : ∃ i, eps i=1) :
    certificate eps ≠ 0 := by
  intro h
  apply certificate_cast_ne_zero hp hbin hzero hone
  rw [h, Int.cast_zero]

#print axioms circulant_isUnit_of_sum_ne_zero
#print axioms certificate_ne_zero

end CollatzConjecture.PrimeBlock


/-! Component: PrimeBlockDetBounds. -/
namespace CollatzConjecture.PrimeBlock

open Finset

/-- The Leibniz bound for an integer matrix with entries of absolute value
at most one. No nonemptiness or nonsingularity assumption is needed. -/
theorem abs_det_le_factorial_of_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hM : ∀ i j, |M i j| ≤ 1) :
    |M.det| ≤ ((Fintype.card ι).factorial : ℤ) := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm ι, |(Equiv.Perm.sign σ : ℤ) * ∏ i, M (σ i) i| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, (1 : ℤ) := by
      apply sum_le_sum
      intro σ _
      rw [abs_mul, Equiv.Perm.sign_abs, one_mul, abs_prod]
      exact prod_le_one₀ (by intros; exact abs_nonneg _) (by intros; exact hM _ _)
    _ = ((Fintype.card ι).factorial : ℤ) := by simp [Fintype.card_perm]

/-- Every binary integer matrix has determinant of absolute value at most
the factorial of its dimension. -/
theorem abs_det_le_factorial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    |M.det| ≤ ((Fintype.card ι).factorial : ℤ) := by
  apply abs_det_le_factorial_of_abs_le_one
  intro i j
  rcases hM i j with h | h <;> rw [h] <;> norm_num

theorem natAbs_det_le_factorial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    M.det.natAbs ≤ (Fintype.card ι).factorial := by
  have h := abs_det_le_factorial M hM
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

theorem certificate_abs_le_factorial {g : ℕ} [NeZero g] (eps : ZMod g → ℕ)
    (hbin : Binary eps) : |certificate eps| ≤ (g.factorial : ℤ) := by
  have h := abs_det_le_factorial (circ eps) (by
    intro i j
    change (eps (i - j) : ℤ) = 0 ∨ (eps (i - j) : ℤ) = 1
    rcases hbin (i - j) with h | h <;> simp [h])
  simpa only [certificate, ZMod.card] using h

theorem certificate_natAbs_le_factorial {g : ℕ} [NeZero g] (eps : ZMod g → ℕ)
    (hbin : Binary eps) : (certificate eps).natAbs ≤ g.factorial := by
  have h := certificate_abs_le_factorial eps hbin
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

theorem certificate_abs_le_pow {g : ℕ} [NeZero g] (eps : ZMod g → ℕ)
    (hbin : Binary eps) : |certificate eps| ≤ ((g ^ g : ℕ) : ℤ) :=
  (certificate_abs_le_factorial eps hbin).trans (by exact_mod_cast Nat.factorial_le_pow g)

theorem certificate_natAbs_le_pow {g : ℕ} [NeZero g] (eps : ZMod g → ℕ)
    (hbin : Binary eps) : (certificate eps).natAbs ≤ g ^ g :=
  (certificate_natAbs_le_factorial eps hbin).trans (Nat.factorial_le_pow g)

end CollatzConjecture.PrimeBlock


/-! Component: PrimeBlockDetCancellation. -/
/-! # The circulant determinant annihilates a character-evaluation kernel

No primality, nonsingularity, or unit hypothesis is required. In particular,
the statement remains valid over a residue ring with zero divisors.
-/

namespace CollatzConjecture.PrimeBlock

open scoped BigOperators Matrix

variable {g : ℕ} [NeZero g]

theorem character_add {R : Type*} [CommRing R] (z : R) (hz : z ^ g = 1)
    (i j : ZMod g) : z ^ (i + j).val = z ^ i.val * z ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod (i.val + j.val) hz).symm

/-- The character is a left eigenvector for the standard circulant
`C i j = eps (i-j)`, including over rings with zero divisors. -/
theorem character_vecMul_circ {R : Type*} [CommRing R]
    (eps : ZMod g → ℕ) (z : R) (hz : z ^ g = 1) (t : R) :
    (fun i : ZMod g => t * z ^ i.val) ᵥ*
      (circ eps).map (fun a : ℤ => (a : R)) =
        fun j : ZMod g => (t * eval eps z) * z ^ j.val := by
  classical
  ext j
  simp only [Matrix.vecMul, dotProduct, circ, Matrix.map_apply,
    Matrix.circulant_apply, Int.cast_natCast]
  calc
    (∑ i : ZMod g, (t * z ^ i.val) * (eps (i - j) : R)) =
        ∑ r : ZMod g, (t * z ^ (r + j).val) * (eps r : R) := by
      apply Fintype.sum_equiv (Equiv.addRight (-j)) _ _
      intro i
      simp [Equiv.coe_addRight, sub_eq_add_neg, add_assoc]
    _ = (t * eval eps z) * z ^ j.val := by
      simp_rw [character_add z hz]
      simp only [eval, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- An annihilator of the actual character evaluation also annihilates the
integer circulant certificate after casting to any commutative ring. -/
theorem mul_certificate_eq_zero {R : Type*} [CommRing R]
    (eps : ZMod g → ℕ) (z : R) (hz : z ^ g = 1) (t : R)
    (h : t * eval eps z = 0) : t * (certificate eps : R) = 0 := by
  classical
  let C : Matrix (ZMod g) (ZMod g) R := (circ eps).map (fun a : ℤ => (a : R))
  let v : ZMod g → R := fun i => t * z ^ i.val
  have hrow : v ᵥ* C = 0 := by
    have he := character_vecMul_circ eps z hz t
    simpa only [h, zero_mul, Pi.zero_def] using he
  have hmain : v ᵥ* (C * C.adjugate) = 0 := by
    rw [← Matrix.vecMul_vecMul, hrow, Matrix.zero_vecMul]
  rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hmain
  have h0 := congrFun hmain (0 : ZMod g)
  have hcast : (certificate eps : R) = C.det := by
    exact Int.cast_det (circ eps)
  have hz0 : z ^ (0 : ZMod g).val = 1 := by simp
  change C.det * (t * z ^ (0 : ZMod g).val) = 0 at h0
  rw [hz0, mul_one, ← hcast] at h0
  simpa only [mul_comm] using h0

/-- Natural divisibility form for an arbitrary residue-ring modulus, including
modulus zero. The determinant is retained as a bounded nonunit loss. -/
theorem nat_dvd_mul_natAbs_certificate {G T : ℕ}
    (eps : ZMod g → ℕ) (z : ZMod G) (hz : z ^ g = 1)
    (h : (T : ZMod G) * eval eps z = 0) :
    G ∣ T * (certificate eps).natAbs := by
  have hc := mul_certificate_eq_zero eps z hz (T : ZMod G) h
  have hzcast : (((T : ℤ) * certificate eps : ℤ) : ZMod G) = 0 := by
    simpa only [Int.cast_mul, Int.cast_natCast] using hc
  have hd : (G : ℤ) ∣ (T : ℤ) * certificate eps :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ G).mp hzcast
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

#print axioms character_vecMul_circ
#print axioms mul_certificate_eq_zero
#print axioms nat_dvd_mul_natAbs_certificate

end CollatzConjecture.PrimeBlock


/-! Component: PrimeBlockThreshold. -/
namespace CollatzConjecture.PrimeBlock

/-- A raw exponential denominator bound survives a loss of at most `g ^ g`
once the block scale satisfies `g ^ 4 ≤ 2 ^ q`. -/
theorem fourth_power_gt_of_loss_bound {g q b L : ℕ} (hg : 5 ≤ g)
    (_hq : 0 < q) (_hb : 0 < b) (_hL : 0 < L)
    (hraw : 2 ^ ((g - 2) * q) < b * L) (hLcap : L ≤ g ^ g)
    (hsize : g ^ 4 ≤ 2 ^ q) : 2 ^ (g * q) < b ^ 4 := by
  by_contra! hsmall
  have hL4 : L ^ 4 ≤ 2 ^ (g * q) := by
    calc
      _ ≤ (g ^ g) ^ 4 := Nat.pow_le_pow_left hLcap 4
      _ = (g ^ 4) ^ g := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ (2 ^ q) ^ g := Nat.pow_le_pow_left hsize g
      _ = 2 ^ (g * q) := by rw [← pow_mul, Nat.mul_comm q g]
  have hraw4 : 2 ^ (4 * ((g - 2) * q)) < b ^ 4 * L ^ 4 := by
    calc
      _ = (2 ^ ((g - 2) * q)) ^ 4 := by
        rw [← pow_mul]
        congr 1
        omega
      _ < (b * L) ^ 4 := Nat.pow_lt_pow_left hraw (by decide)
      _ = b ^ 4 * L ^ 4 := mul_pow b L 4
  have hupper : b ^ 4 * L ^ 4 ≤ 2 ^ (2 * (g * q)) := by
    calc
      _ ≤ 2 ^ (g * q) * 2 ^ (g * q) := Nat.mul_le_mul hsmall hL4
      _ = 2 ^ (2 * (g * q)) := by rw [← pow_add]; congr 1; omega
  have he : 2 * (g * q) ≤ 4 * ((g - 2) * q) := by
    have h : 2 * g ≤ 4 * (g - 2) := by omega
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right q h
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) he
  exact (not_lt_of_ge (hupper.trans hpow)) hraw4

theorem one_lt_of_loss_bound {g q b L : ℕ} (hg : 5 ≤ g) (hq : 0 < q)
    (hb : 0 < b) (hL : 0 < L)
    (hraw : 2 ^ ((g - 2) * q) < b * L) (hLcap : L ≤ g ^ g)
    (hsize : g ^ 4 ≤ 2 ^ q) : 1 < b := by
  have h := fourth_power_gt_of_loss_bound hg hq hb hL hraw hLcap hsize
  by_contra! hb1
  have hb4 : b ^ 4 ≤ 1 := by simpa using Nat.pow_le_pow_left hb1 4
  have h2 : 1 ≤ 2 ^ (g * q) := Nat.one_le_pow _ _ (by decide)
  omega

theorem ne_one_of_loss_bound {g q b L : ℕ} (hg : 5 ≤ g) (hq : 0 < q)
    (hb : 0 < b) (hL : 0 < L)
    (hraw : 2 ^ ((g - 2) * q) < b * L) (hLcap : L ≤ g ^ g)
    (hsize : g ^ 4 ≤ 2 ^ q) : b ≠ 1 :=
  (one_lt_of_loss_bound hg hq hb hL hraw hLcap hsize).ne'

end CollatzConjecture.PrimeBlock


/-! Component: PrimeBlockActual. -/
namespace CollatzConjecture.PrimeBlock

open Finset

variable {g : ℕ} [NeZero g]

/-- The circulant certificate bounds the loss of a geometric block factor,
without any modular-unit assumption on the binary forcing evaluation. -/
theorem geometric_dvd_mul_certificate (A B W N D b : ℕ) (eps : ZMod g → ℕ)
    (hbin : Binary eps)
    (hGdiv : BlockUnit.geometric A B g ∣ D)
    (hB : Nat.Coprime (BlockUnit.geometric A B g) B)
    (hcancel : D ∣ b*N)
    (hnum : 2 ^ eps 0 * N = W * BlockUnit.weightedSum A B (height eps) g) :
    BlockUnit.geometric A B g ∣ b*W*(certificate eps).natAbs := by
  let G := BlockUnit.geometric A B g
  let R := ZMod G
  have hBunit : IsUnit (B:R) := (ZMod.isUnit_iff_coprime B G).mpr hB.symm
  let β : Rˣ := ZMod.unitOfCoprime B hB.symm
  have hβ : (↑β:R)=(B:R) := ZMod.coe_unitOfCoprime B hB.symm
  let z : R := (A:R)*↑(β⁻¹)
  have hA : (A:R)=z*(B:R) := by
    dsimp [z]
    rw [← hβ]
    simp [mul_assoc]
  have hGzero : (G:R)=0 := (ZMod.natCast_eq_zero_iff G G).mpr (dvd_refl G)
  have htel := BlockUnit.geometric_cast_mul_sub (R:=R) A B g
  change ((A:R)-(B:R))*(G:R)=(A:R)^g-(B:R)^g at htel
  rw [hGzero,mul_zero] at htel
  have hpow : (A:R)^g=(B:R)^g := sub_eq_zero.mp htel.symm
  have hz : z^g=1 := by
    apply (IsUnit.pow g hBunit).mul_left_cancel
    calc
      _ = (z*(B:R))^g := by rw [mul_pow]; ring
      _ = (A:R)^g := by rw [← hA]
      _ = (B:R)^g*1 := by rw [hpow,mul_one]
  have hgeom := BlockUnit.geometric_cast_mul (R:=R) A B g z hA
  change (B:R)*(G:R)=(B:R)^g*∑ j ∈ range g, z^j at hgeom
  rw [hGzero,mul_zero] at hgeom
  have hgeo : (∑ j ∈ range g, z^j)=0 := by
    apply (IsUnit.pow g hBunit).mul_left_cancel
    simpa only [mul_zero] using hgeom.symm
  have hw : (B:R)*(BlockUnit.weightedSum A B (height eps) g:R) =
      (B:R)^g*eval eps z := by
    have he := BlockUnit.weightedSum_cast_mul A B (height eps) g z hA
    rw [binary_height_sum hbin z, hgeo, zero_add] at he
    exact he
  have hnr : (2:R)^eps 0*(N:R)=
      (W:R)*(BlockUnit.weightedSum A B (height eps) g:R) := by
    have hncast := congrArg (fun x : ℕ => (x:R)) hnum
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hncast
  have hbN : (b:R)*(N:R)=0 := by
    have hdvd : G ∣ b*N := hGdiv.trans hcancel
    have hnzero := (ZMod.natCast_eq_zero_iff (b*N) G).mpr hdvd
    simpa only [Nat.cast_mul] using hnzero
  have hzero : ((b:R)*(W:R))*((B:R)^g*eval eps z)=0 := by
    calc
      _ = (b:R)*(W:R)*((B:R)*(BlockUnit.weightedSum A B (height eps) g:R)) :=
        by rw [hw]
      _ = (B:R)*((b:R)*((W:R)*(BlockUnit.weightedSum A B (height eps) g:R))) :=
        by ring
      _ = (B:R)*((b:R)*((2:R)^eps 0*(N:R))) := by rw [hnr]
      _ = (2:R)^eps 0*(B:R)*((b:R)*(N:R)) := by ring
      _ = 0 := by rw [hbN,mul_zero]
  have hkernel : ((b*W:ℕ):R)*eval eps z=0 := by
    have hh : (B:R)^g * (((b:R)*(W:R))*eval eps z) = 0 := by
      simpa only [mul_assoc, mul_left_comm] using hzero
    have hh' : (((b:R)*(W:R))*eval eps z) * (B:R)^g = 0 := by
      simpa only [mul_comm] using hh
    have he := (IsUnit.pow g hBunit).mul_left_eq_zero.mp hh'
    simpa only [Nat.cast_mul] using he
  exact nat_dvd_mul_natAbs_certificate eps z hz hkernel

/-- Divisibility for the actual reduced denominator and actual base numerator.
The determinant is retained rather than incorrectly cancelled as a unit. -/
theorem geometric_factor_dvd_den_mul_certificate (u : List ℕ) {a : ℕ}
    (eps : ZMod g → ℕ) (ha : 2 ≤ a) (hbin : Binary eps)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    BlockUnit.geometric (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) g ∣
      (cycleRoot (word u a eps)).den * wordNumerator (BlockUnit.base u a) *
        (certificate eps).natAbs := by
  let w := word u a eps
  let G := BlockUnit.geometric (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) g
  have hd : 0 < cycleDenominator w := word_cycleDenominator_pos u eps ha hbin hgap
  have hGD : G ∣ cycleDenominatorNat w := by
    rw [word_cycleDenominatorNat u eps ha hbin]
    exact BlockUnit.geometric_dvd_pow_sub hgap.le g
  have hG3 : Nat.Coprime G 3 :=
    ((cycleDenominatorNat_coprime_three w hd).of_dvd_right hGD).symm
  exact geometric_dvd_mul_certificate
    (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) (wordNumerator (BlockUnit.base u a))
    (wordNumerator w) (cycleDenominatorNat w) (cycleRoot w).den eps hbin hGD
    (hG3.pow_right (u.length + 1))
    (BlockUnit.cycle_denominator_dvd_den_mul_numerator w hd)
    (word_numerator_identity u eps ha hbin)

/-- Raw bound valid without the later block-size threshold. -/
theorem denominator_mul_certificate_exp_bound {u : List ℕ} {a : ℕ}
    {eps : ZMod g → ℕ} (hu : ∀ x ∈ u, 0 < x) (ha : 2 ≤ a)
    (hp : g.Prime) (hg : 3 ≤ g) (hbin : Binary eps)
    (hzero : ∃ i, eps i = 0) (hone : ∃ i, eps i = 1)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    2 ^ ((g - 2) * (u.length + 1)) <
      (cycleRoot (word u a eps)).den * (certificate eps).natAbs := by
  have hbase : ∀ x ∈ BlockUnit.base u a, 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hu x hx
    · have hx' := List.mem_singleton.mp hx
      omega
  have hqp : u.length + 1 ≤ u.sum + a := by
    by_contra! h
    have h2 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h.le
    have h3 := Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) (u.length + 1)
    exact (not_le_of_gt hgap) (h2.trans h3)
  have hW : 0 < wordNumerator (BlockUnit.base u a) :=
    wordNumerator_pos (by simp [BlockUnit.base])
  have hcap := wordNumerator_lt_pow_excess (BlockUnit.base u a) hbase
  simp only [BlockUnit.base, List.length_append, List.length_singleton, List.sum_append,
    List.sum_singleton] at hcap
  have hL : 0 < (certificate eps).natAbs :=
    Int.natAbs_pos.mpr (certificate_ne_zero hp hbin hzero hone)
  have hdiv := geometric_factor_dvd_den_mul_certificate u eps ha hbin hgap
  rw [mul_right_comm _ (wordNumerator (BlockUnit.base u a))] at hdiv
  exact BlockUnit.denominator_exp_lower hqp (by omega) hg hW hcap hgap
    (Nat.mul_pos (cycleRoot (word u a eps)).den_pos hL) hdiv

/-- Every proper nonempty prime-length binary pattern has an exponentially
large actual root denominator at the explicit block-size threshold. -/
theorem denominator_fourth_power_exp_bound {u : List ℕ} {a : ℕ}
    {eps : ZMod g → ℕ} (hu : ∀ x ∈ u, 0 < x) (ha : 2 ≤ a)
    (hp : g.Prime) (hg : 5 ≤ g) (hbin : Binary eps)
    (hzero : ∃ i, eps i = 0) (hone : ∃ i, eps i = 1)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a))
    (hsize : g ^ 4 ≤ 2 ^ (u.length + 1)) :
    2 ^ (g * (u.length + 1)) < (cycleRoot (word u a eps)).den ^ 4 := by
  have hL := Int.natAbs_pos.mpr (certificate_ne_zero hp hbin hzero hone)
  exact fourth_power_gt_of_loss_bound hg (by omega)
    (cycleRoot (word u a eps)).den_pos hL
    (denominator_mul_certificate_exp_bound hu ha hp (by omega) hbin hzero hone hgap)
    (certificate_natAbs_le_pow eps hbin) hsize

/-- Actual integrality exclusion, with all determinant nonvanishing and loss
bounds discharged internally from the binary pattern. -/
theorem no_integral_root {u : List ℕ} {a : ℕ}
    {eps : ZMod g → ℕ} (hu : ∀ x ∈ u, 0 < x) (ha : 2 ≤ a)
    (hp : g.Prime) (hg : 5 ≤ g) (hbin : Binary eps)
    (hzero : ∃ i, eps i = 0) (hone : ∃ i, eps i = 1)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a))
    (hsize : g ^ 4 ≤ 2 ^ (u.length + 1)) :
    (cycleRoot (word u a eps)).den ≠ 1 := by
  have h := denominator_fourth_power_exp_bound hu ha hp hg hbin hzero hone hgap hsize
  intro he
  rw [he, one_pow] at h
  exact (not_lt_of_ge (Nat.one_le_pow _ _ (by decide))) h

/-- The exclusion is independent of the phase at which the word is read. -/
theorem no_integral_rotated_root {u : List ℕ} {a : ℕ}
    {eps : ZMod g → ℕ} (hu : ∀ x ∈ u, 0 < x) (ha : 2 ≤ a)
    (hp : g.Prime) (hg : 5 ≤ g) (hbin : Binary eps)
    (hzero : ∃ i, eps i = 0) (hone : ∃ i, eps i = 1)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a))
    (hsize : g ^ 4 ≤ 2 ^ (u.length + 1)) (j : ℕ) :
    (cycleRoot ((word u a eps).rotate j)).den ≠ 1 := by
  rw [cycleRoot_den_list_rotate (word u a eps) j
    (word_cycleDenominator_pos u eps ha hbin hgap)]
  exact no_integral_root hu ha hp hg hbin hzero hone hgap hsize

#print axioms geometric_factor_dvd_den_mul_certificate
#print axioms denominator_mul_certificate_exp_bound
#print axioms denominator_fourth_power_exp_bound
#print axioms no_integral_root
#print axioms no_integral_rotated_root

end CollatzConjecture.PrimeBlock


/-! Component: PrimeBlockFamily. -/
namespace CollatzConjecture.PrimeBlock

/-- A base prefix giving clock length `3r` and exponent sum `5r`. -/
def familyPrefix (r : ℕ) : List ℕ := List.replicate (3 * r - 1) 1

def familyWord {g : ℕ} (r : ℕ) (eps : ZMod g → ℕ) : List ℕ :=
  word (familyPrefix r) (2 * r + 1) eps

theorem family_block_length {r : ℕ} (hr : 0 < r) :
    (familyPrefix r).length + 1 = 3 * r := by
  simp only [familyPrefix, List.length_replicate]
  omega

theorem family_block_sum {r : ℕ} (hr : 0 < r) :
    (familyPrefix r).sum + (2 * r + 1) = 5 * r := by
  simp [familyPrefix] 
  omega

theorem family_prefix_positive (r : ℕ) : ∀ x ∈ familyPrefix r, 0 < x := by
  intro x hx
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
  decide

/-- The multiplier inequality is proved internally from `27 < 32`. -/
theorem family_shape_gap {r : ℕ} (hr : 0 < r) :
    3 ^ ((familyPrefix r).length + 1) < 2 ^ ((familyPrefix r).sum + (2 * r + 1)) := by
  rw [family_block_length hr, family_block_sum hr]
  calc
    (3 : ℕ) ^ (3 * r) = (3 ^ 3) ^ r := pow_mul _ _ _
    _ < (2 ^ 5) ^ r := Nat.pow_lt_pow_left (by norm_num) hr.ne'
    _ = 2 ^ (5 * r) := (pow_mul _ _ _).symm

theorem family_length {g r : ℕ} (eps : ZMod g → ℕ) (hr : 0 < r) :
    (familyWord r eps).length = 3 * g * r := by
  rw [familyWord, word_length, family_block_length hr]
  ring

theorem family_sum {g r : ℕ} (eps : ZMod g → ℕ) (hr : 0 < r) (hb : Binary eps) :
    (familyWord r eps).sum = 5 * g * r := by
  rw [familyWord, word_sum _ eps (by omega) hb, family_block_sum hr]
  ring

theorem family_positive {g r : ℕ} {eps : ZMod g → ℕ}
    (hr : 0 < r) (hb : Binary eps) : ∀ x ∈ familyWord r eps, 0 < x :=
  word_positive (family_prefix_positive r) (by omega) hb

/-- This family has the fixed relevant mean `5/3`, strictly between one and
two; the normalized shape inequality is not an input. -/
theorem family_mean {g r : ℕ} [NeZero g] (eps : ZMod g → ℕ)
    (hr : 0 < r) (hb : Binary eps) :
    ((familyWord r eps).sum : ℚ) / ((familyWord r eps).length : ℚ) = 5 / 3 := by
  rw [family_sum eps hr hb, family_length eps hr]
  push_cast
  have hgQ : (g : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne g
  have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hgQ, hrQ]

/-- Every proper nonempty binary pattern at the prescribed size yields an
actual positive word of mean `5/3`, with a nonintegral root and an exponential
fourth-power denominator bound. -/
theorem family_exclusion {g r : ℕ} [NeZero g] {eps : ZMod g → ℕ}
    (hr : 0 < r) (hp : g.Prime) (hg : 5 ≤ g) (hb : Binary eps)
    (hzero : ∃ i, eps i = 0) (hone : ∃ i, eps i = 1)
    (hsize : g ^ 4 ≤ 2 ^ (3 * r)) :
    let w := familyWord r eps
    w.length = 3 * g * r ∧ w.sum = 5 * g * r ∧
      (∀ x ∈ w, 0 < x) ∧ 0 < cycleDenominator w ∧
      w.length < w.sum ∧ w.sum < 2 * w.length ∧
      2 ^ w.length < (cycleRoot w).den ^ 4 ∧ (cycleRoot w).den ≠ 1 := by
  have ha : 2 ≤ 2 * r + 1 := by omega
  have hgap := family_shape_gap hr
  have hsize' : g ^ 4 ≤ 2 ^ ((familyPrefix r).length + 1) := by
    simpa only [family_block_length hr] using hsize
  have hpow := denominator_fourth_power_exp_bound (family_prefix_positive r) ha hp hg hb
    hzero hone hgap hsize'
  have hpow' : 2 ^ (familyWord r eps).length < (cycleRoot (familyWord r eps)).den ^ 4 := by
    simpa only [familyWord, word_length] using hpow
  have hne := no_integral_root (family_prefix_positive r) ha hp hg hb hzero hone hgap hsize'
  have hprod : 0 < g * r := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne g)) hr
  have hlen := family_length eps hr
  have hsum := family_sum eps hr hb
  refine ⟨hlen, hsum, family_positive hr hb,
    word_cycleDenominator_pos (familyPrefix r) eps ha hb hgap, ?_, ?_, hpow', hne⟩
  · nlinarith only [hlen, hsum, hprod]
  · nlinarith only [hlen, hsum, hprod]

/-- A coarse explicit lower bound on `r` discharges the size threshold, so
the application contains every sufficiently large base block. -/
theorem family_threshold_of_large {g r : ℕ} (hgr : g ^ 4 ≤ r) :
    g ^ 4 ≤ 2 ^ (3 * r) := by
  have hrpow : r ≤ 2 ^ r := (Nat.lt_two_pow_self (n := r)).le
  exact hgr.trans (hrpow.trans (Nat.pow_le_pow_right (by decide) (by omega : r ≤ 3 * r)))

/-- For every fixed proper nonempty prime-length pattern there are excluded
actual words of arbitrarily large odd depth, all at the same mean `5/3`. -/
theorem arbitrarily_long_family {g : ℕ} [NeZero g] {eps : ZMod g → ℕ}
    (hp : g.Prime) (hg : 5 ≤ g) (hb : Binary eps)
    (hzero : ∃ i, eps i = 0) (hone : ∃ i, eps i = 1) (K : ℕ) :
    ∃ r : ℕ, 0 < r ∧ K < (familyWord r eps).length ∧
      ((familyWord r eps).sum : ℚ) / ((familyWord r eps).length : ℚ) = 5 / 3 ∧
      2 ^ (familyWord r eps).length < (cycleRoot (familyWord r eps)).den ^ 4 ∧
      (cycleRoot (familyWord r eps)).den ≠ 1 := by
  let r := max (K + 1) (g ^ 4)
  have hKr : K < r := by dsimp [r]; omega
  have hr : 0 < r := by omega
  have hgr : g ^ 4 ≤ r := le_max_right _ _
  have hE := family_exclusion hr hp hg hb hzero hone (family_threshold_of_large hgr)
  have hrlen : r ≤ (familyWord r eps).length := by
    rw [family_length eps hr]
    exact Nat.le_mul_of_pos_left r
      (Nat.mul_pos (by decide : 0 < 3) (Nat.pos_of_ne_zero (NeZero.ne g)))
  exact ⟨r, hr, hKr.trans_le hrlen, family_mean eps hr hb, hE.2.2.2.2.2.2.1,
    hE.2.2.2.2.2.2.2⟩

end CollatzConjecture.PrimeBlock


/-! Component: PrimeBlockExamples. -/
/-!
# An actual nonunit block-pattern fixture

The circulant determinant is certified by explicit stages of Mathlib's proved
Bird algorithm. Every finite computation below is checked by the Lean kernel.
-/

namespace CollatzConjecture.PrimeBlock

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def sampleEps (i : ZMod 11) : ℕ :=
  if i = 0 ∨ i = 1 ∨ i = 8 then 1 else 0

theorem sampleEps_binary : Binary sampleEps := by
  intro i
  unfold sampleEps
  split <;> simp

theorem sample_word :
    word [] 2 sampleEps = [2, 1, 2, 2, 2, 2, 2, 3, 1, 2, 3] := by
  decide +kernel

theorem sample_denominator_nat : cycleDenominatorNat (word [] 2 sampleEps) = 4017157 := by
  rw [sample_word]
  decide +kernel

theorem sample_numerator : wordNumerator (word [] 2 sampleEps) = 2372381 := by
  rw [sample_word]
  decide +kernel

theorem sample_denominator_positive : 0 < cycleDenominator (word [] 2 sampleEps) := by
  rw [sample_word]
  decide +kernel

theorem sample_reduced_denominator : (cycleRoot (word [] 2 sampleEps)).den = 174659 := by
  rw [cycleRoot_den _ sample_denominator_positive, sample_denominator_nat, sample_numerator]
  decide +kernel

theorem sample_cancelled_factor :
    Nat.gcd (cycleDenominatorNat (word [] 2 sampleEps))
      (wordNumerator (word [] 2 sampleEps)) = 23 := by
  rw [sample_denominator_nat, sample_numerator]
  decide +kernel

private def bird0 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1;
    1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1;
    1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1]

private def bird1 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-10, 0, 2, -9, 0, 0, 1, 0, 0, 1, -9;
    -9, -9, 0, 1, -8, 0, 0, 1, 0, 0, 0;
    0, -8, -8, 0, 1, -7, 0, 0, 1, 0, 0;
    0, 0, -7, -7, 0, 1, -6, 0, 0, 1, 0;
    0, 0, 0, -6, -6, 0, 1, -5, 0, 0, 1;
    1, 0, 0, 0, -5, -5, 0, 1, -4, 0, 0;
    0, 1, 0, 0, 0, -4, -4, 0, 1, -3, 0;
    0, 0, 1, 0, 0, 0, -3, -3, 0, 1, -2;
    -2, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, -1, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def bird2 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![45, 3, -16, 36, 0, 3, -8, 0, 1, -7, 36;
    36, 36, 1, -7, 28, 0, 2, -7, 0, 0, 1;
    1, 28, 28, 1, -6, 21, 0, 2, -6, 0, 0;
    0, 1, 21, 21, 1, -5, 15, 0, 2, -5, 0;
    0, 0, 1, 15, 15, 1, -4, 10, 0, 2, -4;
    -4, 0, 0, 0, 10, 10, 1, -3, 6, 0, 1;
    1, -3, 0, 0, 0, 6, 6, 1, -2, 3, 0;
    0, 1, -2, 0, 0, 0, 3, 3, 1, -1, 1;
    1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def bird3 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-116, -20, 56, -84, 6, -21, 28, 1, -3, 21, -84;
    -84, -83, -5, 21, -56, 3, -12, 21, 0, 3, -6;
    -6, -56, -55, -5, 15, -35, 3, -10, 15, 0, 2;
    2, -5, -35, -34, -4, 10, -20, 3, -8, 10, 0;
    0, 2, -4, -20, -19, -3, 6, -10, 3, -6, 6;
    6, 0, 1, 0, -10, -9, -2, 3, -4, 2, -2;
    -2, 3, 0, 0, 0, -4, -3, -1, 1, -1, 1;
    1, -1, 1, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def bird4 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![180, 57, -112, 125, -35, 63, -55, 4, -3, -35, 120;
    120, 118, 10, -35, 67, -14, 30, -35, 6, -15, 15;
    15, 65, 62, 10, -20, 33, -12, 20, -20, 5, -8;
    -8, 10, 31, 27, 6, -10, 14, -9, 12, -10, 3;
    3, -6, 6, 12, 9, 3, -4, 5, -6, 6, -4;
    -4, 2, -2, 0, 3, 1, 1, -1, 1, -2, 1;
    1, -1, 1, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def bird5 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-162, -90, 133, -126, 85, -104, 74, -34, 25, 30, -92;
    -92, -103, -10, 32, -45, 26, -40, 38, -23, 30, -20;
    -20, -31, -34, -10, 13, -15, 18, -20, 18, -15, 12;
    12, -10, -6, -3, -4, 4, -4, 9, -8, 7, -6;
    -6, 6, -4, 0, 3, -1, 1, -1, 3, -2, 1;
    1, -2, 1, 0, 1, 2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def bird6 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![70, 73, -85, 94, -109, 103, -86, 76, -49, 12, 9;
    9, 52, 2, -13, 13, -24, 30, -30, 33, -30, 18;
    18, -17, 0, 3, -2, 1, -12, 11, -12, 15, -8;
    -8, 7, -11, -9, 0, 0, 0, -3, 3, -3, 3;
    3, -2, 1, -2, -3, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def bird7 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-16, 0, 18, -55, 67, -68, 84, -82, 66, -65, 45;
    45, -16, 7, 0, 1, 8, -13, 16, -21, 18, -12;
    -12, 27, 7, 1, -1, 1, 2, -3, 4, -5, 3;
    3, -3, 6, 3, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def bird8 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![72, -47, 8, 18, -1, 34, -53, 51, -67, 64, -31;
    -31, 15, -5, 1, -1, 2, 3, -4, 5, -7, 4;
    4, -8, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def bird9 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-130, 25, -5, 1, -14, -11, 16, -17, 31, -20, 4;
    4, -13, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def bird10 : Matrix (Fin 11) (Fin 11) ℤ :=
  !![69, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]


private theorem sample_circulant_fin :
    (circ sampleEps).submatrix (ZMod.finEquiv 11).toEquiv
      (ZMod.finEquiv 11).toEquiv = bird0 := by
  decide +kernel

private theorem bird_step0 : BirdDet.Spec.stepEntry bird0 bird0 = bird1 := by
  decide +kernel

private theorem bird_step1 : BirdDet.Spec.stepEntry bird0 bird1 = bird2 := by
  decide +kernel

private theorem bird_step2 : BirdDet.Spec.stepEntry bird0 bird2 = bird3 := by
  decide +kernel

private theorem bird_step3 : BirdDet.Spec.stepEntry bird0 bird3 = bird4 := by
  decide +kernel

private theorem bird_step4 : BirdDet.Spec.stepEntry bird0 bird4 = bird5 := by
  decide +kernel

private theorem bird_step5 : BirdDet.Spec.stepEntry bird0 bird5 = bird6 := by
  decide +kernel

private theorem bird_step6 : BirdDet.Spec.stepEntry bird0 bird6 = bird7 := by
  decide +kernel

private theorem bird_step7 : BirdDet.Spec.stepEntry bird0 bird7 = bird8 := by
  decide +kernel

private theorem bird_step8 : BirdDet.Spec.stepEntry bird0 bird8 = bird9 := by
  decide +kernel

private theorem bird_step9 : BirdDet.Spec.stepEntry bird0 bird9 = bird10 := by
  decide +kernel


private def sampleArray : Array ℤ :=
  #[1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1]

private theorem sampleArray_size : sampleArray.size = 11 * 11 := by decide

private theorem sampleArray_matrix :
    Matrix.ofArray sampleArray sampleArray_size = bird0 := by
  decide +kernel

private theorem bird_sumFrom_Ico (lo : ℕ) (f : ℕ → ℤ) :
    BirdDet.sumFrom 11 lo f = ∑ k ∈ Finset.Ico lo 11, f k := by
  induction lo using BirdDet.sumFrom_induct 11 with
  | step lo hlo ih =>
    rw [BirdDet.sumFrom_step 11 lo f hlo, ih,
      ← Finset.sum_eq_sum_Ico_succ_bot hlo f]
  | stop lo hlo =>
    rw [BirdDet.sumFrom_stop 11 lo f hlo, Finset.Ico_eq_empty hlo, Finset.sum_empty]

private theorem bird_sumFrom_fin_tail (i : Fin 11) (f : ℕ → ℤ) :
    BirdDet.sumFrom 11 (i.val + 1) f = ∑ k ∈ Finset.Ioi i, f k.val := by
  calc
    _ = ∑ k ∈ Finset.Ico (i.val + 1) 11, f k := bird_sumFrom_Ico _ _
    _ = ∑ k ∈ (Finset.range 11).filter (i.val < ·), f k := by
      congr
      ext
      aesop
    _ = ∑ k ∈ Finset.range 11, if i.val < k then f k else 0 := by
      rw [Finset.sum_filter]
    _ = ∑ k : Fin 11, if i.val < k.val then f k.val else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
    _ = ∑ k ∈ Finset.Ioi i, f k.val := by
      simp [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

/-- Bridge to the public array algorithm, proved from its bounded-entry recurrences. -/
private theorem bird_array_iterate (A : Array ℤ) (hA : A.size = 11 * 11)
    (t : ℕ) (i j : Fin 11) :
    ((BirdDet.stepEntry 11 A)^[t] (BirdDet.get 11 A)) i.val j.val =
      (BirdDet.Spec.stepEntry (Matrix.ofArray A hA))^[t] (Matrix.ofArray A hA) i j := by
  rw [Matrix.ofArray_eq_of_getD]
  induction t generalizing i j with
  | zero => simp [BirdDet.get_eq]
  | succ t ih =>
    simp_rw [Function.iterate_succ_apply', BirdDet.stepEntry_eq,
      BirdDet.Spec.stepEntry_eq, bird_sumFrom_fin_tail, ih,
      Matrix.of_apply, BirdDet.get_eq]


private theorem bird_iterate :
    (BirdDet.Spec.stepEntry bird0)^[10] bird0 = bird10 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [bird_step0, bird_step1, bird_step2, bird_step3, bird_step4, bird_step5, bird_step6, bird_step7, bird_step8, bird_step9]

theorem sample_certificate : certificate sampleEps = 69 := by
  change (circ sampleEps).det = 69
  rw [← Matrix.det_submatrix_equiv_self (ZMod.finEquiv 11).toEquiv (circ sampleEps),
    sample_circulant_fin, ← sampleArray_matrix,
    BirdDet.det_eq_birdDet sampleArray sampleArray_size, BirdDet.birdDet_succ]
  have he := bird_array_iterate sampleArray sampleArray_size 10 (0 : Fin 11) (0 : Fin 11)
  rw [sampleArray_matrix, bird_iterate] at he
  change (BirdDet.stepEntry 11 sampleArray)^[10] (BirdDet.get 11 sampleArray) 0 0 =
    bird10 0 0 at he
  change (-1 : ℤ) ^ 10 *
    (BirdDet.stepEntry 11 sampleArray)^[10] (BirdDet.get 11 sampleArray) 0 0 = 69
  rw [he]
  decide +kernel

theorem sample_certificate_natAbs : (certificate sampleEps).natAbs = 69 := by
  rw [sample_certificate]
  decide +kernel

theorem sample_geometric : BlockUnit.geometric 4 3 11 = 4017157 := by
  decide +kernel

theorem sample_base_numerator : wordNumerator (BlockUnit.base [] 2) = 1 := by
  decide +kernel

/-- The geometric factor cannot be cancelled as if the pattern were a unit. -/
theorem sample_not_dvd_without_certificate :
    ¬ BlockUnit.geometric 4 3 11 ∣
      (cycleRoot (word [] 2 sampleEps)).den * wordNumerator (BlockUnit.base [] 2) := by
  rw [sample_geometric, sample_reduced_denominator, sample_base_numerator]
  decide +kernel

/-- Retaining the determinant's nonunit loss restores the true divisibility. -/
theorem sample_dvd_with_certificate :
    BlockUnit.geometric 4 3 11 ∣
      (cycleRoot (word [] 2 sampleEps)).den * wordNumerator (BlockUnit.base [] 2) *
        (certificate sampleEps).natAbs := by
  rw [sample_geometric, sample_reduced_denominator, sample_base_numerator,
    sample_certificate_natAbs]
  decide +kernel

theorem sample_certificate_gcd :
    Nat.gcd (BlockUnit.geometric 4 3 11) (certificate sampleEps).natAbs = 23 := by
  rw [sample_geometric, sample_certificate_natAbs]
  decide +kernel

#print axioms sample_word
#print axioms sample_reduced_denominator
#print axioms sample_certificate
#print axioms sample_not_dvd_without_certificate
#print axioms sample_dvd_with_certificate
#print axioms sample_certificate_gcd

end CollatzConjecture.PrimeBlock
