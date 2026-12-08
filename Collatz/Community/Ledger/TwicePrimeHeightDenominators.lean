import Mathlib
import Collatz.Community.Ledger.PrimeBlockPatternDenominators
import Collatz.Community.Ledger.BinaryAlphabetCycles

/-!
# Arbitrary-height twice-prime block denominators

Let g=2p with p prime and p>=5. A word consists of g copies of
u ++ [a + eps(j+1) - eps(j)], where u is positive and 0<=eps<=H<a.
Set Q=length(u)+1, S=sum(u)+a, and assume 3^Q<2^S.
At the explicit budget g^64*2^(64H)<=2^Q, every rotation-primitive
word of this form has reduced root denominator b satisfying
2^(gQ)<b^16. The module also rules out a positive closed integer
affine orbit for the actual word.

No binary, modular-unit, supplied-resultant-nonzero or external
analytic hypothesis is used. Nonvanishing is derived from the
fact that a nonzero difference of two powers of two identifies
both exponents. Vanishing at a primitive 2p-root would therefore
force period p or period 2 in the height pattern. An integral
resultant bounds the possible composite-factor cancellation.

The earlier binary prototype is omitted from this publication's
progress claim. Its integer exclusion is already implied by the
accepted SingleWindowCycles balanced-window theorem. The arbitrary
height result allows jumps of three or larger and increasing H.
The existing all-block word model and its source credits are imported
unchanged from PrimeBlockPatternDenominators.

This is a supporting Cycle Arithmetic theorem. The unrestricted
cycle-word exclusion and noDivergentOrbit remain open.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace CollatzConjecture.TwicePrimeNonvanishing

open Polynomial Finset
open Fin.CommRing

noncomputable def maskPolynomial {n : ℕ} (eps : Fin n → ℕ) : ℤ[X] :=
  ∑ i, Polynomial.monomial i.val (eps i : ℤ)

def halfDifference {p : ℕ} (eps : Fin (2*p) → ℕ) (i : Fin p) : ℤ :=
  (eps ⟨i.val,by omega⟩:ℤ)-(eps ⟨i.val+p,by omega⟩:ℤ)

def ShiftInvariant {n : ℕ} [NeZero n] (eps : Fin n → ℕ) (d : ℕ) : Prop :=
  ∀ i, eps (i+(d:Fin n))=eps i

private theorem half_power_neg_one {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : 0<p) {ζ : K} (hζ : IsPrimitiveRoot ζ (2*p)) :
    ζ^p = -1 := by
  have hs : (ζ^p)^2=1 := by
    rw [←pow_mul,Nat.mul_comm p 2]
    exact hζ.pow_eq_one
  have hn : ζ^p≠1 := hζ.pow_ne_one_of_pos_of_lt hp.ne' (by omega)
  exact (sq_eq_one_iff.mp hs).resolve_left hn

private theorem neg_primitive {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : 0<p) (hodd : Odd p) {ζ : K} (hζ : IsPrimitiveRoot ζ (2*p)) :
    IsPrimitiveRoot (-ζ) p := by
  have hhalf := half_power_neg_one hp hζ
  constructor
  · rw [neg_pow,hodd.neg_one_pow,hhalf]
    ring
  · intro n hn
    have hz : ζ^(n*2)=1 := by
      calc
        ζ^(n*2) = (ζ^2)^n := by rw [←pow_mul,Nat.mul_comm n 2]
        _ = ((-ζ)^2)^n := by congr 1; ring
        _ = ((-ζ)^n)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 2 n]
        _ = 1 := by rw [hn]; simp
    have hd := hζ.dvd_of_pow_eq_one (n*2) hz
    obtain ⟨t,ht⟩ := hd
    refine ⟨t,?_⟩
    nlinarith only [ht]

private theorem split_mask_sum {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : 0<p) {ζ : K} (hζ : IsPrimitiveRoot ζ (2*p))
    (eps : Fin (2*p) → ℕ) :
    ∑ i : Fin (2*p), (eps i : K)*ζ^i.val =
      ∑ i : Fin p, (halfDifference eps i:K)*ζ^i.val := by
  have hhalf := half_power_neg_one hp hζ
  have he : 2*p=p+p := by omega
  have hs : (∑ i : Fin (2*p), (eps i:K)*ζ^i.val) =
      ∑ i : Fin (p+p), (eps (Fin.cast he.symm i):K)*ζ^i.val := by
    simpa only [finCongr_apply,Fin.val_cast] using
      (Equiv.sum_comp (finCongr he.symm) (fun i : Fin (2*p) => (eps i:K)*ζ^i.val)).symm
  rw [hs,Fin.sum_univ_add,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi₁ : Fin.cast he.symm (Fin.castAdd p i) = (⟨i.val,by omega⟩ : Fin (2*p)) := Fin.ext rfl
  have hi₂ : Fin.cast he.symm (Fin.natAdd p i) = (⟨i.val+p,by omega⟩ : Fin (2*p)) := by
    apply Fin.ext; simp [Nat.add_comm]
  rw [hi₁,hi₂]
  simp only [Fin.val_castAdd,Fin.val_natAdd,Nat.add_comm p i.val,pow_add,hhalf,
    halfDifference,Int.cast_sub,Int.cast_natCast]
  ring

theorem alternating_differences_constant {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2*p)) (eps : Fin (2*p) → ℕ)
    (hz : ∑ i : Fin (2*p), (eps i:K)*ζ^i.val=0) :
    ∀ i j : Fin p,
      (-1:ℤ)^i.val*halfDifference eps i =
      (-1:ℤ)^j.val*halfDifference eps j := by
  have hn := neg_primitive hp.pos hodd hζ
  apply (hn.sum_eq_zero_iff_forall_eq_int hp _).mp
  have hh := split_mask_sum hp.pos hζ eps
  have hh0 : (∑ i : Fin p, (halfDifference eps i:K)*ζ^i.val)=0 := hh.symm.trans hz
  calc
    _ =
        ∑ i : Fin p, (halfDifference eps i:K)*ζ^i.val := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
      rw [neg_pow]
      have hs : (-1:K)^i.val*(-1)^i.val=1 := by
        rw [←mul_pow]; norm_num
      calc
        _ = ((-1:K)^i.val*(-1)^i.val)*(halfDifference eps i:K)*ζ^i.val := by ring
        _ = _ := by rw [hs]; ring
    _ = 0 := hh0


theorem period_p_of_half_equal {p : ℕ} [NeZero (2*p)] (hp : 0<p)
    (eps : Fin (2*p) → ℕ)
    (hh : ∀ i : Fin p, eps ⟨i.val,by omega⟩=eps ⟨i.val+p,by omega⟩) :
    ShiftInvariant eps p := by
  intro i
  by_cases hi : i.val<p
  · have he : i+(p:Fin (2*p))=(⟨i.val+p,by omega⟩:Fin (2*p)) := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_natCast]
      rw [Nat.mod_eq_of_lt (by omega : p<2*p),Nat.mod_eq_of_lt (by omega)]
    rw [he]
    exact (hh ⟨i.val,hi⟩).symm
  · let j : Fin p := ⟨i.val-p,by omega⟩
    have he : i+(p:Fin (2*p))=(⟨j.val,by omega⟩:Fin (2*p)) := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_natCast]
      rw [Nat.mod_eq_of_lt (by omega : p<2*p),
        Nat.mod_eq_sub_mod (by omega : 2*p ≤ i.val+p),
        Nat.mod_eq_of_lt (by omega)]
      dsimp [j]
      omega
    have hi' : i=(⟨j.val+p,by omega⟩:Fin (2*p)) := by apply Fin.ext; dsimp [j]; omega
    exact (congrArg eps he).trans ((hh j).trans (congrArg eps hi'.symm))


end CollatzConjecture.TwicePrimeNonvanishing

namespace CollatzConjecture.TwicePrimeCertificate

open Polynomial
open scoped Nat

/-- Evaluated Bezout identity for an integer resultant. This cancellation
certificate remains valid over rings with zero divisors. -/
theorem resultant_annihilator {R : Type*} [CommRing R]
    (f g : ℤ[X]) (mapInt : ℤ →+* R) (z t : R)
    (hdeg : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0)
    (hg : Polynomial.eval₂ mapInt z g = 0)
    (hf : t * Polynomial.eval₂ mapInt z f = 0) :
    t * mapInt (f.resultant g) = 0 := by
  obtain ⟨P,Q,_,_,hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    f g le_rfl le_rfl hdeg
  have he := congrArg (Polynomial.eval₂ mapInt z) hbez
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C] at he
  rw [← he,mul_add,← mul_assoc,hf,zero_mul,hg,zero_mul,mul_zero,add_zero]

/-- Rational coprimality establishes nonvanishing of the integer certificate. -/
theorem resultant_ne_zero_of_coprime (f g : ℤ[X])
    (hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    f.resultant g ≠ 0 := by
  have hQ : (f.map (Int.castRingHom ℚ)).resultant (g.map (Int.castRingHom ℚ)) ≠ 0 := by
    intro h
    exact (Polynomial.resultant_eq_zero_iff.mp h).2 hcop
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [Polynomial.natDegree_map_eq_of_injective hinj f,
    Polynomial.natDegree_map_eq_of_injective hinj g,
    Polynomial.resultant_map_map] at hQ
  exact fun h => hQ (by rw [h]; simp)

/-- Unit-bounded coefficients give an explicit factorial bound on the integer
certificate, directly from its Sylvester matrix. -/
theorem resultant_abs_le_factorial (f g : ℤ[X])
    (hf : ∀ i : ℕ, |f.coeff i| ≤ 1)
    (hg : ∀ i : ℕ, |g.coeff i| ≤ 1) :
    |f.resultant g| ≤ ((f.natDegree+g.natDegree)! : ℤ) := by
  have hmat (i j : Fin (f.natDegree+g.natDegree)) :
      |Polynomial.sylvester f g f.natDegree g.natDegree i j| ≤ (1:ℤ) := by
    induction j using Fin.addCases <;>
      simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right]
    · split_ifs <;> first | exact hg _ | norm_num
    · split_ifs <;> first | exact hf _ | norm_num
  have hbound := Matrix.det_le (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)) hmat
  simpa only [Polynomial.resultant,AbsoluteValue.abs_apply,Fintype.card_fin,one_pow,
    nsmul_eq_mul,mul_one] using hbound

/-- A degree budget makes the certificate size independent of the selected mask. -/
theorem resultant_natAbs_le_factorial (f g : ℤ[X]) (n : ℕ)
    (hf : ∀ i : ℕ, |f.coeff i| ≤ 1)
    (hg : ∀ i : ℕ, |g.coeff i| ≤ 1)
    (hdeg : f.natDegree+g.natDegree ≤ n) :
    (f.resultant g).natAbs ≤ Nat.factorial n := by
  have h := resultant_abs_le_factorial f g hf hg
  have hh : (f.resultant g).natAbs ≤ (f.natDegree+g.natDegree)! := by
    have hh' : ((f.resultant g).natAbs:ℤ) ≤ ((f.natDegree+g.natDegree)! : ℤ) := by
      simpa only [Int.natCast_natAbs] using h
    exact_mod_cast hh'
  exact hh.trans (Nat.factorial_le hdeg)

/-- In the integer residue ring, the certificate bounds every possible
cancellation of the polynomial forcing. -/
theorem modulus_dvd_mul_resultant (f g : ℤ[X]) (M : ℕ) (z : ZMod M) (t : ℤ)
    (hdeg : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0)
    (hg : Polynomial.eval₂ (Int.castRingHom (ZMod M)) z g = 0)
    (hf : (t:ZMod M) * Polynomial.eval₂ (Int.castRingHom (ZMod M)) z f = 0) :
    (M:ℤ) ∣ t*(f.resultant g) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa using resultant_annihilator f g
    (Int.castRingHom (ZMod M)) z (t:ZMod M) hdeg hg hf

/-- When both polynomial evaluations annihilate the same scalar, their
integer resultant also annihilates it. -/
theorem resultant_annihilator_pair {R : Type*} [CommRing R]
    (f g : ℤ[X]) (mapInt : ℤ →+* R) (z t : R)
    (hdeg : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0)
    (hf : t * Polynomial.eval₂ mapInt z f = 0)
    (hg : t * Polynomial.eval₂ mapInt z g = 0) :
    t * mapInt (f.resultant g) = 0 := by
  obtain ⟨P,Q,_,_,hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    f g le_rfl le_rfl hdeg
  have he := congrArg (Polynomial.eval₂ mapInt z) hbez
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C] at he
  rw [←he,mul_add,←mul_assoc,hf,zero_mul,←mul_assoc,hg,zero_mul,add_zero]

/-- Arbitrary natural coefficient amplitudes have an explicit determinant
budget. This supports unrestricted power-of-two mask heights. -/
theorem resultant_abs_le_coefficient_bound (f g : ℤ[X]) (M : ℕ)
    (hf : ∀ i : ℕ, |f.coeff i| ≤ (M:ℤ))
    (hg : ∀ i : ℕ, |g.coeff i| ≤ (M:ℤ)) :
    |f.resultant g| ≤ ((f.natDegree+g.natDegree)! : ℤ)*
      (M:ℤ)^(f.natDegree+g.natDegree) := by
  have hmat (i j : Fin (f.natDegree+g.natDegree)) :
      |Polynomial.sylvester f g f.natDegree g.natDegree i j| ≤ (M:ℤ) := by
    induction j using Fin.addCases <;>
      simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right]
    · split_ifs <;> first | exact hg _ | simp
    · split_ifs <;> first | exact hf _ | simp
  have hbound := Matrix.det_le (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)) hmat
  simpa only [Polynomial.resultant,AbsoluteValue.abs_apply,Fintype.card_fin,
    nsmul_eq_mul] using hbound

/-- A larger uniform degree budget bounds every coefficient-bounded resultant.
The nontrivial amplitude premise is automatic for M=2^H. -/
theorem resultant_natAbs_le_coefficient_bound (f g : ℤ[X]) (n M : ℕ)
    (hM : 1≤M)
    (hf : ∀ i : ℕ, |f.coeff i| ≤ (M:ℤ))
    (hg : ∀ i : ℕ, |g.coeff i| ≤ (M:ℤ))
    (hdeg : f.natDegree+g.natDegree ≤ n) :
    (f.resultant g).natAbs ≤ Nat.factorial n*M^n := by
  have h := resultant_abs_le_coefficient_bound f g M hf hg
  have hh : (f.resultant g).natAbs ≤
      (f.natDegree+g.natDegree)!*M^(f.natDegree+g.natDegree) := by
    have hh' : ((f.resultant g).natAbs:ℤ) ≤
        (((f.natDegree+g.natDegree)!*M^(f.natDegree+g.natDegree):ℕ):ℤ) := by
      simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow] using h
    exact_mod_cast hh'
  apply hh.trans
  exact Nat.mul_le_mul (Nat.factorial_le hdeg)
    (Nat.pow_le_pow_right (by omega) hdeg)


end CollatzConjecture.TwicePrimeCertificate

namespace CollatzConjecture.TwicePrimeCyclotomic

open Polynomial Finset

/-- The alternating geometric polynomial for an odd prime. -/
noncomputable def alternating (p : ℕ) : ℤ[X] :=
  ∑ i ∈ range p, monomial i ((-1:ℤ)^i)

theorem alternating_coeff (p i : ℕ) :
    (alternating p).coeff i = if i<p then (-1:ℤ)^i else 0 := by
  simp [alternating,coeff_monomial,Finsupp.single_apply,eq_comm]

theorem alternating_coeff_abs (p i : ℕ) : |(alternating p).coeff i| ≤ 1 := by
  rw [alternating_coeff]
  split_ifs <;> simp

theorem alternating_eq_geometric (p : ℕ) :
    alternating p = ∑ i ∈ range p, (-X:ℤ[X])^i := by
  apply sum_congr rfl
  intro i hi
  have hbase : (monomial 1 (-1:ℤ):ℤ[X]) = -X := by
    rw [←C_mul_X_eq_monomial]
    simp
  rw [←hbase,monomial_pow]
  simp

theorem alternating_mul (p : ℕ) (hp : Odd p) :
    alternating p*(X+1) = X^p+1 := by
  rw [alternating_eq_geometric]
  have h := geom_sum_mul (-X:ℤ[X]) p
  rw [hp.neg_pow] at h
  linear_combination -h

/-- The primitive twice-prime factor is exactly the alternating polynomial. -/
theorem alternating_eq_cyclotomic (p : ℕ) (hp : Nat.Prime p) (hp2 : p≠2) :
    alternating p = cyclotomic (2*p) ℤ := by
  have hodd := hp.odd_of_ne_two hp2
  have hnd : ¬p∣2 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0<(2:ℕ)) hd
    have hlo := hp.two_le
    omega
  have he := cyclotomic_expand_eq_cyclotomic_mul hp hnd ℤ
  have hexp : (X:ℤ[X])^p+1 = cyclotomic (2*p) ℤ*(X+1) := by
    simpa using he
  apply mul_right_cancel₀ (cyclotomic_ne_zero 2 ℤ)
  rw [cyclotomic_two,alternating_mul p hodd,hexp]

theorem cyclotomic_coeff_abs (p : ℕ) (hp : Nat.Prime p) (hp2 : p≠2) (i : ℕ) :
    |(cyclotomic (2*p) ℤ).coeff i| ≤ 1 := by
  rw [←alternating_eq_cyclotomic p hp hp2]
  exact alternating_coeff_abs p i

theorem natDegree_cyclotomic (p : ℕ) (hp : Nat.Prime p) (hp2 : p≠2) :
    (cyclotomic (2*p) ℤ).natDegree = p-1 := by
  rw [Polynomial.natDegree_cyclotomic,Nat.totient_two_mul_of_odd (hp.odd_of_ne_two hp2),
    Nat.totient_prime hp]

theorem irreducible_rat (p : ℕ) (hp : Nat.Prime p) :
    Irreducible (cyclotomic (2*p) ℚ) :=
  Polynomial.cyclotomic.irreducible_rat (by have := hp.pos; omega)

/-- The cyclotomic resultant controls cancellation with one explicit linear
loss, even when z+1 is a zero divisor in the residue ring. -/
theorem annihilator_with_linear_loss {R : Type*} [CommRing R]
    (p : ℕ) (hp : Nat.Prime p) (hp2 : p≠2) (f : ℤ[X])
    (mapInt : ℤ →+* R) (z t A B : R)
    (hpower : z^p+1=0) (hscale : z*B=A)
    (hf : t*Polynomial.eval₂ mapInt z f=0) :
    t*mapInt (f.resultant (cyclotomic (2*p) ℤ))*(A+B)=0 := by
  have he := congrArg (Polynomial.eval₂ mapInt z) (alternating_mul p (hp.odd_of_ne_two hp2))
  rw [alternating_eq_cyclotomic p hp hp2] at he
  simp only [Polynomial.eval₂_mul,Polynomial.eval₂_add,Polynomial.eval₂_pow,
    Polynomial.eval₂_X,Polynomial.eval₂_one] at he
  have hg : (t*(z+1))*Polynomial.eval₂ mapInt z (cyclotomic (2*p) ℤ)=0 := by
    calc
      _ = t*(Polynomial.eval₂ mapInt z (cyclotomic (2*p) ℤ)*(z+1)) := by ring
      _ = 0 := by rw [he,hpower,mul_zero]
  have hft : (t*(z+1))*Polynomial.eval₂ mapInt z f=0 := by
    calc
      _ = (z+1)*(t*Polynomial.eval₂ mapInt z f) := by ring
      _ = 0 := by rw [hf,mul_zero]
  have hdeg : f.natDegree≠0 ∨ (cyclotomic (2*p) ℤ).natDegree≠0 := by
    right
    rw [natDegree_cyclotomic p hp hp2]
    have := hp.two_le
    omega
  have hc := TwicePrimeCertificate.resultant_annihilator_pair f
    (cyclotomic (2*p) ℤ) mapInt z (t*(z+1)) hdeg hft hg
  calc
    _ = ((t*(z+1))*mapInt (f.resultant (cyclotomic (2*p) ℤ)))*B := by
      rw [←hscale]
      ring
    _ = 0 := by rw [hc,zero_mul]

/-- The nonnegative certificate has the same annihilation property, allowing
the actual denominator bounds to use its natural absolute value. -/
theorem annihilator_with_natAbs_loss {R : Type*} [CommRing R]
    (p : ℕ) (hp : Nat.Prime p) (hp2 : p≠2) (f : ℤ[X])
    (mapInt : ℤ →+* R) (z t A B : R)
    (hpower : z^p+1=0) (hscale : z*B=A)
    (hf : t*Polynomial.eval₂ mapInt z f=0) :
    t*((f.resultant (cyclotomic (2*p) ℤ)).natAbs:R)*(A+B)=0 := by
  let r:=f.resultant (cyclotomic (2*p) ℤ)
  have hc := annihilator_with_linear_loss p hp hp2 f mapInt z t A B hpower hscale hf
  change t*mapInt r*(A+B)=0 at hc
  have hcast : (r.natAbs:R)=mapInt |r| := by
    rw [←Int.natCast_natAbs]
    simp
  change t*(r.natAbs:R)*(A+B)=0
  rw [hcast]
  rcases le_total 0 r with hr|hr
  · rw [abs_of_nonneg hr]
    exact hc
  · rw [abs_of_nonpos hr,map_neg]
    have hn:=congrArg Neg.neg hc
    simpa only [neg_mul,mul_neg,neg_zero] using hn


end CollatzConjecture.TwicePrimeCyclotomic

namespace CollatzConjecture.TwicePrimeActual

open PrimeBlock BinaryAlphabet Finset

private theorem prefix_append (u : List ℕ) (a : ℕ) (H : ℕ → ℕ) (m n : ℕ) :
    BlockUnit.prefixWord u a H (m+n) =
      BlockUnit.prefixWord u a H m ++
        BlockUnit.prefixWord u a (fun j => H (m+j)) n := by
  induction n with
  | zero => simp [BlockUnit.prefixWord]
  | succ n ih =>
    rw [Nat.add_succ,BlockUnit.prefixWord,ih,BlockUnit.prefixWord]
    simp only [List.append_assoc,Nat.add_assoc]

private theorem prefix_period_append (u : List ℕ) (a : ℕ) (H : ℕ → ℕ) (m n : ℕ)
    (hm : ∀ j, H (m+j)=H j) :
    BlockUnit.prefixWord u a H (m+n) =
      BlockUnit.prefixWord u a H m ++ BlockUnit.prefixWord u a H n := by
  rw [prefix_append]
  congr 1
  exact congrArg (fun K => BlockUnit.prefixWord u a K n) (funext hm)

/-- A period of the block mask is an actual exponent-word rotation period.
No positivity, sum or integrality premise is needed. -/
theorem rotate_of_mask_period {g : ℕ} (u : List ℕ) (a : ℕ)
    (eps : ZMod g → ℕ) (d : ℕ) (hd : d≤g)
    (hperiod : ∀ i : ZMod g, eps (i+(d:ZMod g))=eps i) :
    (PrimeBlock.word u a eps).rotate (d*(u.length+1))=PrimeBlock.word u a eps := by
  let H:=PrimeBlock.height eps
  have hD (j : ℕ) : H (d+j)=H j := by
    dsimp [H,PrimeBlock.height]
    simpa only [Nat.cast_add,add_comm] using hperiod (j:ZMod g)
  have hG (j : ℕ) : H (g+j)=H j := by
    simp [H,PrimeBlock.height]
  have hR (j : ℕ) : H (g-d+j)=H j := by
    have h:=hD (g-d+j)
    rw [show d+(g-d+j)=g+j by omega,hG] at h
    exact h.symm
  have hleft := prefix_period_append u a H d (g-d) hD
  have hright := prefix_period_append u a H (g-d) d hR
  rw [Nat.add_sub_of_le hd] at hleft
  rw [Nat.sub_add_cancel hd] at hright
  change (BlockUnit.prefixWord u a H g).rotate (d*(u.length+1))=
    BlockUnit.prefixWord u a H g
  rw [hleft,←BlockUnit.prefixWord_length u a H d,List.rotate_append_length_eq]
  exact hright.symm.trans hleft

/-- Actual primitive words exclude every nontrivial mask period. -/
theorem mask_not_periodic_of_primitive {g : ℕ} [NeZero g]
    (u : List ℕ) (a : ℕ) (eps : ZMod g → ℕ)
    (hprim : PrimitiveRotations (PrimeBlock.word u a eps))
    (d : ℕ) (hd : 0<d) (hdg : d<g) :
    ¬∀ i : ZMod g, eps (i+(d:ZMod g))=eps i := by
  intro hp
  have hr := rotate_of_mask_period u a eps d hdg.le hp
  have hlen := PrimeBlock.word_length u a eps
  have hlen0 : 0<(PrimeBlock.word u a eps).length := by
    rw [hlen]
    exact Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne g)) (by omega)
  have hdlen : d*(u.length+1)<(PrimeBlock.word u a eps).length := by
    rw [hlen]
    exact Nat.mul_lt_mul_of_pos_right hdg (by omega)
  have he : (⟨d*(u.length+1),hdlen⟩ : Fin (PrimeBlock.word u a eps).length) =
      ⟨0,hlen0⟩ := hprim (by simpa using hr)
  have he' := congrArg Fin.val he
  simp only at he'
  have hdpos := Nat.mul_pos hd (show 0<u.length+1 by omega)
  omega


/-- The homogeneous primitive twice-prime factor. -/
def factor (A B p : ℕ) : ℕ := (A^p+B^p)/(A+B)

theorem factor_identity (A B p : ℕ) (hp : Odd p) :
    (A+B)*factor A B p=A^p+B^p := by
  exact Nat.mul_div_cancel' (hp.nat_add_dvd_pow_add_pow A B)

theorem factor_pos (A B p : ℕ) (hp : Odd p) (hA : 0<A) :
    0<factor A B p := by
  have hi:=factor_identity A B p hp
  have hpow : 0<A^p := pow_pos hA _
  by_contra! h
  rw [show factor A B p=0 by omega,mul_zero] at hi
  omega

theorem factor_dvd_pow_sub (A B p : ℕ) (hp : Odd p) (hAB : B≤A) :
    factor A B p ∣ A^(2*p)-B^(2*p) := by
  have hmul:=factor_identity A B p hp
  have hd : factor A B p ∣ A^p+B^p :=
    ⟨A+B,by simpa only [Nat.mul_comm] using hmul.symm⟩
  apply hd.trans
  refine ⟨A^p-B^p,?_⟩
  have hpw:=Nat.pow_le_pow_left hAB p
  have hsub:=Nat.sub_add_cancel hpw
  have hsq:=Nat.sub_add_cancel (Nat.mul_le_mul hpw hpw)
  rw [show 2*p=p*2 by omega,pow_mul,pow_mul,pow_two,pow_two]
  zify [hpw,Nat.mul_le_mul hpw hpw]
  ring


private theorem geometric_add (A B m n : ℕ) :
    BlockUnit.geometric A B (m+n)=
      B^n*BlockUnit.geometric A B m+A^m*BlockUnit.geometric A B n := by
  induction n with
  | zero => simp [BlockUnit.geometric]
  | succ n ih =>
    rw [Nat.add_succ,BlockUnit.geometric,ih,BlockUnit.geometric,pow_succ,pow_add]
    ring

theorem factor_dvd_geometric (A B p : ℕ) (hp : Odd p) :
    factor A B p ∣ BlockUnit.geometric A B (2*p) := by
  have hmul:=factor_identity A B p hp
  have hd : factor A B p ∣ A^p+B^p :=
    ⟨A+B,by simpa only [Nat.mul_comm] using hmul.symm⟩
  rw [show 2*p=p+p by omega,geometric_add]
  have he : B^p*BlockUnit.geometric A B p+A^p*BlockUnit.geometric A B p =
      (A^p+B^p)*BlockUnit.geometric A B p := by ring
  rw [he]
  exact dvd_mul_of_dvd_left hd _



/-- The quotient factor gives a negative p-th power relation even over the
possibly nonreduced residue ring. -/
theorem factor_power_relation (A B p : ℕ) (hp : Odd p)
    (hCB : Nat.Coprime (factor A B p) B) (z : ZMod (factor A B p))
    (hz : z*(B:ZMod (factor A B p))=(A:ZMod (factor A B p))) :
    z^p+1=0 := by
  let C:=factor A B p
  let R:=ZMod C
  have hc : C ∣ A^p+B^p :=
    ⟨A+B,by simpa only [Nat.mul_comm] using (factor_identity A B p hp).symm⟩
  have hzero : (A:R)^p+(B:R)^p=0 := by
    have hh:=(ZMod.natCast_eq_zero_iff (A^p+B^p) C).mpr hc
    simpa only [Nat.cast_add,Nat.cast_pow] using hh
  have hB : IsUnit (B:R):=(ZMod.isUnit_iff_coprime B C).mpr hCB.symm
  have hmul : (z^p+1)*(B:R)^p=0 := by
    rw [←hz,mul_pow] at hzero
    linear_combination hzero
  exact (IsUnit.pow p hB).mul_left_eq_zero.mp hmul


end CollatzConjecture.TwicePrimeActual

namespace CollatzConjecture.TwicePrimeHeightNonvanishing
open Polynomial Finset
open Fin.CommRing
open TwicePrimeNonvanishing

private theorem positive_difference_injective {a b c d : ℕ}
    (hab : b<a) (hcd : d<c)
    (heq : (2:ℕ)^a+2^d=2^c+2^b) : a=c ∧ b=d := by
  have hbd : b=d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · have ha : (2:ℕ)^(b+1)∣2^a := pow_dvd_pow 2 (by omega)
      have hc : (2:ℕ)^(b+1)∣2^c := pow_dvd_pow 2 (by omega)
      have hd : (2:ℕ)^(b+1)∣2^d := pow_dvd_pow 2 (by omega)
      have hb : (2:ℕ)^(b+1)∣2^b :=
        (Nat.dvd_add_right hc).mp (heq ▸ dvd_add ha hd)
      have hle := Nat.le_of_dvd (by positivity : 0<(2:ℕ)^b) hb
      have hlt := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by omega : b<b+1)
      omega
    · have ha : (2:ℕ)^(d+1)∣2^a := pow_dvd_pow 2 (by omega)
      have hb : (2:ℕ)^(d+1)∣2^b := pow_dvd_pow 2 (by omega)
      have hc : (2:ℕ)^(d+1)∣2^c := pow_dvd_pow 2 (by omega)
      have hd : (2:ℕ)^(d+1)∣2^d :=
        (Nat.dvd_add_right ha).mp (heq.symm ▸ dvd_add hc hb)
      have hle := Nat.le_of_dvd (by positivity : 0<(2:ℕ)^d) hd
      have hlt := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by omega : d<d+1)
      omega
  subst d
  have hp : (2:ℕ)^a=2^c := by omega
  exact ⟨(Nat.pow_right_inj (by decide : 1<(2:ℕ))).mp hp,rfl⟩

/-- A nonzero difference of two nonnegative powers of two identifies both
exponents. This keeps the size of the exponents unrestricted. -/
theorem two_pow_difference_injective {a b c d : ℕ}
    (hne : a≠b) (heq : (2:ℤ)^a-2^b=2^c-2^d) : a=c ∧ b=d := by
  have hsum : (2:ℕ)^a+2^d=2^c+2^b := by
    exact_mod_cast (show (2:ℤ)^a+2^d=2^c+2^b by linarith only [heq])
  rcases lt_or_gt_of_ne hne with hab|hab
  · have hcd : c<d := by
      by_contra! h
      have hl := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h
      have hr := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) hab
      omega
    have hh := positive_difference_injective hab hcd (by omega : (2:ℕ)^b+2^c=2^d+2^a)
    exact ⟨hh.2,hh.1⟩
  · have hcd : d<c := by
      by_contra! h
      have hl := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h
      have hr := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) hab
      omega
    exact positive_difference_injective hab hcd hsum

noncomputable def heightPolynomial {n : ℕ} (eps : Fin n → ℕ) : ℤ[X] :=
  maskPolynomial (fun i => 2^(eps i))


private theorem full_difference_pattern {p : ℕ} [NeZero (2*p)]
    (hp : 0<p) (hodd : Odd p) (eps : Fin (2*p) → ℕ) (c : ℤ)
    (hd : ∀ j : Fin p, halfDifference eps j=c*(-1:ℤ)^j.val) :
    ∀ i : Fin (2*p), (eps i:ℤ)-(eps (i+(p:Fin (2*p))):ℤ)=c*(-1:ℤ)^i.val := by
  intro i
  by_cases hi : i.val<p
  · have he : i+(p:Fin (2*p))=(⟨i.val+p,by omega⟩:Fin (2*p)) := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_natCast]
      rw [Nat.mod_eq_of_lt (by omega : p<2*p),Nat.mod_eq_of_lt (by omega)]
    rw [he]
    exact hd ⟨i.val,hi⟩
  · let j : Fin p := ⟨i.val-p,by omega⟩
    have he : i+(p:Fin (2*p))=(⟨j.val,by omega⟩:Fin (2*p)) := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_natCast]
      rw [Nat.mod_eq_of_lt (by omega : p<2*p),
        Nat.mod_eq_sub_mod (by omega : 2*p ≤ i.val+p),
        Nat.mod_eq_of_lt (by omega)]
      dsimp [j]
      omega
    have hi' : i=(⟨j.val+p,by omega⟩:Fin (2*p)) := by apply Fin.ext; dsimp [j]; omega
    have hpw : (-1:ℤ)^i.val= -((-1:ℤ)^j.val) := by
      have hv : i.val=j.val+p := by dsimp [j]; omega
      rw [hv,pow_add,hodd.neg_one_pow]
      ring
    rw [congrArg eps he,congrArg eps hi',hpw]
    have hh := hd j
    unfold halfDifference at hh
    nlinarith only [hh]

private theorem period_two_of_power_pattern {p : ℕ} [NeZero (2*p)]
    (hp : 0<p) (hodd : Odd p) (eps : Fin (2*p) → ℕ)
    (c : ℤ) (hc : c≠0)
    (hd : ∀ j : Fin p, halfDifference (fun i => 2^(eps i)) j=c*(-1:ℤ)^j.val) :
    ShiftInvariant eps 2 := by
  have hf := full_difference_pattern hp hodd (fun i => 2^(eps i)) c hd
  have hf' (i : Fin (2*p)) :
      (2:ℤ)^(eps i)-2^(eps (i+(p:Fin (2*p))))=c*(-1:ℤ)^i.val := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hf i
  intro i
  have h₁ := hf' i
  have h₂ := hf' (i+(2:Fin (2*p)))
  have hpar : Even (i+(2:Fin (2*p))).val ↔ Even i.val := by
    rw [Nat.even_iff,Nat.even_iff]
    have hd2 : 2∣2*p := ⟨p,rfl⟩
    change ((i.val+(2%(2*p)))%(2*p))%2=0 ↔ i.val%2=0
    rw [Nat.mod_mod_of_dvd _ hd2,Nat.add_mod,Nat.mod_mod_of_dvd _ hd2]
    norm_num
  have hpow : (-1:ℤ)^(i+(2:Fin (2*p))).val=(-1)^i.val :=
    neg_one_pow_congr hpar
  rw [hpow] at h₂
  have hn : eps i≠eps (i+(p:Fin (2*p))) := by
    intro he
    rw [he,sub_self] at h₁
    exact (mul_ne_zero hc (pow_ne_zero _ (by norm_num))) h₁.symm
  have hi := (two_pow_difference_injective hn (h₁.trans h₂.symm)).1
  have heq : (i+(2:Fin (2*p)))=(i+((2:ℕ):Fin (2*p))) := rfl
  change eps (i+(2:Fin (2*p)))=eps i
  exact hi.symm

/-- A height mask of arbitrary natural size can vanish at a primitive
twice-prime root only if the heights themselves have a proper factor period. -/
theorem height_vanishing_has_period {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [NeZero (2*p)] (hp : p.Prime) (hodd : Odd p) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2*p)) (eps : Fin (2*p) → ℕ)
    (hz : ∑ i : Fin (2*p), (2:K)^(eps i)*ζ^i.val=0) :
    ShiftInvariant eps p ∨ ShiftInvariant eps 2 := by
  let zero : Fin p := ⟨0,hp.pos⟩
  let c := halfDifference (fun i => 2^(eps i)) zero
  have hz' : ∑ i : Fin (2*p), ((2^(eps i):ℕ):K)*ζ^i.val=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz
  have he := alternating_differences_constant hp hodd hζ (fun i => 2^(eps i)) hz'
  have hpattern (i : Fin p) :
      halfDifference (fun i => 2^(eps i)) i=c*(-1:ℤ)^i.val := by
    have hh := he i zero
    have hs : (-1:ℤ)^i.val*(-1)^i.val=1 := by rw [←mul_pow]; norm_num
    simp only [zero,pow_zero,one_mul] at hh
    change (-1:ℤ)^i.val*halfDifference (fun i => 2^(eps i)) i=c at hh
    have hmul := congrArg (fun t:ℤ => (-1:ℤ)^i.val*t) hh
    rw [←mul_assoc,hs,one_mul] at hmul
    simpa only [mul_comm] using hmul
  by_cases hc : c=0
  · left
    apply period_p_of_half_equal hp.pos eps
    intro i
    have hh := hpattern i
    rw [hc,zero_mul] at hh
    unfold halfDifference at hh
    have hpw : (2:ℕ)^(eps ⟨i.val,by omega⟩)=2^(eps ⟨i.val+p,by omega⟩) := by
      exact_mod_cast (sub_eq_zero.mp hh)
    exact (Nat.pow_right_inj (by decide : 1<(2:ℕ))).mp hpw
  · right
    exact period_two_of_power_pattern hp.pos hodd eps c hc hpattern

theorem height_root_sum_ne_zero {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [NeZero (2*p)] (hp : p.Prime) (hodd : Odd p) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2*p)) (eps : Fin (2*p) → ℕ)
    (hnp : ¬ShiftInvariant eps p) (hn2 : ¬ShiftInvariant eps 2) :
    (∑ i : Fin (2*p), (2:K)^(eps i)*ζ^i.val)≠0 := by
  intro hz
  exact (height_vanishing_has_period hp hodd hζ eps hz).elim hnp hn2

/-- Natural height patterns require no alphabet, amplitude or modular-unit
premise to supply the primitive cyclotomic nonvanishing certificate. -/
theorem height_coprime_cyclotomic {p : ℕ} [NeZero (2*p)]
    (hp : p.Prime) (hodd : Odd p) (eps : Fin (2*p) → ℕ)
    (hnp : ¬ShiftInvariant eps p) (hn2 : ¬ShiftInvariant eps 2) :
    IsCoprime ((heightPolynomial eps).map (Int.castRingHom ℚ))
      (Polynomial.cyclotomic (2*p) ℚ) := by
  apply IsCoprime.symm
  apply (Irreducible.coprime_iff_not_dvd
    (Polynomial.cyclotomic.irreducible_rat (by have:=hp.pos; omega : 0<2*p))).mpr
  intro hd
  let ζ : ℂ := Complex.exp (2*Real.pi*Complex.I/((2*p:ℕ):ℂ))
  have hζ : IsPrimitiveRoot ζ (2*p) := Complex.isPrimitiveRoot_exp (2*p) (by have:=hp.pos; omega)
  have hΦ : Polynomial.aeval ζ (Polynomial.cyclotomic (2*p) ℚ)=0 := by
    have hh : (Polynomial.cyclotomic (2*p) ℂ).eval ζ=0 :=
      IsPrimitiveRoot.isRoot_cyclotomic (by have:=hp.pos; omega) hζ
    calc
      Polynomial.aeval ζ (Polynomial.cyclotomic (2*p) ℚ) =
        Polynomial.eval ζ ((Polynomial.cyclotomic (2*p) ℚ).map (algebraMap ℚ ℂ)) := by
          rw [Polynomial.eval_map,Polynomial.aeval_def]
      _ = Polynomial.eval ζ (Polynomial.cyclotomic (2*p) ℂ) := by rw [Polynomial.map_cyclotomic]
      _ = 0 := hh
  have he := height_root_sum_ne_zero hp hodd hζ eps hnp hn2
  apply he
  obtain ⟨P,hP⟩ := hd
  have hz : Polynomial.aeval ζ ((heightPolynomial eps).map (Int.castRingHom ℚ))=0 := by
    rw [hP,map_mul,hΦ,zero_mul]
  simpa only [Polynomial.aeval_def,Polynomial.eval₂_map,heightPolynomial,maskPolynomial,
    Polynomial.eval₂_finsetSum,Polynomial.eval₂_monomial,RingHom.comp_apply,map_intCast,
    map_pow,map_natCast,map_ofNat,Nat.cast_pow,Nat.cast_ofNat,Int.cast_natCast] using hz


end CollatzConjecture.TwicePrimeHeightNonvanishing

namespace CollatzConjecture.TwicePrimeHeightActual

open Finset PrimeBlock BinaryAlphabet

private theorem block_sum (u : List ℕ) {a s t : ℕ} (hs : s<a) :
    (BlockUnit.block u a s t).sum+s=u.sum+a+t := by
  simp only [BlockUnit.block,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
  omega

private theorem block_positive {u : List ℕ} {a s t : ℕ}
    (hu : ∀x∈u,0<x) (hs : s<a) : ∀x∈BlockUnit.block u a s t,0<x := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · exact hu x hx
  · have he:=List.mem_singleton.mp hx
    omega

/-- Natural height changes telescope without any binary-height restriction. -/
theorem prefix_sum (u : List ℕ) {a : ℕ} {h : ℕ→ℕ}
    (hh : ∀j,h j<a) (n : ℕ) :
    (BlockUnit.prefixWord u a h n).sum+h 0=n*(u.sum+a)+h n := by
  induction n with
  | zero => simp [BlockUnit.prefixWord]
  | succ n ih =>
    have hb:=block_sum (t:=h (n+1)) u (hh n)
    simp only [BlockUnit.prefixWord,List.sum_append,Nat.add_mul,Nat.one_mul]
    omega

theorem prefix_positive {u : List ℕ} {a : ℕ} {h : ℕ→ℕ}
    (hu : ∀x∈u,0<x) (hh : ∀j,h j<a) (n : ℕ) :
    ∀x∈BlockUnit.prefixWord u a h n,0<x := by
  induction n with
  | zero => simp [BlockUnit.prefixWord]
  | succ n ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ih x hx
    · exact block_positive hu (hh n) x hx

theorem prefix_numerator (u : List ℕ) {a : ℕ} {h : ℕ→ℕ}
    (hh : ∀j,h j<a) (n : ℕ) :
    2^h 0*wordNumerator (BlockUnit.prefixWord u a h n)=
      wordNumerator (BlockUnit.base u a)*
        BlockUnit.weightedSum (2^(u.sum+a)) (3^(u.length+1)) h n := by
  induction n with
  | zero => simp [BlockUnit.prefixWord,wordNumerator,BlockUnit.weightedSum]
  | succ n ih =>
    have hs:=prefix_sum u hh n
    have hp : 2^h 0*2^(BlockUnit.prefixWord u a h n).sum =
        (2^(u.sum+a))^n*2^h n := by
      rw [←pow_add,Nat.add_comm (h 0),hs,pow_add,Nat.mul_comm n (u.sum+a),pow_mul]
    simp only [BlockUnit.prefixWord,wordNumerator_append,BlockUnit.block_length,
      BlockUnit.block_wordNumerator,BlockUnit.weightedSum]
    calc
      _ = 3^(u.length+1)*(2^h 0*wordNumerator (BlockUnit.prefixWord u a h n))+
          wordNumerator (BlockUnit.base u a)*(2^h 0*2^(BlockUnit.prefixWord u a h n).sum) := by ring
      _ = _ := by rw [ih,hp]; ring

theorem word_sum {g : ℕ} (u : List ℕ) {a H : ℕ} (eps : ZMod g→ℕ)
    (ha : H<a) (hH : ∀i,eps i≤H) :
    (PrimeBlock.word u a eps).sum=g*(u.sum+a) := by
  have hs:=prefix_sum (h:=height eps) u (fun j => (hH (j:ZMod g)).trans_lt ha) g
  rw [height_closed eps] at hs
  exact Nat.add_right_cancel hs

theorem word_positive {g : ℕ} {u : List ℕ} {a H : ℕ} {eps : ZMod g→ℕ}
    (hu : ∀x∈u,0<x) (ha : H<a) (hH : ∀i,eps i≤H) :
    ∀x∈PrimeBlock.word u a eps,0<x :=
  prefix_positive hu (fun j => (hH (j:ZMod g)).trans_lt ha) g

theorem word_numerator {g : ℕ} (u : List ℕ) {a H : ℕ} (eps : ZMod g→ℕ)
    (ha : H<a) (hH : ∀i,eps i≤H) :
    2^eps 0*wordNumerator (PrimeBlock.word u a eps)=
      wordNumerator (BlockUnit.base u a)*
        BlockUnit.weightedSum (2^(u.sum+a)) (3^(u.length+1)) (height eps) g := by
  simpa only [height_zero,PrimeBlock.word] using prefix_numerator (h:=height eps) u
    (fun j => (hH (j:ZMod g)).trans_lt ha) g

theorem word_denominator_nat {g : ℕ} (u : List ℕ) {a H : ℕ}
    (eps : ZMod g→ℕ) (ha : H<a) (hH : ∀i,eps i≤H) :
    cycleDenominatorNat (PrimeBlock.word u a eps)=
      (2^(u.sum+a))^g-(3^(u.length+1))^g := by
  simp only [cycleDenominatorNat,PrimeBlock.word_length,word_sum u eps ha hH,
    Nat.mul_comm g (u.sum+a),Nat.mul_comm g (u.length+1),pow_mul]

theorem word_denominator_pos {g : ℕ} [NeZero g] (u : List ℕ) {a H : ℕ}
    (eps : ZMod g→ℕ) (ha : H<a) (hH : ∀i,eps i≤H)
    (hgap : 3^(u.length+1)<2^(u.sum+a)) :
    0<cycleDenominator (PrimeBlock.word u a eps) := by
  have hp:=Nat.pow_lt_pow_left hgap (NeZero.ne g)
  have hp' : (3:ℕ)^(g*(u.length+1))<2^(g*(u.sum+a)) := by
    simpa only [←pow_mul,Nat.mul_comm (u.length+1) g,Nat.mul_comm (u.sum+a) g] using hp
  unfold cycleDenominator
  rw [PrimeBlock.word_length,word_sum u eps ha hH]
  apply sub_pos.mpr
  exact_mod_cast hp'

noncomputable def heightEval {g : ℕ} [NeZero g] {R : Type*} [CommRing R]
    (eps : ZMod g→ℕ) (z : R) : R := ∑i:ZMod g,(2:R)^eps i*z^i.val

theorem height_sum {g : ℕ} [NeZero g] {R : Type*} [CommRing R]
    (eps : ZMod g→ℕ) (z : R) :
    (∑j∈range g,(2:R)^height eps j*z^j)=heightEval eps z := by
  unfold heightEval
  apply sum_bij (fun (j:ℕ) _ => (j:ZMod g))
  · intro j hj
    exact mem_univ _
  · intro j hj k hk he
    have hv:=congrArg ZMod.val he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hj),
      ZMod.val_natCast_of_lt (mem_range.mp hk)] using hv
  · intro i _
    exact ⟨i.val,mem_range.mpr i.val_lt,ZMod.natCast_zmod_val i⟩
  · intro j hj
    rw [ZMod.val_natCast_of_lt (mem_range.mp hj)]
    rfl

/-- General natural-height cancellation at an actual geometric factor. -/
theorem divisor_dvd_den_mul_annihilator {g : ℕ} [NeZero g]
    (u : List ℕ) {a H : ℕ} (eps : ZMod g→ℕ)
    (ha : H<a) (hH : ∀i,eps i≤H)
    (hgap : 3^(u.length+1)<2^(u.sum+a)) (C L : ℕ)
    (hC : C∣BlockUnit.geometric (2^(u.sum+a)) (3^(u.length+1)) g)
    (hann : ∀z:ZMod C,z*(3^(u.length+1):ℕ)=((2^(u.sum+a):ℕ):ZMod C) →
      ∀t:ZMod C,t*heightEval eps z=0 → t*(L:ZMod C)=0) :
    C∣(cycleRoot (PrimeBlock.word u a eps)).den*wordNumerator (BlockUnit.base u a)*L := by
  let A:=2^(u.sum+a)
  let B:=3^(u.length+1)
  let w:=PrimeBlock.word u a eps
  let b:=(cycleRoot w).den
  let W:=wordNumerator (BlockUnit.base u a)
  let R:=ZMod C
  have hd:=word_denominator_pos u eps ha hH hgap
  have hGD : BlockUnit.geometric A B g∣cycleDenominatorNat w := by
    rw [word_denominator_nat u eps ha hH]
    exact BlockUnit.geometric_dvd_pow_sub hgap.le g
  have hCD:=hC.trans hGD
  have hC3:=((cycleDenominatorNat_coprime_three w hd).of_dvd_right hCD).symm
  have hCB : Nat.Coprime C B:=hC3.pow_right (u.length+1)
  have hBunit : IsUnit (B:R):=(ZMod.isUnit_iff_coprime B C).mpr hCB.symm
  let β : Rˣ:=ZMod.unitOfCoprime B hCB.symm
  have hβ : (↑β:R)=(B:R):=ZMod.coe_unitOfCoprime B hCB.symm
  let z : R:=(A:R)*↑(β⁻¹)
  have hA : (A:R)=z*(B:R) := by
    dsimp [z]
    rw [←hβ]
    simp [mul_assoc]
  have hw : (B:R)*(BlockUnit.weightedSum A B (height eps) g:R)=
      (B:R)^g*heightEval eps z := by
    have he:=BlockUnit.weightedSum_cast_mul A B (height eps) g z hA
    rw [height_sum eps z] at he
    exact he
  have hnr : (2:R)^eps 0*(wordNumerator w:R)=
      (W:R)*(BlockUnit.weightedSum A B (height eps) g:R) := by
    have hh:=congrArg (fun x:ℕ=>(x:R)) (word_numerator u eps ha hH)
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hh
  have hbN : (b:R)*(wordNumerator w:R)=0 := by
    have hh:=hCD.trans (BlockUnit.cycle_denominator_dvd_den_mul_numerator w hd)
    have hz:=(ZMod.natCast_eq_zero_iff (b*wordNumerator w) C).mpr hh
    simpa only [Nat.cast_mul] using hz
  have hzero : ((b:R)*(W:R))*((B:R)^g*heightEval eps z)=0 := by
    calc
      _ = (b:R)*(W:R)*((B:R)*(BlockUnit.weightedSum A B (height eps) g:R)) := by rw [hw]
      _ = (B:R)*((b:R)*((W:R)*(BlockUnit.weightedSum A B (height eps) g:R))) := by ring
      _ = (B:R)*((b:R)*((2:R)^eps 0*(wordNumerator w:R))) := by rw [hnr]
      _ = (2:R)^eps 0*(B:R)*((b:R)*(wordNumerator w:R)) := by ring
      _ = 0 := by rw [hbN,mul_zero]
  have hkernel : ((b*W:ℕ):R)*heightEval eps z=0 := by
    have hh : (B:R)^g*(((b:R)*(W:R))*heightEval eps z)=0 := by
      simpa only [mul_assoc,mul_left_comm] using hzero
    have hh' : (((b:R)*(W:R))*heightEval eps z)*(B:R)^g=0 := by simpa only [mul_comm] using hh
    have he:=(IsUnit.pow g hBunit).mul_left_eq_zero.mp hh'
    simpa only [Nat.cast_mul] using he
  have he:=hann z hA.symm (((b*W:ℕ):R)) hkernel
  apply (ZMod.natCast_eq_zero_iff (b*W*L) C).mp
  simpa only [Nat.cast_mul] using he

theorem actual_factor_coprime_base {p : ℕ} [NeZero (2*p)]
    (u : List ℕ) {a H : ℕ} (eps : ZMod (2*p)→ℕ)
    (ha : H<a) (hH : ∀i,eps i≤H) (hp : Odd p)
    (hgap : 3^(u.length+1)<2^(u.sum+a)) :
    Nat.Coprime (TwicePrimeActual.factor (2^(u.sum+a)) (3^(u.length+1)) p) (3^(u.length+1)) := by
  let w:=PrimeBlock.word u a eps
  have hd:=word_denominator_pos u eps ha hH hgap
  have hG : BlockUnit.geometric (2^(u.sum+a)) (3^(u.length+1)) (2*p)∣
      cycleDenominatorNat w := by
    rw [word_denominator_nat u eps ha hH]
    exact BlockUnit.geometric_dvd_pow_sub hgap.le (2*p)
  have hC:=(TwicePrimeActual.factor_dvd_geometric (2^(u.sum+a)) (3^(u.length+1)) p hp).trans hG
  have hC3:=((cycleDenominatorNat_coprime_three w hd).of_dvd_right hC).symm
  exact hC3.pow_right (u.length+1)


end CollatzConjecture.TwicePrimeHeightActual

namespace CollatzConjecture.TwicePrimeHeightNumeric

open scoped Nat

/-- Both the resultant dimension and the height amplitude are paid for by the
explicit base-length budget. -/
theorem certificate_loss (p Q R H : ℕ) (hp : 5≤p)
    (hR : R≤(3*p)!*2^(H*(3*p))) (hbudget : (2*p)^64*2^(64*H)≤2^Q) :
    (4*R)^16≤2^((2*p)*Q) := by
  let g:=2*p
  have hg : 10≤g := by dsimp [g]; omega
  have hfac : (3*p)!≤g^(3*g) := calc
    _ ≤ (3*p)^(3*p) := Nat.factorial_le_pow _
    _ ≤ (g^2)^(3*p) := Nat.pow_le_pow_left (by dsimp [g]; nlinarith) _
    _ = _ := by rw [←pow_mul]; dsimp [g]; ring_nf
  have hRpow : R≤g^(3*g)*2^(H*(3*p)) :=
    hR.trans (Nat.mul_le_mul_right _ hfac)
  have hL : 4*R≤g^(4*g)*2^(4*g*H) := calc
    _ ≤ g*(g^(3*g)*2^(H*(3*p))) := Nat.mul_le_mul (by omega) hRpow
    _ = g^(3*g+1)*2^(H*(3*p)) := by rw [pow_succ]; ring
    _ ≤ g^(4*g)*2^(4*g*H) := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_right (by decide) (by dsimp [g]; nlinarith))
  calc
    (4*R)^16 ≤ (g^(4*g)*2^(4*g*H))^16 := Nat.pow_le_pow_left hL _
    _ = (g^64*2^(64*H))^g := by
      rw [mul_pow,←pow_mul,←pow_mul]
      conv_rhs => rw [mul_pow,←pow_mul,←pow_mul]
      congr 1 <;> congr 1 <;> ring
    _ ≤ (2^Q)^g := Nat.pow_le_pow_left hbudget _
    _ = _ := by rw [←pow_mul]; dsimp [g]; ring_nf

/-- A surviving cyclotomic factor forces an exponential reduced denominator.
All size and cancellation inputs are exact integers. -/
theorem denominator_bound (p S Q C N b R H : ℕ) (hp : 5≤p) (hQ : 0<Q)
    (hSQ : Q≤S) (hgap : 3^Q<2^S) (_hC : 0<C) (hNpos : 0<N) (hb : 0<b) (hRpos : 0<R)
    (hN : N<2^(S-Q)*3^Q)
    (hfactor : (2^S+3^Q)*C=(2^S)^p+(3^Q)^p)
    (hdiv : C∣b*N*R*(2^S+3^Q))
    (hR : R≤(3*p)!*2^(H*(3*p)))
    (hbudget : (2*p)^64*2^(64*H)≤2^Q) :
    2^((2*p)*Q)<b^16 := by
  have hNu : N<2^(2*S-Q) := calc
    _ < 2^(S-Q)*3^Q := hN
    _ < 2^(S-Q)*2^S := Nat.mul_lt_mul_of_pos_left hgap (by positivity)
    _ = _ := by rw [←pow_add]; congr 1; omega
  have hsum : 2^S+3^Q≤2*(2^S) := by omega
  have hprodpos : 0<b*N*R*(2^S+3^Q) := by positivity
  have hcle := Nat.le_of_dvd hprodpos hdiv
  have hP : 2^(p*S)<(4*b*R)*2^(4*S-Q) := by
    have hlow : (2^S)^p≤(2^S+3^Q)*C := by rw [hfactor]; omega
    have hbound := Nat.mul_le_mul_left (2^S+3^Q) hcle
    have hnR := Nat.mul_lt_mul_of_pos_left hNu (Nat.mul_pos hb hRpos)
    have hh : (2^S)^p < b*R*(2^(2*S-Q))*(2*(2^S))^2 := by
      calc
        _ ≤ (2^S+3^Q)*C := hlow
        _ ≤ (2^S+3^Q)*(b*N*R*(2^S+3^Q)) := hbound
        _ = b*R*N*(2^S+3^Q)^2 := by ring
        _ ≤ b*R*N*(2*(2^S))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum _)
        _ < _ := Nat.mul_lt_mul_of_pos_right hnR (by positivity)
    convert hh using 1
    · rw [←pow_mul,Nat.mul_comm S p]
    · rw [show 4*S-Q=(2*S-Q)+(S+S) by omega,pow_add,pow_add]
      ring
  have hleft : 2^((p-4)*S+Q)<4*b*R := by
    have hex : ((p-4)*S+Q)+(4*S-Q)=p*S := by
      have hp4 : (p-4)*S+4*S=p*S := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
      omega
    have hh : 2^((p-4)*S+Q)*2^(4*S-Q)<(4*b*R)*2^(4*S-Q) := by rwa [←pow_add,hex]
    exact Nat.lt_of_mul_lt_mul_right hh
  have hbase : 2^((p-3)*Q)<4*b*R := by
    apply lt_of_le_of_lt _ hleft
    apply Nat.pow_le_pow_right (by decide)
    have hm := Nat.mul_le_mul_left (p-4) hSQ
    have hh : (p-3)*Q=(p-4)*Q+Q := by
      rw [←Nat.add_one_mul]
      congr 1
      omega
    omega
  let T:=2^((2*p)*Q)
  let L:=4*R
  have hT : 1<T := by
    dsimp [T]
    exact Nat.one_lt_pow (Nat.mul_pos (by omega : 0<2*p) hQ).ne' (by decide)
  have hmain : T<(b*L)^5 := by
    have he : (2*p)*Q≤5*((p-3)*Q) := by
      have hh : 2*p≤5*(p-3) := by omega
      nlinarith
    calc
      T ≤ (2^((p-3)*Q))^5 := by dsimp [T]; rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ < (4*b*R)^5 := Nat.pow_lt_pow_left hbase (by decide)
      _ = _ := by dsimp [L]; ring
  have hL : L^16≤T := certificate_loss p Q R H hp hR hbudget
  by_contra! hbad
  change b^16≤T at hbad
  have hmul : (b*L)^16≤T^2 := by
    rw [mul_pow,pow_two]
    exact Nat.mul_le_mul hbad hL
  have hpow := Nat.pow_lt_pow_left hmain (by decide : (16:ℕ)≠0)
  have hupper : ((b*L)^5)^16≤T^10 := by
    rw [←pow_mul,show (5:ℕ)*16=16*5 by decide,pow_mul]
    have hh:=Nat.pow_le_pow_left hmul 5
    simpa only [←pow_mul] using hh
  have hlt := hpow.trans_le hupper
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by omega : 0<T) (by decide : 10≤16))) hlt

end CollatzConjecture.TwicePrimeHeightNumeric

namespace CollatzConjecture.TwicePrimeExclusion

open Polynomial Finset PrimeBlock BinaryAlphabet
open TwicePrimeActual TwicePrimeNonvanishing
open Fin.CommRing
open scoped Nat

def maskFin {g : ℕ} (eps : ZMod g → ℕ) (i : Fin g) : ℕ :=
  eps (i.val:ZMod g)

theorem maskFin_period {g : ℕ} [NeZero g] (eps : ZMod g → ℕ) (d : ℕ)
    (h : ShiftInvariant (maskFin eps) d) :
    ∀ i : ZMod g,eps (i+(d:ZMod g))=eps i := by
  intro i
  have hh:=h (⟨i.val,i.val_lt⟩:Fin g)
  simp only [maskFin,Fin.val_add,Fin.val_natCast,Nat.cast_add,
    ZMod.natCast_mod,ZMod.natCast_zmod_val] at hh
  simpa only [ZMod.natCast_mod] using hh

theorem maskPolynomial_eval {g : ℕ} [NeZero g]
    {R : Type*} [CommRing R] (eps : ZMod g → ℕ) (z : R) :
    Polynomial.eval₂ (Int.castRingHom R) z (maskPolynomial (maskFin eps)) =
      PrimeBlock.eval eps z := by
  simp only [maskPolynomial,Polynomial.eval₂_finsetSum,Polynomial.eval₂_monomial]
  rw [←PrimeBlock.sum_range_eq_eval eps z]
  simpa only [maskFin,Int.coe_castRingHom,Int.cast_natCast] using
    (Fin.sum_univ_eq_sum_range (fun j => (eps (j:ZMod g):R)*z^j) g)

theorem maskPolynomial_coeff {g : ℕ} (eps : Fin g → ℕ) (i : ℕ) :
    (maskPolynomial eps).coeff i =
      if hi:i<g then (eps ⟨i,hi⟩:ℤ) else 0 := by
  classical
  rw [maskPolynomial,Polynomial.finsetSum_coeff]
  by_cases hi : i<g
  · rw [dite_eq_left hi]
    rw [sum_eq_single (⟨i,hi⟩:Fin g)]
    · simp
    · intro j _ hji
      have hn : j.val≠i := by
        intro he
        apply hji
        exact Fin.ext he
      simp [coeff_monomial,Ne.symm hn]
    · simp
  · rw [dite_eq_right hi]
    apply sum_eq_zero
    intro j _
    have hn : j.val≠i := by intro he; subst i; exact hi j.isLt
    simp [coeff_monomial,Ne.symm hn]

theorem maskPolynomial_degree {g : ℕ} (eps : Fin g → ℕ) :
    (maskPolynomial eps).natDegree≤g-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [maskPolynomial_coeff]
  have hn : ¬i<g := by omega
  simp [hn]



end CollatzConjecture.TwicePrimeExclusion

namespace CollatzConjecture.TwicePrimeHeightExclusion

open Polynomial Finset PrimeBlock BinaryAlphabet
open TwicePrimeActual TwicePrimeNonvanishing TwicePrimeHeightNonvanishing
open TwicePrimeExclusion
open scoped Nat

theorem heightPolynomial_eval {g : ℕ} [NeZero g]
    {R : Type*} [CommRing R] (eps : ZMod g→ℕ) (z : R) :
    Polynomial.eval₂ (Int.castRingHom R) z (heightPolynomial (maskFin eps))=
      TwicePrimeHeightActual.heightEval eps z := by
  change Polynomial.eval₂ (Int.castRingHom R) z
    (maskPolynomial (maskFin (fun i:ZMod g=>2^eps i)))=_
  rw [maskPolynomial_eval]
  simp only [PrimeBlock.eval,TwicePrimeHeightActual.heightEval,Nat.cast_pow,Nat.cast_ofNat]

theorem heightPolynomial_coeff_abs {g H : ℕ} (eps : Fin g→ℕ) (hH : ∀i,eps i≤H)
    (i : ℕ) : |(heightPolynomial eps).coeff i|≤(2^H:ℕ) := by
  unfold heightPolynomial
  rw [maskPolynomial_coeff]
  split_ifs with hi
  · simp only [Int.abs_natCast]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (hH ⟨i,hi⟩)
  · simp

/-- Arbitrary natural-valued block heights retain an exponential rational
denominator at the explicit amplitude/length budget. -/
theorem denominator_bound_of_mask_aperiodic {p : ℕ} [NeZero (2*p)]
    {u : List ℕ} {a H : ℕ} {eps : ZMod (2*p)→ℕ}
    (hu : ∀x∈u,0<x) (ha : H<a) (hp : p.Prime) (hp5 : 5≤p)
    (hH : ∀i,eps i≤H)
    (hnp : ¬∀i:ZMod (2*p),eps (i+(p:ZMod (2*p)))=eps i)
    (hn2 : ¬∀i:ZMod (2*p),eps (i+(2:ZMod (2*p)))=eps i)
    (hgap : 3^(u.length+1)<2^(u.sum+a))
    (hbudget : (2*p)^64*2^(64*H)≤2^(u.length+1)) :
    2^((2*p)*(u.length+1))<(cycleRoot (PrimeBlock.word u a eps)).den^16 := by
  classical
  let e:=maskFin eps
  let f:=heightPolynomial e
  let phi:=Polynomial.cyclotomic (2*p) ℤ
  let A:=2^(u.sum+a)
  let B:=3^(u.length+1)
  let C:=TwicePrimeActual.factor A B p
  let b:=(cycleRoot (PrimeBlock.word u a eps)).den
  let N:=wordNumerator (BlockUnit.base u a)
  let r:=(f.resultant phi).natAbs
  have hp2 : p≠2:=by omega
  have hodd:=hp.odd_of_ne_two hp2
  have heH (i:Fin (2*p)) : e i≤H:=hH (i.val:ZMod (2*p))
  have heNp : ¬ShiftInvariant e p:=fun h=>hnp (maskFin_period eps p h)
  have heN2 : ¬ShiftInvariant e 2:=fun h=>hn2 (maskFin_period eps 2 h)
  have hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (phi.map (Int.castRingHom ℚ)) := by
    simpa only [phi,Polynomial.map_cyclotomic] using
      height_coprime_cyclotomic hp hodd e heNp heN2
  have hrne : f.resultant phi≠0:=TwicePrimeCertificate.resultant_ne_zero_of_coprime f phi hcop
  have hrpos : 0<r:=Int.natAbs_pos.mpr hrne
  have hbound : r≤(3*p)!*2^(H*(3*p)) := by
    have hc:=TwicePrimeCertificate.resultant_natAbs_le_coefficient_bound f phi (3*p) (2^H)
      (Nat.one_le_two_pow (n:=H)) (heightPolynomial_coeff_abs e heH) ?_ ?_
    · simpa only [←Nat.pow_mul] using hc
    · intro i
      have hh:=TwicePrimeCyclotomic.cyclotomic_coeff_abs p hp hp2 i
      have hm : (1:ℤ)≤(2^H:ℕ):=by exact_mod_cast Nat.one_le_two_pow (n:=H)
      exact hh.trans hm
    · have hf:=maskPolynomial_degree (fun i=>2^e i)
      have hg:=TwicePrimeCyclotomic.natDegree_cyclotomic p hp hp2
      change (maskPolynomial (fun i=>2^e i)).natDegree+
        (Polynomial.cyclotomic (2*p) ℤ).natDegree≤3*p
      omega
  have hCB : Nat.Coprime C B:=
    TwicePrimeHeightActual.actual_factor_coprime_base u eps ha hH hodd hgap
  have hdv : C∣b*N*(r*(A+B)) := by
    apply TwicePrimeHeightActual.divisor_dvd_den_mul_annihilator u eps ha hH hgap C (r*(A+B))
      (factor_dvd_geometric A B p hodd)
    intro z hz t ht
    have hpower : z^p+1=0:=factor_power_relation A B p hodd hCB z hz
    have he : t*Polynomial.eval₂ (Int.castRingHom (ZMod C)) z f=0 := by
      rw [show f=heightPolynomial (maskFin eps) from rfl,heightPolynomial_eval]
      exact ht
    have hh:=TwicePrimeCyclotomic.annihilator_with_natAbs_loss p hp hp2 f
      (Int.castRingHom (ZMod C)) z t (A:ZMod C) (B:ZMod C) hpower hz he
    simpa only [Nat.cast_mul,Nat.cast_add,mul_assoc] using hh
  have hNpos : 0<N:=wordNumerator_pos (by simp [BlockUnit.base])
  have hbase : ∀x∈BlockUnit.base u a,0<x := by
    intro x hx
    simp only [BlockUnit.base,List.mem_append,List.mem_singleton] at hx
    rcases hx with hx|rfl
    · exact hu x hx
    · omega
  have hcap:=wordNumerator_lt_pow_excess (BlockUnit.base u a) hbase
  simp only [BlockUnit.base,List.length_append,List.length_singleton,List.sum_append,
    List.sum_singleton] at hcap
  have hSQ : u.length+1≤u.sum+a := by
    by_contra! hh
    have h₂:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hh.le
    have h₃:=Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) (u.length+1)
    exact (not_le_of_gt hgap) (h₂.trans h₃)
  apply TwicePrimeHeightNumeric.denominator_bound p (u.sum+a) (u.length+1) C N b r H
    hp5 (by omega) hSQ hgap
    (factor_pos A B p hodd (by positivity)) hNpos (Rat.den_pos _) hrpos hcap
    (factor_identity A B p hodd)
  · simpa only [Nat.mul_assoc] using hdv
  · exact hbound
  · exact hbudget

/-- Actual primitive exponent words supply all mask aperiodicity assumptions. -/
theorem denominator_bound_of_primitive_word {p : ℕ} [NeZero (2*p)]
    {u : List ℕ} {a H : ℕ} {eps : ZMod (2*p)→ℕ}
    (hu : ∀x∈u,0<x) (ha : H<a) (hp : p.Prime) (hp5 : 5≤p)
    (hH : ∀i,eps i≤H) (hprim : PrimitiveRotations (PrimeBlock.word u a eps))
    (hgap : 3^(u.length+1)<2^(u.sum+a))
    (hbudget : (2*p)^64*2^(64*H)≤2^(u.length+1)) :
    2^((2*p)*(u.length+1))<(cycleRoot (PrimeBlock.word u a eps)).den^16 :=
  denominator_bound_of_mask_aperiodic hu ha hp hp5 hH
    (mask_not_periodic_of_primitive u a eps hprim p hp.pos (by omega))
    (mask_not_periodic_of_primitive u a eps hprim 2 (by decide) (by omega)) hgap hbudget

theorem no_integral_root {p : ℕ} [NeZero (2*p)]
    {u : List ℕ} {a H : ℕ} {eps : ZMod (2*p)→ℕ}
    (hu : ∀x∈u,0<x) (ha : H<a) (hp : p.Prime) (hp5 : 5≤p)
    (hH : ∀i,eps i≤H) (hprim : PrimitiveRotations (PrimeBlock.word u a eps))
    (hgap : 3^(u.length+1)<2^(u.sum+a))
    (hbudget : (2*p)^64*2^(64*H)≤2^(u.length+1)) :
    (cycleRoot (PrimeBlock.word u a eps)).den≠1 := by
  have hh:=denominator_bound_of_primitive_word hu ha hp hp5 hH hprim hgap hbudget
  intro he
  rw [he,one_pow] at hh
  have hone : 1≤(2:ℕ)^((2*p)*(u.length+1)):=Nat.one_le_two_pow
  omega

/-- The actual word cannot close as a positive integer affine orbit. -/
theorem no_positive_closed_affine_word {p : ℕ} [NeZero (2*p)]
    {u : List ℕ} {a H : ℕ} {eps : ZMod (2*p)→ℕ}
    (hu : ∀x∈u,0<x) (ha : H<a) (hp : p.Prime) (hp5 : 5≤p)
    (hH : ∀i,eps i≤H) (hprim : PrimitiveRotations (PrimeBlock.word u a eps))
    (hgap : 3^(u.length+1)<2^(u.sum+a))
    (hbudget : (2*p)^64*2^(64*H)≤2^(u.length+1))
    (x : ℕ) (_hx : 0<x) :
    ¬AffineWord (PrimeBlock.word u a eps) x x := by
  intro hw
  have hlen:=PrimeBlock.word_length u a eps
  have hne : PrimeBlock.word u a eps≠[] := by
    intro he
    rw [he,List.length_nil] at hlen
    have hp0 : 0<2*p:=by omega
    have hl0 : 0<u.length+1:=by omega
    have :=Nat.mul_pos hp0 hl0
    omega
  have he:=cycleRoot_of_affineWord hne hw
  have hi : (cycleRoot (PrimeBlock.word u a eps)).den=1 := by rw [he]; simp
  exact no_integral_root hu ha hp hp5 hH hprim hgap hbudget hi


end CollatzConjecture.TwicePrimeHeightExclusion

namespace CollatzConjecture.TwicePrimeHeightExample

/-- A genuine height-three profile with two different nonzero jumps. -/
def mask (p : ℕ) (i : ZMod (2*p)) : ℕ :=
  if i=1 then 3 else if i=(p:ZMod (2*p)) then 2 else if i=2 then 1 else 0

private theorem casts_ne {p a b : ℕ} [NeZero (2*p)]
    (ha : a<2*p) (hb : b<2*p) (hab : a≠b) :
    (a:ZMod (2*p))≠(b:ZMod (2*p)) := by
  intro he
  have hv := congrArg ZMod.val he
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hv
  exact hab hv

theorem values (p : ℕ) [NeZero (2*p)] (hp : 5≤p) :
    (∀ i, mask p i≤3) ∧ mask p 0=0 ∧ mask p 1=3 ∧
      mask p (p:ZMod (2*p))=2 ∧ mask p 2=1 := by
  have h01 : (0:ZMod (2*p))≠1 := by
    simpa using (casts_ne (p:=p) (a:=0) (b:=1) (by omega) (by omega) (by omega))
  have h02 : (0:ZMod (2*p))≠2 := by
    simpa using (casts_ne (p:=p) (a:=0) (b:=2) (by omega) (by omega) (by omega))
  have h0p : (0:ZMod (2*p))≠(p:ZMod (2*p)) := by
    simpa using (casts_ne (p:=p) (a:=0) (b:=p) (by omega) (by omega) (by omega))
  have hp1 : (p:ZMod (2*p))≠1 := by
    simpa using (casts_ne (p:=p) (a:=p) (b:=1) (by omega) (by omega) (by omega))
  have hp2 : (p:ZMod (2*p))≠2 := by
    simpa using (casts_ne (p:=p) (a:=p) (b:=2) (by omega) (by omega) (by omega))
  have h21 : (2:ZMod (2*p))≠1 := by
    simpa using (casts_ne (p:=p) (a:=2) (b:=1) (by omega) (by omega) (by omega))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    unfold mask
    split_ifs <;> omega
  · simp only [mask,ite_eq_right h01,ite_eq_right h0p,ite_eq_right h02]
  · simp [mask]
  · simp [mask,hp1]
  · simp [mask,h21,hp2.symm]

theorem not_period_p (p : ℕ) [NeZero (2*p)] (hp : 5≤p) :
    ¬∀ i : ZMod (2*p), mask p (i+(p:ZMod (2*p)))=mask p i := by
  intro h
  have hh := h 0
  simp only [zero_add] at hh
  have hv := values p hp
  omega

theorem not_period_two (p : ℕ) [NeZero (2*p)] (hp : 5≤p) :
    ¬∀ i : ZMod (2*p), mask p (i+2)=mask p i := by
  intro h
  have hh := h 0
  simp only [zero_add] at hh
  have hv := values p hp
  omega


end CollatzConjecture.TwicePrimeHeightExample
