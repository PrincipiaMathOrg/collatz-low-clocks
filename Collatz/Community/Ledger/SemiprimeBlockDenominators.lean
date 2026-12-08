import Mathlib
import Collatz.Community.Ledger.TwicePrimeHeightDenominators
import Collatz.Community.Ledger.DyadicBlockDenominators

/-! Actual bounded-height block-cycle exclusions for two distinct odd primes.
Supporting the existing Cycle Arithmetic / individual-norms part.
The additive-grid rigidity and full-order nonvanishing are derived, not assumed.

Let g=p*q for distinct primes p>=3,q>=5. For a positive internal word u,
bounded cyclic seam heights eps<=H<a, and an actual primitive block word,
K=g*2^H and K^4<=2^(sum(u)+a) imply that no natural closed AffineWord exists.
The contracting-base inequality is derived from hypothetical closure.
Under contraction and the stronger K^8 budget, 2^(g*(sum(u)+a))<den(root)^8.
The no-prime-period interface can replace word primitivity.

Credit: existing BlockUnit/PrimeBlock definitions, arbitrary-height actual
adapters, power-difference uniqueness, and base numerator estimates are
imported unchanged. The new step is the semiprime cyclic mixed relation and
power-grid rigidity, discharging the full-order norm nonvanishing internally.

Connection to Collatz: this proves the stated family case of the still-open
cycleRoot_eq_one_of_integral_long_word. Extending the exclusion to arbitrary
remaining words is unproved; the established integral-word reduction then
gives NoNontrivialCycle. NoDivergentOrbit remains independently open.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2048

namespace CollatzConjecture.SemiprimeBlock

open Polynomial Finset

/-- An additively separable grid of powers of two is constant in one direction.
The nonzero power-difference uniqueness lemma is imported unchanged. -/
theorem power_grid_rigid {I J : Type*} (h : I → J → ℕ) (i₀ : I) (j₀ : J)
    (hadd : ∀ i j, (2 : ℤ) ^ h i j + 2 ^ h i₀ j₀ =
      2 ^ h i j₀ + 2 ^ h i₀ j) :
    (∀ i j, h i j = h i₀ j) ∨ (∀ i j, h i j = h i j₀) := by
  by_cases hall : ∀ i, h i j₀ = h i₀ j₀
  · left
    intro i j
    have he := hadd i j
    rw [hall i] at he
    have hp : (2 : ℤ) ^ h i j = 2 ^ h i₀ j := by linarith only [he]
    exact pow_right_injective₀ (by decide : 0 < (2 : ℤ)) (by decide) hp
  · push Not at hall
    obtain ⟨i₁, hi₁⟩ := hall
    have hrow (j : J) : h i₀ j = h i₀ j₀ := by
      have he := hadd i₁ j
      exact (TwicePrimeHeightNonvanishing.two_pow_difference_injective hi₁
        (by linarith only [he] :
          (2 : ℤ) ^ h i₁ j₀ - 2 ^ h i₀ j₀ = 2 ^ h i₁ j - 2 ^ h i₀ j)).2.symm
    right
    intro i j
    have he := hadd i j
    rw [hrow j] at he
    have hp : (2 : ℤ) ^ h i j = 2 ^ h i j₀ := by linarith only [he]
    exact pow_right_injective₀ (by decide : 0 < (2 : ℤ)) (by decide) hp

/-- The primitive semiprime factor leaves an exact mixed-difference identity. -/
theorem cyclotomic_mixed_identity (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) :
    cyclotomic (p * q) ℤ * (X ^ p - 1) * (X ^ q - 1) =
      (X ^ (p * q) - 1) * (X - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  have hdiv : ¬ p ∣ q := by
    intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have he := congrArg (expand ℤ p) (cyclotomic_prime_mul_X_sub_one ℤ q)
  rw [map_mul, cyclotomic_expand_eq_cyclotomic_mul hp hdiv ℤ] at he
  simp only [map_sub, map_pow, expand_X, map_one, ← pow_mul] at he
  rw [Nat.mul_comm q p] at he
  have hqrel := cyclotomic_prime_mul_X_sub_one ℤ q
  calc
    _ = (cyclotomic (p * q) ℤ * cyclotomic q ℤ * (X ^ p - 1)) * (X - 1) := by
      rw [← hqrel]
      ring
    _ = _ := by rw [he]

/-- Every cyclic residue is a nonnegative combination of two coprime clocks.
Bezout coefficients are first taken in the finite residue ring. -/
theorem exists_clock_coordinates {g p q : ℕ} [NeZero g] (hcop : Nat.Coprime p q)
    (k : ZMod g) : ∃ n r : ℕ, (n * p + r * q : ZMod g) = k := by
  have hc : IsCoprime (p : ZMod g) (q : ZMod g) := by
    simpa only [map_natCast] using hcop.isCoprime.map (Int.castRingHom (ZMod g))
  obtain ⟨a, b, hab⟩ := hc
  refine ⟨(a * k).val, (b * k).val, ?_⟩
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  calc
    _ = (a * (p : ZMod g) + b * (q : ZMod g)) * k := by ring
    _ = k := by rw [hab, one_mul]

/-- A vanishing mixed difference telescopes to an additive two-clock grid. -/
theorem mixed_additive_grid {G : Type*} [AddCommGroup G] (c : G → ℤ) (a b : G)
    (hmix : ∀ k, c (k + a + b) + c k = c (k + a) + c (k + b))
    (n r : ℕ) : c (n • a + r • b) + c 0 = c (n • a) + c (r • b) := by
  let D : G → ℤ := fun k => c (k + a) - c k
  have hd (k : G) : D (k + b) = D k := by
    dsimp [D]
    have he := hmix k
    have hs : k + b + a = k + a + b := by abel
    rw [hs]
    linarith only [he]
  have hdr (k : G) (s : ℕ) : D (k + s • b) = D k := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [succ_nsmul, ← add_assoc]
      exact (hd (k + s • b)).trans ih
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    have he := hdr (n • a) r
    dsimp [D] at he
    have hs : (n + 1) • a + r • b = (n • a + r • b) + a := by
      rw [succ_nsmul]
      abel
    rw [hs, succ_nsmul]
    linarith only [he, ih]

/-- The cyclic mixed relation and coprimality force a genuine profile period.
No height bound is used in this nonvanishing argument. -/
theorem mixed_power_profile_has_period {g p q : ℕ} [NeZero g]
    (hcop : Nat.Coprime p q) (eps : ZMod g → ℕ)
    (hmix : ∀ k : ZMod g,
      (2 : ℤ) ^ eps (k + p + q) + 2 ^ eps k =
        2 ^ eps (k + p) + 2 ^ eps (k + q)) :
    (∀ k, eps (k + p) = eps k) ∨ (∀ k, eps (k + q) = eps k) := by
  let h : ℕ → ℕ → ℕ := fun n r => eps (n • (p : ZMod g) + r • (q : ZMod g))
  have hadd (n r : ℕ) : (2 : ℤ) ^ h n r + 2 ^ h 0 0 =
      2 ^ h n 0 + 2 ^ h 0 r := by
    simpa only [h, zero_nsmul, add_zero, zero_add] using
      mixed_additive_grid (fun k => (2 : ℤ) ^ eps k) (p : ZMod g) (q : ZMod g)
        hmix n r
  rcases power_grid_rigid h 0 0 hadd with hp | hq
  · left
    intro k
    obtain ⟨n, r, hk⟩ := exists_clock_coordinates hcop k
    have hs : (n + 1) • (p : ZMod g) + r • (q : ZMod g) = k + p := by
      rw [succ_nsmul]
      simpa only [nsmul_eq_mul] using (show
        (n : ZMod g) * p + p + (r : ZMod g) * q = k + p by rw [← hk]; ring)
    have hz : n • (p : ZMod g) + r • (q : ZMod g) = k := by
      simpa only [nsmul_eq_mul] using hk
    have he := (hp (n + 1) r).trans (hp n r).symm
    simpa only [h, hs, hz] using he
  · right
    intro k
    obtain ⟨n, r, hk⟩ := exists_clock_coordinates hcop k
    have hs : n • (p : ZMod g) + (r + 1) • (q : ZMod g) = k + q := by
      rw [succ_nsmul]
      simpa only [nsmul_eq_mul] using (show
        (n : ZMod g) * p + ((r : ZMod g) * q + q) = k + q by rw [← hk]; ring)
    have hz : n • (p : ZMod g) + r • (q : ZMod g) = k := by
      simpa only [nsmul_eq_mul] using hk
    have he := (hq n (r + 1)).trans (hq n r).symm
    simpa only [h, hs, hz] using he

noncomputable def profile {g : ℕ} (eps : ZMod g → ℕ) : ℤ[X] :=
  TwicePrimeHeightNonvanishing.heightPolynomial (TwicePrimeExclusion.maskFin eps)

theorem profile_eval {g : ℕ} [NeZero g] {R : Type*} [CommRing R]
    (eps : ZMod g → ℕ) (z : R) :
    (profile eps).eval₂ (Int.castRingHom R) z = TwicePrimeHeightActual.heightEval eps z :=
  TwicePrimeHeightExclusion.heightPolynomial_eval eps z

/-- Evaluating the actual height polynomial at the cyclic shift recovers its
coefficients in the integral cyclic group algebra. -/
theorem profile_group_coeff {g : ℕ} [NeZero g] (eps : ZMod g → ℕ) (i : ZMod g) :
    ((profile eps).eval₂ (Int.castRingHom (AddMonoidAlgebra ℤ (ZMod g)))
      (AddMonoidAlgebra.single (1 : ZMod g) 1)).coeff i = (2 : ℤ) ^ eps i := by
  classical
  rw [profile_eval]
  unfold TwicePrimeHeightActual.heightEval
  simp only [AddMonoidAlgebra.ofNat_def, AddMonoidAlgebra.single_pow,
    one_pow, AddMonoidAlgebra.single_mul_single, mul_one,
    nsmul_eq_mul, ZMod.natCast_zmod_val]
  simp [AddMonoidAlgebra.coeff_sum, Finsupp.single_apply, eq_comm]

/- Divisibility by the full-order factor gives zero mixed cyclic differences.
This is the exact algebraic input to power-grid rigidity. -/
set_option backward.isDefEq.respectTransparency false in
theorem cyclotomic_dvd_has_mixed_relation (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (eps : ZMod (p * q) → ℕ)
    (hdiv : cyclotomic (p * q) ℤ ∣ profile eps) :
    ∀ k : ZMod (p * q),
      (2 : ℤ) ^ eps (k + p + q) + 2 ^ eps k =
        2 ^ eps (k + p) + 2 ^ eps (k + q) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  let R := AddMonoidAlgebra ℤ (ZMod (p * q))
  let S : R := AddMonoidAlgebra.single 1 1
  let F : R := (profile eps).eval₂ (Int.castRingHom R) S
  have hSpow (n : ℕ) : S ^ n = AddMonoidAlgebra.single (n : ZMod (p * q)) (1 : ℤ) := by
    change (AddMonoidAlgebra.single (1 : ZMod (p * q)) (1 : ℤ)) ^ n = _
    rw [AddMonoidAlgebra.single_pow]
    simp [nsmul_eq_mul]
  have hS : S ^ (p * q) = 1 := by
    rw [hSpow]
    simp only [ZMod.natCast_self]
    rfl
  obtain ⟨Q, hQ⟩ := hdiv
  have hid := congrArg (fun P : ℤ[X] => P.eval₂ (Int.castRingHom R) S)
    (cyclotomic_mixed_identity p q hp hq hne)
  simp only [eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, hS,
    sub_self, zero_mul] at hid
  have hzero : (S ^ p - 1) * (S ^ q - 1) * F = 0 := by
    dsimp [F]
    rw [hQ, eval₂_mul]
    calc
      _ = (((cyclotomic (p * q) ℤ).eval₂ (Int.castRingHom R) S) *
        (S ^ p - 1) * (S ^ q - 1)) * Q.eval₂ (Int.castRingHom R) S := by ring
      _ = 0 := by rw [hid, zero_mul]
  have he : S ^ (p + q) * F - S ^ p * F - S ^ q * F + F = 0 := by
    calc
      _ = (S ^ p - 1) * (S ^ q - 1) * F := by rw [pow_add]; ring
      _ = 0 := hzero
  have hFc (i : ZMod (p * q)) : F.coeff i = (2 : ℤ) ^ eps i :=
    profile_group_coeff eps i
  intro k
  have hc := congrArg (fun x : R => x.coeff (k + p + q)) he
  simp only [hSpow] at hc
  change ((AddMonoidAlgebra.single ((p + q : ℕ) : ZMod (p * q)) (1 : ℤ) * F -
    AddMonoidAlgebra.single (p : ZMod (p * q)) (1 : ℤ) * F -
    AddMonoidAlgebra.single (q : ZMod (p * q)) (1 : ℤ) * F + F) :
      AddMonoidAlgebra ℤ (ZMod (p * q))).coeff (k + p + q) = 0 at hc
  change (AddMonoidAlgebra.single ((p + q : ℕ) : ZMod (p * q)) (1 : ℤ) * F).coeff (k+p+q) -
    (AddMonoidAlgebra.single (p : ZMod (p * q)) (1 : ℤ) * F).coeff (k+p+q) -
    (AddMonoidAlgebra.single (q : ZMod (p * q)) (1 : ℤ) * F).coeff (k+p+q) +
    F.coeff (k+p+q) = 0 at hc
  have hShift (j t : ZMod (p * q)) :
      (AddMonoidAlgebra.single j (1 : ℤ) * F).coeff t = F.coeff (-j + t) := by
    simpa only [one_mul] using AddMonoidAlgebra.coeff_single_mul_apply F (1 : ℤ) j t
  rw [hShift, hShift, hShift] at hc
  simp only [Nat.cast_add] at hc
  have hi₀ : -((p : ZMod (p * q)) + q) + (k + p + q) = k := by abel
  have hi₁ : -(p : ZMod (p * q)) + (k + p + q) = k + q := by abel
  have hi₂ : -(q : ZMod (p * q)) + (k + p + q) = k + p := by abel
  rw [hi₀, hi₁, hi₂] at hc
  simp only [hFc] at hc
  linarith only [hc]

/-- Full-order cyclotomic divisibility forces a proper period of the actual
power-of-two height profile. -/
theorem cyclotomic_dvd_has_period (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (eps : ZMod (p * q) → ℕ)
    (hdiv : cyclotomic (p * q) ℤ ∣ profile eps) :
    (∀ k, eps (k + p) = eps k) ∨ (∀ k, eps (k + q) = eps k) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  exact mixed_power_profile_has_period hcop eps
    (cyclotomic_dvd_has_mixed_relation p q hp hq hne eps hdiv)

/-- Actual word primitivity discharges both possible proper profile periods. -/
theorem profile_not_dvd_of_primitive (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (u : List ℕ) (a : ℕ) (eps : ZMod (p * q) → ℕ)
    (hprim : BinaryAlphabet.PrimitiveRotations (PrimeBlock.word u a eps)) :
    ¬ cyclotomic (p * q) ℤ ∣ profile eps := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  intro hd
  rcases cyclotomic_dvd_has_period p q hp hq hne eps hd with h | h
  · exact TwicePrimeActual.mask_not_periodic_of_primitive u a eps hprim p hp.pos
      (by nlinarith [hp.pos, hq.two_le]) h
  · exact TwicePrimeActual.mask_not_periodic_of_primitive u a eps hprim q hq.pos
      (by nlinarith [hq.pos, hp.two_le]) h

/-- The full-order integer norm is nonzero, derived from the actual primitive
word, with no nonvanishing hypothesis supplied by the caller. -/
theorem norm_ne_zero (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (eps : ZMod (p * q) → ℕ)
    (hnp : ¬ ∀ k, eps (k + p) = eps k) (hnq : ¬ ∀ k, eps (k + q) = eps k) :
    (cyclotomic (p * q) ℤ).resultant (profile eps) ≠ 0 := by
  have hnot : ¬ cyclotomic (p * q) ℤ ∣ profile eps := by
    intro hd
    exact (cyclotomic_dvd_has_period p q hp hq hne eps hd).elim hnp hnq
  have hnotRat : ¬ (cyclotomic (p * q) ℚ) ∣ (profile eps).map (Int.castRingHom ℚ) := by
    intro hd
    apply hnot
    apply (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (cyclotomic.monic (p * q) ℤ).isPrimitive).mpr
    simpa only [map_cyclotomic] using hd
  have hc : IsCoprime ((cyclotomic (p * q) ℤ).map (Int.castRingHom ℚ))
      ((profile eps).map (Int.castRingHom ℚ)) := by
    rw [map_cyclotomic]
    exact (dvd_or_isCoprime _ _ (cyclotomic.irreducible_rat
      (Nat.mul_pos hp.pos hq.pos))).resolve_left hnotRat
  exact TwicePrimeCertificate.resultant_ne_zero_of_coprime _ _ hc

private theorem norm_multiset_prod_le (s : Multiset ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ z ∈ s, ‖z‖ ≤ C) : ‖s.prod‖ ≤ C ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    simpa only [mul_comm] using
      mul_le_mul (hs z (by simp)) (ih (fun x hx => hs x (by simp [hx])))
        (norm_nonneg _) hC

/-- Unit-circle evaluation bounds the full-order norm without requiring any
coefficient estimate for the semiprime cyclotomic polynomial itself. -/
theorem cyclotomic_norm_bound (g C : ℕ) (hg : 0 < g) (hC : 1 ≤ C)
    (P : ℤ[X]) (hdeg : P.natDegree < g)
    (hcoeff : ∀ i < g, |P.coeff i| ≤ (C : ℤ)) :
    ((cyclotomic g ℤ).resultant P).natAbs ≤ (g * C) ^ g := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  let Q := (cyclotomic g ℤ).map f
  let W := P.map f
  have hmonic : Q.Monic := (cyclotomic.monic g ℤ).map f
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  have hdegW : W.natDegree = P.natDegree := natDegree_map_eq_of_injective Int.cast_injective P
  have hcast : Q.resultant W = (((cyclotomic g ℤ).resultant P : ℤ) : ℂ) := by
    have hinj : Function.Injective f := Int.cast_injective
    change ((cyclotomic g ℤ).map f).resultant (P.map f)
      ((cyclotomic g ℤ).map f).natDegree (P.map f).natDegree =
        f ((cyclotomic g ℤ).resultant P)
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj]
    exact Polynomial.resultant_map_map _ _ _ _ f
  have hprod : (((cyclotomic g ℤ).resultant P : ℤ) : ℂ) =
      (Q.roots.map W.eval).prod := by
    rw [← hcast]
    simpa only [hdegW, hmonic.leadingCoeff, one_pow, one_mul] using
      Polynomial.resultant_eq_prod_eval Q W W.natDegree le_rfl hsplit
  have hroot : ∀ z ∈ Q.roots, ‖W.eval z‖ ≤ (g * C : ℕ) := by
    intro z hz
    have hzr := (Polynomial.mem_roots hmonic.ne_zero).mp hz
    have hd : Q ∣ (X ^ g - 1 : ℂ[X]) := by
      dsimp [Q]
      rw [map_cyclotomic]
      exact cyclotomic.dvd_X_pow_sub_one g ℂ
    have he := hzr.dvd hd
    have hpow : z ^ g = 1 := by
      simpa only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] using he
    have hn := Complex.norm_eq_one_of_pow_eq_one hpow hg.ne'
    simpa only [W, eval_map] using DyadicBlock.eval_norm_le g C P hdeg hcoeff z hn
  have hn := norm_multiset_prod_le (Q.roots.map W.eval) (g * C : ℕ) (by positivity) (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    exact hroot x hx)
  push_cast at hn
  have hcard : (Q.roots.map W.eval).card ≤ g := by
    rw [Multiset.card_map, ← hsplit.natDegree_eq_card_roots]
    dsimp [Q]
    rw [natDegree_map_eq_of_injective Int.cast_injective, natDegree_cyclotomic]
    exact Nat.totient_le g
  have hK : 1 ≤ (g * C : ℝ) := by
    exact_mod_cast (show 1 ≤ g * C from Nat.mul_le_mul (by omega : 1 ≤ g) hC)
  have hn' : ‖(Q.roots.map W.eval).prod‖ ≤ (g * C : ℝ) ^ g :=
    hn.trans (pow_le_pow_right₀ hK hcard)
  rw [← hprod, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast] at hn'
  exact_mod_cast hn'

/-- The actual bounded profile satisfies the norm budget uniformly. -/
theorem norm_bound {g H : ℕ} [NeZero g] (eps : ZMod g → ℕ)
    (hH : ∀ i, eps i ≤ H) :
    ((cyclotomic g ℤ).resultant (profile eps)).natAbs ≤ (g * 2 ^ H) ^ g := by
  have hd : (profile eps).natDegree < g := by
    have hh := TwicePrimeExclusion.maskPolynomial_degree
      (fun i : Fin g => 2 ^ TwicePrimeExclusion.maskFin eps i)
    change (profile eps).natDegree ≤ g - 1 at hh
    have hg := Nat.pos_of_ne_zero (NeZero.ne g)
    omega
  apply cyclotomic_norm_bound g (2 ^ H) (Nat.pos_of_ne_zero (NeZero.ne g))
    (Nat.one_le_two_pow) (profile eps) hd
  intro i _
  exact TwicePrimeHeightExclusion.heightPolynomial_coeff_abs _
    (fun j => hH (j.val : ZMod g)) i

/-- The resultant retains the two lower-order losses over arbitrary rings,
including composite residue rings with zero divisors. -/
theorem norm_annihilated {R : Type*} [CommRing R]
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (P : ℤ[X]) (z t : R) (hz : z ^ (p * q) = 1)
    (ht : t * P.eval₂ (Int.castRingHom R) z = 0) :
    (t * (z ^ p - 1) * (z ^ q - 1)) *
      (((cyclotomic (p * q) ℤ).resultant P : ℤ) : R) = 0 := by
  have he := congrArg (fun f : ℤ[X] => f.eval₂ (Int.castRingHom R) z)
    (cyclotomic_mixed_identity p q hp hq hne)
  simp only [eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, hz,
    sub_self, zero_mul] at he
  apply TwicePrimeCertificate.resultant_annihilator_pair
    (cyclotomic (p * q) ℤ) P (Int.castRingHom R) z
    (t * (z ^ p - 1) * (z ^ q - 1))
    (Or.inl (by
      rw [natDegree_cyclotomic]
      exact (Nat.totient_pos.mpr (Nat.mul_pos hp.pos hq.pos)).ne'))
  · calc
      _ = t * ((cyclotomic (p * q) ℤ).eval₂ (Int.castRingHom R) z *
          (z ^ p - 1) * (z ^ q - 1)) := by ring
      _ = 0 := by rw [he, mul_zero]
  · calc
      _ = ((z ^ p - 1) * (z ^ q - 1)) *
          (t * P.eval₂ (Int.castRingHom R) z) := by ring
      _ = 0 := by rw [ht, mul_zero]

theorem mul_natAbs_eq_zero {R : Type*} [CommRing R] (t : R) (r : ℤ)
    (h : t * (r : R) = 0) : t * (r.natAbs : R) = 0 := by
  have hcast : (r.natAbs : R) = ((|r| : ℤ) : R) := by
    rw [← Int.natCast_natAbs]
    simp
  rw [hcast]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    exact h
  · rw [abs_of_nonpos hr, Int.cast_neg, mul_neg, h, neg_zero]

/-- Exact cancellation for the ACTUAL word. The full norm and both lower
cyclotomic factors remain visible; none is incorrectly called a unit. -/
theorem actual_norm_divisibility (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) {u : List ℕ} {a H : ℕ} (eps : ZMod (p * q) → ℕ)
    (ha : H < a) (hH : ∀ i, eps i ≤ H)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    BlockUnit.geometric (2 ^ (u.sum + a)) (3 ^ (u.length + 1)) (p * q) ∣
      (cycleRoot (PrimeBlock.word u a eps)).den * wordNumerator (BlockUnit.base u a) *
      ((cyclotomic (p * q) ℤ).resultant (profile eps)).natAbs *
      ((2 ^ (u.sum + a)) ^ p - (3 ^ (u.length + 1)) ^ p) *
      ((2 ^ (u.sum + a)) ^ q - (3 ^ (u.length + 1)) ^ q) := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  let g := p * q
  let A := 2 ^ (u.sum + a)
  let B := 3 ^ (u.length + 1)
  let C := BlockUnit.geometric A B g
  let w := PrimeBlock.word u a eps
  let L := ((cyclotomic g ℤ).resultant (profile eps)).natAbs
  let Pp := A ^ p - B ^ p
  let Pq := A ^ q - B ^ q
  have hd := TwicePrimeHeightActual.word_denominator_pos u eps ha hH hgap
  have hCD : C ∣ cycleDenominatorNat w := by
    rw [TwicePrimeHeightActual.word_denominator_nat u eps ha hH]
    exact BlockUnit.geometric_dvd_pow_sub hgap.le g
  have hCB : Nat.Coprime C B :=
    (((cycleDenominatorNat_coprime_three w hd).of_dvd_right hCD).symm).pow_right _
  have hdiv : C ∣ (cycleRoot w).den * wordNumerator (BlockUnit.base u a) * (L * Pp * Pq) := by
    apply TwicePrimeHeightActual.divisor_dvd_den_mul_annihilator u eps ha hH hgap C
      (L * Pp * Pq) (dvd_refl C)
    intro z hz t ht
    let R := ZMod C
    change z * (B : R) = (A : R) at hz
    have hBu : IsUnit (B : R) := (ZMod.isUnit_iff_coprime B C).mpr hCB.symm
    have hC0 : (C : R) = 0 := (ZMod.natCast_eq_zero_iff C C).mpr (dvd_refl C)
    have htel := BlockUnit.geometric_cast_mul_sub (R := R) A B g
    change ((A : R) - B) * (C : R) = (A : R) ^ g - (B : R) ^ g at htel
    rw [hC0, mul_zero] at htel
    have hpow : (A : R) ^ g = (B : R) ^ g := sub_eq_zero.mp htel.symm
    have hzg : z ^ g = 1 := by
      apply (hBu.pow g).mul_left_cancel
      calc
        (B : R) ^ g * z ^ g = (z * (B : R)) ^ g := by rw [mul_pow]; ring
        _ = (A : R) ^ g := by rw [hz]
        _ = (B : R) ^ g * 1 := by rw [hpow, mul_one]
    have htP : t * (profile eps).eval₂ (Int.castRingHom R) z = 0 := by
      rw [profile_eval]
      exact ht
    have hr := norm_annihilated p q hp hq hne (profile eps) z t hzg htP
    have hrA : (t * (z ^ p - 1) * (z ^ q - 1)) * (L : R) = 0 :=
      mul_natAbs_eq_zero _ _ hr
    have hPp : (Pp : R) = (B : R) ^ p * (z ^ p - 1) := by
      dsimp only [Pp]
      rw [Nat.cast_sub (Nat.pow_le_pow_left hgap.le p),
        Nat.cast_pow (α := R) A p, Nat.cast_pow (α := R) B p,
        ← hz, mul_pow]
      ring
    have hPq : (Pq : R) = (B : R) ^ q * (z ^ q - 1) := by
      dsimp only [Pq]
      rw [Nat.cast_sub (Nat.pow_le_pow_left hgap.le q),
        Nat.cast_pow (α := R) A q, Nat.cast_pow (α := R) B q,
        ← hz, mul_pow]
      ring
    have he : t * (L : R) * (Pp : R) * (Pq : R) = 0 := by
      calc
        _ = ((t * (z ^ p - 1) * (z ^ q - 1)) * (L : R)) *
            (B : R) ^ (p + q) := by rw [hPp, hPq, pow_add]; ring
        _ = 0 := by rw [hrA, zero_mul]
    simpa only [Nat.cast_mul, mul_assoc] using he
  simpa only [mul_assoc] using hdiv

theorem semiprime_dimension_bound (p q : ℕ) (hp : 3 ≤ p) (hq : 5 ≤ q) :
    4 * p + 4 * q + 12 ≤ 3 * (p * q) := by
  have hp' : (3 : ℤ) ≤ p := by omega
  have hq' : (5 : ℤ) ≤ q := by omega
  have hmul : 0 ≤ ((p : ℤ) - 3) * ((q : ℤ) - 5) := mul_nonneg (by omega) (by omega)
  have he : 4 * (p : ℤ) + 4 * q + 12 ≤ 3 * ((p : ℤ) * q) := by
    nlinarith only [hp', hq', hmul]
  exact_mod_cast he

/-- A fourth-power norm budget suffices for integrality exclusion. -/
theorem ne_one_of_raw_bound {A K L b p q : ℕ} (hA : 0 < A)
    (hp : 3 ≤ p) (hq : 5 ≤ q) (hL : L ≤ K ^ (p * q)) (hsize : K ^ 4 ≤ A)
    (hraw : A ^ (p * q - 1) < b * L * A ^ (p + q + 2)) : b ≠ 1 := by
  intro hb
  rw [hb, one_mul] at hraw
  have hL4 : L ^ 4 ≤ A ^ (p * q) := by
    calc
      L ^ 4 ≤ (K ^ (p * q)) ^ 4 := Nat.pow_le_pow_left hL 4
      _ = (K ^ 4) ^ (p * q) := by simp only [← pow_mul]; congr 1; omega
      _ ≤ A ^ (p * q) := Nat.pow_le_pow_left hsize _
  have hdim := semiprime_dimension_bound p q hp hq
  have hg : 1 ≤ p * q := by nlinarith
  have he : p * q + 4 * (p + q + 2) ≤ 4 * (p * q - 1) := by omega
  have hlt : A ^ (4 * (p * q - 1)) < A ^ (4 * (p * q - 1)) := by
    calc
      _ = (A ^ (p * q - 1)) ^ 4 := by rw [← pow_mul]; congr 1; omega
      _ < (L * A ^ (p + q + 2)) ^ 4 := Nat.pow_lt_pow_left hraw (by decide)
      _ = L ^ 4 * A ^ (4 * (p + q + 2)) := by rw [mul_pow, ← pow_mul]; congr 1; congr 1; omega
      _ ≤ A ^ (p * q) * A ^ (4 * (p + q + 2)) := Nat.mul_le_mul_right _ hL4
      _ = A ^ (p * q + 4 * (p + q + 2)) := (pow_add _ _ _).symm
      _ ≤ A ^ (4 * (p * q - 1)) := Nat.pow_le_pow_right hA he
  exact (lt_irrefl _) hlt

/-- The stronger eighth-power budget yields an exponential denominator. -/
theorem eighth_power_of_raw_bound {A K L b p q : ℕ} (hA : 0 < A)
    (hp : 3 ≤ p) (hq : 5 ≤ q) (hL : L ≤ K ^ (p * q)) (hsize : K ^ 8 ≤ A)
    (hraw : A ^ (p * q - 1) < b * L * A ^ (p + q + 2)) : A ^ (p * q) < b ^ 8 := by
  have hL8 : L ^ 8 ≤ A ^ (p * q) := by
    calc
      L ^ 8 ≤ (K ^ (p * q)) ^ 8 := Nat.pow_le_pow_left hL 8
      _ = (K ^ 8) ^ (p * q) := by simp only [← pow_mul]; congr 1; omega
      _ ≤ A ^ (p * q) := Nat.pow_le_pow_left hsize _
  have hdim := semiprime_dimension_bound p q hp hq
  have hg : 1 ≤ p * q := by nlinarith
  have he : p * q + (p * q + 8 * (p + q + 2)) ≤ 8 * (p * q - 1) := by omega
  have hmain : A ^ (8 * (p * q - 1)) < b ^ 8 * A ^ (p * q + 8 * (p + q + 2)) := by
    calc
      _ = (A ^ (p * q - 1)) ^ 8 := by rw [← pow_mul]; congr 1; omega
      _ < (b * L * A ^ (p + q + 2)) ^ 8 := Nat.pow_lt_pow_left hraw (by decide)
      _ = b ^ 8 * L ^ 8 * A ^ (8 * (p + q + 2)) := by
        rw [mul_pow, mul_pow, ← pow_mul]
        congr 1
        congr 1
        omega
      _ ≤ b ^ 8 * A ^ (p * q) * A ^ (8 * (p + q + 2)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL8)
      _ = b ^ 8 * A ^ (p * q + 8 * (p + q + 2)) := by rw [pow_add]; ring
  apply (Nat.mul_lt_mul_right (pow_pos hA (p * q + 8 * (p + q + 2)))).mp
  calc
    _ = A ^ (p * q + (p * q + 8 * (p + q + 2))) := (pow_add _ _ _).symm
    _ ≤ A ^ (8 * (p * q - 1)) := Nat.pow_le_pow_right hA he
    _ < _ := hmain

/-- The actual surviving return divisor gives the raw lower bound used by
both final exclusion statements. -/
theorem actual_raw_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {u : List ℕ} {a H : ℕ} (eps : ZMod (p * q) → ℕ)
    (hu : ∀ x ∈ u, 0 < x) (ha : H < a) (hH : ∀ i, eps i ≤ H)
    (hnp : ¬ ∀ k, eps (k + p) = eps k) (hnq : ¬ ∀ k, eps (k + q) = eps k)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a)) :
    (2 ^ (u.sum + a)) ^ (p * q - 1) <
      (cycleRoot (PrimeBlock.word u a eps)).den *
      ((cyclotomic (p * q) ℤ).resultant (profile eps)).natAbs *
      (2 ^ (u.sum + a)) ^ (p + q + 2) := by
  let A := 2 ^ (u.sum + a)
  let B := 3 ^ (u.length + 1)
  let W := wordNumerator (BlockUnit.base u a)
  let L := ((cyclotomic (p * q) ℤ).resultant (profile eps)).natAbs
  let b := (cycleRoot (PrimeBlock.word u a eps)).den
  have hLpos : 0 < L := Int.natAbs_pos.mpr (norm_ne_zero p q hp hq hne eps hnp hnq)
  have hWpos : 0 < W := wordNumerator_pos (by simp [BlockUnit.base])
  have hbpos : 0 < b := (cycleRoot (PrimeBlock.word u a eps)).den_pos
  have hPp : 0 < A ^ p - B ^ p := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hgap hp.ne_zero)
  have hPq : 0 < A ^ q - B ^ q := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hgap hq.ne_zero)
  have hWcap : W ≤ A ^ 2 := (DyadicBlock.base_numerator_lt_square hu (by omega) hgap).le
  have hdiv := actual_norm_divisibility p q hp hq hne eps ha hH hgap
  calc
    _ < BlockUnit.geometric A B (p * q) :=
      BlockUnit.geometric_gt_pow (by positivity) (by positivity) (by nlinarith [hp.two_le, hq.two_le])
    _ ≤ b * W * L * (A ^ p - B ^ p) * (A ^ q - B ^ q) :=
      Nat.le_of_dvd (by positivity) hdiv
    _ ≤ b * A ^ 2 * L * A ^ p * A ^ q :=
      Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hWcap))
          (Nat.sub_le _ _)) (Nat.sub_le _ _)
    _ = b * L * A ^ (p + q + 2) := by simp only [pow_add]; ring

/-- Every actual bounded profile without either proper prime period is
nonintegral under the explicit fourth-power budget. -/
theorem no_integral_root (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) {u : List ℕ} {a H : ℕ}
    (eps : ZMod (p * q) → ℕ) (hu : ∀ x ∈ u, 0 < x)
    (ha : H < a) (hH : ∀ i, eps i ≤ H)
    (hnp : ¬ ∀ k, eps (k + p) = eps k) (hnq : ¬ ∀ k, eps (k + q) = eps k)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a))
    (hsize : (p * q * 2 ^ H) ^ 4 ≤ 2 ^ (u.sum + a)) :
    (cycleRoot (PrimeBlock.word u a eps)).den ≠ 1 := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  exact ne_one_of_raw_bound (by positivity : 0 < 2 ^ (u.sum + a)) hp3 hq5
    (norm_bound eps hH) hsize (actual_raw_bound p q hp hq hne eps hu ha hH hnp hnq hgap)

theorem denominator_eighth_power_exp_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) {u : List ℕ} {a H : ℕ}
    (eps : ZMod (p * q) → ℕ) (hu : ∀ x ∈ u, 0 < x)
    (ha : H < a) (hH : ∀ i, eps i ≤ H)
    (hnp : ¬ ∀ k, eps (k + p) = eps k) (hnq : ¬ ∀ k, eps (k + q) = eps k)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a))
    (hsize : (p * q * 2 ^ H) ^ 8 ≤ 2 ^ (u.sum + a)) :
    2 ^ ((p * q) * (u.sum + a)) < (cycleRoot (PrimeBlock.word u a eps)).den ^ 8 := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have he := eighth_power_of_raw_bound (by positivity : 0 < 2 ^ (u.sum + a)) hp3 hq5
    (norm_bound eps hH) hsize (actual_raw_bound p q hp hq hne eps hu ha hH hnp hnq hgap)
  simpa only [← pow_mul, Nat.mul_comm (u.sum + a)] using he

theorem no_integral_rotated_root (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) {u : List ℕ} {a H : ℕ}
    (eps : ZMod (p * q) → ℕ) (hu : ∀ x ∈ u, 0 < x)
    (ha : H < a) (hH : ∀ i, eps i ≤ H)
    (hnp : ¬ ∀ k, eps (k + p) = eps k) (hnq : ¬ ∀ k, eps (k + q) = eps k)
    (hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a))
    (hsize : (p * q * 2 ^ H) ^ 4 ≤ 2 ^ (u.sum + a)) (j : ℕ) :
    (cycleRoot ((PrimeBlock.word u a eps).rotate j)).den ≠ 1 := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  rw [cycleRoot_den_list_rotate _ j
    (TwicePrimeHeightActual.word_denominator_pos u eps ha hH hgap)]
  exact no_integral_root p q hp hq hne hp3 hq5 eps hu ha hH hnp hnq hgap hsize

/-- Direct actual closed-trajectory exclusion. The contracting multiplier
inequality is derived from the hypothetical closure, not assumed. -/
theorem no_affine_cycle (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) {u : List ℕ} {a H : ℕ}
    (eps : ZMod (p * q) → ℕ) (hu : ∀ t ∈ u, 0 < t)
    (ha : H < a) (hH : ∀ i, eps i ≤ H)
    (hnp : ¬ ∀ k, eps (k + p) = eps k) (hnq : ¬ ∀ k, eps (k + q) = eps k)
    (hsize : (p * q * 2 ^ H) ^ 4 ≤ 2 ^ (u.sum + a)) (x : ℕ) :
    ¬ AffineWord (PrimeBlock.word u a eps) x x := by
  intro hloop
  have hlen : 0 < (PrimeBlock.word u a eps).length := by
    rw [PrimeBlock.word_length]
    exact Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) (by omega)
  have hw : PrimeBlock.word u a eps ≠ [] := by
    intro he
    rw [he, List.length_nil] at hlen
    omega
  have hd := cycleDenominator_pos_of_affineWord hw hloop
  rw [DyadicBlock.word_cycleDenominator u eps ha hH] at hd
  have hpow : (3 ^ (u.length + 1) : ℕ) ^ (p * q) <
      (2 ^ (u.sum + a)) ^ (p * q) := by exact_mod_cast (sub_pos.mp hd)
  have hgap : 3 ^ (u.length + 1) < 2 ^ (u.sum + a) := by
    by_contra! h
    exact (not_le_of_gt hpow) (Nat.pow_le_pow_left h (p * q))
  have hn := no_integral_root p q hp hq hne hp3 hq5 eps hu ha hH hnp hnq hgap hsize
  apply hn
  rw [cycleRoot_of_affineWord hw hloop]
  simp

/-- Actual word primitivity supplies all the nonperiodicity hypotheses.
This is the direct primitive-candidate consumer for Cycle Arithmetic. -/
theorem no_affine_cycle_of_primitive (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) {u : List ℕ} {a H : ℕ}
    (eps : ZMod (p * q) → ℕ) (hu : ∀ t ∈ u, 0 < t)
    (ha : H < a) (hH : ∀ i, eps i ≤ H)
    (hprim : BinaryAlphabet.PrimitiveRotations (PrimeBlock.word u a eps))
    (hsize : (p * q * 2 ^ H) ^ 4 ≤ 2 ^ (u.sum + a)) (x : ℕ) :
    ¬ AffineWord (PrimeBlock.word u a eps) x x := by
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  exact no_affine_cycle p q hp hq hne hp3 hq5 eps hu ha hH
    (TwicePrimeActual.mask_not_periodic_of_primitive u a eps hprim p hp.pos
      (by nlinarith [hp.pos, hq.two_le]))
    (TwicePrimeActual.mask_not_periodic_of_primitive u a eps hprim q hq.pos
      (by nlinarith [hq.pos, hp.two_le])) hsize x

def sampleHeight (i : ZMod 15) : ℕ :=
  [0, 3, 0, 0, 0, 3, 0, 3, 0, 3, 3, 0, 0, 3, 3].getD i.val 0

def sampleU : List ℕ :=
  List.ofFn (fun i : Fin 40 => ((i.val + 1) * 61) / 40 - (i.val * 61) / 40)

def sampleWord : List ℕ := PrimeBlock.word sampleU 4 sampleHeight

theorem sample_bound : ∀ i : ZMod 15, sampleHeight i ≤ 3 := by decide

theorem sample_no_period_three : ¬ ∀ k : ZMod 15, sampleHeight (k + 3) = sampleHeight k := by
  intro h
  exact (by decide : sampleHeight (2 + 3) ≠ sampleHeight 2) (h 2)

theorem sample_no_period_five : ¬ ∀ k : ZMod 15, sampleHeight (k + 5) = sampleHeight k := by
  intro h
  exact (by decide : sampleHeight (0 + 5) ≠ sampleHeight 0) (h 0)

theorem sample_positive : ∀ x ∈ sampleU, 0 < x := by decide

theorem sample_clock : sampleWord.length = 615 ∧ sampleWord.sum = 975 := by decide

theorem sample_denominator_bound : 2 ^ 975 < (cycleRoot sampleWord).den ^ 8 := by
  exact denominator_eighth_power_exp_bound 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (u := sampleU) (a := 4) (H := 3)
    sampleHeight sample_positive (by decide) sample_bound
    sample_no_period_three sample_no_period_five (by decide) (by decide)

theorem sample_no_affine_cycle (x : ℕ) : ¬ AffineWord sampleWord x x := by
  exact no_affine_cycle 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (u := sampleU) (a := 4) (H := 3)
    sampleHeight sample_positive (by decide) sample_bound sample_no_period_three
    sample_no_period_five (by decide) x

end CollatzConjecture.SemiprimeBlock

#print axioms CollatzConjecture.SemiprimeBlock.power_grid_rigid
#print axioms CollatzConjecture.SemiprimeBlock.cyclotomic_dvd_has_mixed_relation
#print axioms CollatzConjecture.SemiprimeBlock.cyclotomic_dvd_has_period
#print axioms CollatzConjecture.SemiprimeBlock.norm_ne_zero
#print axioms CollatzConjecture.SemiprimeBlock.norm_bound
#print axioms CollatzConjecture.SemiprimeBlock.actual_norm_divisibility
#print axioms CollatzConjecture.SemiprimeBlock.no_integral_root
#print axioms CollatzConjecture.SemiprimeBlock.denominator_eighth_power_exp_bound
#print axioms CollatzConjecture.SemiprimeBlock.no_affine_cycle
#print axioms CollatzConjecture.SemiprimeBlock.no_affine_cycle_of_primitive
#print axioms CollatzConjecture.SemiprimeBlock.sample_denominator_bound
#print axioms CollatzConjecture.SemiprimeBlock.sample_no_affine_cycle
