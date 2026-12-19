import Mathlib

/-!
# The binomial used to group shortcut-cycle numerators
For coprime clocks P and k, grouping by a grid of size d leaves a rational
binomial of full degree. A common modular zero of it and any shorter
nonzero polynomial gives a nonzero integral multiple of the modulus.
-/

namespace CollatzConjecture.ClockBinomial
open Polynomial AdjoinRoot

private lemma lift_mod_factor {d m r : ℕ} (h : d ∣ (m % d) * r) :
    d ∣ m * r := by
  have he : m * r = (m % d) * r + d * (m / d * r) := by
    rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
  rw [he]
  exact dvd_add h (dvd_mul_right _ _)

theorem degree_dvd {P k d r : ℕ} (cop : P.Coprime k) (z : ℚ)
    (hz : z^d = ((3:ℚ)^(k % d) / 2^(P % d))^r) : d ∣ r := by
  have h22 : padicValRat 2 2 = 1 := by
    simpa only [Nat.cast_ofNat] using padicValRat.self (p := 2) (by decide)
  have h33 : padicValRat 3 3 = 1 := by
    simpa only [Nat.cast_ofNat] using padicValRat.self (p := 3) (by decide)
  have h23 : padicValRat 2 3 = 0 := by
    have he := padicValRat.of_nat (p := 2) (n := 3)
    rw [padicValNat.eq_zero_of_not_dvd (by decide)] at he
    norm_num at he
    exact he
  have h32 : padicValRat 3 2 = 0 := by
    have he := padicValRat.of_nat (p := 3) (n := 2)
    rw [padicValNat.eq_zero_of_not_dvd (by decide)] at he
    norm_num at he
    exact he
  have ha := congrArg (padicValRat 2) hz
  have hb := congrArg (padicValRat 3) hz
  rw [padicValRat.pow, padicValRat.pow, padicValRat.div (by positivity) (by positivity),
      padicValRat.pow, padicValRat.pow, h22, h23] at ha
  rw [padicValRat.pow, padicValRat.pow, padicValRat.div (by positivity) (by positivity),
      padicValRat.pow, padicValRat.pow, h33, h32] at hb
  have h1 : d ∣ P * r := by
    apply lift_mod_factor
    rw [← Int.natCast_dvd_natCast]
    refine ⟨-padicValRat 2 z, ?_⟩
    rw [Nat.cast_mul]
    linarith
  have h2 : d ∣ k * r := by
    apply lift_mod_factor
    rw [← Int.natCast_dvd_natCast]
    refine ⟨padicValRat 3 z, ?_⟩
    rw [Nat.cast_mul]
    linarith
  have h := Nat.dvd_gcd h1 h2
  rwa [Nat.gcd_mul_right, cop.gcd_eq_one, one_mul] at h

theorem clock_irreducible {P k d : ℕ} (cop : P.Coprime k) (hd : 0 < d) :
    Irreducible (X ^ d - C ((3:ℚ)^(k % d) / 2^(P % d))) := by
  let a : ℚ := (3:ℚ)^(k % d) / 2^(P % d)
  have hn : ¬ IsUnit (X ^ d - C a) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_X_pow_sub_C hd, Nat.cast_eq_zero]
    exact hd.ne'
  obtain ⟨g, hg, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hn (X_pow_sub_C_ne_zero hd a)
  have hz : (Algebra.norm ℚ (AdjoinRoot.root g)) ^ d = a ^ g.natDegree := by
    have he := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hdiv (AdjoinRoot.eval₂_root g)
    rw [eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, sub_eq_zero] at he
    rw [← map_pow, he, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      (powerBasis hg.ne_zero).finrank, powerBasis_dim hg.ne_zero]
  have hm := degree_dvd (d := d) (r := g.natDegree) cop _ hz
  have hge := Nat.le_of_dvd
    (natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hg)) hm
  exact (associated_of_dvd_of_natDegree_le hdiv (X_pow_sub_C_ne_zero hd a)
    (by rw [natDegree_X_pow_sub_C]; exact hge)).irreducible hg

noncomputable def clock (P k d : ℕ) : ℤ[X] :=
  C ((2:ℤ)^(P % d)) * X^d - C ((3:ℤ)^(k % d))

theorem clock_map {P k d : ℕ} :
    (clock P k d).map (Int.castRingHom ℚ) =
    C ((2:ℚ)^(P % d)) * (X^d - C ((3:ℚ)^(k % d) / 2^(P % d))) := by
  simp only [clock, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, map_X, Int.coe_castRingHom, Int.cast_pow, Int.cast_ofNat,
    mul_sub, ← C.map_mul, mul_div_cancel₀ _ (show (2:ℚ)^(P % d) ≠ 0 by positivity)]

theorem resultant_nonzero {P k d : ℕ} (cop : P.Coprime k) (hd : 0 < d)
    {f : ℤ[X]} (hf : f ≠ 0) (hdeg : f.natDegree < d) :
    (clock P k d).resultant f d f.natDegree ≠ 0 := by
  let φ := Int.castRingHom ℚ
  have hinj : Function.Injective φ := Int.cast_injective
  have hirr : Irreducible ((clock P k d).map φ) := by
    rw [show φ = Int.castRingHom ℚ from rfl, clock_map]
    exact irreducible_mul_iff.mpr (Or.inr ⟨clock_irreducible cop hd,
      (isUnit_iff_ne_zero.mpr (by positivity : (2:ℚ)^(P % d) ≠ 0)).map C⟩)
  have hdg : ((clock P k d).map φ).natDegree = d := by
    rw [show φ = Int.castRingHom ℚ from rfl, clock_map,
      natDegree_C_mul (by positivity), natDegree_X_pow_sub_C]
  have hfg : (f.map φ).natDegree = f.natDegree := natDegree_map_eq_of_injective hinj _
  have hn : f.map φ ≠ 0 := by
    exact fun he => hf ((Polynomial.map_injective φ hinj) (by simpa using he : f.map φ = (0:ℤ[X]).map φ))
  have hc : IsCoprime ((clock P k d).map φ) (f.map φ) := by
    apply hirr.coprime_iff_not_dvd.mpr
    intro h
    have he := natDegree_le_of_dvd h hn
    rw [hdg, hfg] at he
    exact hdeg.not_ge he
  have hr := resultant_ne_zero _ _ hc
  rw [hdg, hfg, resultant_map_map] at hr
  exact fun he => hr (by rw [he, map_zero])

theorem resultant_witness {P k d : ℕ} (cop : P.Coprime k) (hd : 0 < d)
    {f : ℤ[X]} (hf : f ≠ 0) (hdeg : f.natDegree < d)
    {z N : ℤ} (hc : N ∣ (clock P k d).eval z) (he : N ∣ f.eval z) :
    N ∣ (clock P k d).resultant f d f.natDegree ∧
      (clock P k d).resultant f d f.natDegree ≠ 0 := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hde : (clock P k d).natDegree ≤ d := by
    rw [← natDegree_map_eq_of_injective hinj, clock_map, natDegree_C_mul (by positivity),
      natDegree_X_pow_sub_C]
  obtain ⟨a,b,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant (clock P k d) f hde
    (le_refl f.natDegree) (Or.inl hd.ne')
  apply And.intro _ (resultant_nonzero cop hd hf hdeg)
  have hs := congrArg (Polynomial.eval z) h
  rw [eval_add, eval_mul, eval_mul, eval_C] at hs
  rw [← hs]
  exact dvd_add (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_left he _)

#print axioms clock_irreducible
#print axioms resultant_witness
end CollatzConjecture.ClockBinomial
