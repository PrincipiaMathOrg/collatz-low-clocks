import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Prime.Defs
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Finprod

namespace CollatzConjecture.Row314JointJacobiWindow

private theorem power_dvd (p : ℤ) (nz : p ≠ 0)
    (euclid : ∀ a b : ℤ, p ∣ a*b → p ∣ a ∨ p ∣ b) (e : ℕ) (K w : ℤ)
    (factor : (p^e)^2 ∣ w*(p^e*K-w)) : p^e ∣ w := by
  induction e generalizing w with
  | zero => simp
  | succ e ih =>
    have base : p ∣ (p^(e+1))^2 := ⟨(p^e)^2*p, by rw [pow_succ p e]; ring⟩
    have row : p ∣ p^(e+1)*K := ⟨p^e*K, by rw [pow_succ p e]; ring⟩
    have first : p ∣ w := by
      rcases euclid _ _ (dvd_trans base factor) with done | other
      · exact done
      · simpa only [sub_sub_cancel] using Int.dvd_sub row other
    obtain ⟨v,rfl⟩ := first
    obtain ⟨r,hr⟩ := factor
    have reduce : p^2*(v*(p^e*K-v)) = p^2*((p^e)^2*r) := by
      calc
        _ = (p*v)*(p^(e+1)*K-p*v) := by rw [pow_succ p e]; ring
        _ = (p^(e+1))^2*r := hr
        _ = _ := by rw [pow_succ p e]; ring
    have smaller := mul_left_cancel₀ (pow_ne_zero 2 nz) reduce
    obtain ⟨s,hs⟩ := ih v ⟨r,smaller⟩
    exact ⟨s, by rw [hs,pow_succ p e]; ring⟩

/-- Over the signed integers, divisibility on the quadratic residual forces
    divisibility of the coordinate by the whole prime power. -/
theorem prime_power_dvd {p : ℤ} (hp : Prime p) (e : ℕ) (K w : ℤ)
    (factor : (p^e)^2 ∣ w*(p^e*K-w)) : p^e ∣ w :=
  power_dvd p hp.ne_zero (fun _ _ h => hp.dvd_mul.mp h) e K w factor

private theorem three_euclid (a b : ℤ) (divisor : 3 ∣ a*b) : 3 ∣ a ∨ 3 ∣ b := by
  have product : (a*b)%3=0 := Int.emod_eq_zero_of_dvd divisor
  rw [Int.mul_emod] at product
  by_cases ha : a%3=0
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha)
  by_cases hb : b%3=0
  · exact Or.inr (Int.dvd_of_emod_eq_zero hb)
  have left : a%3=1 ∨ a%3=2 := by omega
  have right : b%3=1 ∨ b%3=2 := by omega
  rcases left with hl | hl <;> rcases right with hr | hr <;>
    rw [hl,hr] at product <;> omega

/-- The integer sign test simultaneously forces collinearity and bounds w. -/
theorem nonnegative_iff (A w c : ℤ) (hA : 0≤A) :
    0≤w*(A-w)-(A+1)^2*c^2 ↔ c=0 ∧ 0≤w ∧ w≤A := by
  constructor
  · intro sign
    have penalty := mul_nonneg (sq_nonneg (A+1)) (sq_nonneg c)
    have product : 0≤w*(A-w) := by omega
    have lo : 0≤w := by
      by_contra! h
      exact (not_lt_of_ge product) (mul_neg_of_neg_of_pos h (by omega))
    have hi : w≤A := by
      by_contra! h
      exact (not_lt_of_ge product) (mul_neg_of_pos_of_neg (by omega) (by omega))
    refine ⟨?_,lo,hi⟩
    by_contra hc
    have cpositive := sq_pos_of_ne_zero hc
    have one : (1:ℤ)≤c^2 := by omega
    have big : (A+1)^2 ≤ (A+1)^2*c^2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left one (sq_nonneg (A+1))
    have upper : w*(A-w) ≤ A*A := mul_le_mul hi (by omega) (by omega) hA
    have strict : A*A < (A+1)^2 := by nlinarith
    omega
  · rintro ⟨rfl,lo,hi⟩
    simpa using mul_nonneg lo (sub_nonneg.mpr hi)

/-- The arithmetic readout takes two signed physical coordinates and the
    two intercepts and slopes. K is the largest admitted integer index. -/
def residual (Q K Q₂ U₁ U₂ z₁ z₂ : ℤ) : ℤ :=
  let w := z₁-U₁
  let A := Q*K
  let c := Q*(z₂-U₂)-Q₂*w
  w*(A-w)-(A+1)^2*c^2

/-- An exact joint coefficient index in the closed window, including both
    endpoints. This assertion concerns signed integer data. -/
theorem joint (e : ℕ) (K Q₂ U₁ U₂ z₁ z₂ : ℤ) (hK : 0≤K) :
    let Q : ℤ := 3^e
    let N := residual Q K Q₂ U₁ U₂ z₁ z₂
    (0≤N ∧ Q^2 ∣ N) ↔
      ∃ k : ℤ, 0≤k ∧ k≤K ∧ z₁=U₁+Q*k ∧ z₂=U₂+Q₂*k := by
  let Q : ℤ := 3^e
  let w := z₁-U₁
  let c := Q*(z₂-U₂)-Q₂*w
  have hQ : 0<Q := pow_pos (by decide : (0:ℤ)<3) _
  have hA := mul_nonneg (le_of_lt hQ) hK
  change (0≤w*(Q*K-w)-(Q*K+1)^2*c^2 ∧ Q^2 ∣ w*(Q*K-w)-(Q*K+1)^2*c^2) ↔ _
  constructor
  · rintro ⟨sign,divide⟩
    obtain ⟨hc,lo,hi⟩ := (nonnegative_iff (Q*K) w c hA).mp sign
    have div : Q^2 ∣ w*(Q*K-w) := by simpa only [hc,zero_pow (by decide : 2≠0),mul_zero,sub_zero] using divide
    obtain ⟨k,hk⟩ := power_dvd 3 (by decide) three_euclid e K w div
    change w=Q*k at hk
    rw [hk] at lo hi
    have cancel : Q*(z₂-U₂)=Q*(Q₂*k) := by
      calc
        _ = Q₂*w := sub_eq_zero.mp hc
        _ = _ := by rw [hk]; ring
    have second := mul_left_cancel₀ (ne_of_gt hQ) cancel
    refine ⟨k,nonneg_of_mul_nonneg_right lo hQ,le_of_mul_le_mul_left hi hQ,?_,?_⟩
    · change z₁-U₁=Q*k at hk
      change z₁=U₁+Q*k
      omega
    · omega
  · rintro ⟨k,lo,hi,h₁,h₂⟩
    change z₁=U₁+Q*k at h₁
    have hw : w=Q*k := by change z₁-U₁=Q*k; omega
    have hc : c=0 := by
      change Q*(z₂-U₂)-Q₂*w=0
      rw [hw,h₂]
      ring
    refine ⟨(nonnegative_iff (Q*K) w c hA).mpr ⟨hc,?_,?_⟩,?_⟩
    · rw [hw]; exact mul_nonneg (le_of_lt hQ) lo
    · rw [hw]; exact mul_le_mul_of_nonneg_left hi (le_of_lt hQ)
    · use k*(K-k)
      rw [hc,hw]
      ring

end CollatzConjecture.Row314JointJacobiWindow

namespace CollatzConjecture.Row314JacobiEisensteinPencil

/-- The first `k` terms of the 27-geometric sum. -/
def geom (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, 27^j

private theorem geom_succ (k : ℕ) : geom (k+1) = geom k + 27^k := by
  simp only [geom, Finset.sum_range_succ]

private theorem geom_mono : StrictMono geom := strictMono_nat_of_lt_succ fun k => by
  rw [geom_succ]
  exact Nat.lt_add_of_pos_right (by positivity)

theorem geom_closed (k : ℕ) : 26 * geom k + 1 = 27^k := by
  induction k with
  | zero => simp [geom]
  | succ k ih => rw [geom_succ, pow_succ]; omega

theorem threshold (e : ℕ) : geom (2*e) = (27^(2*e)-1)/26 := by
  have := geom_closed (2*e)
  omega

private theorem geom_shift (h : ℕ) : geom (h+2) = 1 + 27*geom (h+1) := by
  have := geom_closed (h+1)
  rw [geom_succ (h+1)]
  omega

private theorem divisor_factor (h u : ℕ) (hu : ¬3 ∣ u) :
    ArithmeticFunction.sigma 3 (3^h*u) = geom (h+1) * ArithmeticFunction.sigma 3 u := by
  have prime : Nat.Prime 3 := by decide
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (((prime.coprime_iff_not_dvd).2 hu).pow_left h), ArithmeticFunction.sigma_apply_prime_pow prime]
  unfold geom
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.mul_comm j 3, pow_mul]
  rfl

/-- Signed integer coefficients of the normalized weight-four Eisenstein series. -/
noncomputable def baseCoeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)

/-- The coefficient at q^n of the same series evaluated at q^3. -/
noncomputable def dilatedCoeff (n : ℕ) : ℤ :=
  if 3 ∣ n then baseCoeff (n/3) else 0

noncomputable def pencilCoeff (e n : ℕ) : ℤ :=
  let K : ℤ := geom (2*e)
  (1-K)*baseCoeff n + 27*K*dilatedCoeff n

/-- Extend the coefficient sequence by zero at all negative degrees. -/
noncomputable def signedCoeff (e : ℕ) (N : ℤ) : ℤ :=
  if N < 0 then 0 else pencilCoeff e N.toNat

theorem vacuum (e : ℕ) : pencilCoeff e 0 = (27:ℤ)^(2*e) := by
  have h : (26:ℤ)*(geom (2*e) : ℤ)+1=27^(2*e) := by exact_mod_cast geom_closed (2*e)
  simp [pencilCoeff, baseCoeff, dilatedCoeff]
  linarith

theorem local_factor (e h u : ℕ) (hu : ¬3 ∣ u) :
    pencilCoeff e (3^h*u) =
      240*(ArithmeticFunction.sigma 3 u : ℤ)*((geom (h+1):ℤ)-geom (2*e)) := by
  have un : u ≠ 0 := fun he => hu (he ▸ dvd_zero _)
  cases h with
  | zero =>
    simp [pencilCoeff, baseCoeff, dilatedCoeff, hu, un, geom]
    ring
  | succ h =>
    have eqn : 3^(h+1)*u = (3^h*u)*3 := by ring
    have divided : 3^(h+1)*u/3 = 3^h*u := by simp [eqn]
    have divisible : 3 ∣ 3^(h+1)*u := eqn ▸ dvd_mul_left _ _
    have shift : (geom (h+2):ℤ) = 1+27*(geom (h+1):ℤ) := by exact_mod_cast geom_shift h
    simp only [pencilCoeff, dilatedCoeff, ite_eq_left divisible, divided, baseCoeff,
      mul_ne_zero (pow_ne_zero _ (by decide : 3 ≠ 0)) un, ite_false,
      divisor_factor _ _ hu, Nat.cast_mul]
    rw [shift]
    ring

theorem positive_iff (e h u : ℕ) (hu : ¬3 ∣ u) :
    0 < pencilCoeff e (3^h*u) ↔ 2*e ≤ h := by
  rw [local_factor e h u hu]
  have pos : 0 < (ArithmeticFunction.sigma 3 u : ℤ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 3 u (fun hz => hu (hz ▸ dvd_zero _))
  rw [mul_pos_iff_of_pos_left (mul_pos (by decide : (0:ℤ)<240) pos), sub_pos,
    Nat.cast_lt, geom_mono.lt_iff_lt]
  omega

/-- The exact vanishing boundary on every positive Fourier degree. -/
theorem zero_iff (e h u : ℕ) (hu : ¬3 ∣ u) :
    pencilCoeff e (3^h*u) = 0 ↔ h+1 = 2*e := by
  rw [local_factor e h u hu]
  have pos : 0 < (ArithmeticFunction.sigma 3 u : ℤ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 3 u (fun hz => hu (hz ▸ dvd_zero _))
  rw [mul_eq_zero, or_iff_right (ne_of_gt (mul_pos (by decide : (0:ℤ)<240) pos)),
    sub_eq_zero, Nat.cast_inj, geom_mono.injective.eq_iff]

private theorem prime_dvd_factor (a h u : ℕ) (hu : ¬3 ∣ u) :
    3^a ∣ 3^h*u ↔ a ≤ h := by
  have prime : Nat.Prime 3 := by decide
  have un : u ≠ 0 := fun hz => hu (hz ▸ dvd_zero _)
  rw [prime.pow_dvd_iff_le_factorization (mul_ne_zero (pow_ne_zero h prime.ne_zero) un),
      Nat.factorization_mul (pow_ne_zero h prime.ne_zero) un, Finsupp.add_apply,
      prime.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hu,
      Nat.add_zero]

theorem signed_positive (e : ℕ) (N : ℤ) :
    0 < signedCoeff e N ↔ 0 ≤ N ∧ ((3:ℤ)^e)^2 ∣ N := by
  by_cases neg : N < 0
  · simp [signedCoeff, neg, not_le.mpr neg]
  have nonneg := le_of_not_gt neg
  lift N to ℕ using nonneg
  simp only [signedCoeff, Int.natCast_nonneg, not_lt.mpr, ite_false, Int.toNat_natCast,
    true_and, ←pow_mul, Nat.mul_comm e 2]
  have castDvd : (3:ℤ)^(2*e) ∣ (N:ℤ) ↔ (3:ℕ)^(2*e) ∣ N := by
    exact_mod_cast (Iff.rfl : (3:ℕ)^(2*e) ∣ N ↔ _)
  rw [castDvd]
  rcases eq_or_ne N 0 with rfl | nz
  · simp only [vacuum, dvd_zero, iff_true]
    positivity
  obtain ⟨h,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd nz 3 (by decide)
  rw [positive_iff e h u hu, prime_dvd_factor _ h u hu]

/-- Actual Mathlib q-expansion of the normalized analytic Eisenstein series. -/
noncomputable def E4 : PowerSeries ℂ :=
  UpperHalfPlane.qExpansion 1 (ModularForm.E (k := 4) (by decide))

theorem E4_coeff (n : ℕ) : PowerSeries.coeff n E4 = (baseCoeff n : ℂ) := by
  unfold E4
  rw [EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 4) (by decide : Even 4)]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]
  by_cases hn : n = 0 <;> norm_num [baseCoeff, hn]

/-- The pencil (1−K)E₄(q) + 27K E₄(q³) with its actual modular-form expansion. -/
noncomputable def series (e : ℕ) : PowerSeries ℂ :=
  let K : ℂ := geom (2*e)
  (1-K) • E4 + (27*K) • (PowerSeries.expand 3 (by decide) E4)

theorem series_coeff (e n : ℕ) : PowerSeries.coeff n (series e) = (pencilCoeff e n : ℂ) := by
  simp only [series, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_expand, E4_coeff,
    smul_eq_mul]
  by_cases hn : 3 ∣ n <;> simp [pencilCoeff, dilatedCoeff, hn]

/-- The sign test applied to the original joint arithmetic residual. -/
theorem window (e : ℕ) (K Q₂ U₁ U₂ z₁ z₂ : ℤ) (hK : 0 ≤ K) :
    0 < signedCoeff e (Row314JointJacobiWindow.residual (3^e) K Q₂ U₁ U₂ z₁ z₂) ↔
      ∃ k : ℤ, 0 ≤ k ∧ k ≤ K ∧ z₁ = U₁+3^e*k ∧ z₂ = U₂+Q₂*k := by
  rw [signed_positive]
  exact Row314JointJacobiWindow.joint e K Q₂ U₁ U₂ z₁ z₂ hK

/-- Read the real Fourier coefficient, using zero below the support of the series. -/
noncomputable def readCoefficient (e : ℕ) (N : ℤ) : ℝ :=
  if N < 0 then 0 else (PowerSeries.coeff N.toNat (series e)).re

theorem read_eq (e : ℕ) (N : ℤ) : readCoefficient e N = (signedCoeff e N : ℝ) := by
  by_cases neg : N < 0 <;> simp [readCoefficient, signedCoeff, neg, series_coeff]

/-- Apply the Fourier coefficient itself to the two-coordinate affine window. -/
theorem detects (e : ℕ) (K Q₂ U₁ U₂ z₁ z₂ : ℤ) (hK : 0 ≤ K) :
    0 < readCoefficient e (Row314JointJacobiWindow.residual (3^e) K Q₂ U₁ U₂ z₁ z₂) ↔
      ∃ k : ℤ, 0 ≤ k ∧ k ≤ K ∧ z₁ = U₁+3^e*k ∧ z₂ = U₂+Q₂*k := by
  rw [read_eq]
  exact_mod_cast window e K Q₂ U₁ U₂ z₁ z₂ hK

end CollatzConjecture.Row314JacobiEisensteinPencil

/-! The lattice Fourier expansion is indexed by doubled coordinates `z = 2λ`.
At a fixed lattice charge λ the Jacobi theta series contributes one monomial
of degree (λ,λ)/2. The analytic transformation law for this E₈ theta series
is classical; see Adler–Gritsenko, *The D₈-tower of weak Jacobi forms and
applications*, Example 2.1, https://arxiv.org/abs/1910.05226. -/

namespace CollatzConjecture.Row314JacobiThetaCoefficient

abbrev Coordinates := Fin 8 → ℤ

/-- Twice the E₈ lattice in its D₈ and half-shifted D₈ cosets. -/
def Admitted (z : Coordinates) : Prop :=
  ((∀ i, Even (z i)) ∨ (∀ i, Odd (z i))) ∧ (4:ℤ) ∣ ∑ i, z i

abbrev Charge := {z : Coordinates // Admitted z}

def squareSum (z : Coordinates) : ℤ := ∑ i, (z i)^2

private theorem even_square (v : ℤ) (hv : Even v) : (8:ℤ) ∣ v^2-2*v := by
  obtain ⟨t,rfl⟩ := hv
  obtain ⟨k,h | h⟩ := Int.even_or_odd' t <;> rw [h]
  · exact ⟨2*k^2-k, by ring⟩
  · exact ⟨2*k^2+k, by ring⟩

private theorem odd_square (v : ℤ) (hv : Odd v) : (8:ℤ) ∣ v^2-1 := by
  obtain ⟨t,rfl⟩ := hv
  obtain ⟨k,h | h⟩ := Int.even_or_odd' t <;> rw [h]
  · exact ⟨2*k^2+k, by ring⟩
  · exact ⟨2*k^2+3*k+1, by ring⟩

theorem norm_divisible (z : Charge) : (8:ℤ) ∣ squareSum z.val := by
  obtain ⟨he | ho,h4⟩ := z.property
  · have ht := Finset.dvd_sum (s := Finset.univ) (fun i _ => even_square _ (he i))
    rw [Finset.sum_sub_distrib, ←Finset.mul_sum] at ht
    obtain ⟨k,hk⟩ := ht
    obtain ⟨l,hl⟩ := h4
    exact ⟨k+l, by unfold squareSum; omega⟩
  · have ht := Finset.dvd_sum (s := Finset.univ) (fun i _ => odd_square _ (ho i))
    rw [Finset.sum_sub_distrib, show (∑ _i : Fin 8, (1:ℤ)) = 8 by simp] at ht
    obtain ⟨k,hk⟩ := ht
    exact ⟨k+1, by unfold squareSum; omega⟩

def energy (z : Charge) : ℕ := (squareSum z.val / 8).toNat

/-- In doubled coordinates `q`-degree is the sum of the squares divided by eight. -/
theorem energy_exact (z : Charge) : 8*(energy z : ℤ) = squareSum z.val := by
  have hs : 0 ≤ squareSum z.val := Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold energy
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hs (by decide))]
  exact Int.mul_ediv_cancel' (norm_divisible z)

/-- At a fixed charge of the genuine lattice sum there is one summand. -/
noncomputable def theta (z : Charge) : PowerSeries ℂ :=
  ∑ᶠ y : Charge, if y = z then (PowerSeries.X : PowerSeries ℂ)^energy y else 0

theorem theta_at (z : Charge) : theta z = PowerSeries.X ^ energy z := by
  unfold theta
  rw [finsum_eq_single _ z (fun y h => by simp [h])]
  simp

theorem theta_coeff (d : ℕ) (z : Charge) :
    PowerSeries.coeff d (theta z) = if d = energy z then 1 else 0 := by
  rw [theta_at, PowerSeries.coeff_X_pow]

/-- Multiplication by a scalar series acts on the ordinary power series at each charge. -/
noncomputable def productCoeff (f : PowerSeries ℂ) (D : ℤ) (z : Charge) : ℂ :=
  if D < 0 then 0 else PowerSeries.coeff D.toNat (f * theta z)

theorem product_shift (f : PowerSeries ℂ) (D : ℤ) (z : Charge) :
    productCoeff f D z =
      if D < (energy z : ℤ) then 0 else PowerSeries.coeff (D-energy z).toNat f := by
  rw [productCoeff]
  by_cases neg : D < 0
  · have small : D < (energy z : ℤ) := by omega
    simp [neg, small]
  · rw [ite_eq_right neg, theta_at, PowerSeries.coeff_mul_X_pow']
    by_cases small : D < (energy z : ℤ)
    · have hn : ¬energy z ≤ D.toNat := by omega
      simp [hn, small]
    · have hn : energy z ≤ D.toNat := by omega
      have hd : D.toNat-energy z = (D-energy z).toNat := by omega
      rw [ite_eq_left hn, ite_eq_right small, hd]

private def pair (a b : ℤ) : Coordinates := ![a,-a,b,-b,0,0,0,0]

/-- Linear combinations of two orthogonal roots (1,−1,0,…) and (0,0,1,−1,0,…). -/
def mark (a b : ℤ) : Charge :=
  ⟨fun i => 2*pair a b i, by
    constructor
    · exact Or.inl fun i => ⟨pair a b i, by ring⟩
    · simp [pair, Fin.sum_univ_succ]⟩

/-- The independent root directions have diagonal half-norm a²+b². -/
theorem mark_energy (a b : ℤ) : (energy (mark a b) : ℤ) = a^2+b^2 := by
  have h := energy_exact (mark a b)
  have norm : squareSum (mark a b).val = 8*(a^2+b^2) := by
    simp [squareSum, mark, pair, Fin.sum_univ_succ]
    ring
  rw [norm] at h
  omega

open Row314JacobiEisensteinPencil

theorem marked_shift (e : ℕ) (D a b : ℤ) :
    (productCoeff (series e) D (mark a b)).re = readCoefficient e (D-a^2-b^2) := by
  rw [product_shift, mark_energy, readCoefficient, sub_sub]
  by_cases h : D < a^2+b^2
  · have neg : D-(a^2+b^2)<0 := by omega
    simp [h,neg]
  · have nn : ¬ D-(a^2+b^2)<0 := by omega
    simp [h,nn]

/-- Positivity of the literal Fourier coefficient of the scalar pencil times Θ_E₈. -/
theorem detects (e : ℕ) (K Q₂ U₁ U₂ z₁ z₂ : ℤ) (hK : 0 ≤ K) :
    let Q : ℤ := 3^e
    let A := Q*K
    let w := z₁-U₁
    let c := Q*(z₂-U₂)-Q₂*w
    0 < (productCoeff (series e) (A*w) (mark w ((A+1)*c))).re ↔
      ∃ k : ℤ, 0 ≤ k ∧ k ≤ K ∧ z₁ = U₁+Q*k ∧ z₂ = U₂+Q₂*k := by
  dsimp only
  rw [marked_shift]
  convert Row314JacobiEisensteinPencil.detects e K Q₂ U₁ U₂ z₁ z₂ hK using 2
  unfold Row314JointJacobiWindow.residual
  ring_nf

private theorem scaled_sign (e d : ℕ) (N : ℤ) :
    0 < readCoefficient (e+d) (((3:ℤ)^d)^2*N) ↔ 0 < readCoefficient e N := by
  simp only [read_eq, Int.cast_pos, signed_positive]
  have hp : 0 < ((3:ℤ)^d)^2 := by positivity
  have he : ((3:ℤ)^(e+d))^2 = ((3:ℤ)^d)^2*((3:ℤ)^e)^2 := by rw [pow_add]; ring
  rw [he, mul_nonneg_iff_of_pos_left hp]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,mul_left_cancel₀ (ne_of_gt hp) ?_⟩
    rw [h, mul_assoc]
  · exact mul_dvd_mul_left _

/-- A common pencil of exponent e+d also serves a sheet of exponent e,
    by scaling both charge coordinates by 3^d and its degree by 3^(2d). -/
theorem detects_scaled (e d : ℕ) (K Q₂ U₁ U₂ z₁ z₂ : ℤ) (hK : 0 ≤ K) :
    let Q : ℤ := 3^e
    let A := Q*K
    let w := z₁-U₁
    let c := Q*(z₂-U₂)-Q₂*w
    let s : ℤ := 3^d
    0 < (productCoeff (series (e+d)) (s^2*A*w) (mark (s*w) (s*(A+1)*c))).re ↔
      ∃ k : ℤ, 0 ≤ k ∧ k ≤ K ∧ z₁ = U₁+Q*k ∧ z₂ = U₂+Q₂*k := by
  dsimp only
  rw [marked_shift]
  have scale (A w c s : ℤ) : s^2*A*w-(s*w)^2-(s*(A+1)*c)^2 =
      s^2*(A*w-w^2-((A+1)*c)^2) := by ring
  rw [scale, scaled_sign, ←marked_shift]
  exact detects e K Q₂ U₁ U₂ z₁ z₂ hK

end CollatzConjecture.Row314JacobiThetaCoefficient
