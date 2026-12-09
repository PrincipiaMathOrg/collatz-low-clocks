import Collatz.Ledger.ShortcutIncomingSignBlocks
import Collatz.Ledger.ShortcutStationaryDirichlet
import Collatz.Ledger.ShortcutStationaryPrimitiveCounts

/-! # Stationary payment along a minimal odd incoming edge -/

namespace CollatzConjecture

open Erdos1135.Tao

private theorem stationaryDirichletTerm_eq_reciprocal_mul {p : ℕ → ℝ} (s : ℝ) {n : ℕ}
    (hn : 0 < n) :
    stationaryDirichletTerm p s n = (p n / (n : ℝ)) * (n : ℝ)^((1 : ℝ)-s) := by
  have hnℝ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [stationaryDirichletTerm, Real.rpow_sub hnℝ, Real.rpow_one]
  field_simp [hnℝ.ne', (Real.rpow_pos_of_pos hnℝ s).ne']

/-- The affine shift increases the inverse branch's contribution to a
stationary Dirichlet sum when `s ≥ 1`. -/
theorem stationaryDirichletTerm_syracuse_lower_of_one_le {p : ℕ → ℝ} {x : ℕ} {s : ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n) (hx : Odd x) (hs : 1 ≤ s) :
    (3 / (2 : ℝ)^syracuseExponent x)^s * stationaryDirichletTerm p s (syracuse x) ≤
      stationaryDirichletTerm p s x := by
  let y := syracuse x
  let e := syracuseExponent x
  let a := 3 / (2 : ℝ)^e
  have hxℝ : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx.pos
  have hy : 0 < y := (syracuse_odd x).pos
  have hyℝ : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have ha : 0 < a := by dsimp [a]; positivity
  have haff : (2 : ℝ)^e * (y : ℝ) = 3 * (x : ℝ) + 1 := by
    exact_mod_cast two_pow_syracuseExponent_mul_syracuse x
  have hle : (x : ℝ) ≤ (y : ℝ) / a := by
    apply (le_div_iff₀ ha).mpr
    dsimp [a]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [haff]
  have hrpow := Real.rpow_le_rpow_of_nonpos hxℝ hle (show 1-s ≤ 0 by linarith only [hs])
  have hpow : a * ((y : ℝ) / a)^((1 : ℝ)-s) = a^s * (y : ℝ)^((1 : ℝ)-s) := by
    rw [Real.div_rpow hyℝ.le ha.le, Real.rpow_sub ha, Real.rpow_one]
    field_simp [ha.ne', (Real.rpow_pos_of_pos ha s).ne']
  have hrecip : p x / (x : ℝ) = a * (p y / (y : ℝ)) := stationary_harmonicWeight_syracuse hp hx
  change a^s * stationaryDirichletTerm p s y ≤ stationaryDirichletTerm p s x
  calc
    _ = (p y / (y : ℝ)) * (a^s * (y : ℝ)^((1 : ℝ)-s)) := by
      rw [stationaryDirichletTerm_eq_reciprocal_mul s hy]
      ring
    _ = (a * (p y / (y : ℝ))) * ((y : ℝ) / a)^((1 : ℝ)-s) := by rw [← hpow]; ring
    _ ≤ (a * (p y / (y : ℝ))) * (x : ℝ)^((1 : ℝ)-s) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg ha.le (div_nonneg (hnonneg y) hyℝ.le))
    _ = _ := by rw [stationaryDirichletTerm_eq_reciprocal_mul s hx.pos, hrecip]

private theorem shortcutIncoming_payment_pow_factor (s : ℝ) (e : ℕ) :
    (2 : ℝ)^(-s) * (3 / (2 : ℝ)^e)^s = ((2 : ℝ)^(-s))^e * ((3/2 : ℝ)^s) := by
  have hcomm : ((2 : ℝ)^e)^s = ((2 : ℝ)^s)^e := by
    calc
      _ = ((2 : ℝ)^((e : ℕ) : ℝ))^s := by rw [Real.rpow_natCast]
      _ = (2 : ℝ)^((e : ℝ)*s) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = _ := by rw [mul_comm (e : ℝ) s, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity : (0 : ℝ) ≤ (2 : ℝ)^e),
    Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hcomm, inv_pow]
  ring

private theorem shortcutIncoming_payment_threeHalves_lower : (11/6 : ℝ) ≤ (3/2 : ℝ)^(3/2 : ℝ) := by
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3/2),
    show (3/2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- A positive incoming target is paid by its minimal odd parent in
residue five modulo nine, with a fixed strict margin per unit target weight. -/
theorem shortcutIncomingPayment_le_of_minimal_parent_residue_five {p : ℕ → ℝ} {y : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (hnonneg : ∀ n, 0 ≤ p n)
    (hy : Odd y) (hy₉ : y % 9 = 4 ∨ y % 9 = 8)
    (hx₉ : shortcutIncomingPredecessor y (shortcutIncomingBaseExponent y) % 9 = 5) :
    let s : ℝ := 3/2
    let q := (2 : ℝ)^(-s)
    let e := shortcutIncomingBaseExponent y
    let x := shortcutIncomingPredecessor y e
    shortcutIncomingTotal s y * stationaryDirichletTerm p s y +
      shortcutIncomingTotal s x * stationaryDirichletTerm p s x ≤
        -(5/192 : ℝ) * (q^e * stationaryDirichletTerm p s y / (1-q^6)) := by
  let s : ℝ := 3/2
  let q := (2 : ℝ)^(-s)
  let e := shortcutIncomingBaseExponent y
  let x := shortcutIncomingPredecessor y e
  let g := 1 - q^6
  let a := 3 / (2 : ℝ)^e
  let V := stationaryDirichletTerm p s
  let K := shortcutIncomingTotal s
  let w := q^e * V y / g
  change K y * V y + K x * V x ≤ -(5/192 : ℝ) * w
  have hyu : y % 3 ≠ 0 := by omega
  have hx₉' : x % 9 = 5 := hx₉
  have hxu : x % 3 ≠ 0 := by omega
  have hx₃ : x % 3 = 2 := by omega
  have hxe : shortcutIncomingBaseExponent x = 1 := by simp [shortcutIncomingBaseExponent, hx₃]
  have hxdata : Odd x ∧ syracuse x = y ∧ syracuseExponent x = e := by
    simpa only [Nat.mul_zero, Nat.add_zero] using shortcutIncomingPredecessor_odd_hit hy hyu 0
  obtain ⟨hx, hxy, hexp⟩ := hxdata
  have hVlower := stationaryDirichletTerm_syracuse_lower_of_one_le hp hnonneg hx (show 1 ≤ s by norm_num [s])
  rw [hxy, hexp] at hVlower
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q ≤ (9/25 : ℝ) := shortcutIncomingDyadicBase_le (s := s) le_rfl
  have hg : 0 < g := by
    dsimp [g]
    have hpow := pow_le_pow_left₀ hq.le hq' 6
    linarith only [hpow, show (9/25 : ℝ)^6 < 1 by norm_num]
  have hVy : 0 ≤ V y := div_nonneg (hnonneg y) (by positivity)
  have hVx : 0 ≤ V x := div_nonneg (hnonneg x) (by positivity)
  have hw : 0 ≤ w := div_nonneg (mul_nonneg (pow_nonneg hq.le _) hVy) hg.le
  have hsy : shortcutIncomingResidueSeed (y % 9) = 2 := by simp [shortcutIncomingResidueSeed, hy₉]
  have hsx : shortcutIncomingResidueSeed (x % 9) = 0 := by simp [shortcutIncomingResidueSeed, hx₉']
  have hKy : K y ≤ ((85/36 : ℝ)*q^e) / g := (shortcutIncomingTotal_threeHalves_envelopes hy hyu).2 hsy
  have hKx : K x ≤ (-(125/96 : ℝ)*q) / g := by
    simpa only [K,s,g,q,hxe,pow_one] using (shortcutIncomingTotal_threeHalves_envelopes hx hxu).1 hsx
  have hpayY : K y * V y ≤ (85/36 : ℝ) * w := by
    calc
      _ ≤ (((85/36 : ℝ) * q^e) / g) * V y := mul_le_mul_of_nonneg_right hKy hVy
      _ = _ := by dsimp [w]; ring
  have hcoef : (-(125/96 : ℝ) * q) / g ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hq.le) hg.le
  have hfac : q*a^s = q^e*((3/2 : ℝ)^s) := shortcutIncoming_payment_pow_factor s e
  have hC : -(125/96 : ℝ)*((3/2 : ℝ)^s) ≤ -(125/96 : ℝ)*(11/6) :=
    mul_le_mul_of_nonpos_left shortcutIncoming_payment_threeHalves_lower (by norm_num)
  have hpayX : K x * V x ≤ (-(125/96 : ℝ)*(11/6)) * w := by
    calc
      _ ≤ ((-(125/96 : ℝ)*q)/g)*V x := mul_le_mul_of_nonneg_right hKx hVx
      _ ≤ ((-(125/96 : ℝ)*q)/g)*(a^s*V y) := mul_le_mul_of_nonpos_left hVlower hcoef
      _ = (-(125/96 : ℝ))*(q*a^s)*(V y/g) := by ring
      _ = (-(125/96 : ℝ)*((3/2 : ℝ)^s))*w := by rw [hfac]; dsimp [w]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hw
  linarith only [hpayX, hpayY]

#print axioms stationaryDirichletTerm_syracuse_lower_of_one_le
#print axioms shortcutIncomingPayment_le_of_minimal_parent_residue_five

end CollatzConjecture
