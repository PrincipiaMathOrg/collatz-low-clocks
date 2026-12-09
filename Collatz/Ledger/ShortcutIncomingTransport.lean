import Collatz.Ledger.ShortcutIncomingOddReindex
import Collatz.Ledger.ShortcutStationaryDirichlet
import Collatz.Ledger.ShortcutStationaryPrimitiveCounts

/-! # Exact transport of a stationary weight to its odd target -/

namespace CollatzConjecture

open Erdos1135.Tao

private theorem stationaryDirichletTerm_eq_reciprocal_mul_for_incoming {p : ℕ → ℝ}
    (s : ℝ) {n : ℕ} (hn : 0 < n) :
    stationaryDirichletTerm p s n = (p n / (n : ℝ)) * (n : ℝ)^((1 : ℝ)-s) := by
  have hnℝ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [stationaryDirichletTerm, Real.rpow_sub hnℝ, Real.rpow_one]
  field_simp [hnℝ.ne', (Real.rpow_pos_of_pos hnℝ s).ne']

private theorem shortcutIncoming_gain_rpow (s : ℝ) (e : ℕ) :
    (3 / (2 : ℝ)^e)^s = (3 : ℝ)^s * ((2 : ℝ)^(-s))^e := by
  have hcomm : ((2 : ℝ)^e)^s = ((2 : ℝ)^s)^e := by
    calc
      _ = ((2 : ℝ)^((e : ℕ) : ℝ))^s := by rw [Real.rpow_natCast]
      _ = (2 : ℝ)^((e : ℝ)*s) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = _ := by rw [mul_comm (e : ℝ) s, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity : (0 : ℝ) ≤ (2 : ℝ)^e),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_pow, hcomm, div_eq_mul_inv]

/-- At a physical odd source, the stationary Dirichlet weight is an exact
product of the target weight, the affine factor, and the dyadic power. -/
theorem stationaryDirichletTerm_syracuse_exact_incomingWeight {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (s : ℝ) {x : ℕ} (hx : Odd x) :
    stationaryDirichletTerm p s x = (3 : ℝ)^s * stationaryDirichletTerm p s (syracuse x) *
      shortcutIncomingWeight s ((2 : ℝ)^(-s)) (syracuse x) (syracuseExponent x) := by
  let y := syracuse x
  let e := syracuseExponent x
  let a := 3 / (2 : ℝ)^e
  let D := (2 : ℝ)^e * (y : ℝ)
  let α := 1 - 1 / D
  have hxℝ : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx.pos
  have hy : 0 < y := (syracuse_odd x).pos
  have hyℝ : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have ha : 0 < a := by dsimp [a]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have haff : D = 3 * (x : ℝ) + 1 := by
    change (2 : ℝ)^e * (y : ℝ) = 3 * (x : ℝ) + 1
    exact_mod_cast two_pow_syracuseExponent_mul_syracuse x
  have hα : 0 < α := by
    have hD₁ : 1 < D := by linarith only [haff, hxℝ]
    exact sub_pos.mpr ((div_lt_one hD).mpr hD₁)
  have hya : (y : ℝ) / a = D/3 := by
    dsimp only [a, D]
    field_simp [show (2 : ℝ)^e ≠ 0 by positivity]
  have hDα : D*α = D-1 := by
    dsimp only [α]
    rw [mul_sub, mul_one, mul_one_div, div_self hD.ne']
  have hxform : (x : ℝ) = ((y : ℝ)/a)*α := by
    calc
      _ = (D-1)/3 := by linarith only [haff]
      _ = (D*α)/3 := by rw [hDα]
      _ = _ := by rw [hya]; ring
  have hpow : a * ((y : ℝ)/a)^((1 : ℝ)-s) = a^s * (y : ℝ)^((1 : ℝ)-s) := by
    rw [Real.div_rpow hyℝ.le ha.le, Real.rpow_sub ha, Real.rpow_one]
    field_simp [ha.ne', (Real.rpow_pos_of_pos ha s).ne']
  have hrecip : p x / (x : ℝ) = a * (p y / (y : ℝ)) := stationary_harmonicWeight_syracuse hp hx
  have htarget : stationaryDirichletTerm p s y = (p y / (y : ℝ)) * (y : ℝ)^((1 : ℝ)-s) :=
    stationaryDirichletTerm_eq_reciprocal_mul_for_incoming s hy
  change stationaryDirichletTerm p s x = (3 : ℝ)^s * stationaryDirichletTerm p s y *
    shortcutIncomingWeight s ((2 : ℝ)^(-s)) y e
  calc
    _ = (p x / (x : ℝ)) * (x : ℝ)^((1 : ℝ)-s) :=
      stationaryDirichletTerm_eq_reciprocal_mul_for_incoming s hx.pos
    _ = (a * ((y : ℝ)/a)^((1 : ℝ)-s)) * ((p y / (y : ℝ))*α^((1 : ℝ)-s)) := by
      rw [hrecip, hxform, Real.mul_rpow (div_nonneg hyℝ.le ha.le) hα.le]
      ring
    _ = a^s * stationaryDirichletTerm p s y * α^((1 : ℝ)-s) := by rw [hpow, htarget]; ring
    _ = _ := by
      rw [show a^s = (3 : ℝ)^s * ((2 : ℝ)^(-s))^e from shortcutIncoming_gain_rpow s e]
      change _ = (3 : ℝ)^s * stationaryDirichletTerm p s y * (((2 : ℝ)^(-s))^e * α^((1 : ℝ)-s))
      ring

/-- Transport along the actual predecessor of index `k`. -/
theorem shortcutIncomingWeight_mul_stationaryDirichletTerm_eq {p : ℕ → ℝ} {y : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (s : ℝ)
    (hy : Odd y) (hu : y % 3 ≠ 0) (k : ℕ) :
    let e := shortcutIncomingBaseExponent y + 2*k
    let x := shortcutIncomingPredecessor y e
    (3 : ℝ)^s * stationaryDirichletTerm p s y * shortcutIncomingWeight s ((2 : ℝ)^(-s)) y e =
      stationaryDirichletTerm p s x := by
  obtain ⟨hx, hxy, he⟩ := shortcutIncomingPredecessor_odd_hit hy hu k
  have h := stationaryDirichletTerm_syracuse_exact_incomingWeight hp s hx
  rw [hxy, he] at h
  exact h.symm

/-- Multiplying by the source residue coefficient gives exactly the
corresponding term of the incoming coefficient series. -/
theorem shortcutIncomingTerm_mul_stationaryDirichletTerm_eq {p : ℕ → ℝ} {y : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (s : ℝ)
    (hy : Odd y) (hu : y % 3 ≠ 0) (k : ℕ) :
    let x := shortcutIncomingPredecessor y (shortcutIncomingBaseExponent y + 2*k)
    (3 : ℝ)^s * stationaryDirichletTerm p s y * shortcutIncomingTerm s y k =
      shortcutIncomingCoefficient ((2 : ℝ)^(-s)) (x % 3) * stationaryDirichletTerm p s x := by
  let q := (2 : ℝ)^(-s)
  let e := shortcutIncomingBaseExponent y + 2*k
  let x := shortcutIncomingPredecessor y e
  have h := shortcutIncomingWeight_mul_stationaryDirichletTerm_eq hp s hy hu k
  change (3 : ℝ)^s * stationaryDirichletTerm p s y *
    (shortcutIncomingCoefficient q (x % 3) * shortcutIncomingWeight s q y e) = _
  calc
    _ = shortcutIncomingCoefficient q (x % 3) *
        ((3 : ℝ)^s * stationaryDirichletTerm p s y * shortcutIncomingWeight s q y e) := by ring
    _ = _ := by rw [show (3 : ℝ)^s * stationaryDirichletTerm p s y *
        shortcutIncomingWeight s q y e = stationaryDirichletTerm p s x from h]

/-- Sum the exact stationary transports over the legal incoming exponents. -/
theorem tsum_shortcutIncomingTerm_mul_stationaryDirichletTerm_eq {p : ℕ → ℝ} {y : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (s : ℝ) (hy : Odd y) (hu : y % 3 ≠ 0) :
    (∑' k : ℕ, let x := shortcutIncomingPredecessor y (shortcutIncomingBaseExponent y + 2*k)
      shortcutIncomingCoefficient ((2 : ℝ)^(-s)) (x % 3) * stationaryDirichletTerm p s x) =
      (3 : ℝ)^s * stationaryDirichletTerm p s y * shortcutIncomingTotal s y := by
  unfold shortcutIncomingTotal
  rw [← tsum_mul_left]
  exact tsum_congr (fun k => (shortcutIncomingTerm_mul_stationaryDirichletTerm_eq hp s hy hu k).symm)

private theorem summable_abs_odd_incomingCoefficient_stationaryDirichletTerm {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s) :
    Summable (fun x : {x : ℕ // Odd x} => |shortcutIncomingCoefficient ((2 : ℝ)^(-s)) (x.val % 3) *
      stationaryDirichletTerm p s x.val|) := by
  let q := (2 : ℝ)^(-s)
  let f := fun n : ℕ => shortcutIncomingCoefficient q (n % 3) * stationaryDirichletTerm p s n
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1/2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show -s ≤ -(1 : ℝ) by linarith only [hs])
    simpa [q, Real.rpow_neg_one, one_div] using h
  have hc (r : ℕ) : |shortcutIncomingCoefficient q r| ≤ 2 := by
    unfold shortcutIncomingCoefficient
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hq₀, hq₁]
  have hg : Summable (fun n : ℕ => (2 : ℝ) * (1 / (n : ℝ)^s)) :=
    (Real.summable_one_div_nat_rpow.mpr hs).mul_left _
  have habs : Summable (fun n : ℕ => |f n|) := by
    apply Summable.of_nonneg_of_le (fun n => abs_nonneg _) _ hg
    intro n
    have hnn : 0 ≤ stationaryDirichletTerm p s n := div_nonneg (hbound n).1 (by positivity)
    have hle : stationaryDirichletTerm p s n ≤ 1 / (n : ℝ)^s :=
      div_le_div_of_nonneg_right (hbound n).2 (by positivity)
    dsimp [f]
    rw [abs_mul, abs_of_nonneg hnn]
    exact (mul_le_mul_of_nonneg_right (hc _) hnn).trans (mul_le_mul_of_nonneg_left hle (by norm_num))
  exact habs.comp_injective Subtype.val_injective

/-- The residue-weighted sum over all odd sources groups exactly by their
actual next odd label. Absolute convergence justifies changing the index. -/
theorem tsum_odd_incomingCoefficient_stationaryDirichletTerm_eq {p : ℕ → ℝ} {s : ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s) :
    (∑' x : {x : ℕ // Odd x}, shortcutIncomingCoefficient ((2 : ℝ)^(-s)) (x.val % 3) *
      stationaryDirichletTerm p s x.val) =
      (3 : ℝ)^s * ∑' y : {y : ℕ // Odd y ∧ y % 3 ≠ 0},
        stationaryDirichletTerm p s y.val * shortcutIncomingTotal s y.val := by
  let f := fun n : ℕ => shortcutIncomingCoefficient ((2 : ℝ)^(-s)) (n % 3) * stationaryDirichletTerm p s n
  have hOdd : Summable (fun x : {x : ℕ // Odd x} => |f x.val|) :=
    summable_abs_odd_incomingCoefficient_stationaryDirichletTerm hbound hs
  change (∑' x : {x : ℕ // Odd x}, f x.val) = _
  rw [tsum_odd_eq_tsum_shortcutIncoming f hOdd]
  calc
    _ = ∑' y : {y : ℕ // Odd y ∧ y % 3 ≠ 0},
        (3 : ℝ)^s * stationaryDirichletTerm p s y.val * shortcutIncomingTotal s y.val := by
      apply tsum_congr
      intro y
      exact tsum_shortcutIncomingTerm_mul_stationaryDirichletTerm_eq hp s y.property.1 y.property.2
    _ = _ := by simp_rw [mul_assoc]; rw [tsum_mul_left]

/-- The weighted sum over odd unit targets remains absolutely summable, so
later partitioning by the target's residue is valid. -/
theorem summable_abs_shortcutIncomingTotal_stationaryDirichletTerm {p : ℕ → ℝ} {s : ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s) :
    Summable (fun y : {y : ℕ // Odd y ∧ y % 3 ≠ 0} =>
      |stationaryDirichletTerm p s y.val * shortcutIncomingTotal s y.val|) := by
  let f := fun n : ℕ => shortcutIncomingCoefficient ((2 : ℝ)^(-s)) (n % 3) * stationaryDirichletTerm p s n
  have hOdd : Summable (fun x : {x : ℕ // Odd x} => |f x.val|) :=
    summable_abs_odd_incomingCoefficient_stationaryDirichletTerm hbound hs
  have hprod := (shortcutIncomingOddSource_abs_summable_iff f).mp hOdd
  have hscaled : Summable (fun y : {y : ℕ // Odd y ∧ y % 3 ≠ 0} =>
      |(3 : ℝ)^s * (stationaryDirichletTerm p s y.val * shortcutIncomingTotal s y.val)|) := by
    apply Summable.of_nonneg_of_le (fun y => abs_nonneg _) _ hprod.prod
    intro y
    have hneq := tsum_shortcutIncomingTerm_mul_stationaryDirichletTerm_eq hp s y.property.1 y.property.2
    rw [mul_assoc] at hneq
    rw [← hneq]
    have hnorm : Summable (fun k : ℕ => ‖f (shortcutIncomingPredecessor y.val
        (shortcutIncomingBaseExponent y.val + 2*k))‖) := by
      simpa only [Real.norm_eq_abs] using hprod.prod_factor y
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
  have hc : 0 < (3 : ℝ)^s := by positivity
  refine (hscaled.mul_left (((3 : ℝ)^s)⁻¹)).congr (fun y => ?_)
  rw [abs_mul, abs_of_pos hc, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

#print axioms stationaryDirichletTerm_syracuse_exact_incomingWeight
#print axioms shortcutIncomingWeight_mul_stationaryDirichletTerm_eq
#print axioms shortcutIncomingTerm_mul_stationaryDirichletTerm_eq
#print axioms tsum_shortcutIncomingTerm_mul_stationaryDirichletTerm_eq
#print axioms tsum_odd_incomingCoefficient_stationaryDirichletTerm_eq
#print axioms summable_abs_shortcutIncomingTotal_stationaryDirichletTerm

end CollatzConjecture
