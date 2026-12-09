import Collatz.Community.Ledger.CycleProfileComplexity
import Collatz.Ledger.RankGap

/- An unconditional restriction on actual integral cycle shapes.  No logarithmic
lower-bound hypothesis is used: the conclusion retains the convergent-shaped
possibilities. -/
namespace CollatzConjecture.ProfileConvergentRigidity

open RankBlockComplexity SparseProfileObstruction ProfileDenominatorGrowth
open BinaryAlphabet CycleProfileObstruction

/-- The complexity budget supplies the size premise of the actual block theorem. -/
theorem size_of_budget {n C : ℕ} (hn : 0 < n) (hC : 0 < C)
    (hcost : 64 * (C : ℝ) * (1 + Real.log n) ≤ n) : 2 * C + 1 ≤ n := by
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hh : 0 ≤ (C : ℝ) * Real.log n := mul_nonneg (by positivity) hL
  have hn : (2 : ℝ) * C + 1 ≤ n := by nlinarith
  exact_mod_cast hn

/-- A conservative explicit budget beats the quadratic Legendre threshold. -/
theorem block_power_gt_quadratic {n C H : ℕ} (hn : 0 < n) (hC : 0 < C)
    (hH : (H : ℝ) ≤ Real.log n)
    (hcost : 64 * (C : ℝ) * (1 + Real.log n) ≤ n) :
    4 * (2 : ℝ) ^ H * (n : ℝ) ^ 2 < (3 : ℝ) ^ ((n - 1) / (8 * C)) := by
  let L := Real.log n
  let ell := (n - 1) / (8 * C)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hn)
  have hell := short_block_length_lower hn hC
  have hbudget : 8 * (1 + L) ≤ (n : ℝ) / (8 * C) := by
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [L]
    nlinarith [hcost]
  have hell' : 8 * (1 + L) - 1 ≤ (ell : ℝ) := by
    change (n : ℝ) / (8 * C) - 1 ≤ (ell : ℝ) at hell
    linarith
  have hellpos : (0 : ℝ) ≤ ell := by positivity
  have hl3 : (1 / 2 : ℝ) ≤ Real.log 3 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at hh
    linarith
  have hl2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hl4 : Real.log 4 ≤ 2 := by
    have hh : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hheight : (H : ℝ) * Real.log 2 ≤ L := by
    have hh := mul_le_mul_of_nonneg_left hl2 (by positivity : (0 : ℝ) ≤ H)
    linarith
  have hlog : Real.log (4 * (2 : ℝ) ^ H * (n : ℝ) ^ 2) <
      Real.log ((3 : ℝ) ^ ell) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have hm := mul_le_mul_of_nonneg_left hl3 hellpos
    change Real.log 4 + (H : ℝ) * Real.log 2 + 2 * L < (ell : ℝ) * Real.log 3
    nlinarith
  exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog

/-- A finite actual-gap estimate already suffices; no lower bound for a linear
form in logarithms is assumed. -/
theorem gap_lt_legendre_of_block_bound {n C H : ℕ} (hn : 0 < n) (hC : 0 < C)
    (hH : (H : ℝ) ≤ Real.log n)
    (hcost : 64 * (C : ℝ) * (1 + Real.log n) ≤ n) {g : ℝ}
    (hbound : (3 : ℝ) ^ ((n - 1) / (8 * C)) * g ≤ (2 : ℝ) ^ (H + 1)) :
    g < 1 / (2 * (n : ℝ) ^ 2) := by
  have hpow := block_power_gt_quadratic hn hC hH hcost
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : g ≤ (2 : ℝ) ^ (H + 1) / (3 : ℝ) ^ ((n - 1) / (8 * C)) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hbound)
  refine lt_of_le_of_lt hg ?_
  apply (div_lt_div_iff₀ (by positivity) (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2)).mpr
  rw [pow_succ]
  nlinarith

/-- The relevant arithmetic survivor class, with its direction made explicit. -/
def UpperConvergentShape (s n : ℕ) : Prop :=
  Real.log 3 / Real.log 2 < (s : ℝ) / n ∧
    ∃ j, (GenContFract.of (Real.log 3 / Real.log 2)).convs j =
      (((s : ℚ) / (n : ℚ) : ℚ) : ℝ)

theorem upper_convergent_of_mean_gap {n s : ℕ} (hn : 0 < n)
    (hcop : Nat.Coprime s n)
    (hpos : 0 < (s : ℝ) / n - Real.log 3 / Real.log 2)
    (hsmall : (s : ℝ) / n - Real.log 3 / Real.log 2 < 1 / (2 * (n : ℝ) ^ 2)) :
    UpperConvergentShape s n := by
  let q : ℚ := (s : ℚ) / n
  have hden : q.den = n := by
    have hc : 0 < (n : ℤ) := by exact_mod_cast hn
    have hd := Rat.den_div_eq_of_coprime (a := (s : ℤ)) (b := (n : ℤ)) hc
      (by simpa only [Int.natAbs_natCast] using hcop)
    exact Int.natCast_inj.mp (by simpa only [q, Int.cast_natCast] using hd)
  have hq : (q : ℝ) = (s : ℝ) / n := by
    simp only [q, Rat.cast_div, Rat.cast_natCast]
  have habs : |Real.log 3 / Real.log 2 - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    rw [hden, hq, abs_of_neg (by linarith)]
    linarith
  exact ⟨by linarith, Real.exists_convs_eq_rat habs⟩

/-- Actual integral cycles in the sparse periodic profile budget have a
Legendre-small excess of exponent mean over log base two of three. -/
theorem integral_profile_mean_gap
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (hint : (cycleRoot (a :: v)).den = 1)
    (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiodic : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hheight : (H : ℝ) ≤ Real.log (v.length + 1 : ℕ))
    (hcost : 64 * (defectCost q d e : ℝ) * (1 + Real.log (v.length + 1 : ℕ)) ≤ v.length + 1) :
    0 < ((a :: v).sum : ℝ) / (v.length + 1 : ℕ) - Real.log 3 / Real.log 2 ∧
      ((a :: v).sum : ℝ) / (v.length + 1 : ℕ) - Real.log 3 / Real.log 2 <
        1 / (2 * (v.length + 1 : ℕ) ^ (2 : ℕ)) := by
  let n := v.length + 1
  let C := defectCost q d e
  let ω : ℝ := (2 : ℝ) ^ ((n : ℝ)⁻¹)
  have hn : 0 < n := by dsimp [n]; omega
  have hdC : d ≤ C := by dsimp [C, defectCost]; nlinarith
  have hC : 0 < C := lt_of_lt_of_le hdpos hdC
  have hsize : 2 * C + 1 ≤ n := size_of_budget hn hC (by exact_mod_cast hcost)
  have hf := denominator_bound_from_actual_gap a v hcop hpos hp hden H hH
    hdpos hd base lo hi hsupport hperiodic hedits hsize
  have hbound : (3 : ℝ) ^ ((n - 1) / (8 * C)) * (ω ^ (a :: v).sum - 3) ≤
      (2 : ℝ) ^ (H + 1) := by
    simpa only [hint, Nat.cast_one, mul_one] using hf
  have hgsmall := gap_lt_legendre_of_block_bound hn hC hheight
    (by exact_mod_cast hcost) hbound
  have hw : 1 < ω := Real.one_lt_rpow (by norm_num) (by positivity)
  have hω : ω ^ n = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hg := cycle_dyadic_gap_pos (a :: v) rfl hden hw hω
  obtain ⟨hmpos, hmlt⟩ := RankGap.mean_gap_of_dyadic_gap hn hw hω hg
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh
  have hscale : 1 ≤ 3 * Real.log 2 := by linarith
  have hrescale := div_le_self hg.le hscale
  exact ⟨hmpos, lt_trans (lt_of_lt_of_le hmlt hrescale) hgsmall⟩

/-- Positive primitive integral words in this growing profile family must have
upper-convergent shape, unconditionally. -/
theorem integral_profile_upper_convergent
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (hint : (cycleRoot (a :: v)).den = 1)
    (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiodic : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hheight : (H : ℝ) ≤ Real.log (v.length + 1 : ℕ))
    (hcost : 64 * (defectCost q d e : ℝ) * (1 + Real.log (v.length + 1 : ℕ)) ≤ v.length + 1) :
    UpperConvergentShape (a :: v).sum (v.length + 1) := by
  obtain ⟨hmpos, hmsmall⟩ := integral_profile_mean_gap a v hcop hpos hp hden hint
    H hH hdpos hd base lo hi hsupport hperiodic hedits hheight hcost
  exact upper_convergent_of_mean_gap (by omega) hcop hmpos hmsmall

/-- The actual rank-profile family excludes every nonconvergent coprime shape. -/
theorem nonconvergent_profile_nonintegral
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v))
    (hshape : ¬ UpperConvergentShape (a :: v).sum (v.length + 1))
    (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiodic : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hheight : (H : ℝ) ≤ Real.log (v.length + 1 : ℕ))
    (hcost : 64 * (defectCost q d e : ℝ) * (1 + Real.log (v.length + 1 : ℕ)) ≤ v.length + 1) :
    (cycleRoot (a :: v)).den ≠ 1 := by
  intro hint
  exact hshape (integral_profile_upper_convergent a v hcop hpos hp hden hint
    H hH hdpos hd base lo hi hsupport hperiodic hedits hheight hcost)

/-- At nonconvergent shapes, every actual integral cycle has either tall ranks
or a quantitative lower bound on its periodic-window and edit cost. -/
theorem nonconvergent_integral_height_or_cost
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (hint : (cycleRoot (a :: v)).den = 1)
    (hshape : ¬ UpperConvergentShape (a :: v).sum (v.length + 1))
    (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiodic : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e) :
    Real.log (v.length + 1 : ℕ) < H ∨
      ((v.length + 1 : ℕ) : ℝ) <
        64 * (defectCost q d e : ℝ) * (1 + Real.log (v.length + 1 : ℕ)) := by
  by_contra! hh
  exact hshape (integral_profile_upper_convergent a v hcop hpos hp hden hint
    H hH hdpos hd base lo hi hsupport hperiodic hedits hh.1 (by simpa using hh.2))

/-- A consumer for genuine closed integer paths: denominator positivity and
integrality are derived from the original AffineWord, not supplied. -/
theorem affineWord_profile_upper_convergent
    {x : ℕ} (a : ℕ) (v : List ℕ) (hword : AffineWord (a :: v) x x)
    (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiodic : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hheight : (H : ℝ) ≤ Real.log (v.length + 1 : ℕ))
    (hcost : 64 * (defectCost q d e : ℝ) * (1 + Real.log (v.length + 1 : ℕ)) ≤ v.length + 1) :
    UpperConvergentShape (a :: v).sum (v.length + 1) := by
  have hden := cycleDenominator_pos_of_affineWord (List.cons_ne_nil a v) hword
  have hroot := cycleRoot_of_affineWord (List.cons_ne_nil a v) hword
  have hint : (cycleRoot (a :: v)).den = 1 := by simp [hroot]
  exact integral_profile_upper_convergent a v hcop hpos hp hden hint
    H hH hdpos hd base lo hi hsupport hperiodic hedits hheight hcost

#print axioms size_of_budget
#print axioms block_power_gt_quadratic
#print axioms gap_lt_legendre_of_block_bound
#print axioms upper_convergent_of_mean_gap
#print axioms integral_profile_mean_gap
#print axioms integral_profile_upper_convergent
#print axioms nonconvergent_profile_nonintegral
#print axioms nonconvergent_integral_height_or_cost
#print axioms affineWord_profile_upper_convergent

end CollatzConjecture.ProfileConvergentRigidity
