import Collatz.Community.Ledger.HeightOneInverseWordGateSpread
import Collatz.Community.Ledger.HeightOneInverseWordGap
import Mathlib.Tactic.LinearCombination

namespace CollatzConjecture.HeightOneInverseWordPairedSpread
open HeightOneInverseWordTail

/-- Adding the omitted geometric tail gives a sharp bound for a word with its actual
number of odd letters. -/
theorem weight_with_tail (w : List Bool) :
    weight w + (3 : ℚ)^odds w / 2^w.length ≤ (3/2 : ℚ)^odds w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    have two : (2 : ℚ)^w.length ≠ 0 := by positivity
    cases b
    · have one : (1:ℚ) ≤ (3/2:ℚ)^odds w := one_le_pow₀ (by norm_num)
      simp only [weight_cons_false,odds_cons_false,List.length_cons,pow_succ]
      have e : (3:ℚ)^odds w/(2^w.length*2)=((3:ℚ)^odds w/2^w.length)/2 := by field_simp
      rw [e]
      linarith
    · simp only [weight_cons_true,odds_cons_true,List.length_cons,pow_succ]
      have e : (3:ℚ)^odds w*3/(2^w.length*2) = 3/2*(3^odds w/2^w.length) := by field_simp
      rw [e]
      linarith

private theorem odds_lower (w : List Bool) (d : ℚ) (a : ℕ) (stride : (2:ℚ)^w.length ≤ d)
    (slope : (3:ℚ)^a=d*3^odds w/2^w.length) : odds w ≤ a := by
  have pow : (3:ℚ)^odds w ≤ 3^a := by
    rw [slope];apply (le_div_iff₀ (by positivity)).2
    simpa [mul_comm] using mul_le_mul_of_nonneg_right stride (show (0:ℚ)≤3^odds w by positivity)
  by_contra! larger
  exact (not_lt_of_ge pow) (pow_lt_pow_right₀ (by norm_num) larger)

private theorem one_rail (w : List Bool) (n d A : ℚ) (a : ℕ) (stride : (2:ℚ)^w.length ≤ d)
    (head : A=3^odds w*(n+1)/2^w.length + weight w)
    (slope : (3:ℚ)^a=d*3^odds w/2^w.length) :
    n/d ≤ A/3^a ∧ A/3^a ≤ n/d+1/2^a := by
  have hd : 0<d := lt_of_lt_of_le (by positivity) stride
  have b : 0 < (3:ℚ)^a := by positivity
  have sig : 3^odds w/2^w.length=3^a/d := by rw [slope]; field_simp
  have eq : A/3^a = n/d + (weight w + 3^odds w/2^w.length)/3^a := by
    apply (div_eq_iff (ne_of_gt b)).2
    rw [head,show (3:ℚ)^odds w*(n+1)/2^w.length=(n+1)*(3^odds w/2^w.length) by ring,sig]
    field_simp <;> ring
  rw [eq]
  have v := weight_with_tail w
  have non := weight_nonneg w
  have bounds : (3/2:ℚ)^odds w ≤ (3/2:ℚ)^a :=
    pow_le_pow_right₀ (by norm_num) (odds_lower w d a stride slope)
  have id : (3/2:ℚ)^a / 3^a=1/2^a := by rw [div_pow];field_simp
  constructor
  · have e : (0:ℚ) ≤ (weight w + 3^odds w/2^w.length)/3^a := by positivity
    linarith
  · apply add_le_add_right
    rw [←id]
    exact div_le_div_of_nonneg_right (v.trans bounds) b.le

/-- Both original shifted rails lie in a common interval of width 2⁻ᵏ whenever
both physical gate exponents are at least k. -/
theorem paired_spread (w u : List Bool) (D d A B : ℚ) (a b k : ℕ)
    (clock : u.length=w.length) (stride : (2:ℚ)^w.length ≤ d)
    (lowHead : A=3^odds w*(D+1)/2^w.length + weight w)
    (lowSlope : (3:ℚ)^a=d*3^odds w/2^w.length)
    (upHead : B=3^odds u*(9*D)/2^u.length + weight u)
    (upSlope : (3:ℚ)^b=9*d*3^odds u/2^u.length)
    (al : k≤a) (bl : k≤b) : |A/3^a-B/3^b| ≤ 1/2^k := by
  have hd : 0<d := lt_of_lt_of_le (by positivity) stride
  have low := one_rail w D d A a stride lowHead lowSlope
  have non := weight_nonneg u
  have sig : 3^odds u/2^u.length=3^b/(9*d) := by rw [upSlope]; field_simp
  have eq : B/3^b=D/d+weight u/3^b := by
    apply (div_eq_iff (by positivity)).2
    rw [upHead,show (3:ℚ)^odds u*(9*D)/2^u.length=(9*D)*(3^odds u/2^u.length) by ring,sig]
    field_simp <;> ring
  have ustr : (2:ℚ)^u.length ≤ 9*d := by rw [clock]; linarith
  have oddsB := odds_lower u (9*d) b ustr upSlope
  have hi : weight u ≤ (3/2:ℚ)^b := (weight_le u).trans (pow_le_pow_right₀ (by norm_num) oddsB)
  have id : (3/2:ℚ)^b / 3^b=1/2^b := by rw [div_pow];field_simp
  have cost : weight u/3^b ≤ 1/2^b := by rw [←id];exact div_le_div_of_nonneg_right hi (by positivity)
  have na : 1/(2:ℚ)^a ≤ 1/2^k := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) al)
  have nb : 1/(2:ℚ)^b ≤ 1/2^k := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) bl)
  have nn : 0 ≤ weight u/(3:ℚ)^b := by positivity
  rw [eq]
  exact abs_le.mpr ⟨by linarith [low.1],by linarith [low.2]⟩

/-- At trit depth ten, a registered head exponent floor of eleven excludes every
relative inverse clock of at least 35 through the actual paired gap. -/
theorem excludes_at_35 (c h : ℕ) (A B : ℚ) (a b : ℕ) (credit : c≤10) (late : 35≤h)
    (spread : |A/3^a-B/3^b| ≤ (1:ℚ)/2^11) :
    (3:ℚ)^(25+c)*|A/3^a-B/3^b| < 2^h*HeightOneInverseWordGap.gap := by
  have pc : (3:ℚ)^(25+c) ≤ 3^35 := pow_le_pow_right₀ (by norm_num) (by omega)
  have ph : (2:ℚ)^35 ≤ 2^h := pow_le_pow_right₀ (by norm_num) late
  have sharp : (3:ℚ)^35*(1/2^11) < 2^35*HeightOneInverseWordGap.gap := by norm_num [HeightOneInverseWordGap.gap]
  exact lt_of_le_of_lt (mul_le_mul pc spread (abs_nonneg _) (by positivity))
    (lt_of_lt_of_le sharp (mul_le_mul_of_nonneg_right ph (by norm_num [HeightOneInverseWordGap.gap])))

#print axioms weight_with_tail
#print axioms paired_spread
#print axioms excludes_at_35
end CollatzConjecture.HeightOneInverseWordPairedSpread
