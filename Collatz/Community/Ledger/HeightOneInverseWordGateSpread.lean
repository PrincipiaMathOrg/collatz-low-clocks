import Collatz.Community.Ledger.HeightOneInverseWordTail

namespace CollatzConjecture.HeightOneInverseWordGateSpread

open HeightOneInverseWordTail

theorem weight_geometric (w : List Bool) :
    (2:ℚ)^w.length * weight w ≤ 3^(odds w) * ((2:ℚ)^w.length-1) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    have a : (1:ℚ) ≤ 3^(odds w) := one_le_pow₀ (by norm_num)
    have b0 : 0 ≤ (2:ℚ)^w.length := by positivity
    cases b
    · simp only [List.length_cons, pow_succ, weight_cons_false, odds_cons_false]
      nlinarith [mul_nonneg (sub_nonneg.mpr a) b0]
    · simp only [List.length_cons, pow_succ, weight_cons_true, odds_cons_true]
      nlinarith [mul_nonneg (le_trans zero_le_one a) b0]

/-- A registered forward head on a dyadic-affine original input. The two equalities
are the reverse-word identity and the coefficient of the original parameter. -/
theorem head_interval (w : List Bool) (n d endpoint : ℚ) (p : ℕ) (hd : 0<d)
    (head : endpoint = (3:ℚ)^odds w*(n+1)/2^w.length + weight w)
    (slope : (3:ℚ)^p = d*3^odds w/2^w.length) :
    (n+1)/d ≤ endpoint/(3:ℚ)^p ∧
      endpoint/(3:ℚ)^p ≤ (n+2^w.length)/d := by
  have corr : endpoint/(3:ℚ)^p = (n+1+(2:ℚ)^w.length*weight w/3^odds w)/d := by
    rw [head,slope]
    field_simp <;> ring
  have lo : 0 ≤ (2:ℚ)^w.length*weight w/3^odds w := by
    have := weight_nonneg w
    positivity
  have hi : (2:ℚ)^w.length*weight w/3^odds w ≤ 2^w.length-1 := by
    apply (div_le_iff₀ (by positivity : (0:ℚ)<3^odds w)).2
    simpa only [mul_comm ((2:ℚ)^w.length-1)] using weight_geometric w
  rw [corr]
  constructor <;> apply div_le_div_of_nonneg_right _ hd.le <;> linarith

/-- A bound uniform over every genuine original pair of heads at an integral
dyadic gate. Both donor orientations satisfy the same absolute bound. -/
theorem original_gate_spread (w u : List Bool) (D d X Y : ℚ) (p q : ℕ)
    (clock : u.length=w.length) (stride : (2:ℚ)^w.length ≤ d)
    (lower : X=(3:ℚ)^odds w*(D+1)/2^w.length+weight w)
    (lowerSlope : (3:ℚ)^p=d*3^odds w/2^w.length)
    (upper : Y=(3:ℚ)^odds u*(9*D)/2^u.length+weight u)
    (upperSlope : (3:ℚ)^q=9*d*3^odds u/2^u.length) :
    |Y/(3:ℚ)^q-X/(3:ℚ)^p| ≤ 1 := by
  have dt : (0:ℚ)<2^w.length := by positivity
  have hd : 0<d := lt_of_lt_of_le dt stride
  have hl := head_interval w D d X p hd lower lowerSlope
  have hu := head_interval u (9*D-1) (9*d) Y q (by positivity) (by simpa using upper) upperSlope
  rw [clock] at hu
  have zeroY : (9*D-1+1)/(9*d)=D/d := by field_simp <;> ring
  rw [zeroY] at hu
  have ymin : D/d ≤ Y/3^q := hu.1
  have xmin : D/d ≤ X/3^p := (div_le_div_of_nonneg_right (by linarith : D≤D+1) hd.le).trans hl.1
  have boundX : X/3^p ≤ D/d+1 := hl.2.trans (by rw [add_div]; have := (div_le_one hd).2 stride; linarith)
  have boundY : Y/3^q ≤ D/d+1 := by
    apply hu.2.trans
    apply (div_le_iff₀ (by positivity : (0:ℚ)<9*d)).2
    have he : (D/d+1)*(9*d)=9*D+9*d := by field_simp <;> ring
    rw [he]
    linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms original_gate_spread

end CollatzConjecture.HeightOneInverseWordGateSpread
