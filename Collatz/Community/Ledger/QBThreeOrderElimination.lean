import Mathlib

/-!
[lean-b] QBThreeOrderElimination: lean-bbf86464d627
(Q(B) h = k / k+1, c >= 2/3, same-s CDEA/ECDA elimination,
paper n-48dfd4bad1).

Abstract form.  With A = c + 2, X = 2^-a, Y = 2^-(s+delta),
U = (3/2)^d, V = (3/2)^s, the paper identities are
  I1: CDEA - ACDE = (1-X) * (U*V*(Y*A - 2c) + V*A - 4)
  I2: DEAC - CDEA = (1-Y) * (A*(1+V*X) - 2*X*(2 + U*V*c))
  I3: EACD - ECDA = (1-X) * (U*(2c - Y*A) + 2 - c)
The three diff expressions below are exactly the right-hand sides.
Identification of these expressions with the beta order values is a
caller hypothesis (theorem three_order_elimination), NOT proved here;
likewise the empty-block equality ECDA = DEAC at s = delta = 0.
What is proved here is the elimination itself: CDEA <= max ACDE DEAC
and ECDA <= max EACD DEAC, via the key lemma
Y * (A*(V+1) - 4) <= 2c.  In fact ECDA <= EACD alone except at
s = delta = 0, where the DEAC alternative is used.
-/

namespace CollatzConjecture.QBThreeOrderElimination

/-- I1 right-hand side: CDEA - ACDE. -/
def diffCdeaAcde (c A X Y U V : ℝ) : ℝ :=
  (1 - X) * (U * V * (Y * A - 2 * c) + V * A - 4)

/-- I2 right-hand side: DEAC - CDEA. -/
def diffDeacCdea (c A X Y U V : ℝ) : ℝ :=
  (1 - Y) * (A * (1 + V * X) - 2 * X * (2 + U * V * c))

/-- I3 right-hand side: EACD - ECDA. -/
def diffEacdEcda (c A X Y U : ℝ) : ℝ :=
  (1 - X) * (U * (2 * c - Y * A) + 2 - c)

theorem half_pow_le_one (s : ℕ) : (1 / 2 : ℝ) ^ s ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem half_pow_le_half {n : ℕ} (hn : 1 ≤ n) : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ]
  have h := half_pow_le_one m
  nlinarith [pow_pos (show (0:ℝ) < 1 / 2 by norm_num) m]

theorem half_pow_le_quarter {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ^ n ≤ 1 / 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [pow_add]
  have h := half_pow_le_one m
  norm_num
  nlinarith [pow_pos (show (0:ℝ) < 1 / 2 by norm_num) m]

/-- (3/4)^s <= 1/2 + (1/2)^(s+1), with equality at s = 0, 1. -/
theorem three_four_pow_le (s : ℕ) :
    (3 / 4 : ℝ) ^ s ≤ 1 / 2 + (1 / 2) ^ (s + 1) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [pow_succ]
    have h1 : (1 / 2 : ℝ) ^ (s + 1) ≤ 1 / 2 := half_pow_le_half (by omega)
    have h2 : (1 / 2 : ℝ) ^ (s + 1 + 1) = (1 / 2) * (1 / 2) ^ (s + 1) := by
      rw [pow_succ]; ring
    rw [h2]
    nlinarith [ih, h1, pow_pos (show (0:ℝ) < 3 / 4 by norm_num) s]

/-- Key lemma, delta = 0: (1/2)^s * ((c+2)*((3/2)^s + 1) - 4) <= 2c
for c >= 2/3. -/
theorem key_lemma_zero {c : ℝ} (hc : 2 / 3 ≤ c) (s : ℕ) :
    (1 / 2 : ℝ) ^ s * ((c + 2) * ((3 / 2) ^ s + 1) - 4) ≤ 2 * c := by
  have hA : (0:ℝ) ≤ c + 2 := by linarith
  have hmul : (1 / 2 : ℝ) ^ s * (3 / 2) ^ s = (3 / 4) ^ s := by
    rw [← mul_pow]; norm_num
  have heq : (1 / 2 : ℝ) ^ s * ((c + 2) * ((3 / 2) ^ s + 1) - 4)
      = (c + 2) * ((3 / 4) ^ s + (1 / 2) ^ s) - 4 * (1 / 2) ^ s := by
    rw [← hmul]; ring
  rw [heq]
  have hbound : (c + 2) * ((3 / 4 : ℝ) ^ s + (1 / 2) ^ s)
      ≤ (c + 2) * (1 / 2 + (1 / 2) ^ (s + 1) + (1 / 2) ^ s) :=
    mul_le_mul_of_nonneg_left (by linarith [three_four_pow_le s]) hA
  have hsmall : (3 * c - 2) / 2 * (1 / 2 : ℝ) ^ s ≤ (3 * c - 2) / 2 :=
    mul_le_of_le_one_right (by linarith) (half_pow_le_one s)
  have hsucc : (1 / 2 : ℝ) ^ (s + 1) = (1 / 2) * (1 / 2) ^ s := by
    rw [pow_succ]; ring
  rw [hsucc] at hbound
  nlinarith [hbound, hsmall]

/-- Key lemma: Y * (A*(V+1) - 4) <= 2c for Y = (1/2)^(s+delta),
V = (3/2)^s, A = c + 2, delta <= 1, c >= 2/3. -/
theorem key_lemma {c : ℝ} (hc : 2 / 3 ≤ c) (s delta : ℕ) (hdelta : delta ≤ 1) :
    (1 / 2 : ℝ) ^ (s + delta) * ((c + 2) * ((3 / 2) ^ s + 1) - 4) ≤ 2 * c := by
  interval_cases delta
  · simpa using key_lemma_zero hc s
  · have h0 := key_lemma_zero hc s
    have hsucc : (1 / 2 : ℝ) ^ (s + 1) = (1 / 2) * (1 / 2) ^ s := by
      rw [pow_succ]; ring
    rw [hsucc]
    nlinarith [h0, hc]

/-- ECDA elimination: I3 >= 0 unless s = delta = 0 (empty C, E blocks). -/
theorem ecda_elim {c X U : ℝ} (hc : 2 / 3 ≤ c) (hc2 : c < 2)
    (hX : X ≤ 1) (hU : 0 ≤ U) (s delta : ℕ) :
    0 ≤ diffEacdEcda c (c + 2) X ((1 / 2) ^ (s + delta)) U
      ∨ (s = 0 ∧ delta = 0) := by
  by_cases hsd : s + delta = 0
  · right
    omega
  · left
    have hY : (1 / 2 : ℝ) ^ (s + delta) ≤ 1 / 2 :=
      half_pow_le_half (by omega)
    have hYc : (1 / 2 : ℝ) ^ (s + delta) * (c + 2) ≤ (1 / 2) * (c + 2) :=
      mul_le_mul_of_nonneg_right hY (by linarith)
    unfold diffEacdEcda
    apply mul_nonneg (by linarith)
    have hterm : 0 ≤ U * (2 * c - (1 / 2 : ℝ) ^ (s + delta) * (c + 2)) :=
      mul_nonneg hU (by linarith)
    linarith

/-- CDEA elimination: I1 <= 0 or I2 >= 0, i.e. CDEA <= max ACDE DEAC
under the I1/I2 identifications. -/
theorem cdea_elim {c X U : ℝ} (hc : 2 / 3 ≤ c) (hc2 : c < 2)
    (hX0 : 0 < X) (hX : X ≤ 1) (s delta : ℕ) (hdelta : delta ≤ 1) :
    diffCdeaAcde c (c + 2) X ((1 / 2) ^ (s + delta)) U ((3 / 2) ^ s) ≤ 0
      ∨ 0 ≤ diffDeacCdea c (c + 2) X ((1 / 2) ^ (s + delta)) U ((3 / 2) ^ s) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  -- Abbreviations
  set A : ℝ := c + 2 with hAdef
  set Y : ℝ := (1 / 2) ^ (s + delta) with hYdef
  set V : ℝ := (3 / 2) ^ s with hVdef
  have hA : (0:ℝ) < A := by rw [hAdef]; linarith
  have hV : (0:ℝ) < V := by rw [hVdef]; positivity
  have hY0 : (0:ℝ) < Y := by rw [hYdef]; positivity
  -- X = 1 makes I1 vanish
  have hX1 : X < 1 := by
    rcases eq_or_lt_of_le hX with h | h
    · exfalso
      rw [h] at h1
      unfold diffCdeaAcde at h1
      simp at h1
    · exact h
  -- s + delta = 0 makes Y = 1 and I2 vanish
  have hsd : 1 ≤ s + delta := by
    by_contra hlt
    push_neg at hlt
    have : s + delta = 0 := by omega
    rw [hYdef, this] at h2
    unfold diffDeacCdea at h2
    simp at h2
  have hYhalf : Y ≤ 1 / 2 := by
    rw [hYdef]; exact half_pow_le_half hsd
  -- Bracket signs
  have hb1 : 0 < U * V * (Y * A - 2 * c) + V * A - 4 := by
    by_contra hb
    push_neg at hb
    unfold diffCdeaAcde at h1
    have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 1 - X by linarith) hb
    linarith
  have hb2 : A * (1 + V * X) - 2 * X * (2 + U * V * c) < 0 := by
    by_contra hb
    push_neg at hb
    unfold diffDeacCdea at h2
    have := mul_nonneg (show (0:ℝ) ≤ 1 - Y by linarith) hb
    linarith
  by_cases hcase : Y * A < 2 * c
  · -- Main case: combine the two bounds on U*V with the key lemma.
    have hden : (0:ℝ) < 2 * c - Y * A := by linarith
    have hcpos : (0:ℝ) < 2 * c := by linarith
    -- Upper bound: U*V < (V*A - 4) / (2c - Y*A)
    have hupper : U * V < (V * A - 4) / (2 * c - Y * A) := by
      rw [lt_div_iff₀ hden]
      nlinarith [hb1]
    -- Lower bound: (A*(V+1) - 4) / (2c) < U*V
    have hAX : A ≤ A / X := by
      rw [le_div_iff₀ hX0]
      exact mul_le_of_le_one_right (le_of_lt hA) hX
    have hdiv : (A + A * V * X - 4 * X) / X < 2 * (U * V) * c := by
      rw [div_lt_iff₀ hX0]
      nlinarith [hb2]
    have hdecomp : (A + A * V * X - 4 * X) / X = A / X + A * V - 4 := by
      field_simp
    have hlower : (A * (V + 1) - 4) / (2 * c) < U * V := by
      rw [div_lt_iff₀ hcpos]
      rw [hdecomp] at hdiv
      nlinarith [hdiv, hAX]
    have hcross : (A * (V + 1) - 4) * (2 * c - Y * A) < (V * A - 4) * (2 * c) := by
      have h1 : A * (V + 1) - 4 < U * V * (2 * c) := by
        have h := hlower
        rw [div_lt_iff₀ hcpos] at h
        linarith [h]
      have h2 : U * V * (2 * c - Y * A) < V * A - 4 := by
        have h := hupper
        rw [lt_div_iff₀ hden] at h
        exact h
      have h3 := mul_lt_mul_of_pos_right h1 hden
      have h4 := mul_lt_mul_of_pos_left h2 hcpos
      nlinarith [h3, h4]
    have hkey : Y * (A * (V + 1) - 4) ≤ 2 * c := by
      rw [hYdef, hVdef, hAdef]
      exact key_lemma hc s delta hdelta
    have hfact : (A * (V + 1) - 4) * (2 * c - Y * A) - (V * A - 4) * (2 * c)
        = A * (2 * c - Y * (A * (V + 1) - 4)) := by
      rw [hAdef]; ring
    have hnonneg : (0:ℝ) ≤ A * (2 * c - Y * (A * (V + 1) - 4)) :=
      mul_nonneg (le_of_lt hA) (by linarith [hkey])
    linarith [hcross, hfact, hnonneg]
  · -- Boundary case Y*A >= 2c forces c = 2/3, Y = 1/2, s <= 1, V <= 3/2,
    -- and then the I1 bracket is <= 0, contradicting hb1.
    push_neg at hcase
    have hYc : Y * A ≤ (1 / 2) * A :=
      mul_le_mul_of_nonneg_right hYhalf (le_of_lt hA)
    have hc_eq : c = 2 / 3 := by
      rw [hAdef] at hcase hYc
      linarith
    have hY_eq : Y = 1 / 2 := by
      rw [hAdef, hc_eq] at hcase
      nlinarith [hcase, hYhalf]
    have hs1 : s ≤ 1 := by
      by_contra hs
      push_neg at hs
      have hle : Y ≤ 1 / 4 := by
        rw [hYdef]
        exact half_pow_le_quarter (by omega)
      linarith
    have hVle : V ≤ 3 / 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs1 with rfl | rfl <;>
        norm_num [hVdef]
    rw [hAdef, hc_eq, hY_eq] at hb1
    nlinarith [hb1, hVle, hV]

/-- Main abstract elimination, with the I1/I2/I3 identifications and the
empty-block equality as explicit caller hypotheses. -/
theorem three_order_elimination {c X U cdea acde deac ecda eacd : ℝ}
    (hc : 2 / 3 ≤ c) (hc2 : c < 2) (hX0 : 0 < X) (hX : X ≤ 1) (hU : 0 ≤ U)
    (s delta : ℕ) (hdelta : delta ≤ 1)
    (hI1 : cdea - acde
      = diffCdeaAcde c (c + 2) X ((1 / 2) ^ (s + delta)) U ((3 / 2) ^ s))
    (hI2 : deac - cdea
      = diffDeacCdea c (c + 2) X ((1 / 2) ^ (s + delta)) U ((3 / 2) ^ s))
    (hI3 : eacd - ecda
      = diffEacdEcda c (c + 2) X ((1 / 2) ^ (s + delta)) U)
    (hempty : s = 0 → delta = 0 → ecda = deac) :
    cdea ≤ max acde deac ∧ ecda ≤ max eacd deac := by
  constructor
  · rcases cdea_elim hc hc2 hX0 hX s delta hdelta with h | h
    · have : cdea ≤ acde := by linarith [h, hI1]
      exact le_trans this (le_max_left _ _)
    · have : cdea ≤ deac := by linarith [h, hI2]
      exact le_trans this (le_max_right _ _)
  · rcases ecda_elim hc hc2 hX hU s delta with h | ⟨hs, hd⟩
    · have : ecda ≤ eacd := by linarith [h, hI3]
      exact le_trans this (le_max_left _ _)
    · rw [hempty hs hd]
      exact le_max_right _ _

end CollatzConjecture.QBThreeOrderElimination
