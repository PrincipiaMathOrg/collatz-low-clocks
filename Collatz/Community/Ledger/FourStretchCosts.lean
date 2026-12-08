import Collatz.Community.Ledger.FourStretchPhysical

/-! Binary logarithms of the three terms in a four-stretch cut. -/
namespace CollatzConjecture.FourStretchCosts
open ThreeStretchWords FourStretchPhysical

noncomputable def bits (n : ℕ) : ℝ := Real.logb 2 n
private theorem bits_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    bits (x*y) = bits x + bits y := by
  simp only [bits, Nat.cast_mul]
  exact Real.logb_mul (by exact_mod_cast hx.ne') (by exact_mod_cast hy.ne')

private theorem bits_pow (x m : ℕ) : bits (x^m) = m*bits x := by
  simp [bits, Real.logb_pow]

private theorem bits_mono {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : bits x ≤ bits y :=
  Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hx) (by exact_mod_cast h)

private theorem bits_nonneg (n : ℕ) (h : 0 < n) : 0 ≤ bits n :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))

private theorem p_pos (u : List ℕ) : 0 < P u := by unfold P; positivity
private theorem q_pos (u : List ℕ) : 0 < Q u := by unfold Q; positivity
private theorem m_pos (u : List ℕ) : 0 < M u := lt_of_lt_of_le (p_pos u) (le_max_left _ _)
private theorem l_pos (u : List ℕ) : 0 < L u := lt_of_lt_of_le (p_pos u) (P_le_L u)

private theorem bits_P (u : List ℕ) : bits (P u) = u.length * Real.logb 2 3 := by
  simp [P, bits, Real.logb_pow]
private theorem bits_Q (u : List ℕ) : bits (Q u) = u.sum := by
  simp [Q, bits, Real.logb_pow]

theorem bits_L_le (u : List ℕ) (hu : u.length ≤ u.sum) :
    bits (L u) ≤ u.sum + (3 / 8 : ℝ) * (u.length * Real.logb 2 3) := by
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (x:=(3:ℝ)^5) (y:=(2:ℝ)^8)
    (by positivity) (by norm_num)
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),
    Nat.cast_ofNat, mul_one] at h
  rw [L, bits_mul (by positivity) (p_pos u), bits_pow, bits_P]
  simp only [bits, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),
    mul_one, Nat.cast_sub hu]
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg u.length)]

noncomputable def p (u : List ℕ) (m : ℕ) : ℝ := m*(u.length * Real.logb 2 3)
noncomputable def q (u : List ℕ) (m : ℕ) : ℝ := m*(u.sum : ℝ)
noncomputable def w (u : List ℕ) (m : ℕ) : ℝ := max (p u m) (q u m)
noncomputable def s (u : List ℕ) (m : ℕ) : ℝ := q u m + (3/8:ℝ)*p u m

private theorem bits_M_weight (u : List ℕ) (m : ℕ) : m*bits (M u) = w u m := by
  unfold w p q
  rw [← bits_P, ← bits_Q]
  rcases le_total (P u) (Q u) with h|h
  · have h' := mul_le_mul_of_nonneg_left (bits_mono (p_pos u) h) (Nat.cast_nonneg m)
    rw [M, max_eq_right h, max_eq_right h']
  · have h' := mul_le_mul_of_nonneg_left (bits_mono (q_pos u) h) (Nat.cast_nonneg m)
    rw [M, max_eq_left h, max_eq_left h']

private theorem bits_L_weight (u : List ℕ) (m : ℕ) (hu : u.length ≤ u.sum) :
    m*bits (L u) ≤ s u m := by
  unfold s p q
  linarith only [mul_le_mul_of_nonneg_left (bits_L_le u hu) (Nat.cast_nonneg m)]

noncomputable def central (i j : List ℕ) (a b : ℕ) : ℝ :=
  w j b + (s i a + s j b - w j b)/3

theorem core_bits (i j : List ℕ) (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hi : ∀ e ∈ i, 0 < e) (hj : ∀ e ∈ j, 0 < e) :
    bits (M j^(b-1)*L i*L j) ≤ central i j a b := by
  have hji : M j ≤ L j := max_le (P_le_L j) (Q_le_L j hj)
  have hlj := bits_mono (m_pos j) hji
  have hli := bits_nonneg _ (l_pos i)
  have haa : (3:ℝ) ≤ a := by exact_mod_cast ha
  have hbb : (3:ℝ) ≤ b := by exact_mod_cast hb
  have h1 := mul_le_mul_of_nonneg_right haa hli
  have h2 := mul_le_mul_of_nonneg_right hbb (sub_nonneg.mpr hlj)
  have h3 := bits_L_weight i a (positive_word_length_le_sum i hi)
  have h4 := bits_L_weight j b (positive_word_length_le_sum j hj)
  have hp : 0 < M j^(b-1) := pow_pos (m_pos _) _
  rw [bits_mul (Nat.mul_pos hp (l_pos _)) (l_pos _), bits_mul hp (l_pos _),
      bits_pow, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  unfold central
  rw [← bits_M_weight]
  linarith only [h1, h2, h3, h4]

private theorem bits_PP (u : List ℕ) (m : ℕ) : bits (P u^m) = p u m := by
  rw [bits_pow, bits_P]; rfl
private theorem bits_QQ (u : List ℕ) (m : ℕ) : bits (Q u^m) = q u m := by
  rw [bits_pow, bits_Q]; rfl

theorem all_three_costs (i j t v : List ℕ) (a b c d : ℕ)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 3 ≤ d)
    (hi : ∀ e ∈ i, 0 < e) (hj : ∀ e ∈ j, 0 < e)
    (ht : ∀ e ∈ t, 0 < e) (hv : ∀ e ∈ v, 0 < e) :
    bits (factorFirst i j t v b c d) ≤ p t c + p v d + central i j a b ∧
    bits (factorMiddle i j t v b c d) ≤ q j b + p v d + central i t a c ∧
    bits (factorLast i j t v b c d) ≤ q j b + q t c + central i v a d := by
  have sep (X Y M' L' L'' : ℕ) (hX : 0 < X) (hY : 0 < Y)
      (hM : 0 < M') (hL : 0 < L') (hLL : 0 < L'') :
      bits (X*Y*(M'*L'*L'')) = bits X + bits Y + bits (M'*L'*L'') := by
    rw [bits_mul (Nat.mul_pos hX hY) (Nat.mul_pos (Nat.mul_pos hM hL) hLL),
        bits_mul hX hY]
  constructor
  · rw [factorFirst, show M j^(b-1)*P t^c*P v^d*L i*L j =
        P t^c * P v^d * (M j^(b-1)*L i*L j) by ring,
      sep _ _ _ _ _ (pow_pos (p_pos _) _) (pow_pos (p_pos _) _)
        (pow_pos (m_pos _) _) (l_pos _) (l_pos _), bits_PP, bits_PP]
    linarith only [core_bits i j a b ha hb hi hj]
  constructor
  · rw [factorMiddle, show Q j^b*M t^(c-1)*P v^d*L i*L t =
        Q j^b * P v^d * (M t^(c-1)*L i*L t) by ring,
      sep _ _ _ _ _ (pow_pos (q_pos _) _) (pow_pos (p_pos _) _)
        (pow_pos (m_pos _) _) (l_pos _) (l_pos _), bits_QQ, bits_PP]
    linarith only [core_bits i t a c ha hc hi ht]
  · rw [factorLast, show Q j^b*Q t^c*M v^(d-1)*L i*L v =
        Q j^b * Q t^c * (M v^(d-1)*L i*L v) by ring,
      sep _ _ _ _ _ (pow_pos (q_pos _) _) (pow_pos (q_pos _) _)
        (pow_pos (m_pos _) _) (l_pos _) (l_pos _), bits_QQ, bits_QQ]
    linarith only [core_bits i v a d ha hd hi hv]

theorem four_gap_bits (a b c d : List ℕ)
    (ha : a.length ≤ a.sum) (hb : b.length ≤ b.sum)
    (hc : c.length ≤ c.sum) (hd : d.length ≤ d.sum) :
    bits (L a*L b*L c*L d) ≤ (a.sum+b.sum+c.sum+d.sum : ℕ) +
      (3/8:ℝ)*((a.length+b.length+c.length+d.length : ℕ)*Real.logb 2 3) := by
  rw [bits_mul (Nat.mul_pos (Nat.mul_pos (l_pos _) (l_pos _)) (l_pos _)) (l_pos _),
      bits_mul (Nat.mul_pos (l_pos _) (l_pos _)) (l_pos _), bits_mul (l_pos _) (l_pos _)]
  simp only [Nat.cast_add]
  linarith only [bits_L_le a ha, bits_L_le b hb, bits_L_le c hc, bits_L_le d hd]

#print axioms all_three_costs
#print axioms four_gap_bits

theorem charge_bits_to_bound {D : ℤ} {A co G F₁ F₂ F₃ : ℕ}
    (hD : D ≤ (co*G*max F₁ (max F₂ F₃) : ℕ)) (hco : co ≤ 2*A)
    (hg : 0 < G) (h1 : 0 < F₁) (h2 : 0 < F₂) (h3 : 0 < F₃)
    (hc1 : bits G + bits F₁ ≤ (37195697/37197000:ℝ)*A)
    (hc2 : bits G + bits F₂ ≤ (37195697/37197000:ℝ)*A)
    (hc3 : bits G + bits F₃ ≤ (37195697/37197000:ℝ)*A) :
    (D:ℝ)/(2:ℝ)^A ≤ 2*(A:ℝ)*(2:ℝ)^(-(1303/37197000:ℝ)*A) := by
  let U := (2:ℝ)^((37195697/37197000:ℝ)*A)
  have lift (F : ℕ) (h : 0 < F) (hc : bits G + bits F ≤ (37195697/37197000:ℝ)*A) :
      ((G*F:ℕ):ℝ) ≤ U := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
      (by exact_mod_cast Nat.mul_pos hg h : (0:ℝ)<(G*F:ℕ))).mp
    change bits (G*F) ≤ _
    rwa [bits_mul hg h]
  have hm : ((G*max F₁ (max F₂ F₃):ℕ):ℝ) ≤ U := by
    rcases le_total F₂ F₃ with h|h
    · rw [max_eq_right h]
      rcases le_total F₁ F₃ with hh|hh
      · rw [max_eq_right hh]; exact lift _ h3 hc3
      · rw [max_eq_left hh]; exact lift _ h1 hc1
    · rw [max_eq_left h]
      rcases le_total F₁ F₂ with hh|hh
      · rw [max_eq_right hh]; exact lift _ h2 hc2
      · rw [max_eq_left hh]; exact lift _ h1 hc1
  have hn : (0:ℝ) ≤ U := Real.rpow_nonneg (by norm_num) _
  have hc : (co:ℝ) ≤ 2*(A:ℝ) := by exact_mod_cast hco
  have hr : (D:ℝ) ≤ (co:ℝ)*((G*max F₁ (max F₂ F₃):ℕ):ℝ) := by
    norm_cast
    simpa only [mul_assoc] using hD
  have hd := hr.trans ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg co)).trans
    (mul_le_mul_of_nonneg_right hc hn))
  calc (D:ℝ)/(2:ℝ)^A ≤ (2*(A:ℝ)*U)/(2:ℝ)^A :=
         div_le_div_of_nonneg_right hd (by positivity)
       _ = 2*(A:ℝ)*(2:ℝ)^(-(1303/37197000:ℝ)*A) := by
         rw [mul_div_assoc, ← Real.rpow_natCast (2:ℝ) A]
         dsimp [U]
         rw [← Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
         congr 2
         ring

#print axioms charge_bits_to_bound
end CollatzConjecture.FourStretchCosts
