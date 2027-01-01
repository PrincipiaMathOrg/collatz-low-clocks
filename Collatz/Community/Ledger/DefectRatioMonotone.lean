import Mathlib

namespace DefectRatioMonotone

/-- Shortcut Collatz map: T(2a)=a, T(2a+1)=3a+2.
Definition identical to FixedStartDivergent.T / FSRestartIdentities.T. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd inputs among T^0 y, ..., T^(t-1) y. -/
def J (t y : ℕ) : ℕ :=
  ((Finset.range t).filter (fun i => Odd (T^[i] y))).card

/-- Rational gain g_t(y) = 3^(J t y) / 2^t. -/
def gain (t y : ℕ) : ℚ := (3 : ℚ) ^ (J t y) / (2 : ℚ) ^ t

/-- Phi_t(y) = (T^t y : ℚ) / g_t(y). -/
def Phi (t y : ℕ) : ℚ := (T^[t] y : ℚ) / gain t y

theorem T_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  unfold T
  by_cases h : x % 2 = 0
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem iterate_pos {y : ℕ} (hy : 0 < y) (t : ℕ) : 0 < T^[t] y := by
  induction t with
  | zero => simpa using hy
  | succ t ih => rw [Function.iterate_succ_apply']; exact T_pos ih

theorem J_zero (y : ℕ) : J 0 y = 0 := by simp [J]

theorem J_succ (t y : ℕ) :
    J (t + 1) y = J t y + (if Odd (T^[t] y) then 1 else 0) := by
  unfold J
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : Odd (T^[t] y)
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg h, if_neg h]; simp

theorem J_add (a b y : ℕ) : J (a + b) y = J a y + J b (T^[a] y) := by
  induction b with
  | zero => simp [J_zero]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by ring
    rw [h1, J_succ, ih, J_succ]
    have h2 : T^[a + b] y = T^[b] (T^[a] y) := by
      rw [Function.iterate_add_apply, ← Function.iterate_add_apply,
        add_comm a b, Function.iterate_add_apply]
    rw [h2]; ring

theorem gain_pos (t y : ℕ) : 0 < gain t y := by
  unfold gain; positivity

theorem phi_pos {y : ℕ} (hy : 0 < y) (t : ℕ) : 0 < Phi t y := by
  unfold Phi
  exact div_pos (by exact_mod_cast iterate_pos hy t) (gain_pos t y)

theorem gain_add (s t y : ℕ) :
    gain (s + t) y = gain s y * gain t (T^[s] y) := by
  unfold gain
  rw [J_add, pow_add, pow_add, div_mul_div_comm]

/-- One-step gain: multiplied by 3/2 at an odd input, by 1/2 at an even one. -/
theorem gain_succ (t y : ℕ) :
    gain (t + 1) y = (if Odd (T^[t] y) then 3 / 2 else 1 / 2) * gain t y := by
  unfold gain
  rw [J_succ]
  by_cases h : Odd (T^[t] y)
  · rw [if_pos h, if_pos h]
    field_simp
    ring
  · rw [if_neg h, if_neg h]
    field_simp
    ring

/-- One-step Phi in closed form at the current value e = T^t y. -/
theorem phi_succ_formula (t y : ℕ) :
    Phi (t + 1) y =
      (if Odd (T^[t] y) then (T^[t] y : ℚ) + 1 / 3 else (T^[t] y : ℚ)) / gain t y := by
  have hstep : T^[t + 1] y = T (T^[t] y) := Function.iterate_succ_apply' T t y
  have hg : gain t y ≠ 0 := ne_of_gt (gain_pos t y)
  unfold Phi
  rw [hstep, gain_succ]
  by_cases h : Odd (T^[t] y)
  · rw [if_pos h, if_pos h]
    have hTx : 2 * T (T^[t] y) = 3 * T^[t] y + 1 := by
      have hmod : T^[t] y % 2 ≠ 0 := by
        rcases h with ⟨k, hk⟩; omega
      show 2 * (if T^[t] y % 2 = 0 then T^[t] y / 2
        else (3 * T^[t] y + 1) / 2) = 3 * T^[t] y + 1
      rw [if_neg hmod]; omega
    have hTxQ : (T (T^[t] y) : ℚ) = (3 * (T^[t] y : ℚ) + 1) / 2 := by
      have := congrArg (fun n : ℕ => (n : ℚ)) hTx
      push_cast at this
      linarith
    rw [hTxQ]
    field_simp
  · rw [if_neg h, if_neg h]
    have heven : T^[t] y % 2 = 0 := by
      rw [Nat.odd_iff] at h
      omega
    have hTx : 2 * T (T^[t] y) = T^[t] y := by
      show 2 * (if T^[t] y % 2 = 0 then T^[t] y / 2
        else (3 * T^[t] y + 1) / 2) = T^[t] y
      rw [if_pos heven]; omega
    have hTxQ : (T (T^[t] y) : ℚ) = (T^[t] y : ℚ) / 2 := by
      have := congrArg (fun n : ℕ => (n : ℚ)) hTx
      push_cast at this
      linarith
    rw [hTxQ]
    field_simp

/-- (1) Phi increment formula: Phi_{t+1}(y) - Phi_t(y) is
1 / (3 * g_t(y)) at an odd input T^t y, and 0 at an even input. -/
theorem phi_succ_sub_phi {y : ℕ} (_hy : 0 < y) (t : ℕ) :
    Phi (t + 1) y - Phi t y =
      if Odd (T^[t] y) then 1 / (3 * gain t y) else 0 := by
  have hg : gain t y ≠ 0 := ne_of_gt (gain_pos t y)
  rw [phi_succ_formula]
  unfold Phi
  by_cases h : Odd (T^[t] y)
  · rw [if_pos h, if_pos h]
    field_simp
    ring
  · rw [if_neg h, if_neg h]
    simp

/-- (1, corollary) Phi_t(y) is monotone in t for y > 0. -/
theorem phi_mono {y : ℕ} (hy : 0 < y) : Monotone (fun t => Phi t y) := by
  apply monotone_nat_of_le_succ
  intro t
  have h := phi_succ_sub_phi hy t
  have hnn : 0 ≤ Phi (t + 1) y - Phi t y := by
    rw [h]
    by_cases hodd : Odd (T^[t] y)
    · rw [if_pos hodd]
      exact div_nonneg (by norm_num)
        (mul_nonneg (by norm_num) (le_of_lt (gain_pos t y)))
    · rw [if_neg hodd]
  linarith

/-- Cross identity at a common value e = T^u y = T^v y':
Phi_{u+1}(y) * Phi_v(y') = Phi_u(y) * Phi_{v+1}(y'). -/
theorem phi_cross {u v y y' : ℕ} (he : T^[v] y' = T^[u] y) :
    Phi (u + 1) y * Phi v y' = Phi u y * Phi (v + 1) y' := by
  have hg1 : gain u y ≠ 0 := ne_of_gt (gain_pos u y)
  have hg2 : gain v y' ≠ 0 := ne_of_gt (gain_pos v y')
  rw [phi_succ_formula u y, phi_succ_formula v y']
  unfold Phi
  rw [← he]
  by_cases h : Odd (T^[v] y')
  · rw [if_pos h]
    field_simp
  · rw [if_neg h]

/-- Restart identity: Phi_t(T^s y) = g_s(y) * Phi_{s+t}(y). -/
theorem phi_restart (s t y : ℕ) :
    Phi t (T^[s] y) = gain s y * Phi (s + t) y := by
  have hiter : T^[t] (T^[s] y) = T^[s + t] y := by
    rw [← Function.iterate_add_apply, add_comm t s]
  unfold Phi
  rw [hiter, gain_add]
  have hg1 : gain s y ≠ 0 := ne_of_gt (gain_pos s y)
  have hg2 : gain t (T^[s] y) ≠ 0 := ne_of_gt (gain_pos t (T^[s] y))
  field_simp

/-- Defect ratio r_u(y) = Phi_u(y) / m(T^u y), where m is supplied
explicitly (see hypotheses in the theorems below). -/
def defectRatio (m : ℕ → ℚ) (u y : ℕ) : ℚ := Phi u y / m (T^[u] y)

/-- (2) Defect ratio monotonicity, abstract-conditional on m being the
attained predecessor minimum: m(e) ≤ Phi_v(y') for every predecessor
T^v y' = e with y' > 0, and m(e) is attained by some predecessor for
every e > 0. Then r_{u+1}(y) ≥ r_u(y) for all u and y > 0, by
extending an attaining predecessor of T^u y one step. -/
theorem defectRatio_mono {m : ℕ → ℚ}
    (hm_le : ∀ e y' v : ℕ, 0 < y' → T^[v] y' = e → m e ≤ Phi v y')
    (hm_att : ∀ e : ℕ, 0 < e → ∃ y' v : ℕ, 0 < y' ∧ T^[v] y' = e ∧ Phi v y' = m e)
    {y : ℕ} (hy : 0 < y) (u : ℕ) :
    defectRatio m u y ≤ defectRatio m (u + 1) y := by
  obtain ⟨y', v, hy', he, hatt⟩ := hm_att (T^[u] y) (iterate_pos hy u)
  have hstep : T^[v + 1] y' = T^[u + 1] y := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he]
  have hm' : m (T^[u + 1] y) ≤ Phi (v + 1) y' :=
    hm_le _ _ _ hy' hstep
  have hm_pos : 0 < m (T^[u] y) := by
    rw [← hatt]; exact phi_pos hy' v
  have hm'_pos : 0 < m (T^[u + 1] y) := by
    obtain ⟨y'', v'', hy'', he'', hatt''⟩ :=
      hm_att (T^[u + 1] y) (iterate_pos hy (u + 1))
    rw [← hatt'']; exact phi_pos hy'' v''
  have hcross : Phi (u + 1) y * Phi v y' = Phi u y * Phi (v + 1) y' :=
    phi_cross he
  unfold defectRatio
  rw [div_le_div_iff₀ hm_pos hm'_pos]
  calc Phi u y * m (T^[u + 1] y)
      ≤ Phi u y * Phi (v + 1) y' :=
        mul_le_mul_of_nonneg_left hm' (le_of_lt (phi_pos hy u))
    _ = Phi (u + 1) y * m (T^[u] y) := by rw [← hcross, hatt]

/-- (3) For s < u, r_u(y) ≥ 1 / g_s(y), abstract-conditional on the
predecessor-minimum upper bound m(e) ≤ Phi_v(y') for every predecessor
T^v y' = e with y' > 0 (attainment is not needed here; positivity of
m(T^u y) is taken as the explicit hypothesis hm_pos). -/
theorem defectRatio_ge_inv_gain {m : ℕ → ℚ}
    (hm_le : ∀ e y' v : ℕ, 0 < y' → T^[v] y' = e → m e ≤ Phi v y')
    {y : ℕ} (hy : 0 < y) {s u : ℕ} (hsu : s < u)
    (hm_pos : 0 < m (T^[u] y)) :
    1 / gain s y ≤ defectRatio m u y := by
  have hsplit : s + (u - s) = u := by omega
  have hm : m (T^[u] y) ≤ Phi (u - s) (T^[s] y) := by
    apply hm_le _ _ _ (iterate_pos hy s)
    rw [← Function.iterate_add_apply, add_comm (u - s) s, hsplit]
  have hrestart : Phi (u - s) (T^[s] y) = gain s y * Phi u y := by
    have h := phi_restart s (u - s) y
    rwa [hsplit] at h
  have hg : 0 < gain s y := gain_pos s y
  have hphi : 0 < Phi u y := phi_pos hy u
  unfold defectRatio
  rw [div_le_div_iff₀ hg hm_pos]
  calc 1 * m (T^[u] y) ≤ gain s y * Phi u y := by
        rw [one_mul]; exact le_trans hm (le_of_eq hrestart)
    _ = Phi u y * gain s y := by ring


/-- (3, attained form) Same bound with m the attained predecessor
minimum; positivity of m(T^u y) is derived, not assumed. -/
theorem defectRatio_ge_inv_gain_attained {m : ℕ → ℚ}
    (hm_le : ∀ e y' v : ℕ, 0 < y' → T^[v] y' = e → m e ≤ Phi v y')
    (hm_att : ∀ e : ℕ, 0 < e → ∃ y' v : ℕ, 0 < y' ∧ T^[v] y' = e ∧ Phi v y' = m e)
    {y : ℕ} (hy : 0 < y) {s u : ℕ} (hsu : s < u) :
    1 / gain s y ≤ defectRatio m u y := by
  obtain ⟨y', v, hy', -, hatt⟩ := hm_att (T^[u] y) (iterate_pos hy u)
  exact defectRatio_ge_inv_gain hm_le hy hsu (by rw [← hatt]; exact phi_pos hy' v)

#print axioms phi_succ_sub_phi
#print axioms phi_mono
#print axioms defectRatio_mono
#print axioms defectRatio_ge_inv_gain

end DefectRatioMonotone
