import Mathlib

namespace FSRestartIdentities

/-- Shortcut Collatz map: T(2a)=a, T(2a+1)=3a+2. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd inputs among T^0 y, ..., T^(t-1) y. -/
def J (t y : ℕ) : ℕ :=
  ((Finset.range t).filter (fun i => Odd (T^[i] y))).card

/-- Rational gain 3^(J t y) / 2^t. -/
def gain (t y : ℕ) : ℚ := (3 : ℚ) ^ (J t y) / (2 : ℚ) ^ t

/-- Fixed-start winner at time t: every rival reaching T^t y has smaller
gain, or equal gain and no smaller start. Tie-break and v=0 rival included. -/
def Win (t y : ℕ) : Prop :=
  ∀ y' : ℕ, 0 < y' → ∀ v : ℕ, T^[v] y' = T^[t] y →
    gain v y' < gain t y ∨ (gain v y' = gain t y ∧ y ≤ y')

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


/-- Phi_t(y) = (T^t y : ℚ) / gain t y. -/
def Phi (t y : ℕ) : ℚ := (T^[t] y : ℚ) / gain t y

theorem gain_pos (t y : ℕ) : 0 < gain t y := by
  unfold gain; positivity

/-- (1) Gain multiplicativity. -/
theorem gain_add (s t y : ℕ) :
    gain (s + t) y = gain s y * gain t (T^[s] y) := by
  unfold gain
  rw [J_add, pow_add, pow_add, div_mul_div_comm]

/-- (2) Restart identity: Phi_t(T^s y) = gain s y * Phi_{s+t}(y). -/
theorem phi_restart (s t y : ℕ) :
    Phi t (T^[s] y) = gain s y * Phi (s + t) y := by
  have hiter : T^[t] (T^[s] y) = T^[s + t] y := by
    rw [← Function.iterate_add_apply, add_comm t s]
  unfold Phi
  rw [hiter, gain_add]
  have hg1 : gain s y ≠ 0 := ne_of_gt (gain_pos s y)
  have hg2 : gain t (T^[s] y) ≠ 0 := ne_of_gt (gain_pos t (T^[s] y))
  field_simp

/-- (3) If gain s y > 1, the ancestor rival has strictly larger gain
than the restart, for every t. -/
theorem ancestor_gain_gt {s y : ℕ} (h : 1 < gain s y) (t : ℕ) :
    gain t (T^[s] y) < gain (s + t) y := by
  rw [gain_add]
  exact lt_mul_of_one_lt_left (gain_pos t (T^[s] y)) h

/-- Helper: 3^a * 2^b = 3^c * 2^d in ℕ forces a = c and b = d. -/
theorem pow3_mul_pow2_inj {a b c d : ℕ}
    (h : 3 ^ a * 2 ^ b = 3 ^ c * 2 ^ d) : a = c ∧ b = d := by
  have hac : a = c := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · -- cancel 3^a: 2^b = 3^(c-a) * 2^d, so 3 ∣ 2^b
      have h2 : 2 ^ b = 3 ^ (c - a) * 2 ^ d :=
        Nat.mul_left_cancel (show (0 : ℕ) < 3 ^ a by positivity)
          (calc 3 ^ a * 2 ^ b = 3 ^ c * 2 ^ d := h
            _ = 3 ^ a * (3 ^ (c - a) * 2 ^ d) := by
                have hc : 3 ^ c = 3 ^ a * 3 ^ (c - a) := by
                  rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
                rw [hc]; ring)
      have hdvd : 3 ∣ 2 ^ b := by
        rw [h2]
        exact Dvd.dvd.mul_right (dvd_pow_self 3 (by omega : c - a ≠ 0)) _
      have := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow hdvd
      norm_num at this
    · have h2 : 2 ^ d = 3 ^ (a - c) * 2 ^ b :=
        Nat.mul_left_cancel (show (0 : ℕ) < 3 ^ c by positivity)
          (calc 3 ^ c * 2 ^ d = 3 ^ a * 2 ^ b := h.symm
            _ = 3 ^ c * (3 ^ (a - c) * 2 ^ b) := by
                have ha : 3 ^ a = 3 ^ c * 3 ^ (a - c) := by
                  rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
                rw [ha]; ring)
      have hdvd : 3 ∣ 2 ^ d := by
        rw [h2]
        exact Dvd.dvd.mul_right (dvd_pow_self 3 (by omega : a - c ≠ 0)) _
      have := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow hdvd
      norm_num at this
  subst hac
  refine ⟨rfl, ?_⟩
  have h2 : 2 ^ b = 2 ^ d :=
    Nat.mul_left_cancel (by positivity) h
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) h2

/-- (4) Gain determines (t, J): 3^J/2^t = 3^J'/2^t' in ℚ implies
t = t' and J = J'. -/
theorem gain_det {t J t' J' : ℕ}
    (h : (3 : ℚ) ^ J / (2 : ℚ) ^ t = (3 : ℚ) ^ J' / (2 : ℚ) ^ t') :
    t = t' ∧ J = J' := by
  have hnat : 3 ^ J * 2 ^ t' = 3 ^ J' * 2 ^ t := by
    have hq : ((3 ^ J * 2 ^ t' : ℕ) : ℚ) = ((3 ^ J' * 2 ^ t : ℕ) : ℚ) := by
      push_cast
      rw [div_eq_div_iff (by positivity) (by positivity)] at h
      calc (3 : ℚ) ^ J * (2 : ℚ) ^ t' = (3 : ℚ) ^ J' * (2 : ℚ) ^ t := h
        _ = (3 : ℚ) ^ J' * (2 : ℚ) ^ t := rfl
    exact_mod_cast hq
  obtain ⟨hJ, ht⟩ := pow3_mul_pow2_inj hnat
  exact ⟨ht.symm, hJ⟩

/-- Restart obstruction: if gain s y > 1 then the restart point T^s y
cannot Win at any time t, because the ancestor y itself is a rival
reaching T^t (T^s y) in s + t steps with strictly larger gain
(ancestor_gain_gt), contradicting both Win alternatives. -/
theorem not_win_restart_of_gain_gt_one {s y : ℕ} (hy : 0 < y)
    (h : 1 < gain s y) (t : ℕ) : ¬ Win t (T^[s] y) := by
  intro hwin
  have hreach : T^[s + t] y = T^[t] (T^[s] y) := by
    rw [add_comm s t, Function.iterate_add_apply]
  have hrival := hwin y hy (s + t) hreach
  have hgt : gain t (T^[s] y) < gain (s + t) y := ancestor_gain_gt h t
  rcases hrival with hlt | ⟨heq, -⟩
  · exact absurd hlt (not_lt_of_gt hgt)
  · exact absurd heq (ne_of_gt hgt)

/-- Contrapositive: a winning restart forces gain s y ≤ 1. -/
theorem win_restart_gain_le_one {s y : ℕ} (hy : 0 < y) (t : ℕ)
    (hwin : Win t (T^[s] y)) : gain s y ≤ 1 := by
  by_contra h
  push_neg at h
  exact not_win_restart_of_gain_gt_one hy h t hwin

end FSRestartIdentities
