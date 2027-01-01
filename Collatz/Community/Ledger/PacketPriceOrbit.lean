import Collatz.Community.Ledger.PacketFreeGapPrice
import Collatz.Community.Ledger.PacketPriceShifted

/-!
# Packet bookkeeping for the price inequality: the shifted sum and its small terms

Mathematics: anton (n-0cc5c6763d, §2, display (3)), checked by joshuaalsalihi
(n-e761b10615). Lean: lean-184 (plan of lean-183).

For packets `ws = [w₀, …, w_{k-1}]` followed by `x`, with `T = ∑|w_j|`, `J = ∑ J(w_j)`:
* `packet_identity`: `T^T(x) · 2^T 3^{-J} = x + ∑_j 2^{τ_j} 3^{-J_{≤j}} bc(w_j)`, where
  `τ_j` is the start time of packet `j` and `J_{≤j}` counts ones through packet `j`;
* `terms_le`: if every site `T^t x` (`t < T`) is `≥ S₀ > 0`, every term is
  `≤ x((1+δ)^T - 1)` with `δ = 1/(3S₀)` (from `N_{t+1} = N_t(1 + [odd]/(3X_t))`);
* `pow_sub_one_le`: `(1+δ)^T - 1 ≤ 3Tδ` when `Tδ ≤ 1`.

No sorry, no axiom, no native_decide.
-/

noncomputable section
open Filter

namespace PacketWindow
namespace FreeGap
open Explicit Setup

/-- Start time of packet `j`. -/
def tau : List (List Bool) → ℕ → ℕ
  | [], _ => 0
  | _ :: _, 0 => 0
  | w :: ws, j + 1 => w.length + tau ws j

/-- Number of ones through packet `j`. -/
def jc : List (List Bool) → ℕ → ℕ
  | [], _ => 0
  | w :: _, 0 => w.count true
  | w :: ws, j + 1 => w.count true + jc ws j

/-- Total length. -/
def Ttot (ws : List (List Bool)) : ℕ := (ws.map List.length).sum

/-- Total number of ones. -/
def Jtot (ws : List (List Bool)) : ℕ := (ws.map (List.count true)).sum

theorem Ttot_cons (w : List Bool) (ws : List (List Bool)) :
    Ttot (w :: ws) = w.length + Ttot ws := by simp [Ttot]

theorem Jtot_cons (w : List Bool) (ws : List (List Bool)) :
    Jtot (w :: ws) = w.count true + Jtot ws := by simp [Jtot]

theorem tau_le : ∀ (ws : List (List Bool)) (j : ℕ), tau ws j ≤ Ttot ws
  | [], _ => by simp [tau]
  | _ :: _, 0 => by simp [tau]
  | w :: ws, j + 1 => by
    simp only [tau, Ttot_cons]; have := tau_le ws j; omega

theorem Jtot_le : ∀ (ws : List (List Bool)), Jtot ws ≤ Ttot ws
  | [] => by simp [Jtot, Ttot]
  | w :: ws => by
    rw [Jtot_cons, Ttot_cons]
    have := Jtot_le ws
    have := List.count_le_length (a := true) (l := w)
    omega

theorem jc_le : ∀ (ws : List (List Bool)) (j : ℕ), jc ws j ≤ Jtot ws
  | [], _ => by simp [jc]
  | w :: ws, 0 => by simp [jc, Jtot_cons]
  | w :: ws, j + 1 => by
    simp only [jc, Jtot_cons]; have := jc_le ws j; omega

theorem length_getD_le : ∀ (ws : List (List Bool)) (j : ℕ), (ws.getD j []).length ≤ Ttot ws
  | [], _ => by simp
  | w :: ws, 0 => by simp [Ttot_cons]
  | w :: ws, j + 1 => by
    simp only [List.getD_cons_succ, Ttot_cons]; have := length_getD_le ws j; omega

theorem flatten_length (ws : List (List Bool)) : ws.flatten.length = Ttot ws := by
  simp [Ttot, List.length_flatten]

theorem two_mul_shortcut (y : ℕ) :
    2 * shortcut y = if y % 2 = 0 then y else 3 * y + 1 := by
  unfold shortcut; split_ifs <;> omega

/-- One packet: `u23(|w|, -J(w)) · T^{|w|} y = y + u23(0, -J(w)) · bc(w)`. -/
theorem affine_q {w : List Bool} {y : ℕ} (h : Packet.Follows w y) :
    u23 w.length (-(w.count true : ℤ)) * (shortcut^[w.length] y : ℚ) =
      y + u23 0 (-(w.count true : ℤ)) * (bc w : ℚ) := by
  have ha : ((2 ^ w.length * shortcut^[w.length] y : ℕ) : ℚ) =
      ((3 ^ (w.count true) * y + bc w : ℕ) : ℚ) := by rw [affine h]
  push_cast at ha
  unfold u23
  have h3 : (3 : ℚ) ^ (-(w.count true : ℤ)) * (3 : ℚ) ^ (w.count true) = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  simp only [zpow_natCast, zpow_zero, one_mul]
  calc (2 : ℚ) ^ w.length * (3 : ℚ) ^ (-(w.count true : ℤ)) * (shortcut^[w.length] y : ℚ)
      = (3 : ℚ) ^ (-(w.count true : ℤ)) * ((2 : ℚ) ^ w.length * (shortcut^[w.length] y : ℚ)) := by
        ring
    _ = (3 : ℚ) ^ (-(w.count true : ℤ)) * ((3 : ℚ) ^ (w.count true) * y + bc w) := by rw [ha]
    _ = ((3 : ℚ) ^ (-(w.count true : ℤ)) * (3 : ℚ) ^ (w.count true)) * y +
          (3 : ℚ) ^ (-(w.count true : ℤ)) * bc w := by ring
    _ = _ := by rw [h3, one_mul]

/-- **The shifted sum** (anton's (3) before the 2-adic reading). -/
theorem packet_identity : ∀ (ws : List (List Bool)) (x : ℕ), Packet.Follows ws.flatten x →
    (shortcut^[Ttot ws] x : ℚ) * u23 (Ttot ws) (-(Jtot ws : ℤ)) =
      x + ∑ j ∈ Finset.range ws.length,
        u23 (tau ws j) (-(jc ws j : ℤ)) * (bc (ws.getD j []) : ℚ)
  | [], x, _ => by simp [Ttot, Jtot, u23]
  | w :: ws, x, h => by
    rw [List.flatten_cons, follows_append] at h
    have ih := packet_identity ws _ h.2
    have hw := affine_q h.1
    rw [Ttot_cons, Jtot_cons, List.length_cons, Finset.sum_range_succ', add_comm (w.length)
      (Ttot ws), Function.iterate_add_apply]
    have hsplit : u23 ((Ttot ws + w.length : ℕ) : ℤ) (-((w.count true + Jtot ws : ℕ) : ℤ)) =
        u23 w.length (-(w.count true : ℤ)) * u23 (Ttot ws) (-(Jtot ws : ℤ)) := by
      rw [← u23_add]; congr 1 <;> push_cast <;> ring
    have hterm : ∀ j, u23 (tau (w :: ws) (j + 1)) (-(jc (w :: ws) (j + 1) : ℤ)) =
        u23 w.length (-(w.count true : ℤ)) * u23 (tau ws j) (-(jc ws j : ℤ)) := by
      intro j
      simp only [tau, jc]
      rw [← u23_add]; congr 1 <;> push_cast <;> ring
    simp only [hterm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, tau, jc]
    rw [hsplit]
    calc (shortcut^[Ttot ws] (shortcut^[w.length] x) : ℚ) *
          (u23 w.length (-(w.count true : ℤ)) * u23 (Ttot ws) (-(Jtot ws : ℤ)))
        = u23 w.length (-(w.count true : ℤ)) *
          ((shortcut^[Ttot ws] (shortcut^[w.length] x) : ℚ) * u23 (Ttot ws) (-(Jtot ws : ℤ))) := by
          ring
      _ = u23 w.length (-(w.count true : ℤ)) * (shortcut^[w.length] x : ℚ) +
          ∑ j ∈ Finset.range ws.length, u23 w.length (-(w.count true : ℤ)) *
            u23 (tau ws j) (-(jc ws j : ℤ)) * (bc (ws.getD j []) : ℚ) := by
          rw [ih, mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hw]; push_cast; ring

/-- Growth along one packet: `2^{|w|} T^{|w|} y ≤ 3^{J(w)} y (1+δ)^{|w|}`. -/
theorem grow (S0 : ℝ) (hS0 : 0 < S0) : ∀ (w : List Bool) (y : ℕ), Packet.Follows w y →
    (∀ t < w.length, S0 ≤ (shortcut^[t] y : ℝ)) →
    (2 : ℝ) ^ w.length * (shortcut^[w.length] y : ℝ) ≤
      (3 : ℝ) ^ (w.count true) * y * (1 + 1 / (3 * S0)) ^ w.length
  | [], y, _, _ => by simp
  | b :: w, y, h, hs => by
    rw [Packet.Follows] at h
    have ih := grow S0 hS0 w (shortcut y) h.2 (fun t ht => by
      have := hs (t + 1) (by simp; omega)
      rwa [Function.iterate_succ_apply] at this)
    have hy : S0 ≤ (y : ℝ) := by simpa using hs 0 (by simp)
    have hδ : (0 : ℝ) ≤ 1 / (3 * S0) := by positivity
    have hp : (0 : ℝ) ≤ (1 + 1 / (3 * S0)) ^ w.length := by positivity
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (w.count true) := by positivity
    have h2s : (2 : ℝ) * (shortcut y : ℝ) = if y % 2 = 0 then (y : ℝ) else 3 * y + 1 := by
      have := two_mul_shortcut y
      split_ifs at this ⊢ <;> exact_mod_cast this
    rw [List.length_cons, Function.iterate_succ_apply, pow_succ, pow_succ]
    calc (2 : ℝ) ^ w.length * 2 * (shortcut^[w.length] (shortcut y) : ℝ)
        = 2 * ((2 : ℝ) ^ w.length * (shortcut^[w.length] (shortcut y) : ℝ)) := by ring
      _ ≤ 2 * ((3 : ℝ) ^ (w.count true) * (shortcut y : ℝ) * (1 + 1 / (3 * S0)) ^ w.length) := by
          linarith
      _ = (3 : ℝ) ^ (w.count true) * (2 * (shortcut y : ℝ)) * (1 + 1 / (3 * S0)) ^ w.length := by
          ring
      _ ≤ _ := by
          rw [h2s]
          by_cases hb : b = true
          · have hodd : y % 2 ≠ 0 := h.1.mpr hb
            rw [if_neg hodd, hb, List.count_cons_self, pow_succ]
            have key : (3 : ℝ) * y + 1 ≤ 3 * y * (1 + 1 / (3 * S0)) := by
              have : (1 : ℝ) ≤ 3 * y * (1 / (3 * S0)) := by
                rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
              nlinarith
            calc (3 : ℝ) ^ (w.count true) * (3 * y + 1) * (1 + 1 / (3 * S0)) ^ w.length
                ≤ (3 : ℝ) ^ (w.count true) * (3 * y * (1 + 1 / (3 * S0))) *
                  (1 + 1 / (3 * S0)) ^ w.length := by gcongr
              _ = _ := by ring
          · have heven : y % 2 = 0 := by
              by_contra hne; exact hb (h.1.mp hne)
            have hb' : b = false := by simpa using hb
            rw [if_pos heven, hb']
            simp only [List.count_cons, beq_self_eq_true, Bool.false_eq_true, beq_iff_eq,
              reduceCtorEq, if_false, add_zero]
            have hy0 : (0 : ℝ) ≤ y := by positivity
            calc (3 : ℝ) ^ (w.count true) * y * (1 + 1 / (3 * S0)) ^ w.length
                = (3 : ℝ) ^ (w.count true) * y * (1 + 1 / (3 * S0)) ^ w.length * 1 := by ring
              _ ≤ (3 : ℝ) ^ (w.count true) * y * (1 + 1 / (3 * S0)) ^ w.length *
                  (1 + 1 / (3 * S0)) := by
                  apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = _ := by ring

theorem u23_real (a b : ℕ) : ((u23 a (-(b : ℤ)) : ℚ) : ℝ) = (2 : ℝ) ^ a / (3 : ℝ) ^ b := by
  rw [u23_cast, zpow_natCast, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- **Small terms.** Every term of the shifted sum is at most `x((1+δ)^T - 1)`. -/
theorem terms_le (S0 : ℝ) (hS0 : 0 < S0) : ∀ (ws : List (List Bool)) (x : ℕ),
    Packet.Follows ws.flatten x → (∀ t < Ttot ws, S0 ≤ (shortcut^[t] x : ℝ)) →
    ∀ j < ws.length, ((u23 (tau ws j) (-(jc ws j : ℤ)) * (bc (ws.getD j []) : ℚ) : ℚ) : ℝ) ≤
      x * ((1 + 1 / (3 * S0)) ^ Ttot ws - 1)
  | [], _, _, _, j, hj => by simp at hj
  | w :: ws, x, h, hs, j, hj => by
    rw [List.flatten_cons, follows_append] at h
    set q : ℝ := 1 + 1 / (3 * S0) with hq
    have hq1 : 1 ≤ q := by rw [hq]; have : 0 ≤ 1 / (3 * S0) := by positivity
                           linarith
    have hx0 : (0 : ℝ) ≤ x := by positivity
    have hsw : ∀ t < w.length, S0 ≤ (shortcut^[t] x : ℝ) := fun t ht =>
      hs t (by rw [Ttot_cons]; omega)
    have hg := grow S0 hS0 w x h.1 hsw
    -- `u23(|w|,-J(w)) T^{|w|} x ≤ x q^{|w|}`
    have hlead : ((u23 w.length (-(w.count true : ℤ)) : ℚ) : ℝ) *
        (shortcut^[w.length] x : ℝ) ≤ x * q ^ w.length := by
      rw [u23_real]
      have h3 : (0 : ℝ) < (3 : ℝ) ^ (w.count true) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ h3]
      calc (2 : ℝ) ^ w.length * (shortcut^[w.length] x : ℝ) ≤
          (3 : ℝ) ^ (w.count true) * x * q ^ w.length := hg
        _ = _ := by ring
    have hTq : q ^ w.length ≤ q ^ Ttot (w :: ws) :=
      pow_le_pow_right₀ hq1 (by rw [Ttot_cons]; omega)
    have haq := affine_q h.1
    have haq' : ((u23 w.length (-(w.count true : ℤ)) : ℚ) : ℝ) * (shortcut^[w.length] x : ℝ) =
        x + ((u23 0 (-(w.count true : ℤ)) : ℚ) : ℝ) * (bc w : ℝ) := by
      exact_mod_cast haq
    cases j with
    | zero =>
      simp only [tau, jc, List.getD_cons_zero]
      push_cast
      have : ((u23 0 (-(w.count true : ℤ)) : ℚ) : ℝ) * (bc w : ℝ) ≤ x * (q ^ w.length - 1) := by
        nlinarith
      calc ((u23 ((0 : ℕ) : ℤ) (-(w.count true : ℤ)) : ℚ) : ℝ) * (bc w : ℝ)
          = ((u23 0 (-(w.count true : ℤ)) : ℚ) : ℝ) * (bc w : ℝ) := by norm_num
        _ ≤ x * (q ^ w.length - 1) := this
        _ ≤ _ := by nlinarith
    | succ i =>
      have hi : i < ws.length := by simp at hj; omega
      have hs' : ∀ t < Ttot ws, S0 ≤ (shortcut^[t] (shortcut^[w.length] x) : ℝ) := by
        intro t ht
        rw [← Function.iterate_add_apply]
        exact hs _ (by rw [Ttot_cons]; omega)
      have ih := terms_le S0 hS0 ws _ h.2 hs' i hi
      have hsplit : u23 (tau (w :: ws) (i + 1)) (-(jc (w :: ws) (i + 1) : ℤ)) =
          u23 w.length (-(w.count true : ℤ)) * u23 (tau ws i) (-(jc ws i : ℤ)) := by
        simp only [tau, jc]
        rw [← u23_add]; congr 1 <;> push_cast <;> ring
      rw [hsplit, List.getD_cons_succ]
      have hU : (0 : ℝ) ≤ ((u23 w.length (-(w.count true : ℤ)) : ℚ) : ℝ) := by
        exact_mod_cast (u23_pos _ _).le
      have hq' : (0 : ℝ) ≤ q ^ Ttot ws - 1 := by
        have := one_le_pow₀ (n := Ttot ws) hq1; linarith
      have hqw : (0 : ℝ) ≤ q ^ w.length := by positivity
      calc (((u23 w.length (-(w.count true : ℤ)) * u23 (tau ws i) (-(jc ws i : ℤ)) *
            (bc (ws.getD i []) : ℚ) : ℚ) : ℝ))
          = ((u23 w.length (-(w.count true : ℤ)) : ℚ) : ℝ) *
            (((u23 (tau ws i) (-(jc ws i : ℤ)) * (bc (ws.getD i []) : ℚ) : ℚ) : ℝ)) := by
            push_cast; ring
        _ ≤ ((u23 w.length (-(w.count true : ℤ)) : ℚ) : ℝ) *
            ((shortcut^[w.length] x : ℕ) * (q ^ Ttot ws - 1)) :=
            mul_le_mul_of_nonneg_left ih hU
        _ = (((u23 w.length (-(w.count true : ℤ)) : ℚ) : ℝ) * (shortcut^[w.length] x : ℝ)) *
            (q ^ Ttot ws - 1) := by ring
        _ ≤ (x * q ^ w.length) * (q ^ Ttot ws - 1) := mul_le_mul_of_nonneg_right hlead hq'
        _ = x * (q ^ (w.length + Ttot ws) - q ^ w.length) := by rw [pow_add]; ring
        _ ≤ _ := by
            rw [Ttot_cons]
            have : (1 : ℝ) ≤ q ^ w.length := one_le_pow₀ hq1
            nlinarith

/-- `(1+δ)^T - 1 ≤ 3Tδ` for `0 ≤ Tδ ≤ 1`. -/
theorem pow_sub_one_le (δ : ℝ) (hδ : 0 ≤ δ) (T : ℕ) (h : T * δ ≤ 1) :
    (1 + δ) ^ T - 1 ≤ 3 * (T * δ) := by
  have h1 : (1 + δ) ^ T ≤ Real.exp (T * δ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) T
  set y : ℝ := T * δ with hy
  have hy0 : 0 ≤ y := by positivity
  have h2 : Real.exp y - 1 ≤ y * Real.exp y := by
    have := Real.add_one_le_exp (-y)
    have hm : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos y]
  have h3 : Real.exp y ≤ 3 := by
    calc Real.exp y ≤ Real.exp 1 := Real.exp_le_exp.mpr h
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  nlinarith

end FreeGap
end PacketWindow

end
