import Mathlib
import Collatz.Community.Ledger.UnequalClockUpperArm
import Collatz.Community.Ledger.UnequalClockDrops
import Collatz.Community.Ledger.UnequalClockBothPaid

/-!
# Pair-chain absorption gives the tower-jump identity at every height (n-402bbeffec)

A pair `(y, z)` with `z = 3^d y + c` (`c ∈ ℤ`) evolves under one shortcut step on both members by
the six-case rule `cstep` of n-402bbeffec Lemma 2 (Petojević–Tamura / Said Duran–Leen), which
depends only on the state `(d, c)` and the parity of `y`; in the case `d = 0`, `c` odd, `y` odd
the roles swap. `run` follows the state along the actual orbit. If it reaches `(0, 0)` after
`b` steps then `T^b y = T^b z` (`absorb`).

For the (2;1,4) tower `B = 10 + 144k`, `17 + 243k = 2^h w`, `E = h + 2`, the peak
`x = 3^E w - 1` and the sibling peak `x₁ = 3^(h+1) w - 1` satisfy `x = 3 x₁ + 2` (state `(1,2)`),
so absorption gives `T^(4+E+b)(4B-1) = T^(E-1+b)(2^(E-1) w - 1)` with
`0 < 2^(E-1) w - 1 < 4B - 1` (`tower_jump`), in core `shortcutStep`, for every `h`.
-/

namespace CollatzConjecture.TowerPairChain

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockUpperArm

/-- One step of the pair-chain state, driven by the parity `p` of `y`. -/
def cstep (d : ℕ) (c : ℤ) (p : ℕ) : ℕ × ℤ :=
  if c % 2 = 0 then
    if p = 0 then (d, c / 2) else (d, (3 * c + 1 - 3 ^ d) / 2)
  else
    if p = 0 then (d + 1, (3 * c + 1) / 2)
    else if 1 ≤ d then (d - 1, (c - 3 ^ (d - 1)) / 2) else (1, (1 - 3 * c) / 2)

theorem T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by unfold T; rw [if_pos h]
theorem T_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold T; rw [if_neg (by omega)]

theorem case_EE {d : ℕ} {e : ℤ} {m z : ℕ} (hz : (z : ℤ) = 3 ^ d * ((2 * m : ℕ) : ℤ) + 2 * e) :
    ((T z : ℕ) : ℤ) = 3 ^ d * ((T (2 * m) : ℕ) : ℤ) + 2 * e / 2 := by
  rw [T_even (show (2 * m) % 2 = 0 by omega), show 2 * m / 2 = m by omega, show (2 * e) / 2 = e by omega]
  have hX : (z : ℤ) = 2 * (3 ^ d * m + e) := by rw [hz]; push_cast; ring
  generalize (3 : ℤ) ^ d * m + e = X at hX ⊢
  unfold T; split_ifs <;> omega

theorem case_EO {d : ℕ} {e α : ℤ} {m z : ℕ} (hα : (3 : ℤ) ^ d = 2 * α + 1)
    (hz : (z : ℤ) = 3 ^ d * ((2 * m + 1 : ℕ) : ℤ) + 2 * e) :
    ((T z : ℕ) : ℤ) = 3 ^ d * ((T (2 * m + 1) : ℕ) : ℤ) + (3 * (2 * e) + 1 - 3 ^ d) / 2 := by
  rw [T_odd (show (2 * m + 1) % 2 = 1 by omega), show (3 * (2 * m + 1) + 1) / 2 = 3 * m + 2 by omega]
  have hc : (3 * (2 * e) + 1 - 3 ^ d) / 2 = 3 * e - α := by rw [hα]; omega
  rw [hc]
  have hX : (z : ℤ) = 2 * (3 ^ d * m + e + α) + 1 := by
    push_cast at hz; linear_combination hz + hα
  have hTz : ((T z : ℕ) : ℤ) = 3 * (3 ^ d * m + e + α) + 2 := by
    generalize (3 : ℤ) ^ d * m + e + α = X at hX ⊢
    unfold T; split_ifs <;> omega
  rw [hTz]; push_cast
  linear_combination (-2 : ℤ) * hα

theorem case_OE {d : ℕ} {e : ℤ} {m z : ℕ}
    (hz : (z : ℤ) = 3 ^ d * ((2 * m : ℕ) : ℤ) + (2 * e + 1)) :
    ((T z : ℕ) : ℤ) = 3 ^ (d + 1) * ((T (2 * m) : ℕ) : ℤ) + (3 * (2 * e + 1) + 1) / 2 := by
  rw [T_even (show (2 * m) % 2 = 0 by omega), show 2 * m / 2 = m by omega,
    show (3 * (2 * e + 1) + 1) / 2 = 3 * e + 2 by omega]
  have hX : (z : ℤ) = 2 * (3 ^ d * m + e) + 1 := by push_cast at hz; linear_combination hz
  have hTz : ((T z : ℕ) : ℤ) = 3 * (3 ^ d * m + e) + 2 := by
    generalize (3 : ℤ) ^ d * m + e = X at hX ⊢
    unfold T; split_ifs <;> omega
  rw [hTz, pow_succ]; ring

theorem case_OO {d : ℕ} {e : ℤ} {m z : ℕ} (hd : 1 ≤ d)
    (hz : (z : ℤ) = 3 ^ d * ((2 * m + 1 : ℕ) : ℤ) + (2 * e + 1)) :
    ((T z : ℕ) : ℤ) = 3 ^ (d - 1) * ((T (2 * m + 1) : ℕ) : ℤ) + (2 * e + 1 - 3 ^ (d - 1)) / 2 := by
  obtain ⟨β, hβ⟩ : Odd ((3 : ℤ) ^ (d - 1)) := Odd.pow ⟨1, by norm_num⟩
  have ha : (3 : ℤ) ^ d = 3 * 3 ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
  rw [T_odd (show (2 * m + 1) % 2 = 1 by omega), show (3 * (2 * m + 1) + 1) / 2 = 3 * m + 2 by omega]
  have hc : (2 * e + 1 - 3 ^ (d - 1)) / 2 = e - β := by rw [hβ]; omega
  rw [hc]
  have hX : (z : ℤ) = 2 * (3 * 3 ^ (d - 1) * m + 3 * β + e + 2) := by
    push_cast at hz; linear_combination hz + (2 * (m : ℤ) + 1) * ha + 3 * hβ
  have hTz : ((T z : ℕ) : ℤ) = 3 * 3 ^ (d - 1) * m + 3 * β + e + 2 := by
    generalize 3 * (3 : ℤ) ^ (d - 1) * m + 3 * β + e + 2 = X at hX ⊢
    unfold T; split_ifs <;> omega
  rw [hTz]; push_cast
  linear_combination (-2 : ℤ) * hβ

theorem case_swap {e : ℤ} {m z : ℕ}
    (hz : (z : ℤ) = 3 ^ 0 * ((2 * m + 1 : ℕ) : ℤ) + (2 * e + 1)) :
    ((T (2 * m + 1) : ℕ) : ℤ) = 3 ^ 1 * ((T z : ℕ) : ℤ) + (1 - 3 * (2 * e + 1)) / 2 := by
  rw [T_odd (show (2 * m + 1) % 2 = 1 by omega), show (3 * (2 * m + 1) + 1) / 2 = 3 * m + 2 by omega,
    show (1 - 3 * (2 * e + 1)) / 2 = -3 * e - 1 by omega]
  push_cast [pow_zero, one_mul] at hz
  have hTz : ((T z : ℕ) : ℤ) = m + e + 1 := by unfold T; split_ifs <;> omega
  rw [hTz]; push_cast; ring

/-- Whether the step swaps the roles of the two members. -/
def swap (d : ℕ) (c : ℤ) (p : ℕ) : Prop := c % 2 ≠ 0 ∧ p ≠ 0 ∧ d = 0

instance (d : ℕ) (c : ℤ) (p : ℕ) : Decidable (swap d c p) := by unfold swap; infer_instance

theorem step_rel {d : ℕ} {c : ℤ} {y z : ℕ} (hz : (z : ℤ) = 3 ^ d * y + c) :
    if swap d c (y % 2) then
      ((T y : ℕ) : ℤ) = 3 ^ (cstep d c (y % 2)).1 * (T z : ℕ) + (cstep d c (y % 2)).2
    else ((T z : ℕ) : ℤ) = 3 ^ (cstep d c (y % 2)).1 * (T y : ℕ) + (cstep d c (y % 2)).2 := by
  obtain ⟨α, hα⟩ : Odd ((3 : ℤ) ^ d) := Odd.pow ⟨1, by norm_num⟩
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' y <;> obtain ⟨e, rfl | rfl⟩ := Int.even_or_odd' c
  · have hs : ¬ swap d (2 * e) (2 * m % 2) := by unfold swap; omega
    rw [if_neg hs]; unfold cstep
    split_ifs <;> first | omega | exact case_EE hz
  · have hs : ¬ swap d (2 * e + 1) (2 * m % 2) := by unfold swap; omega
    rw [if_neg hs]; unfold cstep
    split_ifs <;> first | omega | exact case_OE hz
  · have hs : ¬ swap d (2 * e) ((2 * m + 1) % 2) := by unfold swap; omega
    rw [if_neg hs]; unfold cstep
    split_ifs <;> first | omega | exact case_EO hα hz
  · rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have hs : swap 0 (2 * e + 1) ((2 * m + 1) % 2) := by unfold swap; omega
      rw [if_pos hs]; unfold cstep
      split_ifs <;> first | omega | exact case_swap hz
    · have hs : ¬ swap d (2 * e + 1) ((2 * m + 1) % 2) := by unfold swap; omega
      rw [if_neg hs]; unfold cstep
      split_ifs <;> first | omega | exact case_OO hd hz

/-- Follow the pair and its state for `t` steps. -/
def run : ℕ → ℕ × ℕ × ℕ × ℤ → ℕ × ℕ × ℕ × ℤ
  | 0, s => s
  | t + 1, (y, z, d, c) =>
    if swap d c (y % 2) then run t (T z, T y, (cstep d c (y % 2)).1, (cstep d c (y % 2)).2)
    else run t (T y, T z, (cstep d c (y % 2)).1, (cstep d c (y % 2)).2)

theorem run_spec (t : ℕ) : ∀ (y z d : ℕ) (c : ℤ), (z : ℤ) = 3 ^ d * y + c →
    ((run t (y, z, d, c)).2.1 : ℤ) = 3 ^ (run t (y, z, d, c)).2.2.1 * (run t (y, z, d, c)).1 +
      (run t (y, z, d, c)).2.2.2 ∧
    (((run t (y, z, d, c)).1 = T^[t] y ∧ (run t (y, z, d, c)).2.1 = T^[t] z) ∨
     ((run t (y, z, d, c)).1 = T^[t] z ∧ (run t (y, z, d, c)).2.1 = T^[t] y)) := by
  induction t with
  | zero => intro y z d c hz; exact ⟨hz, Or.inl ⟨rfl, rfl⟩⟩
  | succ t ih =>
    intro y z d c hz
    have hs := step_rel hz
    simp only [run]
    split_ifs with hsw
    · rw [if_pos hsw] at hs
      obtain ⟨h1, h2⟩ := ih _ _ _ _ hs
      refine ⟨h1, ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      rcases h2 with h2 | h2
      · exact Or.inr h2
      · exact Or.inl h2
    · rw [if_neg hsw] at hs
      obtain ⟨h1, h2⟩ := ih _ _ _ _ hs
      refine ⟨h1, ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact h2

/-- **Absorption**: reaching state `(0, 0)` forces the two orbits to meet. -/
theorem absorb {t y z d : ℕ} {c : ℤ} (hz : (z : ℤ) = 3 ^ d * y + c)
    (h0 : (run t (y, z, d, c)).2.2 = (0, 0)) : T^[t] y = T^[t] z := by
  obtain ⟨h1, h2⟩ := run_spec t y z d c hz
  have hd : (run t (y, z, d, c)).2.2.1 = 0 := by rw [h0]
  have hc : (run t (y, z, d, c)).2.2.2 = 0 := by rw [h0]
  rw [hd, hc, pow_zero, one_mul, add_zero] at h1
  have h1' : (run t (y, z, d, c)).2.1 = (run t (y, z, d, c)).1 := by exact_mod_cast h1
  rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha, ← hb, h1']
  · rw [← ha, ← hb, h1']

theorem four_steps (k : ℕ) : T^[4] (39 + 576 * k) = 67 + 972 * k := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, Function.iterate_add_apply, UnequalClockDrops.two_steps]
  show T (T (89 + 1296 * k)) = 67 + 972 * k
  have t1 : T (89 + 1296 * k) = 134 + 1944 * k := by unfold T; rw [if_neg (by omega)]; omega
  rw [t1]; unfold T; rw [if_pos (by omega)]; omega

/-- **Tower jump at every height**: if the pair chain from `(1, 2)` on the peaks
`x₁ = 3^(h+1) w - 1`, `x = 3 x₁ + 2` reaches `(0,0)` within `b` steps, then the ray-0 source
`4B - 1` meets the smaller sibling `2^(h+1) w - 1`. -/
theorem tower_jump {h w k b : ℕ} (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (habs : (run b (3 ^ (h + 1) * w - 1, 3 ^ (h + 2) * w - 1, 1, 2)).2.2 = (0, 0)) :
    shortcutStep^[4 + (h + 2) + b] (39 + 576 * k) =
      shortcutStep^[(h + 1) + b] (2 ^ (h + 1) * w - 1) ∧
    0 < 2 ^ (h + 1) * w - 1 ∧ 2 ^ (h + 1) * w - 1 < 39 + 576 * k := by
  have hP : 1 ≤ 3 ^ (h + 1) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e3 : 3 ^ (h + 2) * w = 3 * (3 ^ (h + 1) * w) := by rw [pow_succ]; ring
  have hz : ((3 ^ (h + 2) * w - 1 : ℕ) : ℤ) = 3 ^ 1 * ((3 ^ (h + 1) * w - 1 : ℕ) : ℤ) + 2 := by
    rw [e3]; push_cast [Nat.cast_sub hP, Nat.cast_sub (by omega : 1 ≤ 3 * (3 ^ (h + 1) * w))]
    ring
  have hmeet := absorb hz habs
  have e2 : 2 ^ (h + 1) * w = 2 * (2 ^ h * w) := by rw [pow_succ]; ring
  have e4 : 2 ^ (h + 2) * w = 4 * (2 ^ h * w) := by rw [pow_succ, pow_succ]; ring
  refine ⟨?_, by omega, by omega⟩
  have L : T^[4 + (h + 2) + b] (39 + 576 * k) = T^[b] (3 ^ (h + 2) * w - 1) := by
    rw [show 4 + (h + 2) + b = b + ((h + 2) + 4) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, four_steps,
      show 67 + 972 * k = 2 ^ (h + 2) * w - 1 by omega, odd_chain (h + 2) w hw]
  have R : T^[(h + 1) + b] (2 ^ (h + 1) * w - 1) = T^[b] (3 ^ (h + 1) * w - 1) := by
    rw [show (h + 1) + b = b + (h + 1) by omega, Function.iterate_add_apply,
      odd_chain (h + 1) w hw]
  rw [← UnequalClockBothPaid.T_eq, L, R]
  exact hmeet.symm

end CollatzConjecture.TowerPairChain
