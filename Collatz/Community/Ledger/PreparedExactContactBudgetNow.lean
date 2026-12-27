import Collatz.Community.Ledger.PreparedExactWalletNow

namespace CollatzConjecture.PreparedExactContactBudgetNow
open Function
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (C)
open PreparedExactWalletNow (kappa exact_shrink exact_order exact_quarter)
open PurePreparedLowerAnyClock (W)
set_option maxHeartbeats 5000000

def walletKey (e : ℕ) : ℕ := e+kappa e

/-- A single integer key captures the exact order of both row303
price phases; no construction of a large physical integer is needed. -/
theorem key_order (u e : ℕ) (hu : 64≤u) (he : 64≤e)
    (vu : u%2=0) (ve : e%2=0) :
    C u<C e ↔ walletKey u<walletKey e := by
  rw [exact_order u e hu he vu ve]
  unfold walletKey kappa
  by_cases su : u%6=0 <;> by_cases se : e%6=0 <;>
    simp only [su,se,if_true,if_false] <;> omega

/-- Convert at the exact wallet shrink budget, including the five extra
bits in the small row303 price class. Works for arbitrary parent and donor
prepared clocks. The shorter odd-exponent adjacency costs only delta. -/
theorem actual_contact_exact (t X z h H J d : ℕ)
    (hd : 2≤d) (hf : 64≤h+h%2)
    (room : walletKey (h+h%2)+d≤a t)
    (prepared : shortcutStep^[a t] X=z)
    (hit : shortcutStep^[H] z=shortcutStep^[J] (3^h-1)) :
    let e := h+h%2
    let δ := if h%2=0 then 0 else 2-J
    let clock := if e%6=0 then e+J+δ+13 else e+J+δ+16
    0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
      2^d*C e<B t ∧ shortcutStep^[clock] (C e)=shortcutStep^[a t+H+δ] X := by
  let e := h+h%2
  let δ := if h%2=0 then 0 else 2-J
  have ev : e%2=0 := by dsimp [e];omega
  change 64≤e at hf
  change e+kappa e+d≤a t at room
  have hs : 2^d*C e<B t := (exact_shrink t e d hf ev hd).mpr (by omega)
  have hquarter : 4*C e<B t := by
    have hm := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hd
    exact (Nat.mul_le_mul_right (C e) hm).trans_lt hs
  have hr := (exact_quarter t e hf ev).mp hquarter
  obtain ⟨hp,hu,hw,_,_,hc⟩ :=
    PurePreparedLowerAnyClock.any_clock_prepared t X z h H J 2 (by decide) hf (by omega) prepared hit
  change shortcutStep^[((if e%6=0 then 21 else 28)+e+J+δ)-(if e%6=0 then 8 else 12)] (C e)=
    shortcutStep^[a t+H+δ] X at hc
  change 0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
    2^d*C e<B t ∧ shortcutStep^[(if e%6=0 then e+J+δ+13 else e+J+δ+16)] (C e)=
      shortcutStep^[a t+H+δ] X
  refine ⟨hp,hu,hw,hs,?_⟩
  by_cases hphase : e%6=0
  · simp only [if_pos hphase] at hc ⊢
    rw [show 21+e+J+δ-8=e+J+δ+13 by omega] at hc
    exact hc
  · simp only [if_neg hphase] at hc ⊢
    rw [show 28+e+J+δ-12=e+J+δ+16 by omega] at hc
    exact hc

#print axioms key_order
#print axioms actual_contact_exact
end CollatzConjecture.PreparedExactContactBudgetNow
