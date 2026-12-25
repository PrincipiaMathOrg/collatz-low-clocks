import Collatz.Community.Ledger.TerminalWordMerger

/-! Two synchronized binary blocks and a uniform interval of first descent.
The hypotheses are on parity counts of one residue. No upper bound on
the free cofactor is used. -/
namespace CollatzConjecture.LiftedLateDescent
open Function Q5InversePrefix PairedTerminalWindow ProtectedRunReturnAlgebra
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- The same high binary index j works for every low origin i.
This is why the second block may be evaluated by a cyclic rotation. -/
theorem split_index (i j q k : ℕ) :
    let y := (3^k*i)%2^q
    let z := (3^k*i)/2^q
    shortcutStep^[q] (3^k*(i+2^q*j)) =
      shortcutStep^[q] y + 3^(odds y q)*(z+3^k*j) := by
  dsimp only
  have he : 3^k*(i+2^q*j)=(3^k*i)%2^q + 2^q*((3^k*i)/2^q+3^k*j) := by
    rw [Nat.mul_add (2^q),←Nat.add_assoc,Nat.mod_add_div]
    ring
  rw [he,shortcutIterate_add_pow,slope_count]

private theorem next_count (n j : ℕ) :
    odds n (j+1) = if Even (shortcutStep^[j] n) then odds n j else odds n j+1 := by
  rw [odds]

theorem lower (n j : ℕ) :
    3^(odds n j)*n ≤ 2^j*shortcutStep^[j] n := by
  induction j with
  | zero => simp [odds]
  | succ j ih =>
    have hs := two_mul_step (shortcutStep^[j] n)
    rw [next_count,iterate_succ_apply',pow_succ, mul_assoc,hs]
    by_cases hp : Even (shortcutStep^[j] n)
    · simpa only [hp,ite_true] using ih
    · simp only [hp, ite_false, pow_succ]
      calc
        _ = 3*(3^(odds n j)*n) := by ring
        _ ≤ 3*(2^j*shortcutStep^[j] n) := Nat.mul_le_mul_left _ ih
        _ ≤ _ := by rw [Nat.mul_add]; apply Nat.le_add_right_of_le; exact le_of_eq (by ring)

theorem early (n j : ℕ) (hs : 53*j ≤ 84*odds n j) :
    n ≤ shortcutStep^[j] n := by
  have hp : ((2:ℕ)^j)^53 ≤ (3^(odds n j))^53 := by
    rw [←pow_mul,←pow_mul,mul_comm j 53,mul_comm (odds n j) 53]
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs)
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : (2:ℕ)^84 ≤ 3^53) _
  have hlt : (2:ℕ)^j ≤ 3^(odds n j) := by
    by_contra! hc
    exact (not_lt_of_ge hp) (Nat.pow_lt_pow_left hc (by decide : (53:ℕ) ≠ 0))
  exact Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right n hlt).trans (lower n j)) (by positivity)

private theorem upper_before (n j : ℕ) (hn : 2048 ≤ n)
    (hl : ∀ i < j, n ≤ shortcutStep^[i] n) :
    (2^j*2048^(odds n j))*shortcutStep^[j] n ≤ 6145^(odds n j)*n := by
  induction j with
  | zero => simp [odds]
  | succ j ih =>
    specialize ih (fun i hi => hl i (by omega))
    have hs := two_mul_step (shortcutStep^[j] n)
    have hu := hl j (Nat.lt_succ_self j)
    rw [next_count,iterate_succ_apply',pow_succ]
    by_cases hp : Even (shortcutStep^[j] n)
    · rw [ite_eq_left hp] at hs
      rw [ite_eq_left hp]
      calc
        _ = (2^j*2048^(odds n j))*(2*shortcutStep (shortcutStep^[j] n)) := by ring
        _ ≤ _ := by rw [hs]; exact ih
    · rw [ite_eq_right hp] at hs
      rw [ite_eq_right hp,pow_succ 2048,pow_succ 6145]
      have hc : 2048*(2*shortcutStep (shortcutStep^[j] n)) ≤
          6145*shortcutStep^[j] n := by omega
      calc
        _ = (2^j*2048^(odds n j))*(2048*(2*shortcutStep (shortcutStep^[j] n))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hc
        _ = 6145*((2^j*2048^(odds n j))*shortcutStep^[j] n) := by ring
        _ ≤ 6145*(6145^(odds n j)*n) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring

/-- If the indicated upper bound wins at H, some strict descent has
occurred by H. Earlier times respecting the lower slope cannot be it. -/
theorem drop_interval (r t J H : ℕ) (hn : 2048 ≤ r) (hj : J ≤ H)
    (hl : ∀ i ≤ J, 53*i ≤ 84*odds r i)
    (hu : 6145^(odds r H) < 2^H*2048^(odds r H)) :
    let n := r+2^H*t
    MeetsSmaller n ∧ (∀ i ≤ J, n ≤ shortcutStep^[i] n) ∧
      ∃ i ≤ H, J < i ∧ shortcutStep^[i] n < n := by
  let n := r+2^H*t
  have hn' : 2048 ≤ n := by dsimp [n]; omega
  have he : ∀ i ≤ J, n ≤ shortcutStep^[i] n := by
    intro i hi
    apply early
    rw [show odds n i = odds r i from odds_periodic r H t i (hi.trans hj)]
    exact hl i hi
  have hd : 6145^(odds n H) < 2^H*2048^(odds n H) := by
    rw [show odds n H = odds r H from odds_periodic r H t H le_rfl]
    exact hu
  refine ⟨?_,he,?_⟩
  · apply terminal_descent n 0 H H hn' le_rfl
    rw [←odds_residue _ _ _ le_rfl,←odds_add,zero_add]
    exact hd
  · by_contra! hf
    have hq : ∀ i ≤ H, n ≤ shortcutStep^[i] n := by
      intro i hi
      rcases le_or_gt i J with h|h
      · exact he i h
      · exact hf i hi h
    have hh := upper_before n H hn' (fun i hi => hq i hi.le)
    have ha := Nat.mul_lt_mul_of_pos_right hd (show 0 < n by omega)
    exact (not_lt_of_ge (Nat.mul_le_mul_left _ (hq H le_rfl))) (hh.trans_lt ha)

#print axioms split_index
#print axioms drop_interval
end CollatzConjecture.LiftedLateDescent
