import Collatz.Ledger.HLScopeTerminal

/-!
# Bounding later renewal parameters after the first successful transfer
-/

namespace CollatzConjecture.HLScopeDecay

open HLScopeFilter HLPriority HLScopeRange HLScopeTerminal
open HLScopeCommon (pos_shift unb_shift score_shift)

variable {x e : Seq} {U D V d : ℕ} {z : ℝ}

def Strong (U D : ℕ) (e : Seq) : Prop := ∀ i, date e i+U+D ≤ date e (i+U)
def Weak (V d : ℕ) (e : Seq) : Prop := ∀ i, date e (i+V) ≤ date e i+V+d

theorem Strong.grow (s : Strong U D e) (k : ℕ) : (U+D)*k ≤ date e (U*k) := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [Nat.mul_succ,Nat.mul_succ]
    have := s (U*k)
    omega

theorem Strong.lower (s : Strong U D e) (hx : Marks x e) (pu : 0 < U) (b : Bounded e) :
    Lower U D e := by
  refine ⟨b,(U+D)*U,fun n => ?_⟩
  have h := Nat.mod_lt n pu
  have t := Nat.mod_add_div n U
  have v := (s.grow (n/U)).trans (hx.inc.monotone (Nat.mul_div_le n U))
  calc
    (U+D)*n ≤ (U+D)*(U*(n/U)+U) := Nat.mul_le_mul_left _ (by omega)
    _ = U*((U+D)*(n/U)) + (U+D)*U := by ring
    _ ≤ U*date e n + (U+D)*U :=
      Nat.add_le_add_right (Nat.mul_le_mul_left U v) _

theorem Strong.positive (s : Strong U D e) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) : 2^(U+D) ≤ 3^U := by
  by_contra! bad
  have h : (1:ℝ) < 2^(U+D)/3^U := by
    rw [one_lt_div (by positivity : 0 < (3:ℝ)^U)]
    exact_mod_cast bad
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (shortcutLimitScore (x 0)) h
  rw [div_pow,lt_div_iff₀ (by positivity),← pow_mul,← pow_mul,mul_comm] at hk
  have le : 1 ≤ shortcutLimitScore (x (U*k)) :=
    le_trans (by exact_mod_cast (show 1 ≤ x (U*k) from pos_shift hx _))
      (shortcutLimitScore_ge_start (pos_shift hx _) (unb_shift hx u _))
  rw [score_shift hx u,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at le
  exact (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (s.grow k)).trans le)) hk

theorem Weak.cap (w : Weak V d e) (k : ℕ) : date e (V*k) ≤ (V+d)*k := by
  induction k with
  | zero => simp [date]
  | succ k h =>
    rw [Nat.mul_succ,Nat.mul_succ]
    have := w (V*k)
    omega

theorem Weak.ratio (w : Weak V d e) (l : Lower U D e) : D*V ≤ U*d := by
  obtain ⟨_,C,c⟩ := l
  have a := c (V*(C+1))
  have b := Nat.mul_le_mul_left U (w.cap (C+1))
  by_contra! bad
  have h : (U*d+1)*(C+1) ≤ D*V*(C+1) := Nat.mul_le_mul_right (C+1) bad
  nlinarith only [a,b,h]

theorem small (hz : 0 < z) (h : z^U < 2^D) :
    ∃ N, ∀ u d : ℕ, N ≤ u → D*u ≤ U*(d+1) → z^u/2^d < 1/2 := by
  have a : 1 < (2:ℝ)^D/z^U := (one_lt_div (by positivity)).mpr h
  obtain ⟨N,n⟩ := pow_unbounded_of_one_lt ((4:ℝ)^U) a
  refine ⟨N,fun u d t w => ?_⟩
  have r := n.trans_le (pow_le_pow_right₀ a.le t)
  rw [div_pow,lt_div_iff₀ (by positivity)] at r
  have k : (2*z^u)^U*2^U < ((2:ℝ)^d)^U*2^U := by
    calc
      (2*z^u)^U*2^U = 4^U*(z^U)^u := by
        rw [mul_pow,show (4:ℝ)=2*2 by norm_num,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm u U]
        ring
      _ < ((2:ℝ)^D)^u := r
      _ ≤ ((2:ℝ)^d)^U*2^U := by
        rw [← pow_mul,← pow_mul,← pow_add]
        apply pow_le_pow_right₀ (by norm_num)
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm U d] at w
        exact w
  have q : 2*z^u < 2^d := by
    by_contra! v
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) v U) (by positivity))) k
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem cutoff (hz : 0 < z) (h : z^U < 2^D) :
    ∃ N, ∀ u j d : ℕ, N ≤ u → D*(u+j) ≤ U*(d+1) →
      z^u/2^d + z^(u+j)/2^(d+1) < 1 := by
  obtain ⟨N,m⟩ := small hz h
  refine ⟨N,fun u j d t b => ?_⟩
  have v := m u d t ((Nat.mul_le_mul_left D (Nat.le_add_right u j)).trans b)
  have w := m (u+j) (d+1) (by omega)
    (b.trans (Nat.mul_le_mul_left U (Nat.le_succ _)))
  linarith

#print axioms Strong.lower
#print axioms Strong.positive
#print axioms Weak.ratio
#print axioms cutoff

end CollatzConjecture.HLScopeDecay
