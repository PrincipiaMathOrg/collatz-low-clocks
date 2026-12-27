import Collatz.Ledger.MixedResiduesMore

/-! A two-sided purchase in B05. The arithmetic comparisons are unconditional.
The budget interface is abstract, with the three necessary tariff bounds explicit. -/
namespace CollatzConjecture.Axis36TwoHelpers
open Function
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

def Q (P : ℕ → Prop) (x : ℕ) : Prop := P x ↔ P (9*x-1)
variable {P : ℕ → Prop}

private theorem lift (a m b n h k : ℕ) (diva : 2^h ∣ m) (divb : 2^k ∣ n)
    (eq : shortcutStep^[h] a = shortcutStep^[k] b)
    (rate : shortcutSlope h a * (m / 2^h) = shortcutSlope k b * (n / 2^k))
    (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ) :
    P (a+m*u) ↔ P (b+n*u) := by
  have follow (t x : ℕ) : P x ↔ P (shortcutStep^[t] x) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  have E : shortcutStep^[h] (a+m*u) = shortcutStep^[k] (b+n*u) := by
    rw [show m*u = 2^h*(m/2^h*u) by rw [← Nat.mul_assoc,Nat.mul_div_cancel' diva],
        show n*u = 2^k*(n/2^k*u) by rw [← Nat.mul_assoc,Nat.mul_div_cancel' divb],
        shortcutIterate_add_pow,shortcutIterate_add_pow,eq]
    simp only [← Nat.mul_assoc,rate]
  exact (follow h _).trans (E ▸ (follow k _).symm)
def B (u : ℕ) : ℕ := 911931634450+990677827584*u
def C (u : ℕ) : ℕ := 596969447669120818+648518346341351424*u
def D (u : ℕ) : ℕ := 1790908343007362866+1945555039024054272*u

theorem cross (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (hc : Q P (C u)) (hd : Q P (D u)) : Q P (B u) := by
  unfold Q at *
  unfold B C D at *
  rw [show 9*(911931634450+990677827584*u)-1=8207384710049+8916100448256*u by omega]
  rw [show 9*(596969447669120818+648518346341351424*u)-1=5372725029022087361+5836665117072162816*u by omega] at hc
  rw [show 9*(1790908343007362866+1945555039024054272*u)-1=16118175087066265793+17509995351216488448*u by omega] at hd
  have z0 := lift 911931634450 990677827584 596969447669120818 648518346341351424 24 56 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have z1 := lift 5372725029022087361 5836665117072162816 16118175087066265793 17509995351216488448 56 56 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  have z2 := lift 1790908343007362866 1945555039024054272 8207384710049 8916100448256 56 24 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) inv u
  exact z0.trans (hc.trans (z1.trans (hd.symm.trans z2)))

theorem costs (u : ℕ) : C u < 2^30*B u ∧ D u < 2^30*B u := by
  unfold B C D
  norm_num
  omega

theorem buy (inv : ∀ z, P z ↔ P (shortcutStep z)) (u : ℕ)
    (W : ℕ → ℕ) (K : ℕ) (positive : 0 < K)
    (buyer : K*2^30*B u ≤ W (B u))
    (left : W (C u) ≤ K*C u) (right : W (D u) ≤ K*D u)
    (below : ∀ c, 0 < c → c%9=1 → W c < W (B u) → Q P c) :
    Q P (B u) := by
  have fund (c : ℕ) (p : 0 < c) (r : c%9=1) (cap : W c ≤ K*c)
      (size : c < 2^30*B u) : Q P c := by
    apply below c p r
    apply lt_of_lt_of_le _ buyer
    rw [Nat.mul_assoc]
    exact lt_of_le_of_lt cap (Nat.mul_lt_mul_of_pos_left size positive)
  exact cross inv u
    (fund _ (by unfold C; omega) (by unfold C; omega) left (costs u).1)
    (fund _ (by unfold D; omega) (by unfold D; omega) right (costs u).2)

#print axioms buy
end CollatzConjecture.Axis36TwoHelpers
