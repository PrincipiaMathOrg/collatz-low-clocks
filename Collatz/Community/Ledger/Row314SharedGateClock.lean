import Collatz.Community.Ledger.ThreeOriginalPrices

/-! The shared helper at the aligned row-224 companion of a row-314 parent
gives a variable-clock comparison of two signed-centre towers. -/
namespace CollatzConjecture.Row314SharedGateClock

open Function TriplingNineStackedThree ThreeOriginalPrices

private theorem lap5 (z : ℕ) (hz : 1 ≤ z) :
    shortcutStep^[3] (8*z-5) = 9*z-5 := by
  rw [show 8*z-5 = 3+2^3*(z-1) by omega, shortcutIterate_add_pow,
    show shortcutStep^[3] 3 = 4 by decide, show shortcutSlope 3 3 = 9 by decide]
  omega

private theorem enter17 (z : ℕ) (hz : 6 ≤ z) :
    shortcutStep^[3] (8*z-46) = 3*z-17 := by
  rw [show 8*z-46 = 2+2^3*(z-6) by omega, shortcutIterate_add_pow,
    show shortcutStep^[3] 2 = 1 by decide, show shortcutSlope 3 2 = 3 by decide]
  omega

private theorem lap17 (z : ℕ) (hz : 1 ≤ z) :
    shortcutStep^[11] (2^11*z-17) = 3^7*z-17 := by
  rw [show 2^11*z-17 = 2031+2^11*(z-1) by omega, shortcutIterate_add_pow,
    show shortcutStep^[11] 2031 = 2170 by decide,
    show shortcutSlope 11 2031 = 2187 by decide]
  omega

private theorem iterate5 (t x : ℕ) (hx : 1 ≤ x) :
    shortcutStep^[3*t] (2^(3*t)*x-5) = 3^(2*t)*x-5 := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [show 3*(t+1)=3*t+3 by omega, iterate_add_apply]
    have hstep : 2^(3*t+3)*x=8*(2^(3*t)*x) := by rw [pow_add]; ring
    rw [hstep, lap5 _ (Nat.succ_le_iff.mpr (by positivity))]
    rw [show 9*(2^(3*t)*x)=2^(3*t)*(9*x) by ring, ih _ (by omega)]
    rw [show 2*(t+1)=2*t+2 by omega, pow_add]
    congr 1
    ring

private theorem iterate17 (t x : ℕ) (hx : 1 ≤ x) :
    shortcutStep^[11*t] (2^(11*t)*x-17) = 3^(7*t)*x-17 := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [show 11*(t+1)=11*t+11 by omega, iterate_add_apply]
    have hstep : 2^(11*t+11)*x=2^11*(2^(11*t)*x) := by rw [pow_add]; ring
    rw [hstep, lap17 _ (Nat.succ_le_iff.mpr (by positivity))]
    rw [show 3^7*(2^(11*t)*x)=2^(11*t)*(3^7*x) by ring, ih _ (by omega)]
    rw [show 7*(t+1)=7*t+7 by omega, pow_add]
    congr 1
    ring

private theorem iterate_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (s x : ℕ) : P x ↔ P (shortcutStep^[s] x) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => rw [iterate_succ_apply]; exact (hp x).trans (ih _)

/-- The gate compares two different signed-centre towers at input-dependent
clocks while keeping the cofactor fixed. -/
theorem gate_iff_towers {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    (x n t d u e : ℕ) (hn : 0 < n)
    (hl : x = 2^(3*t+d)*n) (hu : x = 8*(2^(11*u+e)*n)) :
    (P (3*x-5) ↔ P (9*(3*x-5)-1)) ↔
      (P (3^(2*t+1)*2^d*n-5) ↔ P (3^(7*u+4)*2^e*n-17)) := by
  have huPos : 1 ≤ 2^(11*u+e)*n := Nat.succ_le_iff.mpr (by positivity)
  have bleft : 3*x-5 = 2^(3*t)*(3*2^d*n)-5 := by
    rw [hl, pow_add]
    congr 1
    ring
  have bright : 9*(3*x-5)-1=8*(27*2^(11*u+e)*n)-46 := by
    rw [hu, show 8*(27*2^(11*u+e)*n)=216*(2^(11*u+e)*n) by ring]
    omega
  have lstep : shortcutStep^[3*t] (3*x-5) = 3^(2*t+1)*2^d*n-5 := by
    rw [bleft, iterate5 _ _ (Nat.succ_le_iff.mpr (by positivity))]
    rw [show 3^(2*t)*(3*2^d*n)=3^(2*t+1)*2^d*n by rw [pow_succ]; ring]
  have rstep : shortcutStep^[11*u+3] (9*(3*x-5)-1) = 3^(7*u+4)*2^e*n-17 := by
    rw [iterate_add_apply, bright, enter17 _ (by rw [Nat.mul_assoc]; omega)]
    have hx : 3*(27*2^(11*u+e)*n)=2^(11*u)*(3^4*2^e*n) := by rw [pow_add]; ring
    rw [hx, iterate17 _ _ (Nat.succ_le_iff.mpr (by positivity))]
    rw [show 3^(7*u)*(3^4*2^e*n)=3^(7*u+4)*2^e*n by rw [pow_add]; ring]
  have left := iterate_label hp (3*t) (3*x-5)
  have right := iterate_label hp (11*u+3) (9*(3*x-5)-1)
  rw [lstep] at left
  rw [rstep] at right
  rw [left, right]

private theorem grade_factors (x j n t d u e : ℕ) (h : 4*x = 2^j*n)
    (hl : j = 3*t+d+2) (hu : j = 11*u+e+5) :
    x = 2^(3*t+d)*n ∧ x = 8*(2^(11*u+e)*n) := by
  constructor
  · rw [hl, show 2^(3*t+d+2)*n=4*(2^(3*t+d)*n) by rw [pow_add]; ring] at h
    omega
  · rw [hu, show 2^(11*u+e+5)*n=32*(2^(11*u+e)*n) by rw [pow_add]; ring] at h
    omega

theorem literal_gate_not_integral (k c : ℕ) :
    16*c+140 ≠ 3*(82+288*k) := by omega

/-- The shared helper at the aligned companion is the smaller row-303
parent with constant 37 and stride 162. -/
theorem gate_price (k j n : ℕ) (hj : 6 ≤ j) (h : 56+216*k = 2^j*n) :
    16*(37+162*k)+146 = 9*(82+288*k) ∧ (37+162*k)%144 = 91 ∧
      rank (37+162*k) < rank (82+288*k) := by
  have hd : 64 ∣ 56+216*k := by
    rw [h]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) hj) n
  have row : (37+162*k)%144 = 91 := by omega
  refine ⟨by ring, row, ?_⟩
  rw [rank_bottom _ (Or.inr (Or.inl row)), rank_bottom _ (Or.inr (Or.inr (by omega)))]
  omega

/-- The original induction hypothesis at row 314 buys the tower
comparison at the shared helper of the aligned companion. -/
theorem towers_of_original_below {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k j n t d u e : ℕ) (hj : 6 ≤ j) (hn : 0 < n)
    (h : 56+216*k = 2^j*n) (hl : j = 3*t+d+2) (hu : j = 11*u+e+5)
    (below : TriplingAgreementBelowWith rank P (82+288*k)) :
    P (3^(2*t+1)*2^d*n-5) ↔ P (3^(7*u+4)*2^e*n-17) := by
  let x := 14+54*k
  have hx : 4*x = 2^j*n := by dsimp [x]; omega
  have hg := grade_factors x j n t d u e hx hl hu
  have hq : P (3*x-5) ↔ P (9*(3*x-5)-1) := by
    have ex : 3*x-5=37+162*k := by dsimp [x]; omega
    rw [ex]
    exact below (37+162*k) (by omega) (by omega) (gate_price k j n hj h).2.2
  exact (gate_iff_towers hp x n t d u e hn hg.1 hg.2).mp hq

theorem native_gate_price (k x : ℕ) (hx : 4*x = 56+72*k) (hd : 16 ∣ x) :
    16*(3*x-5)+140 = 3*(244+288*k) ∧ (3*x-5)%144 = 91 ∧
      rank (3*x-5) < rank (244+288*k) := by
  have xlarge : 14 ≤ x := by omega
  have hr : (3*x-5)%144=91 := by omega
  refine ⟨by omega, hr, ?_⟩
  rw [rank_bottom _ (Or.inr (Or.inl hr)), rank_bottom _ (Or.inl (by omega))]
  omega

/-- The same tower gate purchased directly from the row-224 caller. -/
theorem towers_of_native224_below {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    (k j n t d u e : ℕ) (hj : 6 ≤ j) (hn : 0 < n)
    (h : 56+72*k = 2^j*n) (hl : j = 3*t+d+2) (hu : j = 11*u+e+5)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (3^(2*t+1)*2^d*n-5) ↔ P (3^(7*u+4)*2^e*n-17) := by
  let x := 2^(j-2)*n
  have hx : 4*x = 56+72*k := by
    rw [h, show j = (j-2)+2 by omega, pow_add]
    dsimp [x]
    ring
  have hd : 16 ∣ x := dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) (by omega : 4 ≤ j-2)) n
  have hg := grade_factors x j n t d u e (hx.trans h) hl hu
  exact (gate_iff_towers hp x n t d u e hn hg.1 hg.2).mp
    (below (3*x-5) (by omega) (by omega) (native_gate_price k x hx hd).2.2)

#print axioms gate_iff_towers
#print axioms towers_of_original_below
#print axioms towers_of_native224_below

end CollatzConjecture.Row314SharedGateClock
