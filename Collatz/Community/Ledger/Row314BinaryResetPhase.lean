import Collatz.Community.Ledger.Row314H2ResetRefinement

/-! A small admissible reset with a prescribed binary endpoint phase. -/
namespace CollatzConjecture.Row314BinaryResetPhase

open Function
open private affine_hit affine_growth iterate_odd_run iterate_even_run clock_pow_mod9
  unit_of_mod9_factor from Collatz.Community.Ledger.Row314H2ResetEndpoint
open private shortcut_slope_odd shortcut_iterate_le
  from Collatz.Community.Ledger.Row314H2ResetRefinement

private theorem odd_slope (a b e j r : ℕ) (oddB : Odd b) (rBound : r < 2 ^ j) :
    ∃ v₀ depth clock : ℕ, 0 < v₀ ∧ ∀ z : ℕ,
      let x := a + b * (v₀ + 2 ^ depth * z)
      let y := (shortcutStep^[clock]) x
      0 < y ∧ y % 9 = 1 ∧ y % 2 ^ j = r ∧ 2 ^ e * y < x + 1 := by
  let q := (e + 6) / 6
  let k := 6 * q + 3
  have enough : e + 4 ≤ k := by dsimp [k, q]; omega
  have kPos : 0 < k := by dsimp [k]; omega
  let p : ℕ := 2 ^ k
  let d : ℕ := 2 ^ (k + j)
  let m : ℕ := 2 ^ (k + j + 2)
  have pLarge : 1 < p := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) kPos.ne'
  have dShape : d = p * 2 ^ j := by dsimp [d,p]; rw [pow_add]
  have mShape : m = 4 * d := by dsimp [m,d]; rw [pow_add]; ring
  have mPos : 0 < m := by dsimp [m]; positivity
  have targetLt : 1 + p*r < d := calc
    _ < p*(r+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ _ := by rw [dShape]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt rBound)
  obtain ⟨u₀, smallU, rawInverse⟩ := affine_hit 0 9 (k+j) (1+p*r) (by decide)
  have inverse : 9*u₀ ≡ 1+p*r [MOD d] := by simpa only [zero_add] using rawInverse
  obtain ⟨v, _, congruent⟩ := affine_hit (a+1) b (k+j+2) (4*u₀) oddB
  have low : 4*u₀ < m := by rw [mShape]; exact Nat.mul_lt_mul_of_pos_left smallU (by decide)
  refine ⟨v+m,k+j+2,k+2,by omega,?_⟩
  intro z
  let x := a + b*(v+m+m*z)
  have xMod : x+1 ≡ 4*u₀ [MOD m] := by
    change a+b*(v+m+m*z)+1 ≡ 4*u₀ [MOD m]
    rw [Nat.add_right_comm, affine_growth]
    exact congruent.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right m _))
  have xRem : (x+1)%m = 4*u₀ := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt low] using xMod
  let u := u₀+d*((x+1)/m)
  have xFactor : x+1=4*u := calc
    _ = 4*u₀+m*((x+1)/m) := by
      conv_lhs => rw [← Nat.mod_add_div (x+1) m]
      rw [xRem]
    _ = _ := by dsimp only [u]; rw [mShape]; ring
  have uMod : u ≡ u₀ [MOD d] := by
    dsimp [u]
    simpa only [Nat.add_zero] using
      (Nat.ModEq.refl u₀).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d ((x+1)/m)))
  have nineMod := ((Nat.ModEq.refl 9).mul uMod).trans inverse
  have remainder : (9*u)%d = 1+p*r := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt targetLt] using nineMod
  let h := 9*u/d
  let y := r+2^j*h
  have yFactor : 9*u = 1+p*y := calc
    _ = (9*u)%d + d*h := (Nat.mod_add_div ..).symm
    _ = _ := by rw [remainder,dShape]; dsimp [y]; ring
  have uPos : 0 < u := by
    by_contra! hzero
    rw [show u=0 by omega, Nat.mul_zero] at yFactor
    omega
  have yPos : 0 < y := by
    by_contra! hzero
    rw [show y=0 by omega, Nat.mul_zero] at yFactor
    omega
  have beginning : (shortcutStep^[2]) x = 9*u-1 := by
    have start : x=4*u-1 := by omega
    simpa only [start, show (2 : ℕ)^2=4 by decide, show (3 : ℕ)^2=9 by decide]
      using iterate_odd_run 2 u uPos
  have clockEq : (shortcutStep^[k+2]) x=y := by
    rw [iterate_add_apply, beginning, yFactor, Nat.add_comm 1, Nat.add_sub_cancel]
    exact iterate_even_run k y
  have unit : y%9 = 1 :=
    unit_of_mod9_factor yFactor (Nat.mod_eq_zero_of_dvd (dvd_mul_right 9 u)) (clock_pow_mod9 q)
  have phase : y % 2^j = r := by
    change (r+2^j*h)%2^j = r
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt rBound]
  have scale : 2^e*9 ≤ p := calc
    _ ≤ 2^e*16 := Nat.mul_le_mul_left _ (by decide)
    _ = (2:ℕ)^(e+4) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) enough
  have price : 2^e*y < x+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 9)
    calc
      _ = 2^e*9*y := by ring
      _ ≤ p*y := Nat.mul_le_mul_right y scale
      _ < 9*u := by omega
      _ ≤ 9*(x+1) := by rw [xFactor]; omega
  change 0 < (shortcutStep^[k+2]) x ∧ _ ∧ _ ∧ _
  rw [clockEq]
  exact ⟨yPos,unit,phase,price⟩

/-- A common affine refinement with a fixed clock, arbitrary binary
endpoint phase, and arbitrary power-of-two contraction. -/
theorem affine_reset_phase (a b e j r : ℕ) (bPos : 0 < b) (rBound : r < 2 ^ j) :
    ∃ v₀ depth clock : ℕ, 0 < v₀ ∧ ∀ z : ℕ,
      let x := a+b*(v₀+2^depth*z)
      let y := (shortcutStep^[clock]) x
      0 < y ∧ y%9=1 ∧ y%2^j=r ∧ 2^e*y<x+1 := by
  obtain ⟨L, m, oddM, rfl⟩ := Nat.exists_eq_two_pow_mul_odd bPos.ne'
  let a' := (shortcutStep^[L]) a
  let b' := shortcutSlope L a * m
  have oddB' : Odd b' := (shortcut_slope_odd L a).mul oddM
  obtain ⟨v₀, depth, k, vPos, every⟩ := odd_slope a' b' (e+L) j r oddB' rBound
  refine ⟨v₀,depth,k+L,vPos,?_⟩
  intro z
  let v := v₀+2^depth*z
  let x := a+(2^L*m)*v
  let x' := a'+b'*v
  let y := (shortcutStep^[k]) x'
  have transport : (shortcutStep^[L]) x=x' := by
    dsimp [x,x',a',b']
    rw [Nat.mul_assoc (2^L),shortcutIterate_add_pow,Nat.mul_assoc]
  have clockEq : (shortcutStep^[k+L]) x=y := by rw [iterate_add_apply,transport]
  obtain ⟨yp,yu,phase,small⟩ := every z
  have bound : x'+1 ≤ 2^L*(x+1) := by
    rw [← transport,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (shortcut_iterate_le L x) (Nat.succ_le_of_lt (by positivity))
  have cost : 2^e*y < x+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a := (2 : ℕ)^L)
    calc
      _ = (2 : ℕ)^(e+L)*y := by rw [pow_add]; ring
      _ < x'+1 := small
      _ ≤ _ := bound
  change 0 < (shortcutStep^[k+L]) x ∧ _ ∧ _ ∧ _
  rw [clockEq]
  exact ⟨yp,yu,phase,cost⟩

theorem affine_reset_row314 (a b e : ℕ) (bPos : 0 < b) :
    ∃ v₀ depth clock : ℕ, 0 < v₀ ∧ ∀ z : ℕ,
      let x := a+b*(v₀+2^depth*z)
      let y := (shortcutStep^[clock]) x
      0 < y ∧ y%576=82 ∧ 2^e*y<x+1 := by
  obtain ⟨v₀,depth,clock,vPos,all⟩ := affine_reset_phase a b e 6 18 bPos (by decide)
  refine ⟨v₀,depth,clock,vPos,?_⟩
  intro z
  obtain ⟨pos,unit,bin,fee⟩ := all z
  change ((shortcutStep^[clock]) (a+b*(v₀+2^depth*z)))%64=18 at bin
  exact ⟨pos,by omega,fee⟩

#print axioms affine_reset_phase
#print axioms affine_reset_row314
end CollatzConjecture.Row314BinaryResetPhase
