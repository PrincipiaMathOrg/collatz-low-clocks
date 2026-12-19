import Mathlib
namespace CollatzConjecture.WalletPoleGainTree

/-- Total ternary-cylinder measure counted with multiplicity at the first
    inverse-word crossing of a positive slope cap, through the indicated depth. -/
noncomputable def mass (cap : ℝ) : ℕ → ℝ → ℝ
  | 0, s => if s≤cap then 1 else 0
  | h+1, s => if s≤cap then 1 else mass cap h (2*s) + mass cap h (2*s/3)/3

theorem quadratic (h : ℕ) {cap s : ℝ} (_cp : 0≤cap) (sp : 0<s) :
    s^2*mass cap h s≤cap^2 := by
  induction h generalizing s with
  | zero =>
    simp only [mass]
    split_ifs with hit
    · rw [mul_one];exact pow_le_pow_left₀ sp.le hit _
    · rw [mul_zero];positivity
  | succ h ih =>
    simp only [mass]
    split_ifs with hit
    · rw [mul_one];exact pow_le_pow_left₀ sp.le hit _
    · have e:=ih (s:=2*s) (by positivity)
      have o:=ih (s:=2*s/3) (by positivity)
      linarith only [show s^2*(mass cap h (2*s)+mass cap h (2*s/3)/3)=
        (2*s)^2*mass cap h (2*s)/4+3*((2*s/3)^2*mass cap h (2*s/3))/4 by ring,e,o]

/-- At a record-low positive product, every earlier odd offset contributes at
    most one third to the normalized affine subtractand. -/
theorem record_offset {ι : Type*} (f : Finset ι) (ratios : ι → ℝ)
    (hit : ∀ i∈f, ratios i≤1) : (∑ i∈f,ratios i/3)≤(f.card:ℝ)/3 := by
  calc
    _ ≤ ∑ _i∈f,(1:ℝ)/3 := Finset.sum_le_sum (fun i hi=>by linarith [hit i hi])
    _ = _ := by simp;ring
theorem overshoot {s cap : ℝ} (prev : cap<s) : 2*cap/3<2*s/3 := by linarith
theorem horizon (g : ℕ) : (2:ℕ)^(g+3) * 2^(24*(g+3))≤3^(16*(g+3)) := by
  rw [pow_mul,pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by decide +kernel : (2:ℕ)*2^24≤3^16) _
#print axioms quadratic
#print axioms record_offset
#print axioms horizon
end CollatzConjecture.WalletPoleGainTree
