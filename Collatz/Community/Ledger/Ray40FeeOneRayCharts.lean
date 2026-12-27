import Collatz.Community.Ledger.Row314RayWord

namespace CollatzConjecture.Ray40FeeOneRayCharts

open DirectFortyReceipts (helper)
open private affine_residue from Collatz.Community.Ledger.Row314RayWord

private theorem affine_chart (a s b h : ℕ) (odd : Odd s) (small : b<2^h) :
    ∃ r q, r<2^h ∧ ∀ u, a+s*(r+2^h*u)=b+2^h*(q+s*u) := by
  obtain ⟨r, lt, phase⟩ := affine_residue a s b h odd
  have eq : (a+s*r)%2^h = b := by
    simpa only [Nat.mod_eq_of_lt small] using (phase r).2 (Nat.mod_eq_of_lt lt)
  refine ⟨r,(a+s*r)/2^h,lt,?_⟩
  intro u
  have base : a+s*r=b+2^h*((a+s*r)/2^h) := by
    simpa only [eq] using (Nat.mod_add_div (a+s*r) (2^h)).symm
  calc
    _ = (a+s*r)+2^h*(s*u) := by ring
    _ = (b+2^h*((a+s*r)/2^h))+2^h*(s*u) := congrArg (fun x => x+2^h*(s*u)) base
    _ = _ := by ring

/-- Lift any specified dyadic q-cylinder to the actual ray-40 chart,
    preserving positivity of the parameter stride and oddness of the
    residual q-parameter stride. -/
theorem ray_chart (k h r : ℕ) (positive : 0<k) (small : r<2^h) :
    ∃ v₀ vS w₀ wS q₀ qS : ℕ, 0<vS ∧ Odd qS ∧
      ∀ u, helper (v₀+vS*u)=1+4^k*(w₀+wS*u) ∧
        3^k*(w₀+wS*u)=r+2^h*(q₀+qS*u) := by
  let S : ℕ := 31381059609
  have odd : Odd S := ⟨15690529804,rfl⟩
  have four : (2:ℕ)^(2*k)=4^k := by rw [pow_mul]; rfl
  have firstPos : 1<(2:ℕ)^(2*k) := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨a,p,_,ha⟩ := affine_chart 8938342108 S 1 (2*k) odd firstPos
  rw [four] at ha
  let qS := 3^k*S
  have qOdd : Odd qS := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow.mul odd
  obtain ⟨b,t,_,hb⟩ := affine_chart (3^k*p) qS r h qOdd small
  refine ⟨a+4^k*b,4^k*2^h,p+S*b,S*2^h,t,qS,
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _),qOdd,?_⟩
  intro u
  have index : a+4^k*b+(4^k*2^h)*u = a+4^k*(b+2^h*u) := by ring
  have aux : p+S*b+(S*2^h)*u = p+S*(b+2^h*u) := by ring
  rw [index,aux]
  constructor
  · exact ha (b+2^h*u)
  · calc
      _ = 3^k*p+qS*(b+2^h*u) := by dsimp only [qS]; ring
      _ = _ := hb u

end CollatzConjecture.Ray40FeeOneRayCharts
