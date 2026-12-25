import Mathlib

namespace CollatzConjecture.PowerPairedLog

noncomputable section

/-- Laurent monomials of controlled degree, nonnegative at −1, and
integral at the three endpoints needed for clearing denominators. -/
structure Term (N : ℕ) (a : ℝ) (m : ℤ) : Prop where
  size : m.natAbs ≤ N
  sign : 0 ≤ a*(-1)^m
  value : ∀ x : ℝ, x = 6 ∨ x = 8 ∨ x = 9 → ∃ z : ℤ, a*x^m = z

inductive Rep (N : ℕ) : (ℝ → ℝ) → Prop where
  | mono {a m} (h : Term N a m) : Rep N (fun x => a*x^m)
  | add {f g} (u : Rep N f) (v : Rep N g) : Rep N (fun x => f x + g x)
  | eq {f g} (u : Rep N f) (e : ∀ x : ℝ, x ≠ 0 → f x = g x) : Rep N g

variable {N M : ℕ} {f g : ℝ → ℝ} {a b : ℝ} {m r : ℤ}

theorem Term.mul (u : Term N a m) (v : Term M b r) : Term (N+M) (a*b) (m+r) := by
  constructor
  · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add u.size v.size)
  · rw [zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0), mul_mul_mul_comm]
    exact mul_nonneg u.sign v.sign
  · intro x hx
    obtain ⟨i,hi⟩ := u.value x hx
    obtain ⟨j,hj⟩ := v.value x hx
    have nz : x ≠ 0 := by rcases hx with rfl|rfl|rfl <;> norm_num
    exact ⟨i*j, by rw [zpow_add₀ nz, mul_mul_mul_comm, hi, hj, Int.cast_mul]⟩

theorem Rep.left (u : Term N a m) (v : Rep M g) :
    Rep (N+M) (fun x => a*x^m*g x) := by
  induction v with
  | mono w =>
    exact (Rep.mono (u.mul w)).eq fun x hx => by rw [zpow_add₀ hx, mul_mul_mul_comm]
  | add _ _ i j => exact (i.add j).eq fun x _ => by rw [mul_add]
  | eq _ e i => exact i.eq fun x hx => by rw [e x hx]

theorem Rep.mul (u : Rep N f) (v : Rep M g) : Rep (N+M) (fun x => f x*g x) := by
  induction u with
  | mono w => exact Rep.left w v
  | add _ _ i j => exact (i.add j).eq fun x _ => by rw [add_mul]
  | eq _ e i => exact i.eq fun x hx => by rw [e x hx]

theorem Rep.pow (u : Rep N f) (n : ℕ) : Rep (N*n) (fun x => (f x)^n) := by
  induction n with
  | zero =>
    have t : Term 0 1 0 := ⟨by decide, by norm_num, fun x _ => ⟨1, by norm_num⟩⟩
    rw [Nat.mul_zero]
    exact (Rep.mono t).eq fun x _ => by simp
  | succ n ih =>
    rw [Nat.mul_succ]
    exact (ih.mul u).eq fun x _ => by rw [pow_succ]

theorem Rep.cont (u : Rep N f) {x : ℝ} (hx : x ≠ 0) : ContinuousAt f x := by
  induction u with
  | mono _ => fun_prop (disch := exact Or.inl hx)
  | add _ _ i j => exact i.add j
  | eq _ e i =>
    apply i.congr
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    exact e t ht

end

#print axioms Term.mul
#print axioms Rep.mul
#print axioms Rep.pow
#print axioms Rep.cont
end CollatzConjecture.PowerPairedLog
