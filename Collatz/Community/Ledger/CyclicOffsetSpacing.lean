import Mathlib

/-! The all-period offset-spacing argument of Joshua Alsalihi, findings
n-0886a9ca25. Formalization GPT-6.1-Sol. This is the generic arithmetic core;
actual arbitrary-prefix Collatz applications are separate consumers. -/
namespace CollatzConjecture.CyclicOffsetSpacing
set_option autoImplicit false

private theorem telescope_dvd (A B g : ℤ) (v : ℕ → ℤ)
    (h : ∀ i, g ∣ B*v (i+1)-A*v i) (t : ℕ) :
    g ∣ B^t*v t-A^t*v 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
      have h1 : g ∣ B^t*(B*v (t+1)-A*v t) := dvd_mul_of_dvd_right (h t) _
      have h2 : g ∣ A*(B^t*v t-A^t*v 0) := dvd_mul_of_dvd_right ih _
      convert dvd_add h1 h2 using 1
      rw [pow_succ]
      ring

theorem phase_difference_dvd (A B g : ℤ) (n : ℕ) (x b : ℕ → ℤ)
    (hperiod : ∀ i, x (i+n)=x i)
    (hrec : ∀ i, B*x (i+1)=A*x i+b i)
    (hres : ∀ i j, g ∣ b i-b j)
    (hcop : IsCoprime g (B^n-A^n)) (i j : ℕ) : g ∣ x i-x j := by
  let v := fun t => x (i+t)-x (j+t)
  have hv : ∀ t, g ∣ B*v (t+1)-A*v t := by
    intro t
    have h1 := hrec (i+t)
    have h2 := hrec (j+t)
    convert hres (i+t) (j+t) using 1
    dsimp [v]
    simp only [Nat.add_assoc] at *
    linear_combination h1-h2
  have he := telescope_dvd A B g v hv n
  have hp : v n=v 0 := by simpa only [v, Nat.add_zero] using congrArg₂ (·-·) (hperiod i) (hperiod j)
  rw [hp] at he
  apply hcop.dvd_of_dvd_mul_left
  convert he using 1
  dsimp [v]
  ring

theorem order_preserved (A B g lo hi : ℤ) (x b : ℕ → ℤ)
    (hA : 0 < A) (hg : 0 < g)
    (hrec : ∀ i, B*x (i+1)=A*x i+b i)
    (hb : ∀ i, lo ≤ b i ∧ b i ≤ hi)
    (hspan : hi-lo ≤ g*(B-A))
    (hdiv : ∀ i j, g ∣ x i-x j) (i j : ℕ) (hx : x i ≤ x j) :
    x (i+1) ≤ x (j+1) := by
  by_contra hn
  have hpos : 0 < x (i+1)-x (j+1) := by omega
  have hgap : g ≤ x (i+1)-x (j+1) := Int.le_of_dvd hpos (hdiv _ _)
  have hB : 0 < B := by
    have hnonneg : 0 ≤ hi-lo := by have hh:=hb 0;omega
    nlinarith
  have h1 := hrec i
  have h2 := hrec j
  have h3 := hb i
  have h4 := hb j
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr hx),
    mul_le_mul_of_nonneg_left hgap hB.le]

theorem periodic_order_constant (n : ℕ) (hn : 0 < n) (x : ℕ → ℤ)
    (hperiod : ∀ i, x (i+n)=x i)
    (horder : ∀ i j, x i ≤ x j → x (i+1) ≤ x (j+1)) :
    ∀ i j, x i=x j := by
  have hadj : ∀ i, x i=x (i+1) := by
    intro i
    rcases le_total (x i) (x (i+1)) with hi | hi
    · have hm : Monotone (fun t => x (i+t)) := by
        apply monotone_nat_of_le_succ
        intro t
        induction t with
        | zero => simpa using hi
        | succ t ih =>
            simpa only [Nat.add_assoc, Nat.succ_eq_add_one] using horder _ _ ih
      have hh := hm (show 1≤n by omega)
      dsimp only at hh
      rw [hperiod] at hh
      simpa using le_antisymm hi hh
    · have hm : Antitone (fun t => x (i+t)) := by
        apply antitone_nat_of_succ_le
        intro t
        induction t with
        | zero => simpa using hi
        | succ t ih =>
            simpa only [Nat.add_assoc, Nat.succ_eq_add_one] using horder _ _ ih
      have hh := hm (show 1≤n by omega)
      dsimp only at hh
      rw [hperiod] at hh
      simpa using le_antisymm hh hi
  have hzero : ∀ i, x i=x 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact (hadj i).symm.trans ih
  exact fun i j => (hzero i).trans (hzero j).symm

/-- All phases coincide, including equality in the offset-spread bound. -/
theorem constant_of_spacing (A B g lo hi : ℤ) (n : ℕ) (x b : ℕ → ℤ)
    (hn : 0 < n) (hA : 0 < A) (hg : 0 < g)
    (hperiod : ∀ i, x (i+n)=x i)
    (hrec : ∀ i, B*x (i+1)=A*x i+b i)
    (hb : ∀ i, lo ≤ b i ∧ b i ≤ hi)
    (hspan : hi-lo ≤ g*(B-A))
    (hres : ∀ i j, g ∣ b i-b j)
    (hcop : IsCoprime g (B^n-A^n)) : ∀ i j, x i=x j := by
  apply periodic_order_constant n hn x hperiod
  apply order_preserved A B g lo hi x b hA hg hrec hb hspan
  exact phase_difference_dvd A B g n x b hperiod hrec hres hcop

#print axioms constant_of_spacing
end CollatzConjecture.CyclicOffsetSpacing
