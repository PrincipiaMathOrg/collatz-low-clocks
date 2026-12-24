import Collatz.Community.Ledger.HeightOneE4TensorPort

namespace CollatzConjecture.HeightOneE4ProductSelector
open HeightOneE4TensorPort

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable def term (n h : ℕ) : ℚ := 1 + charge n h / 3

theorem term_positive {n h : ℕ} (pn : 0 < n) : 0 < term n h := by
  have p := charge_pos n h pn
  unfold term
  positivity

/-- The valuation gap of three in the normalized E4 charge makes the shifted
factor a unit exactly outside the requested triadic cell. -/
theorem term_value {n h : ℕ} (pn : 0 < n) :
    padicValRat 3 (term n h) = min 0 (3 * ((h:ℤ) - multiplicity 3 n) - 1) := by
  have pc := charge_pos n h pn
  have v : padicValRat 3 (charge n h / 3) = 3 * ((h:ℤ) - multiplicity 3 n) - 1 := by
    rw [padicValRat.div pc.ne' (by norm_num), charge_value n h pn]
    rw [show padicValRat 3 (3:ℚ) = 1 from padicValRat.self (by decide)]
  have pos : (0:ℚ) < charge n h / 3 := by positivity
  have nz : (1:ℚ) + charge n h / 3 ≠ 0 := by linarith
  by_cases inside : 3^h ∣ n
  · have lo := (charge_selects n h pn).mpr inside
    rw [charge_value n h pn] at lo
    have lt : padicValRat 3 (charge n h / 3) < padicValRat 3 (1:ℚ) := by
      rw [v,padicValRat.one];omega
    have rev : charge n h / 3 + 1 ≠ 0 := by linarith
    rw [term, add_comm, padicValRat.add_eq_of_lt rev pos.ne' one_ne_zero lt,v,min_eq_right (by omega)]
  · have lo : 0 < padicValRat 3 (charge n h) := by
      by_contra! bad
      exact inside ((charge_selects n h pn).mp bad)
    rw [charge_value n h pn] at lo
    have lt : padicValRat 3 (1:ℚ) < padicValRat 3 (charge n h / 3) := by
      rw [v,padicValRat.one];omega
    rw [term, padicValRat.add_eq_of_lt nz one_ne_zero pos.ne' lt, padicValRat.one,min_eq_left (by omega)]

noncomputable def product {α : Type*} (degree cutoff : α → ℕ) : List α → ℚ
  | [] => 1
  | x :: xs => term (degree x) (cutoff x) * product degree cutoff xs

theorem product_positive {α : Type*} (degree cutoff : α → ℕ) (xs : List α)
    (p : ∀ x∈xs, 0 < degree x) : 0 < product degree cutoff xs := by
  induction xs with
  | nil => norm_num [product]
  | cons x xs ih =>
    exact mul_pos (term_positive (p x (by simp))) (ih (fun y hy => p y (List.mem_cons_of_mem _ hy)))

private theorem step_detect (h k r : ℤ) (hr : r ≤ 0) :
    min 0 (3*(h-k)-1) + r < 0 ↔ 3*(h-k) ≤ 0 ∨ r < 0 := by
  omega

theorem observed_iff {α : Type*} (degree cutoff : α → ℕ) (xs : List α)
    (p : ∀ x∈xs,0 < degree x) :
    padicValRat 3 (product degree cutoff xs) ≤ 0 ∧
      (padicValRat 3 (product degree cutoff xs) < 0 ↔ ∃ x∈xs, 3^(cutoff x) ∣ degree x) := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    have ps := fun y hy => p y (List.mem_cons_of_mem x hy)
    have px := p x (by simp)
    have ⟨tail, hit⟩ := ih ps
    have head := charge_selects (degree x) (cutoff x) px
    rw [charge_value _ _ px] at head
    rw [product, padicValRat.mul (term_positive px).ne' (product_positive degree cutoff xs ps).ne',
      term_value px]
    have bound : min 0 (3*((cutoff x:ℤ)-multiplicity 3 (degree x))-1) ≤ 0 := min_le_left _ _
    constructor
    · omega
    · have mem : (∃ y ∈ x::xs, 3^(cutoff y) ∣ degree y) ↔
          3^(cutoff x) ∣ degree x ∨ ∃ y∈xs, 3^(cutoff y)∣degree y := by
        constructor
        · rintro ⟨y,hy,ok⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inl ok
          · exact Or.inr ⟨y,hy,ok⟩
        · rintro (ok|⟨y,hy,ok⟩)
          · exact ⟨x,by simp,ok⟩
          · exact ⟨y,List.mem_cons_of_mem _ hy,ok⟩
      rw [mem,←hit,←head]
      exact step_detect _ _ _ tail

/-- A locally priced certificate at each accepted address settles the original
goal upon one negative valuation. Repeated and nested addresses are allowed. -/
theorem financed {α : Type*} {T : Prop} (degree cutoff : α → ℕ) (xs : List α)
    (p : ∀ x∈xs,0 < degree x) (paid : ∀ x∈xs, 3^(cutoff x) ∣ degree x → T)
    (detected : padicValRat 3 (product degree cutoff xs) < 0) : T := by
  obtain ⟨x,hx,ok⟩ := (observed_iff degree cutoff xs p).2.mp detected
  exact paid x hx ok

#print axioms term_value
#print axioms financed
end CollatzConjecture.HeightOneE4ProductSelector
