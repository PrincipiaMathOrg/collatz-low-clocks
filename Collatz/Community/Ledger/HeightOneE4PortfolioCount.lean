import Collatz.Community.Ledger.HeightOneE4TensorPort

namespace CollatzConjecture.HeightOneE4PortfolioCount
open HeightOneE4TensorPort

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

noncomputable def factor (n h : ℕ) : ℚ :=
  3 * (3 + charge n h) / (9 + charge n h)

theorem positive_factor (n h : ℕ) (pn : 0 < n) : 0 < factor n h := by
  have p := charge_pos n h pn
  unfold factor
  positivity

/-- Each of the two coordinates is a positive linear combination of the
level-three E4 coefficient ports. -/
theorem coordinates (n h : ℕ) (pn : 0 < n) :
    factor n h =
      (9*delta n + 3*((3:ℚ)^(3*(h+1))*coeff n)) /
      (9*delta n + (3:ℚ)^(3*(h+1))*coeff n) := by
  have ⟨c,d⟩ := positive pn
  have z : 9*delta n + (3:ℚ)^(3*(h+1))*coeff n ≠ 0 := by positivity
  unfold factor charge
  field_simp <;> ring

theorem factor_value (n h : ℕ) (pn : 0 < n) :
    padicValRat 3 (factor n h) = if 3^h ∣ n then 1 else 0 := by
  have p := charge_pos n h pn
  have a : (3:ℚ) + charge n h ≠ 0 := by positivity
  have b : (9:ℚ) + charge n h ≠ 0 := by positivity
  have va : padicValRat 3 (3:ℚ) = 1 := padicValRat.self (by decide)
  have vb : padicValRat 3 (9:ℚ) = 2 := by
    rw [show (9:ℚ) = 3*3 by norm_num, padicValRat.mul (by norm_num) (by norm_num),va]
    all_goals decide
  rw [factor,padicValRat.div (mul_ne_zero (by norm_num) a) b,
    padicValRat.mul (by norm_num) a,va]
  by_cases hit : 3^h∣n
  · have low := (charge_selects n h pn).mpr hit
    have rev3 : charge n h + 3 ≠ 0 := by positivity
    have rev9 : charge n h + 9 ≠ 0 := by positivity
    rw [if_pos hit,add_comm (3:ℚ) _,add_comm (9:ℚ) _,
      padicValRat.add_eq_of_lt rev3 p.ne' (by norm_num) (by omega),
      padicValRat.add_eq_of_lt rev9 p.ne' (by norm_num) (by omega)]
    omega
  · have high : 2 < padicValRat 3 (charge n h) := by
      have bad : ¬padicValRat 3 (charge n h) ≤ 0 := fun z => hit ((charge_selects n h pn).mp z)
      rw [charge_value _ _ pn] at bad ⊢
      omega
    rw [if_neg hit,padicValRat.add_eq_of_lt a (by norm_num) p.ne' (by omega),
      padicValRat.add_eq_of_lt b (by norm_num) p.ne' (by omega),va,vb]
    all_goals decide

noncomputable def product {α : Type*} (n h : α → ℕ) : List α → ℚ
  | [] => 1
  | x :: xs => factor (n x) (h x) * product n h xs

def count {α : Type*} (n h : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => (if 3^(h x) ∣ n x then 1 else 0) + count n h xs

theorem exact_count {α : Type*} (n h : α → ℕ) (xs : List α)
    (p : ∀ x∈xs,0 < n x) :
    0 < product n h xs ∧ padicValRat 3 (product n h xs) = (count n h xs : ℤ) := by
  induction xs with
  | nil => simp [product,count]
  | cons x xs ih =>
    obtain ⟨pos,tail⟩ := ih (fun y hy => p y (List.mem_cons_of_mem x hy))
    have px := p x (by simp)
    have fp := positive_factor (n x) (h x) px
    constructor
    · exact mul_pos fp pos
    · rw [product,padicValRat.mul fp.ne' pos.ne',factor_value _ _ px,tail,count]
      by_cases yes : 3^(h x) ∣ n x <;> simp [yes]

theorem funded {α : Type*} {T : Prop} (n h : α → ℕ) (xs : List α)
    (p : ∀ x∈xs,0 < n x) (licenses : ∀ x∈xs, 3^(h x) ∣ n x → T)
    (obs : 0 < padicValRat 3 (product n h xs)) : T := by
  rw [(exact_count n h xs p).2] at obs
  have find {ys : List α} (hp : 0 < count n h ys) : ∃ y∈ys, 3^(h y) ∣ n y := by
    induction ys with
    | nil => simp [count] at hp
    | cons x ys ih =>
      by_cases ac : 3^(h x) ∣ n x
      · exact ⟨x,by simp,ac⟩
      · simp [count,ac] at hp
        obtain ⟨y,hy,ok⟩ := ih hp
        exact ⟨y,List.mem_cons_of_mem _ hy,ok⟩
  obtain ⟨x,hx,ok⟩ := find (ys:=xs) (by exact_mod_cast obs)
  exact licenses x hx ok

#print axioms coordinates
#print axioms exact_count
#print axioms funded
end CollatzConjecture.HeightOneE4PortfolioCount
