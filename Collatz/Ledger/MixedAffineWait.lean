import Collatz.Ledger.MixedResiduesMore

/-!
# The waiting time for two different odd slopes

At a date with slope difference S of exact binary valuation p > 0,
the intercept difference D after choosing bit r becomes
g_r (D + r S) / 2 provided the parities match. Here g_r is 1 or 3.
The cost below counts the waiting time including the differing letter.
-/
namespace CollatzConjecture.MixedAffine
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def Exact (p : ℕ) (S : ℤ) : Prop := (2:ℤ)^p ∣ S ∧ ¬(2:ℤ)^(p+1) ∣ S

def tick (p : ℕ) (D : ℤ) : ℝ := if (2:ℤ)^p ∣ D then 1 else 0

def waitCost (p : ℕ) (D : ℤ) : ℝ :=
  (∑ j ∈ Finset.range p, tick j D) + 2*tick p D

variable {p : ℕ} {S D : ℤ}

theorem tick0 (x : ℤ) : tick 0 x = 1 := by simp [tick]

theorem tick_le (p : ℕ) (D : ℤ) : tick p D ≤ 1 := by
  unfold tick
  split <;> norm_num

theorem wait_le (p : ℕ) (D : ℤ) : waitCost p D ≤ p+2 := by
  have t := Finset.sum_le_sum (s:=Finset.range p) (fun j _ => tick_le j D)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at t
  unfold waitCost
  linarith only [t,tick_le p D]

theorem wait_odd (hp : 0<p) (o : ¬(2:ℤ) ∣ D) : waitCost p D = 1 := by
  have z : ∀ j : ℕ, 0 < j → tick j D = 0 := by
    intro j h
    have t : ¬(2:ℤ)^j ∣ D := fun e => o ((dvd_pow_self 2 h.ne').trans e)
    simp [tick,t]
  rw [waitCost,z _ hp,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp)
    (fun j _ hj => z j (Nat.pos_of_ne_zero hj)),tick0]
  norm_num

theorem cancel_two (j : ℕ) (z : ℤ) :
    (2:ℤ)^(j+1) ∣ 2*z ↔ (2:ℤ)^j ∣ z := by
  rw [pow_succ',mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)]

theorem cancel_three (j : ℕ) (z : ℤ) :
    (2:ℤ)^j ∣ 3*z ↔ (2:ℤ)^j ∣ z := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    by_cases e : (2:ℤ) ∣ z
    · obtain ⟨y,rfl⟩:=e
      rw [show (3:ℤ)*(2*y)=2*(3*y) by ring,cancel_two,cancel_two,ih]
    have f : ¬(2:ℤ) ∣ 3*z := by omega
    have t : (2:ℤ) ∣ 2^(j+1) := dvd_pow_self 2 (by omega)
    exact iff_of_false (fun h => f (t.trans h)) (fun h => e (t.trans h))

theorem tick_step (j : ℕ) {z y g : ℤ} (u : g=1 ∨ g=3) (a : 2*y=g*z) :
    tick j y = tick (j+1) z := by
  have e : (2:ℤ)^j ∣ y ↔ (2:ℤ)^(j+1) ∣ z := by
    rw [←cancel_two,a]
    rcases u with rfl|rfl
    · rw [one_mul]
    exact cancel_three _ _
  simp only [tick,e]

theorem tick_add (j : ℕ) (s : (2:ℤ)^j ∣ S) :
    tick j (D+S) = tick j D := by
  have e : (2:ℤ)^j ∣ D+S ↔ (2:ℤ)^j ∣ D := by
    constructor
    · intro h
      simpa using dvd_sub h s
    · intro h
      exact dvd_add h s
  simp only [tick,e]

theorem tick_up (j : ℕ) (y : ℤ) :
    tick (j+1) (2^j*y) = if (2:ℤ) ∣ y then 1 else 0 := by
  have h : (2:ℤ)^j ≠ 0 := by positivity
  unfold tick
  simp only [pow_succ,mul_dvd_mul_iff_left h]

theorem top_split (s : Exact p S) (D : ℤ) :
    tick (p+1) D + tick (p+1) (D+S) = tick p D := by
  by_cases d : (2:ℤ)^p ∣ D
  · obtain ⟨x,rfl⟩:=d
    obtain ⟨⟨y,rfl⟩,u⟩:=s
    have h : (2:ℤ)^p≠0 := by positivity
    rw [pow_succ,mul_dvd_mul_iff_left h] at u
    rw [←mul_add,tick_up,tick_up,tick,ite_eq_left (dvd_mul_right _ _)]
    split_ifs <;> first | omega | norm_num
  have o : ¬(2:ℤ)^p ∣ D+S := fun t => d (by simpa using dvd_sub t s.1)
  have z : (2:ℤ)^p ∣ 2^(p+1) := pow_dvd_pow _ (by omega)
  have v : ¬(2:ℤ)^(p+1) ∣ D := fun t => d (z.trans t)
  have w : ¬(2:ℤ)^(p+1) ∣ D+S := fun t => o (z.trans t)
  simp [tick,d,v,w]

theorem sum_shift (p : ℕ) (x : ℤ) :
    (∑ j ∈ Finset.range p, tick (j+1) x) + 1 =
      (∑ j ∈ Finset.range p, tick j x) + tick p x := by
  rw [← Finset.sum_range_succ (fun j => tick j x), Finset.sum_range_succ',tick0]

theorem wait_step (s : Exact p S) {a b g k : ℤ}
    (g1 : g=1 ∨ g=3) (k1 : k=1 ∨ k=3)
    (e : 2*a=g*D) (f : 2*b=k*(D+S)) :
    waitCost p a + waitCost p b + 2 = 2*waitCost p D := by
  have l : (∑ j ∈ Finset.range p, tick j a) =
      ∑ j ∈ Finset.range p, tick (j+1) D :=
    Finset.sum_congr rfl (fun j _=>tick_step j g1 e)
  have r : (∑ j ∈ Finset.range p, tick j b) =
      ∑ j ∈ Finset.range p, tick (j+1) D := by
    refine Finset.sum_congr rfl (fun j hj=>?_ )
    rw [tick_step _ k1 f,tick_add]
    exact (pow_dvd_pow _ (Finset.mem_range.mp hj : j+1 ≤ p)).trans s.1
  unfold waitCost
  rw [l,r,tick_step _ g1 e,tick_step _ k1 f]
  linarith only [top_split s D,sum_shift p D]

#print axioms wait_step
#print axioms wait_odd
#print axioms wait_le
end
end CollatzConjecture.MixedAffine
