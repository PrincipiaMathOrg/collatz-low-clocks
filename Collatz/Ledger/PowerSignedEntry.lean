import Collatz.Ledger.MixedResiduesMore

/-!
# Exponent bound at every integer entry into three negative cycles

On magnitudes of negative starts, U(m)=-T(-m). We use only natural
arithmetic. We make no claim that every trajectory enters one of the
three cycles. The finite calculation stops at magnitude 35. The theorem
handles every entry time and every starting magnitude.
-/
namespace CollatzConjecture.PowerSignedEntry
open Function
set_option maxRecDepth 64000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

def U (m : ℕ) := if m%2=0 then m/2 else 3*m/2

def atTime : ℕ → ℕ → ℕ
  | 0, m => m
  | a+1, m => atTime a (U m)

def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | a+1, m => m%2 + odds a (U m)

def Cycle (r p i : ℕ) := (r=1 ∧ p=1 ∧ i=1) ∨ (r=5 ∧ p=3 ∧ i=2) ∨
  (r=17 ∧ p=11 ∧ i=7)

variable {a m r p i n w : ℕ}

theorem clock (a b m : ℕ) : atTime (a+b) m = atTime b (atTime a m) := by
  induction a generalizing m with
  | zero => simp [atTime]
  | succ a ih => simp only [Nat.succ_add, atTime, ih]

theorem count (a b m : ℕ) : odds (a+b) m = odds a m + odds b (atTime a m) := by
  induction a generalizing m with
  | zero => simp [odds,atTime]
  | succ a ih => simp only [Nat.succ_add, odds, atTime, ih, Nat.add_assoc]

theorem loop (c : Cycle r p i) : atTime p r=r ∧ odds p r=i := by
  rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem laps (c : Cycle r p i) (q : ℕ) :
    atTime (p*q) r=r ∧ odds (p*q) r=i*q := by
  induction q with
  | zero => simp [atTime,odds]
  | succ q ih =>
    rw [Nat.mul_succ,Nat.mul_succ,clock,count,ih.1,ih.2,(loop c).1,(loop c).2]
    exact ⟨rfl,rfl⟩

/-- Complementary starting points have the same shortcut parity until the
specified binary precision has been used. -/
theorem lift (e : n+m=2^a*w) :
    (shortcutStep^[a]) n + atTime a m = 3^(odds a m)*w := by
  induction a generalizing m n w with
  | zero => simpa [atTime,odds] using e
  | succ a ih =>
    rw [pow_succ,Nat.mul_assoc] at e
    have step : shortcutStep n + U m = 2^a * (3^(m%2)*w) := by
      have eq : n+m=2*(2^a*w) := by rw [e]; ring
      unfold shortcutStep U
      simp only [Nat.even_iff]
      rcases show m%2=0 ∨ m%2=1 by omega with b|b
      · rw [b,pow_zero,one_mul]
        split_ifs <;> omega
      have nn : n%2=1 := by omega
      rw [ite_eq_right (show ¬n%2=0 by omega),ite_eq_right (show ¬m%2=0 by omega),b,pow_one,
        Nat.mul_left_comm (2^a)]
      have j : (3*n+1)/2=3*(n/2)+2 := by omega
      have k : 3*m/2=3*(m/2)+1 := by omega
      have l : n/2+m/2+1=2^a*w := by omega
      rw [j,k,←l]
      ring
    rw [iterate_succ_apply,atTime,odds,ih step,pow_add]
    ring

theorem scaled (a m : ℕ) : 2^(odds a m)*m ≤ 2^a*atTime a m := by
  induction a generalizing m with
  | zero => simp [odds,atTime]
  | succ a ih =>
    have h : 2^(m%2)*m ≤ 2*U m := by
      unfold U
      rcases show m%2=0 ∨ m%2=1 by omega with b|b
      · rw [b,pow_zero]
        split <;> omega
      rw [b,pow_one]
      split <;> omega
    rw [odds,atTime,pow_add,pow_succ]
    calc
      _ = 2^(odds a (U m))*(2^(m%2)*m) := by ring
      _ ≤ 2^(odds a (U m))*(2*U m) := Nat.mul_le_mul_left _ h
      _ = 2*(2^(odds a (U m))*U m) := by ring
      _ ≤ 2*(2^a*atTime a (U m)) := Nat.mul_le_mul_left _ (ih (U m))
      _ = _ := by ring

private def Check (r p i : ℕ) :=
  atTime 33 r=r ∧ p*odds 33 r=i*33 ∧
  ((List.range 36).all fun m =>
    decide (atTime (12+33) m=atTime 12 m) &&
    (List.range 45).all fun a => decide (atTime a m=r → p*odds a m ≤ i*a)) = true

private instance (r p i : ℕ) : Decidable (Check r p i) := by unfold Check; infer_instance

private theorem checked (c : Cycle r p i) : Check r p i := by
  rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

private theorem small (c : Cycle r p i) (low : m<36) (hit : atTime a m=r) :
    p*odds a m ≤ i*a := by
  obtain ⟨_,t,q⟩:=checked c
  obtain ⟨looped,base⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp q m (List.mem_range.mpr low))
  have turn:=of_decide_eq_true looped
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases l : a<45
    · exact of_decide_eq_true (List.all_eq_true.mp base a (List.mem_range.mpr l)) hit
    obtain ⟨z,e⟩:=Nat.exists_eq_add_of_le (show 12+33 ≤ a by omega)
    have back : atTime (a-33) m=r := by
      rw [e,clock,turn] at hit
      rw [show a-33=12+z by omega,clock]
      exact hit
    have h:=ih (a-33) (by omega) back
    conv_lhs => rw [show a=a-33+33 by omega,count,back,Nat.mul_add,t]
    rw [show i*a=i*(a-33)+i*33 by rw [←Nat.mul_add,Nat.sub_add_cancel (by omega : 33 ≤ a)]]
    exact Nat.add_le_add_right h _

private theorem expansion (c : Cycle r p i) (high : 36 ≤ m) :
    2^(p*(m%2))*m^i ≤ 2^i*(U m)^i := by
  rcases show m%2=0 ∨ m%2=1 by omega with b|b
  · rw [b,mul_zero,pow_zero,one_mul,←mul_pow,show 2*U m=m by unfold U; split <;> omega]
  have q : 2^p*36^i ≤ (107:ℕ)^i := by
    rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel
  have g : 107*m ≤ 36*(2*U m) := by unfold U; split <;> omega
  rw [b,mul_one]
  apply Nat.le_of_mul_le_mul_left _ (show 0<(36:ℕ)^i by positivity)
  calc
    _ = (2^p*36^i)*m^i := by ring
    _ ≤ (107*m)^i := by rw [mul_pow]; exact Nat.mul_le_mul_right _ q
    _ ≤ (36*(2*U m))^i := Nat.pow_le_pow_left g i
    _ = _ := by rw [mul_pow,mul_pow]

private theorem prefixBound (c : Cycle r p i) (endLow : atTime a m<36) :
    ∃ b, b ≤ a ∧ atTime b m<36 ∧
      2^(p*odds b m)*m^i ≤ 2^(i*b)*(atTime b m)^i := by
  induction a generalizing m with
  | zero => exact ⟨0,le_rfl,endLow,by simp [odds,atTime]⟩
  | succ a ih =>
    by_cases low : m<36
    · exact ⟨0,Nat.zero_le _,low,by simp [odds,atTime]⟩
    have s:=expansion c (le_of_not_gt low)
    obtain ⟨b,h,l,v⟩:=ih (m:=U m) endLow
    refine ⟨b+1,Nat.succ_le_succ h,l,?_⟩
    rw [atTime,odds,Nat.mul_add,Nat.mul_succ,pow_add,pow_add]
    calc
      _ = 2^(p*odds b (U m))*(2^(p*(m%2))*m^i) := by ring
      _ ≤ 2^(p*odds b (U m))*(2^i*(U m)^i) := Nat.mul_le_mul_left _ s
      _ = 2^i*(2^(p*odds b (U m))*(U m)^i) := by ring
      _ ≤ 2^i*(2^(i*b)*(atTime b (U m))^i) := Nat.mul_le_mul_left _ v
      _ = _ := by ring

/-- A signed entry never needs more complete reverse periods than
the available time. This is independent of any upper bound on a. -/
theorem bound (c : Cycle r p i) (hit : atTime a m=r) : p*odds a m ≤ i*a := by
  by_cases low : m<36
  · exact small c low hit
  have final : atTime a m<36 := by
    rw [hit]
    rcases c with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> decide
  obtain ⟨b,l,near,h⟩:=prefixBound c final
  have first : p*odds b m ≤ i*b := by
    have x:=Nat.pow_le_pow_left (show atTime b m ≤ m by omega) i
    have y:=(h.trans (Nat.mul_le_mul_left _ x))
    have mp : 0 < m := by omega
    have z:=Nat.le_of_mul_le_mul_right y (pow_pos mp i)
    exact le_of_not_gt (fun no => (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) no).not_ge z)
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le l
  rw [clock] at hit
  rw [count,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add first (small c near hit)

#print axioms laps
#print axioms lift
#print axioms scaled
#print axioms bound
end CollatzConjecture.PowerSignedEntry
