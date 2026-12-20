import Collatz.Community.Ledger.OneFamilyCashIntegerTail

namespace CollatzConjecture.OneFamilyCashCycleOptimal

open OneFamilyCashIntegerTail (IntegerTail InFiveCycle potential potential_ge
  integer_tail_potential integer_tail_cycle)

def bonus (m : ℕ) : ℕ := if m=5 then 0 else if m=7 then 1 else 2

private def Safe (m : ℕ) : Prop := 5≤m ∧ m≠6 ∧ m≠8

private theorem safe_double {a : ℕ} (h : Safe a) : Safe (2*a) := by
  obtain ⟨size,_,_⟩ := h
  exact ⟨by omega,by omega,by omega⟩

private theorem safe_odd {a n : ℕ} (h : Safe a) (step : 3*n=2*a+1) : Safe n := by
  obtain ⟨size,_,_⟩ := h
  exact ⟨by omega,by omega,by omega⟩

private theorem tail_safe {h j a z : ℕ} (tail : IntegerTail h j a z) (safe : Safe a) :
    Safe z := by
  induction tail with
  | nil => exact safe
  | double _ ih => exact ih (safe_double safe)
  | odd step _ ih => exact ih (safe_odd safe step)

private theorem safe_cycle {m : ℕ} (cycle : InFiveCycle m) : Safe m := by
  rcases cycle with rfl|rfl|rfl <;> unfold Safe <;> decide

private theorem scale_cycle {m : ℕ} (cycle : InFiveCycle m) :
    potential m=11025*2^bonus m := by
  rcases cycle with rfl|rfl|rfl <;> decide +kernel

private theorem min_potential {m : ℕ} (safe : Safe m) : 11025≤potential m := by
  obtain ⟨size,_,_⟩ := safe
  by_cases atFive : m=5
  · subst m
    decide
  · have square : 6^2≤m^2 := Nat.pow_le_pow_left (by omega) 2
    have mul := Nat.mul_le_mul_left 400 square
    exact (by omega : 11025≤400*m^2).trans (potential_ge m)

private theorem off_min_potential {m : ℕ} (safe : Safe m) (off : ¬InFiveCycle m) :
    2*11025<potential m := by
  obtain ⟨size,notSix,notEight⟩ := safe
  have notFive : m≠5 := fun hit => off (.inl hit)
  have notSeven : m≠7 := fun hit => off (.inr (.inl hit))
  have large : 9≤m := by omega
  have square := Nat.pow_le_pow_left large 2
  have mul := Nat.mul_le_mul_left 400 square
  exact (by omega : 2*11025<400*m^2).trans_le (potential_ge m)

theorem odds_bound {h j m z : ℕ}
    (cycle : InFiveCycle m) (tail : IntegerTail h j m z) : j≤2*h+bonus m := by
  have safe := safe_cycle cycle
  have h2 : 2≤m := Nat.le_trans (by decide) safe.1
  have lower := min_potential (tail_safe tail safe)
  have inequality : (2:ℕ)^j*11025≤2^(2*h+bonus m)*11025 := calc
    2^j*11025 ≤ 2^j*potential z := Nat.mul_le_mul_left _ lower
    _ ≤ 4^h*potential m := (integer_tail_potential tail h2).2
    _ = 2^(2*h+bonus m)*11025 := by
      rw [scale_cycle cycle,pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
      ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_of_mul_le_mul_right inequality (by decide))

theorem odds_loss_off_cycle {h j m z : ℕ}
    (cycle : InFiveCycle m) (tail : IntegerTail h j m z) (off : ¬InFiveCycle z) :
    j+2≤2*h+bonus m := by
  have safe := safe_cycle cycle
  have h2 : 2≤m := Nat.le_trans (by decide) safe.1
  have lower := off_min_potential (tail_safe tail safe) off
  have inequality : (2:ℕ)^(j+1)*11025<2^(2*h+bonus m)*11025 := calc
    2^(j+1)*11025 = 2^j*(2*11025) := by rw [pow_succ]; ring
    _ < 2^j*potential z := Nat.mul_lt_mul_of_pos_left lower (Nat.two_pow_pos _)
    _ ≤ 4^h*potential m := (integer_tail_potential tail h2).2
    _ = 2^(2*h+bonus m)*11025 := by
      rw [scale_cycle cycle,pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
      ring
  have power : (2:ℕ)^(j+1)<2^(2*h+bonus m) :=
    Nat.lt_of_mul_lt_mul_right inequality
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp power

/-- All available D moves can be spent on the signed five cycle, with the
initial zero-D odd leg determined by the entry vertex. -/
theorem optimal_tail {m : ℕ} (cycle : InFiveCycle m) (h : ℕ) :
    IntegerTail h (2*h+bonus m) m 5 := by
  have atFive := integer_tail_cycle h
  have atSeven : IntegerTail h (2*h+1) 7 5 := .odd (by decide) atFive
  have atTen : IntegerTail h (2*h+2) 10 5 := by
    rw [show 2*h+2=2*h+1+1 by omega]
    exact .odd (by decide) atSeven
  rcases cycle with rfl|rfl|rfl
  · exact atFive
  · exact atSeven
  · exact atTen

def Cash (wallet H j : ℕ) : Prop := wallet*2^(j+H)<3^j

private theorem cash_more_odds {wallet H j J : ℕ} (paid : Cash wallet H j) (more : j≤J) :
    Cash wallet H J := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le more
  unfold Cash at paid ⊢
  have lt := Nat.mul_lt_mul_of_pos_right paid (Nat.two_pow_pos a)
  have scale : (2:ℕ)^a≤3^a := Nat.pow_le_pow_left (by decide) _
  have addr : wallet*2^(j+a+H)=(wallet*2^(j+H))*2^a := by
    rw [show j+a+H=j+H+a by omega,pow_add]
    ring
  calc
    wallet*2^(j+a+H) = (wallet*2^(j+H))*2^a := addr
    _ < 3^j*2^a := lt
    _ ≤ 3^j*3^a := Nat.mul_le_mul_left _ scale
    _ = 3^(j+a) := (pow_add _ _ _).symm

private theorem cash_one_lap {wallet base h j : ℕ} (paid : Cash wallet (base+h) j) :
    Cash wallet (base+(h+1)) (j+2) := by
  unfold Cash at paid ⊢
  have addr : j+2+(base+(h+1))=j+(base+h)+3 := by omega
  calc
    wallet*2^(j+2+(base+(h+1))) = (wallet*2^(j+(base+h)))*2^3 := by
      rw [addr,pow_add]
      ring
    _ < 3^j*2^3 := Nat.mul_lt_mul_of_pos_right paid (by decide)
    _ ≤ 3^j*3^2 := Nat.mul_le_mul_left _ (by decide)
    _ = 3^(j+2) := (pow_add _ _ _).symm

private theorem cash_fill_laps {wallet base h H J : ℕ} (paid : Cash wallet (base+h) (J+2*h))
    (more : h≤H) : Cash wallet (base+H) (J+2*H) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le more
  clear more
  induction n with
  | zero => exact paid
  | succ n ih =>
    rw [show J+2*(h+n.succ)=J+2*(h+n)+2 by omega]
    exact cash_one_lap ih

/-- For the exact exponential cash test, an arbitrary legal integer suffix
cannot improve on completing all available cycles. -/
theorem suffix_cash_iff {m : ℕ} (cycle : InFiveCycle m) (wallet base j₀ limit : ℕ) :
    (∃ h j z, h≤limit ∧ IntegerTail h j m z ∧ Cash wallet (base+h) (j₀+j)) ↔
      Cash wallet (base+limit) (j₀+2*limit+bonus m) := by
  constructor
  · rintro ⟨h,j,z,cap,tail,paid⟩
    have range := odds_bound cycle tail
    have upgraded : Cash wallet (base+h) (j₀+bonus m+2*h) :=
      cash_more_odds paid (by omega)
    have exactLimit := cash_fill_laps upgraded cap
    rw [show j₀+2*limit+bonus m=j₀+bonus m+2*limit by omega]
    exact exactLimit
  · intro buy
    refine ⟨limit,2*limit+bonus m,5,le_rfl,optimal_tail cycle limit,?_⟩
    simpa only [Nat.add_assoc] using buy

theorem low_tau_fractional_budget {b tau f m : ℕ} (cycle : InFiveCycle m)
    (clock : tau≤b) (room : f+20≤tau)
    (low : 3042*tau≤1800*b+42075)
    (possible : ∃ h j z, h≤tau-20-f ∧ IntegerTail h j m z ∧
      Cash (4*196609) (b-tau+f+h) (tau-f+j)) :
    27*f<tau+6+9*bonus m := by
  have full := (suffix_cash_iff cycle (4*196609) (b-tau+f) (tau-f) (tau-20-f)).mp possible
  unfold Cash at full
  have linear := OneFamilyCashIntegerTail.cash_exponent_inequality full
  omega

#print axioms odds_bound
#print axioms odds_loss_off_cycle
#print axioms optimal_tail
#print axioms suffix_cash_iff
#print axioms low_tau_fractional_budget
end CollatzConjecture.OneFamilyCashCycleOptimal
