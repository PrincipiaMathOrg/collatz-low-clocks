import Collatz.Community.Ledger.OriginalMeetingClockDichotomy

/-!
# Uniqueness of an exact surviving terminal on a balanced meeting word

The ordinary lower map, the terminal affine formula, the literal row12210
source and the single ternary address bound the entire parameter t.
At the remaining source horizon h, its low h binary digits and its
ternary address already determine t. If the source horizon expires
before the head, there is at most one parent for those word parameters.
-/

namespace CollatzConjecture.BalancedMeetingAddressBounds

open Function

/-- The arithmetic and ordinary prefix data of a balanced composition.
The two word parameters and the initial affine intercept are fixed when
using the uniqueness theorem. -/
structure Receipt (M O q a B X t : ℕ) : Prop where
  parent_pos : 0 < B
  source_pos : 0 < X
  source_eq : 2*B=6561*X+6581
  lower_balance : 64*2^M ≤ 3^O
  upper_balance : 3^O ≤ 74*2^M
  slope : shortcutSlope M B=3^O
  intercept : 2^M*shortcutStep^[M] B=3^O*B+q
  terminal : 32768*t=2187*shortcutStep^[M] B+49218
  ternary : t ≡ a [MOD 3^(O+20)]

def remClock (M X : ℕ) := Nat.size X-(M+16)

theorem terminal_cap {M O q a B X t : ℕ} (r : Receipt M O q a B X t) :
    0 < t ∧ t ≤ 5*(B+2^M)+2 := by
  have mass := OriginalMeetingClockDichotomy.slope_upper M B
  rw [r.slope] at mass
  have ub := Nat.mul_le_mul_right (B+2^M) r.upper_balance
  have scaled : 2^M*shortcutStep^[M] B ≤ 2^M*(74*(B+2^M)) := by
    calc _ ≤ _ := mass
      _ ≤ _ := ub
      _ = _ := by ring
  have limit := Nat.le_of_mul_le_mul_left scaled (by positivity)
  have term := r.terminal
  omega

private theorem power_budget {M O : ℕ} (rate : 64*2^M ≤ 3^O) :
    2^(M+32) ≤ 3^(O+20) := by
  have grow := Nat.mul_le_mul_right (3^20) rate
  rw [pow_add,pow_add]
  calc 2^M*2^32 ≤ 2^M*(64*3^20) := Nat.mul_le_mul_left _ (by decide)
    _ = 64*2^M*3^20 := by ring
    _ ≤ _ := grow

/-- The product address already exceeds the whole permitted terminal
range, even if the remaining source clock is zero. -/
theorem whole_range {M O q a B X t : ℕ} (r : Receipt M O q a B X t) :
    t < 2^(remClock M X)*3^(O+20) := by
  let h:=remClock M X
  let z:=2^(M+16+h)
  have len : Nat.size X ≤ M+16+h := by dsimp [h,remClock];omega
  have xb : X < z := Nat.size_le.mp len
  have zp : 0<z := by dsimp [z];positivity
  have mp : 2^M ≤ z := Nat.pow_le_pow_right (by decide) (by omega)
  have parent := r.source_eq
  have maxT := (terminal_cap r).2
  have small : t < 65536*z := by omega
  have power := Nat.mul_le_mul_left (2^h) (power_budget r.lower_balance)
  have eq : 65536*z=2^h*2^(M+32) := by
    dsimp [z]
    rw [←pow_add,show h+(M+32)=(M+16+h)+16 by omega,pow_add (2:ℕ) (M+16+h) 16]
    norm_num [Nat.mul_comm]
  change t < 2^h*3^(O+20)
  exact (small.trans_eq eq).trans_le power

/-- For a full-sized source the saved terminal is close enough in
ordinary size for an independent prefix to fund every surviving suffix. -/
theorem full_source_bounds {M O q a B X t : ℕ} (r : Receipt M O q a B X t)
    (long : M+16 ≤ Nat.size X) :
    2^(remClock M X) ≤ X ∧ t < 65536*X ∧ 36*X<B := by
  have len : Nat.size X=M+16+remClock M X := by unfold remClock;omega
  have xm : 2^M ≤ X := Nat.lt_size.mp (by omega)
  have xh : 2^(remClock M X) ≤ X := Nat.lt_size.mp (by omega)
  have par := r.source_eq
  have xp := r.source_pos
  have hi := (terminal_cap r).2
  exact ⟨xh,by omega,by omega⟩

theorem unique {M O q a B X t D Z s : ℕ} (r : Receipt M O q a B X t)
    (r' : Receipt M O q a D Z s) (clock : remClock M X=remClock M Z)
    (binary : t-1 ≡ s-1 [MOD 2^(remClock M X)]) : t=s ∧ B=D := by
  have tp := (terminal_cap r).1
  have sp := (terminal_cap r').1
  have same : t ≡ s [MOD 2^(remClock M X)] := by
    simpa only [Nat.sub_add_cancel tp,Nat.sub_add_cancel sp] using binary.add_right 1
  have cp : (2^(remClock M X)).Coprime (3^(O+20)) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have full := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨same,r.ternary.trans r'.ternary.symm⟩
  have cap := whole_range r'
  rw [←clock] at cap
  have eq := full.eq_of_lt_of_lt (whole_range r) cap
  have fst := r.terminal
  have snd := r'.terminal
  have targets : shortcutStep^[M] B=shortcutStep^[M] D := by omega
  have low := r.intercept
  rw [targets,r'.intercept] at low
  exact ⟨eq,Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^O) (by omega)⟩

/-- The fixed point of the 22-step expanding block bounds the number
of admissible repetitions, even when the physical source is smaller
than the eventual head length. -/
theorem repetition_limit {B y z u : ℕ} (bp : 0<B)
    (starter : 32768*y=81*B+5462)
    (rep : 2^(22*u)*(588665*z+4947833)=4782969^u*(588665*y+4947833)) :
    22*u ≤ B.log2+24 := by
  have cop : (2^(22*u)).Coprime (4782969^u) :=
    ((by decide : Nat.Coprime 2 4782969).pow_left _).pow_right _
  have dv : 2^(22*u)∣4782969^u*(588665*y+4947833) := ⟨_,rep.symm⟩
  have small := Nat.le_of_dvd (by positivity : 0<588665*y+4947833)
    (cop.dvd_of_dvd_mul_left dv)
  have upper : 588665*y+4947833≤2^23*B := by norm_num;omega
  have high : B<2^(B.log2+1) := (Nat.log2_lt bp.ne').mp (Nat.lt_succ_self _)
  have cap : 2^(22*u)<2^(B.log2+24) := by
    calc _ ≤ _ := small.trans upper
      _ < 2^23*2^(B.log2+1) := Nat.mul_lt_mul_of_pos_left high (by positivity)
      _ = _ := by rw [←pow_add];congr 1;omega
  exact ((Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp cap).le

#print axioms whole_range
#print axioms full_source_bounds
#print axioms unique
#print axioms repetition_limit

end CollatzConjecture.BalancedMeetingAddressBounds
