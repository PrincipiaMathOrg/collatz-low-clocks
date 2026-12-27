import Collatz.Community.Ledger.DirectFortyReceipts

namespace CollatzConjecture.Ray40FeeOneMargins

open Row314CostedPointed (K)
open DirectFortyReceipts (helper tOf)

/-- Physical small-odd buyer on the actual t = 1 + 8v chart. -/
abbrev c (v : ℕ) := 17833634335+13947137604*tOf v

theorem physical (v : ℕ) : 9*c v+5 = 32*helper v := by
  unfold c tOf helper
  omega

private theorem grows (p a b M k₀ : ℕ)
    (seed : p*(a*3^k₀+b) ≤ M*4^k₀) (k : ℕ) (start : k₀ ≤ k) :
    p*(a*3^k+b) ≤ M*4^k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le start
  clear start
  induction r with
  | zero => exact seed
  | succ r ih =>
    rw [show k₀+(r+1) = (k₀+r)+1 by omega, pow_succ, pow_succ]
    have grow : a*(3^(k₀+r)*3)+b ≤ 4*(a*3^(k₀+r)+b) := by
      rw [←Nat.mul_assoc]
      omega
    calc
      _ ≤ p*(4*(a*3^(k₀+r)+b)) := Nat.mul_le_mul_left _ grow
      _ = 4*(p*(a*3^(k₀+r)+b)) := Nat.mul_left_comm _ _ _
      _ ≤ 4*(M*4^(k₀+r)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

private theorem coarse_seed : 9*K*(1*3^1+1) ≤ (32*7^117)*4^1 := by decide +kernel
private theorem sharp_seed : 9*K*(9*3^1+29) ≤ (32*128*7^116)*4^1 := by decide +kernel
private theorem direct_seed : 9*K*(9*3^779+29) ≤ (32*128*7^0)*4^779 := by decide +kernel

theorem coarse (k : ℕ) (start : 1 ≤ k) : 9*K*(3^k+1) ≤ 32*4^k*7^117 := by
  rw [Nat.mul_right_comm 32 (4^k) (7^117)]
  simpa only [one_mul] using grows _ _ _ _ _ coarse_seed k start

theorem sharp (k : ℕ) (start : 1 ≤ k) : 9*K*(9*3^k+29) ≤ 32*128*4^k*7^116 := by
  rw [Nat.mul_right_comm (32*128) (4^k) (7^116)]
  exact grows _ _ _ _ _ sharp_seed k start

theorem direct (k : ℕ) (start : 779 ≤ k) : 9*K*(9*3^k+29) ≤ 32*128*4^k*7^0 := by
  rw [Nat.mul_right_comm (32*128) (4^k) (7^0)]
  exact grows _ _ _ _ _ direct_seed k start

private theorem mul_exchange (a b c d : ℕ) : (a*b)*(c*d) = (c*a)*(b*d) := by
  ac_rfl

/-- A scaled bound on the starting endpoint pays the terminal from c,
    the actual physical value of the small odd helper. -/
theorem absolute {v k w n s A D E : ℕ} (positive : 0<s)
    (addr : helper v = 1+4^k*w) (growth : 7^n*E ≤ D)
    (startCap : s*D ≤ A*w) (margin : 9*K*A ≤ 32*s*4^k*7^n) :
    K*E < c v := by
  have c_id : 9*c v = 27+32*4^k*w := by
    have remove_offset {a b : ℕ} (eq : a+5 = 32+b) : a=27+b := by
      clear growth startCap margin addr positive
      omega
    apply remove_offset
    calc
      _ = 32*helper v := physical v
      _ = _ := by rw [addr, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  have scaled : (s*7^n)*((9*K)*E) ≤ (s*7^n)*(32*4^k*w) := by
    calc
      _ = (9*K)*(s*(7^n*E)) := by
        rw [mul_exchange s (7^n) (9*K) E, Nat.mul_assoc]
      _ ≤ (9*K)*(s*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ growth)
      _ ≤ (9*K)*(A*w) := Nat.mul_le_mul_left _ startCap
      _ = (9*K*A)*w := (Nat.mul_assoc _ _ _).symm
      _ ≤ (32*s*4^k*7^n)*w := Nat.mul_le_mul_right _ margin
      _ = (s*7^n)*(32*4^k*w) := by
        have rearrange (a b c d e : ℕ) : (a*b*c*d)*e = (b*d)*(a*c*e) := by ac_rfl
        exact rearrange _ _ _ _ _
  have unscaled := Nat.le_of_mul_le_mul_left scaled (Nat.mul_pos positive (Nat.pow_pos (by decide)))
  apply Nat.lt_of_mul_lt_mul_left (a:=9)
  rw [←Nat.mul_assoc, c_id]
  exact unscaled.trans_lt (Nat.lt_add_of_pos_left (by decide : 0<27))

end CollatzConjecture.Ray40FeeOneMargins
