import Collatz.Ledger.OddMergerObstruction

namespace CollatzConjecture.TriplingProfileClockParity
open Function

private theorem at_one (n : ℕ) : shortcutStep^[n] 1 = 1+n%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    rcases (show n%2=0 ∨ n%2=1 by omega) with h|h
    · rw [h]; change 2=1+(n+1)%2; omega
    · rw [h]; change 1=1+(n+1)%2; omega

theorem clock_parity (x y p q a b : ℕ)
    (hmeet : shortcutStep^[p] x = shortcutStep^[q] y)
    (hx : shortcutStep^[a] x = 1) (hy : shortcutStep^[b] y = 1) :
    (p+b)%2=(q+a)%2 := by
  have eq : shortcutStep^[p+b] 1 = shortcutStep^[q+a] 1 := calc
    _ = shortcutStep^[(p+b)+a] x := by rw [iterate_add_apply _ (p+b) a,hx]
    _ = shortcutStep^[a+b] (shortcutStep^[p] x) := by
      rw [← iterate_add_apply,show p+b+a=a+b+p by omega]
    _ = shortcutStep^[a+b] (shortcutStep^[q] y) := by rw [hmeet]
    _ = shortcutStep^[(q+a)+b] y := by
      rw [← iterate_add_apply,show a+b+q=q+a+b by omega]
    _ = _ := by rw [iterate_add_apply,hy]
  rw [at_one,at_one] at eq
  omega

private theorem pow_unique (i j A D : ℕ) (ha : Odd A) (hd : Odd D)
    (eq : 2^i*A=2^j*D) : i=j := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨d,hd⟩ := hd
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp only [pow_zero,one_mul,pow_succ] at eq; rw [Nat.mul_right_comm] at eq; omega
  | succ i ih =>
    cases j with
    | zero => simp only [pow_zero,one_mul,pow_succ] at eq; rw [Nat.mul_right_comm] at eq; omega
    | succ j =>
      simp only [pow_succ, Nat.mul_right_comm (2^i) 2 A, Nat.mul_right_comm (2^j) 2 D] at eq
      exact congrArg Nat.succ (ih j (by omega))

theorem uniform_clock_eq (r M p q : ℕ) (hM : 0<M)
    (h : ∀ t : ℕ, shortcutStep^[p] (10+144*(r+M*t)) =
      shortcutStep^[q] (9*(10+144*(r+M*t))-1)) : p=q := by
  let x := 10+144*r
  let y := 89+1296*r
  have at0 : shortcutStep^[p] x=shortcutStep^[q] y := by
    have ee := h 0
    simp only [Nat.mul_zero,Nat.add_zero] at ee
    have form : 9*(10+144*r)-1=y := by dsimp [y]; omega
    rw [form] at ee
    exact ee
  have e := h (2^p*2^q)
  have l : 10+144*(r+M*(2^p*2^q))=x+2^p*(2^q*(144*M)) := by dsimp [x]; ring
  have u : 9*(10+144*(r+M*(2^p*2^q)))-1=y+2^q*(2^p*(9*(144*M))) := by
    have rr : 9*(10+144*(r+M*(2^p*2^q)))=y+2^q*(2^p*(9*(144*M)))+1 := by dsimp [y]; ring
    omega
  rw [u,l,shortcutIterate_add_pow,shortcutIterate_add_pow,at0] at e
  have eq : (2^q*shortcutSlope p x)*(144*M) = (2^p*(9*shortcutSlope q y))*(144*M) := by
    have e' := Nat.add_left_cancel e
    calc
      _ = shortcutSlope p x*(2^q*(144*M)) := by ring
      _ = _ := e'.trans (by ring)
  have eq' := Nat.eq_of_mul_eq_mul_right (show 0<144*M by omega) eq
  have ox : Odd (shortcutSlope p x) := by
    rw [shortcutSlope_eq_three_pow]
    exact (by decide : Odd (3:ℕ)).pow
  have oy : Odd (9*shortcutSlope q y) := by
    rw [shortcutSlope_eq_three_pow]
    exact (by decide : Odd (9:ℕ)).mul ((by decide : Odd (3:ℕ)).pow)
  exact (pow_unique _ _ _ _ ox oy eq').symm

theorem uniform_hit_parity (r M p q t a b : ℕ) (hM : 0<M)
    (h : ∀ z : ℕ, shortcutStep^[p] (10+144*(r+M*z)) =
      shortcutStep^[q] (9*(10+144*(r+M*z))-1))
    (hx : shortcutStep^[a] (10+144*(r+M*t))=1)
    (hy : shortcutStep^[b] (9*(10+144*(r+M*t))-1)=1) : a%2=b%2 := by
  have hp := uniform_clock_eq r M p q hM h
  have he := clock_parity _ _ _ _ _ _ (h t) hx hy
  omega

end CollatzConjecture.TriplingProfileClockParity
