import Collatz.Community.Ledger.WalletInverseDebt
namespace CollatzConjecture.WalletActualDebt
open WalletInverseDebt (ones debt word prior)
local notation "T" =>shortcutStep

theorem odds_le (w : List Bool) : ones w≤w.length :=by
  induction w with
  | nil =>rfl
  | cons b w ih =>cases b <;> simp [ones] <;> omega

theorem debt_lt (w : List Bool) : debt w<3^w.length :=by
  induction w with
  | nil =>decide
  | cons b w ih =>
    have p:3^ones w≤3^w.length:=Nat.pow_le_pow_right (by decide) (odds_le w)
    cases b <;> simp only [debt,List.length_cons,pow_succ,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero]
            <;> omega

theorem previous {cap n t : ℕ} (h : ℕ) (hit : T^[h] n=t)
    (expensive : ∀ j,0<j → j≤h → cap≤T^[j] n) : prior cap t (word n h) :=by
  induction h generalizing n with
  | zero=>trivial
  | succ h ih =>
    have nxt:T^[h] (T n)=t :=by rwa [←Function.iterate_succ_apply]
    have pr:cap≤T n:=by simpa using expensive 1 (by decide) (by omega)
    have aff:=WalletInverseDebt.affine h (T n)
    rw [nxt] at aff
    constructor
    · rw [WalletInverseDebt.length]
      have lb:=Nat.mul_le_mul_left (3^ones (word (T n) h)) pr
      nlinarith only [aff,lb,Nat.zero_le (debt (word (T n) h))]
    · apply ih nxt
      intro j jp jh
      rw [←Function.iterate_succ_apply]
      exact expensive (j+1) (by omega) (by omega)

theorem scaled {cap n t a b c : ℕ} (w : List Bool) (prev : prior cap t w)
    (affine : 3^ones w*n+debt w=2^w.length*t)
    (fee : b*n≤a*cap+c) (large : ones w*(c*3^ones w+b*debt w)<cap) :
    2*b*debt w≤a*ones w*3^ones w :=by
  have first:=Nat.mul_le_mul_left b (WalletInverseDebt.budget w prev)
  have second:=Nat.mul_le_mul_left (ones w*3^ones w) fee
  rw [Nat.mul_comm t (2^w.length),←affine] at first
  have h:cap*(2*b*debt w)≤cap*(a*ones w*3^ones w)+ones w*(c*3^ones w+b*debt w) :=by
    nlinarith only [first,second]
  by_contra! fail
  have too:=Nat.mul_le_mul_left cap (show a*ones w*3^ones w+1≤2*b*debt w by omega)
  nlinarith only [too,large,h]

#print axioms previous
#print axioms debt_lt
#print axioms scaled
end CollatzConjecture.WalletActualDebt
