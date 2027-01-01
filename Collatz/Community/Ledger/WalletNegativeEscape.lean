import Collatz.Community.Ledger.WalletReleaseAnchor
namespace CollatzConjecture.WalletNegativeEscape
open WalletReleaseAnchor (run ones)
open Finset
set_option maxHeartbeats 900000

theorem growth (w : List Bool) (x : ℚ) :
    3^(ones w)*x≤2^w.length*run w x :=by
  induction w generalizing x with
  | nil => simp [ones,run]
  | cons b w ih =>
    cases b with
    | false =>
      have h:=ih (x/2)
      simp only [List.length_cons,run,Bool.false_eq_true,ite_false,pow_succ]
      have eq:ones (false::w)=ones w:=by simp [ones]
      rw [eq];linarith only [h]
    | true =>
      have h:=ih ((3*x+1)/2)
      simp only [List.length_cons,run,ite_true,pow_succ]
      have eq:ones (true::w)=ones w+1:=by simp [ones]
      rw [eq,pow_succ]
      have pos : (0:ℚ)≤3^(ones w):=by positivity
      linarith only [h,pos]

theorem heavy_needed {w : List Bool} {x : ℚ} {P : ℕ} (lower : -(P:ℚ)≤x)
    (dark : run w x≤ -1/3) : 2^w.length≤3*P*3^(ones w) :=by
  have a:=growth w x
  have b:=mul_le_mul_of_nonneg_left lower (show (0:ℚ)≤3^(ones w) by positivity)
  have c:=mul_le_mul_of_nonneg_left dark (show (0:ℚ)≤2^w.length by positivity)
  exact_mod_cast (show (2:ℚ)^w.length≤3*(P:ℚ)*3^(ones w) by linarith only [a,b,c])

abbrev A:ℕ:=1732051
abbrev B:ℕ:=1000000
abbrev D:ℕ:=1414213
def count (n C : ℕ) :=∑ k∈range (n+1), if 2^n≤C*3^k then n.choose k else 0

theorem moment {k n C : ℕ} (kn : k≤n) (win : 2^n≤C*3^k) :
    D^n ≤ C*(A^k*B^(n-k)) :=by
  have h1 : (D^n)^2≤2^n*(B^n)^2 :=by
    calc
      _ = (D^2)^n :=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ (2*B^2)^n :=Nat.pow_le_pow_left (by decide) _
      _ = _ :=by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm 2 n]
  have h2 : 3^k*(B^n)^2≤(A^k*B^(n-k))^2 :=by
    have h:=Nat.pow_le_pow_left (by decide : 3*B^2≤A^2) k
    have eqA : (A^2)^k=(A^k)^2 :=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    have eqB : (B^2)^k=(B^k)^2 :=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [mul_pow,eqB,eqA] at h
    have split:B^n=B^k*B^(n-k):=by rw [←pow_add];congr 1;omega
    calc
      _ = (3^k*(B^k)^2)*(B^(n-k))^2 :=by rw [split,mul_pow];ac_rfl
      _ ≤ (A^k)^2*(B^(n-k))^2 :=Nat.mul_le_mul_right _ h
      _ = _ := (mul_pow _ _ 2).symm
  have pos:0<C:=by by_contra! h;simp [Nat.eq_zero_of_le_zero h] at win
  have b:(D^n)^2≤(C*(A^k*B^(n-k)))^2 :=by
    calc
      _ ≤ 2^n*(B^n)^2 :=h1
      _ ≤ (C*3^k)*(B^n)^2 :=Nat.mul_le_mul_right _ win
      _ = C*(3^k*(B^n)^2) :=by ring
      _ ≤ C*(A^k*B^(n-k))^2 :=Nat.mul_le_mul_left C h2
      _ ≤ C^2*(A^k*B^(n-k))^2 :=Nat.mul_le_mul_right _ (by nlinarith [show 1≤C by omega])
      _ = _ :=(mul_pow _ _ 2).symm
  exact Nat.le_of_not_gt (fun h => (Nat.not_lt_of_ge b) (Nat.pow_lt_pow_left h (by decide)))

theorem sum (n C : ℕ) : count n C*D^n ≤ C*(A+B)^n :=by
  rw [count,sum_mul,add_pow,Finset.mul_sum]
  apply sum_le_sum
  intro k mem
  split_ifs with heavy
  · have h:=Nat.mul_le_mul_left (n.choose k) (moment (by have :=mem_range.mp mem;omega) heavy)
    simpa only [Nat.cast_id] using (show n.choose k*D^n ≤ C*(A^k*B^(n-k)*(n.choose k)) by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h)
  · simp

theorem blocks (k C : ℕ) : count (20*k) C*2^k≤C*2^(20*k) :=by
  have h:=Nat.mul_le_mul_right (2^k) (sum (20*k) C)
  have base : 2*(A+B)^20≤(2*D)^20 :=by decide +kernel
  have p:=Nat.pow_le_pow_left base k
  rw [mul_pow,←pow_mul,←pow_mul,mul_pow] at p
  have extra:=Nat.mul_le_mul_left C p
  have mid : (count (20*k) C * 2^k)*D^(20*k) ≤ (C*2^(20*k))*D^(20*k) :=by
    calc
      _ = (count (20*k) C * D^(20*k))*2^k :=by ac_rfl
      _ ≤ _ :=h
      _ = C*(2^k*(A+B)^(20*k)) :=by ac_rfl
      _ ≤ _ :=extra
      _ = _ :=by ac_rfl
  exact Nat.le_of_mul_le_mul_right mid (by positivity)

#print axioms growth
#print axioms heavy_needed
#print axioms blocks
end CollatzConjecture.WalletNegativeEscape
