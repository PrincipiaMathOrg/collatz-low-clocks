import Collatz.Community.Ledger.WalletMatchedReturn
namespace CollatzConjecture.WalletScaledSignedLift
open WalletMatchedCycles (advance follow)
local notation "T" => shortcutStep

private theorem next (q x u : ℤ) : advance q (x+2*u)=advance q x+(if x%2=0 then 1 else 3)*u :=by
  have eq:(x+2*u)%2=x%2 :=by omega
  unfold advance;rw [eq];split <;> omega

theorem lift (q x u : ℤ) (j : ℕ) :
    follow q j (x+2^j*u)=((follow q j x).1+3^(follow q j x).2*u,(follow q j x).2) :=by
  induction j generalizing x u with
  | zero => simp [follow]
  | succ j ih =>
    rw [show x+2^(j+1)*u=x+2*(2^j*u) by rw [pow_succ];ring]
    simp only [follow,next]
    have eq : (x+2*(2^j*u))%2=x%2 :=by omega
    rw [eq,show (if x%2=0 then (1:ℤ) else 3)*(2^j*u)=2^j*((if x%2=0 then 1 else 3)*u) by ring,ih]
    split <;> simp [pow_add] <;> ring

private theorem step {q : ℕ} (odd : Odd q) (n : ℕ) :
    advance q ((q:ℤ)*n)=(q:ℤ)*T n :=by
  by_cases even : Even n
  · obtain ⟨c,h⟩:=even
    have shape:(q:ℤ)*n=2*(q*c) :=by rw [h];push_cast;ring
    have zero:((q:ℤ)*n)%2=0 :=by omega
    unfold advance;rw [if_pos zero,shape]
    have val : T n=c :=by unfold shortcutStep;rw [if_pos ⟨c,h⟩,h];omega
    rw [val];omega
  · obtain ⟨a,ha⟩:=odd
    have E : n%2=1 :=by rw [Nat.even_iff] at even;omega
    obtain ⟨b,hb⟩:=Nat.odd_iff.mpr E
    have one:((q:ℤ)*n)%2=1 :=by rw [Int.mul_emod];have qodd : q%2=1 := Nat.odd_iff.mp ⟨a,ha⟩;exact_mod_cast (show q%2*(n%2)%2=1 by simp [qodd,E])
    have val : T n=3*b+2 :=by unfold shortcutStep;rw [if_neg even,hb];omega
    unfold advance;rw [one,if_neg (by decide),val,hb];push_cast
    have eq:(3:ℤ)*((q:ℤ)*(2*b+1))+q=2*(q*(3*b+2)) :=by ring
    rw [eq];omega

private theorem physical_iter {q : ℕ} (odd : Odd q) (n j : ℕ) :
    (follow q j ((q:ℤ)*n)).1=(q:ℤ)*T^[j] n :=by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>simp only [follow,step odd,Function.iterate_succ_apply,ih]

theorem physical {q n j : ℕ} {x u : ℤ} (odd : Odd q)
    (start : (q:ℤ)*n=x+2^j*u) :
    (q:ℤ)*(T^[j] n)= (follow q j x).1+3^(follow q j x).2*u :=by
  rw [←physical_iter odd,start,lift]

#print axioms physical
end CollatzConjecture.WalletScaledSignedLift
