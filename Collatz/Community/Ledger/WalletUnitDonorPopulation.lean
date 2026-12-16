import Collatz.Community.Ledger.WalletUnitDonorStrict
namespace CollatzConjecture.WalletUnitDonorPopulation
open WalletUnitDonorStrict (ray previous)
open WalletUnifiedResidual (Residual)

private theorem addr (n t : ℕ) (deep : 1055≤n) : ray n t%2^1055=379 :=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le deep
  unfold ray
  rw [pow_add,show 379+9*(2^1055*2^k)*t=379+2^1055*(9*2^k*t) by ring,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt ((by decide : 379<2^9).trans_le (Nat.pow_le_pow_right (by decide) (by decide)))

theorem box (J : ℕ→ℕ) (n d : ℕ) (deep : 1055≤n)
    (clocks : ∀ x,2^n≤x → x<2^(n+d+4) → 56≤J x ∧ J x≤n+5) :
    ∃ F : Fin (2^d) → Fin (2^(n+d+4)),Function.Injective F ∧
      ∀ i,Residual J (F i).val ∧ (F i).val%2^1055=379 :=by
  have base : 379<2^n :=(show 379<2^9 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have bounds (i : Fin (2^d)) : 2^n≤ray n (i.val+1) ∧ ray n (i.val+1)<2^(n+d+4) :=by
    have h : i.val+1≤2^d :=i.isLt
    have pos : 0<2^d :=by positivity
    have ok:=Nat.mul_le_mul_left (2^n) h
    have one:=Nat.mul_le_mul_left (2^n) (show 1≤2^d by omega)
    dsimp only [ray]
    rw [pow_add,pow_add]
    norm_num only [Nat.reducePow]
    rw [Nat.mul_assoc]
    constructor
    · have v : 2^n≤2^n*(i.val+1) :=by simpa using Nat.mul_le_mul_left (2^n) (show 1 ≤ i.val+1 by omega)
      omega
    · nlinarith
  let F (i : Fin (2^d)) : Fin (2^(n+d+4)) :=⟨ray n (i.val+1),(bounds i).2⟩
  refine ⟨F,?_,?_⟩
  · intro a b eq
    have he:=congrArg Fin.val eq
    change 379+9*2^n*(a.val+1)=379+9*2^n*(b.val+1) at he
    have same:=Nat.eq_of_mul_eq_mul_left (show 0<9*2^n by positivity) (Nat.add_left_cancel he)
    exact Fin.ext (by omega)
  · intro i
    obtain ⟨l,u⟩:=clocks _ (bounds i).1 (bounds i).2
    exact ⟨previous _ _ _ (by omega) l u,addr _ _ deep⟩

theorem sqrt_count (n : ℕ) (deep : 1055≤n) :
    ∃ F : Fin (2^n) → Fin (2^(n+n+4)),Function.Injective F ∧
      ∀ i,Residual (fun x=>x.log2/2) (F i).val ∧ (F i).val%2^1055=379 :=by
  apply box _ n n deep
  intro x l u
  have p : 0<x :=lt_of_lt_of_le (by positivity) l
  have lo:=(Nat.le_log2 p.ne').mpr l
  have up:=(Nat.log2_lt p.ne').mpr u
  omega

theorem log_count (n : ℕ) (deep : 1055≤n) (large : 2^56≤n) :
    ∃ F : Fin (2^(2^n-n-4)) → Fin (2^(2^n)),Function.Injective F ∧
      ∀ i,Residual (fun x=>x.log2.log2) (F i).val ∧ (F i).val%2^1055=379 :=by
  have grow (k : ℕ) (k4 : 4≤k) : k+4≤2^k :=by
    obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le k4
    induction s with
    | zero=>decide
    | succ s ih=>
      rw [show 4+(s+1)=4+s+1 by omega,pow_succ]
      have old:=ih (by omega);omega
  have exp : n+(2^n-n-4)+4=2^n :=by have g:=grow n (by omega);omega
  have proof:=box (fun x=>x.log2.log2) n (2^n-n-4) deep (by
    intro x lo up
    have p : 0<x :=lt_of_lt_of_le (by positivity) lo
    have low:=(Nat.le_log2 p.ne').mpr lo
    rw [exp] at up
    have high:=(Nat.log2_lt p.ne').mpr up
    have lp : x.log2≠0 :=by omega
    have l :=(Nat.le_log2 lp).mpr (large.trans low)
    have u :=(Nat.log2_lt lp).mpr high
    omega)
  rwa [exp] at proof

#print axioms sqrt_count
#print axioms log_count
end CollatzConjecture.WalletUnitDonorPopulation
