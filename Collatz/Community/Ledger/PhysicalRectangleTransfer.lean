import Collatz.Community.Ledger.Lower16PhysicalAdjacent
namespace CollatzConjecture.PhysicalRectangleTransfer
open Lower16PhysicalAdjacent (First)
set_option maxHeartbeats 1800000
private theorem shift (x : ℕ) : ∃ g, Odd g ∧ ∀ y,
    shortcutStep (x+2*y)=shortcutStep x+g*y :=by
  by_cases e : Even x
  · refine ⟨1,by decide,?_⟩
    intro y
    obtain ⟨k,h⟩:=e
    have e' : Even (x+2*y) :=⟨k+y,by omega⟩
    unfold shortcutStep
    rw [if_pos e',if_pos (show Even x from ⟨k,h⟩)];omega
  · refine ⟨3,by decide,?_⟩
    intro y
    have e' : ¬Even (x+2*y) :=by
      rintro ⟨k,h⟩
      apply e;exact ⟨x/2,by omega⟩
    unfold shortcutStep
    rw [if_neg e',if_neg e];omega

theorem affine (a s N i : ℕ) (odd : Odd s) (early : i≤N) : ∃ m,Odd m ∧ ∀ n,
    shortcutStep^[i] (a+2^N*s*n)=shortcutStep^[i] a+2^(N-i)*m*n :=by
  induction i with
  | zero =>exact ⟨s,odd,fun _=>by simp⟩
  | succ i ih =>
    obtain ⟨m,om,all⟩:=ih (by omega)
    obtain ⟨g,og,next⟩:=shift (shortcutStep^[i] a)
    refine ⟨g*m,og.mul om,?_⟩
    intro n
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',all]
    have split : 2^(N-i)*m*n=2*(2^(N-(i+1))*m*n) :=by
      nth_rw 1 [show N-i=(N-(i+1))+1 by omega]
      rw [pow_succ];ring
    rw [split,next];ring

private theorem valuation {m : ℕ} (odd : Odd m) (p : ℕ) :
    (2^p*m).factorization 2=p :=by
  have off : ¬2∣m :=by simpa [even_iff_two_dvd] using (Nat.not_even_iff_odd.mpr odd)
  have zero :=Nat.factorization_eq_zero_of_not_dvd off
  rw [Nat.factorization_mul (by positivity) odd.pos.ne',Nat.Prime.factorization_pow Nat.prime_two]
  simp [zero]

private theorem growth (a i : ℕ) : shortcutStep^[i] a≤2^i*a :=by
  induction i with
  | zero =>simp
  | succ i ih =>
    have step (n : ℕ) : shortcutStep n≤2*n :=by unfold shortcutStep;split_ifs <;> omega
    rw [Function.iterate_succ_apply',pow_succ]
    exact (step _).trans (by rw [Nat.mul_comm (2^i) 2,Nat.mul_assoc];exact Nat.mul_le_mul_left 2 ih)

private theorem distinct {a b p q n : ℕ} (low : a<n) (high : b<n) (diff : p≠q) :
    a+p*n≠b+q*n :=by
  intro eq
  rcases lt_or_gt_of_ne diff with l|r
  · have bound:=Nat.mul_le_mul_right n (show p+1≤q by omega)
    rw [Nat.add_mul,Nat.one_mul] at bound;omega
  · have bound:=Nat.mul_le_mul_right n (show q+1≤p by omega)
    rw [Nat.add_mul,Nat.one_mul] at bound;omega

theorem rectangular {a b s u N n : ℕ} (os : Odd s) (ou : Odd u) (large : 2^N*(a+b+1)<n)
    (sync : First (a+2^N*s*n) (b+2^N*u*n) N) :
    ∀ i<N,∀ k<N,shortcutStep^[i] (a+2^N*s*n)≠shortcutStep^[k] (b+2^N*u*n) :=by
  intro i hi k hk
  by_cases same : i=k
  · subst k;exact sync.2 i hi
  obtain ⟨p,op,l⟩:=affine a s N i os hi.le
  obtain ⟨q,oq,r⟩:=affine b u N k ou hk.le
  rw [l,r]
  apply distinct
  · exact (growth a i).trans_lt ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hi.le) (by omega : a≤a+b+1)).trans_lt large)
  · exact (growth b k).trans_lt ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hk.le) (by omega : b≤a+b+1)).trans_lt large)
  · intro rates
    have ex:=congrArg (fun z:ℕ=>z.factorization 2) rates
    rw [valuation op,valuation oq] at ex
    omega
#print axioms affine
#print axioms rectangular
end CollatzConjecture.PhysicalRectangleTransfer
