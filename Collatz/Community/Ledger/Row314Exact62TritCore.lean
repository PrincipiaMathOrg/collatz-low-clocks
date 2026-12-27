import Collatz.Community.Ledger.Row314Exact62CouponCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore

abbrev CertificateAt (mode : Mode) (t : ℕ) : Prop :=
  ∃ r m k : ℕ, t = r + m*k ∧ Grant r m mode

abbrev Options (t : ℕ) : Prop :=
  CertificateAt .direct t ∨ (CertificateAt .contracted t ∧ CertificateAt .expanded t)

theorem split {r m : ℕ}
    (h0 : ∀ k, Options (r+3*m*k))
    (h1 : ∀ k, Options ((r+m)+3*m*k))
    (h2 : ∀ k, Options ((r+2*m)+3*m*k)) (k : ℕ) : Options (r+m*k) := by
  have repr (j : ℕ) (q : k % 3 = j) : r+m*k = (r+m*j)+3*m*(k/3) := by
    calc
      r+m*k = r+m*(k%3+3*(k/3)) := congrArg (fun x => r+m*x) (Nat.mod_add_div k 3).symm
      _ = (r+m*j)+3*m*(k/3) := by rw [q]; ring
  have cases : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  rcases cases with h | h | h
  · simpa only [repr 0 h,Nat.mul_zero,Nat.add_zero] using h0 (k/3)
  · simpa only [repr 1 h,Nat.mul_one] using h1 (k/3)
  · rw [repr 2 h,Nat.mul_comm m 2]
    exact h2 (k/3)


theorem directAt {r m r0 m0 : ℕ} (grant : Grant r0 m0 .direct)
    (a b : ℕ) (addr : r=r0+m0*a) (step : m=m0*b) (k : ℕ) : Options (r+m*k) :=
  Or.inl ⟨r0,m0,a+b*k,by rw [addr,step];ring,grant⟩

theorem signedAt {r m rn mn rp mp : ℕ} (hn : Grant rn mn .contracted) (hp : Grant rp mp .expanded)
    (a b c d : ℕ) (an : r=rn+mn*a) (bn : m=mn*b) (ap : r=rp+mp*c) (bp : m=mp*d)
    (k : ℕ) : Options (r+m*k) :=
  Or.inr ⟨⟨rn,mn,a+b*k,by rw [an,bn];ring,hn⟩,⟨rp,mp,c+d*k,by rw [ap,bp];ring,hp⟩⟩
end CollatzConjecture.Row314Exact62Coupons
