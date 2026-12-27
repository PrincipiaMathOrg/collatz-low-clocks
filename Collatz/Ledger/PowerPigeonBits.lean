import Collatz.Ledger.PowerHartRay

/-!
# Distinct binary residues in a window of ternary heights

All assertions are uniform in the start of the window. To handle
coefficients with large binary valuation, strip groups of four by
the actual two-step orbit identity before comparing residues.
-/
namespace CollatzConjecture.PowerPigeon
open PowerPairTransfer (Inv)
open PowerRayDirected (A)
set_option maxRecDepth 44000
set_option maxHeartbeats 11000000

variable {P : ℕ → Prop} {i j n m d a b : ℕ}

theorem cancelOdd (o : n%2=1) (e : n*a ≡ n*b [MOD 2^d]) :
    a ≡ b [MOD 2^d] := by
  have u : Odd n := ⟨n/2,by omega⟩
  have c : Nat.Coprime (2^d) n := u.coprime_two_right.symm.pow_left d
  exact Nat.ModEq.cancel_left_of_coprime c e

theorem cancel (o : n%4≠0) (e : n*a ≡ n*b [MOD 2^(d+1)]) :
    a ≡ b [MOD 2^d] := by
  by_cases p : n%2=1
  · exact (cancelOdd p e).of_dvd (pow_dvd_pow _ (by omega))
  have c : n/2%2=1 := by omega
  rw [pow_succ',show n=2*(n/2) by omega,Nat.mul_assoc,Nat.mul_assoc] at e
  exact cancelOdd c (Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0) e)

theorem baseNine (i : ℕ) : 9^i%8=1 := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ];omega

theorem orderNine (d n : ℕ) (h : 9^n ≡ 1 [MOD 2^(d+3)]) : 2^d ∣ n := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    have p : n%2=0 := by
      by_contra o
      have z : 9^n ≡ 1 [MOD 2^4] := h.of_dvd (pow_dvd_pow _ (by omega))
      have t : 81^(n/2) ≡ 1 [MOD 16] := by
        simpa using (show 81 ≡ 1 [MOD 16] by decide).pow (n/2)
      rw [show n=2*(n/2)+1 by omega,pow_succ (9:ℕ) (2*(n/2)),pow_mul] at z
      have w : 9 ≡ 1 [MOD 16] := by
        have l : 81^(n/2)*9 ≡ 1 [MOD 16] := z
        exact (t.mul_right 9).symm.trans l
      exact (by decide : ¬ (9 ≡ 1 [MOD 16])) w
    let v:=n/2
    have r : n=2*v := by unfold v;omega
    have c : (9^v+1)%4≠0 := by have:=baseNine v;omega
    have e : (9^v+1)*9^v ≡ (9^v+1)*1 [MOD 2^(d+3+1)] := by
      rw [show (9^v+1)*9^v=9^(2*v)+9^v by rw [Nat.mul_comm 2 v,pow_mul];ring,
        Nat.mul_one,Nat.add_comm (9^v) 1,←r]
      exact h.add_right _
    rw [pow_succ',r]
    exact Nat.mul_dvd_mul_left _ (ih v (cancel c e))

theorem power_injective (h : i ≤ j) (l : j < 2^d)
    (e : 3^i ≡ 3^j [MOD 2^(d+3)]) : i=j := by
  have t : 3^i*1 ≡ 3^i*3^(j-i) [MOD 2^(d+3)] := by
    rw [Nat.mul_one,←pow_add,Nat.add_sub_of_le h];exact e
  have b : 9^(j-i) ≡ 1 [MOD 2^(d+3)] := by
    rw [show 9=(3:ℕ)^2 by decide,←pow_mul,Nat.mul_comm 2 (j-i),pow_mul]
    simpa using ((cancelOdd (PowerHart.Arm.pow_odd i) t).symm.pow 2)
  have z:=orderNine d (j-i) b
  by_contra ne
  have:=Nat.le_of_dvd (by omega : 0 < j-i) z
  omega

theorem samples (s : ℕ) (o : n%4≠0) (l : i<2^d) (u : j<2^d)
    (e : 3^(s+i)*n%2^(d+4)=3^(s+j)*n%2^(d+4)) : i=j := by
  have g : n*3^(s+i) ≡ n*3^(s+j) [MOD 2^(d+3+1)] := by
    rw [Nat.mul_comm n,Nat.mul_comm n];exact e
  have f:=cancel o g
  rw [pow_add (3:ℕ) s i,pow_add (3:ℕ) s j] at f
  have t:=cancelOdd (PowerHart.Arm.pow_odd s) f
  rcases le_total i j with h|h
  · exact power_injective h u t
  exact (power_injective h l t.symm).symm

theorem strip (inv : Inv P) (n : ℕ) (p : 0 < n) :
    ∃ m, m%4≠0 ∧ ∀ s, A P s n ↔ A P s m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases o : n%4=0
    · obtain ⟨m,z,g⟩:=ih (3*(n/4)) (by omega) (by omega)
      refine ⟨m,z,fun s => Iff.trans ?_ (g s)⟩
      unfold A
      rw [show 3^s*n=4*(3^s*(n/4)) by
            rw [show 4*(3^s*(n/4))=3^s*(4*(n/4)) by ring,show 4*(n/4)=n by omega],
          PowerRayUniversal.two inv,show 3*(3^s*(n/4))=3^s*(3*(n/4)) by ring]
    exact ⟨n,o,fun _=>Iff.rfl⟩

#print axioms orderNine
#print axioms power_injective
#print axioms samples
#print axioms strip
end CollatzConjecture.PowerPigeon
