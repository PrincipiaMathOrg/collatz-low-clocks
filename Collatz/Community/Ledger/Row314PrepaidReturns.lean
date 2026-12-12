-- Community port of Collatz/Ledger/Row314PrepaidReturns.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314PrepaidRank
import Collatz.Community.Ledger.Row314RationalLoopPowers

namespace CollatzConjecture.Row314PrepaidReturns
open Row314BatchRationalReturns (Returns arm)
open Row314PrepaidRank (Certificate)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

/-- Three turns give a factor of 27/64, which is smaller than a half.
    Thus a finite number of turns pays any prescribed finite multiplier. -/
private theorem gain (K : ℕ) : ∃ n : ℕ, K*3^n < 2^(2*n) := by
  let m := K+1
  have lt : K < 2^m := (Nat.lt_two_pow_self (n:=m)).trans_le' (by dsimp [m]; omega)
  have cheap : (2*27:ℕ)^m ≤ 64^m := Nat.pow_le_pow_left (by decide) _
  refine ⟨3*m,?_⟩
  calc
    K*3^(3*m) < 2^m*3^(3*m) := Nat.mul_lt_mul_of_pos_right lt (by positivity)
    _ = (2*27)^m := by rw [pow_mul,mul_pow]; rfl
    _ ≤ 64^m := cheap
    _ = 2^(2*(3*m)) := by rw [←Nat.mul_assoc,pow_mul]; rfl

/-- If both integral anchors enter the ordinary two-cycle, the paired
    comparison is certified below its physical value on a full progression.
    Only the helper's row needs a linear upper price bound. -/
theorem progression {W : ℕ → ℕ} {a s j K : ℕ}
    (apos : 0<a) (step : 0<s) (unit : ∀ u, (a+s*u)%9=1)
    (price : ∀ u, W (a+s*u)≤K*(a+s*u))
    (lower : Returns 1 (a:ℤ) j 2 1) (upper : Returns 1 (9*(a:ℤ)-1) j 2 1) :
    ∃ q u : ℕ, 0<q ∧ ∀ z : ℕ, Certificate W (a+s*(u+q*z)) := by
  obtain ⟨n,room⟩ := gain K
  let q : ℕ := 2^(j+2*n)
  let l : ℕ := 2^j*3^n
  let N := K*a+1
  have slope : K*(s*l)<s*q := by
    simpa only [q,l,pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_lt_mul_of_pos_left room (Nat.mul_pos step (Nat.two_pow_pos j))
  refine ⟨q,q*N,Nat.two_pow_pos _,?_⟩
  intro z
  let t := N+z
  let x := a+s*(q*t)
  let c := a+s*(l*t)
  have eq : a+s*(q*N+q*z)=x := by dsimp only [x,t]; ring
  rw [eq]
  have cp : 0<c := Nat.add_pos_left apos _
  have xp : 0<x := Nat.add_pos_left apos _
  have budget : W c<x := by
    have room' := Nat.mul_le_mul_right t (show K*(s*l)+1 ≤ s*q from slope)
    rw [Nat.add_mul,Nat.one_mul] at room'
    apply (price _).trans_lt
    calc
      K*(a+s*(l*t)) = K*a+(K*(s*l))*t := by ring
      _ < t+(K*(s*l))*t := Nat.add_lt_add_right (by dsimp only [t,N]; omega) _
      _ ≤ x := by dsimp only [x]; rw [←Nat.mul_assoc s q t]; omega
  have lower' : Returns 1 (a:ℤ) j (2*n) n := by
    simpa only [one_mul] using Row314RationalLoopPowers.repeated lower n
  have upper' : Returns 1 (9*(a:ℤ)-1) j (2*n) n := by
    simpa only [one_mul] using Row314RationalLoopPowers.repeated upper n
  have low := arm (b:=x) (c:=c) (t:=(s:ℤ)*t) (by decide : (1:ℤ)%2=1) lower'
    (by dsimp only [x,q]; push_cast; ring) (by dsimp only [c,l]; push_cast; ring)
  have high := arm (b:=9*x-1) (c:=9*c-1) (t:=9*(s:ℤ)*t) (by decide : (1:ℤ)%2=1) upper'
    (by rw [Nat.cast_sub (by omega)]; dsimp only [x,q]; push_cast; ring)
    (by rw [Nat.cast_sub (by omega)]; dsimp only [c,l]; push_cast; ring)
  intro P inv below
  exact (meet_labels inv low).trans ((below c cp (unit _) budget).trans (meet_labels inv high).symm)

#print axioms progression
end CollatzConjecture.Row314PrepaidReturns
