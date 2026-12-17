import Collatz.Community.Ledger.OriginalTransientUpperCycleTerminal

/-! # Decoding a word from its slope and affine offset

The parity of the offset determines the first letter. A fixed signed integer
source and a prescribed positive dyadic target therefore need only one test
per possible odd count, including at the 324-bit first upstream denominator.
-/
namespace CollatzConjecture.OriginalTransientDyadicWordDecoder

open TriplingPhysicalBitHorizonWords (odds offset odds_le)
open OriginalTransientUpperCycleChart (intercept)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 1600

/-- The second argument carries the power of three still to be read. -/
def inspect : ℕ → ℕ → ℕ → Bool
  | 0, a, n => decide (a=1 ∧ n=0)
  | k+1, a, n => if n%2=0 then inspect k a (n/2) else
      let r:=a/3
      decide (a=3*r ∧ r ≤ n) && inspect k r ((n-r)/2)

theorem accepts (w : List Bool) : inspect w.length (3^(odds w)) (offset w)=true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simpa [inspect,offset,odds] using ih
    | true =>
      have odd : 3^(odds w)%2=1 := by simp [Nat.pow_mod]
      have bit : (3^(odds w)+2*offset w)%2≠0 := by omega
      simp only [List.length_cons,odds,offset,inspect,bit,ite_false,pow_succ',
        Nat.mul_div_cancel_left _ (by decide : 0<3),true_and]
      simpa [ih]

/-- This test also reconstructs a genuine Boolean word whenever it succeeds. -/
theorem exact_test {k a n : ℕ} : inspect k a n=true ↔
    ∃ w : List Bool, w.length=k ∧ 3^(odds w)=a ∧ offset w=n := by
  constructor
  · induction k generalizing a n with
    | zero =>
      intro good
      obtain ⟨rfl,rfl⟩ : a=1 ∧ n=0 := by simpa [inspect] using good
      exact ⟨[],rfl,rfl,rfl⟩
    | succ k ih =>
      intro good
      rw [inspect] at good
      split at good <;> rename_i parity
      · obtain ⟨w,l,s,c⟩:=ih good
        exact ⟨false::w,by simp [l],s,by simp only [offset,c];omega⟩
      · obtain ⟨⟨eqn,small⟩,tail⟩:=show (a=3*(a/3) ∧ a/3 ≤ n) ∧ inspect k (a/3) ((n-a/3)/2)=true from by
          simpa only [Bool.and_eq_true,decide_eq_true_eq] using good
        obtain ⟨w,l,s,c⟩:=ih tail
        have odd : (a/3)%2=1 := by rw [←s];simp [Nat.pow_mod]
        exact ⟨true::w,by simp [l],by rw [odds,pow_succ',s,←eqn],by unfold offset;rw [s,c];omega⟩
  · rintro ⟨w,rfl,rfl,rfl⟩
    exact accepts w

/-- The first upstream upper target is exactly `numerator / 2^324` at
terminal center 10, after canceling the common factor 16. -/
def numerator : ℕ := (9*(3^207*10+intercept)-2^328)/16

theorem normalized : 16*numerator+2^328=9*(3^207*10+intercept) ∧ numerator%2=1 ∧ numerator<191*2^324 := by
  decide +kernel

/-- Magnitudes of zero and the three classical signed negative cycles. -/
def smallCycles : List ℕ := [0,1,5,7,10,17,25,37,55,82,41,61,91,136,68,34]

#print axioms exact_test
end CollatzConjecture.OriginalTransientDyadicWordDecoder
