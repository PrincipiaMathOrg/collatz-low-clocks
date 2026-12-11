import Collatz.Community.Ledger.OriginalDyadicFourthPriceBarrier

/-! # A single dyadic reference certificate for every height of an odd run

Along the genuine odd tail the target numerator is multiplied by three
and the denominator by two. For an alternative last even step the
corresponding signed integer starts at minus two. The finite tree below
checks all extensions in height at once by carrying that signed value.
-/
namespace CollatzConjecture.OriginalDyadicOddTailStability

open OriginalDyadicWordClearance (PositiveTail)
open private clearTail from Collatz.Community.Ledger.OriginalDyadicWordClearance
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

/-- The unsigned magnitude of the corresponding negative integer is p. -/
def tree : ℕ → ℕ → ℕ → Bool
  | 0,n,_ => decide (0<n)
  | k+1,n,p => if 3^(k+1)<n+2^(k+1) then true else
      decide (3∣n+p*2^(k+1)) && tree k n (2*p) &&
      (if p%3=1 then decide (2^k≤n ∧ n%3=2^k%3) && tree k ((n-2^k)/3) ((2*p+1)/3) else true)

private def Balance (k t p n N : ℕ) := N+p*2^(k+t)=3^t*(n+p*2^k)

private theorem grows {k t p n N : ℕ} (bal : Balance k t p n N) (pos : 1≤p) :
    2^t*n≤N ∧ 3^t*(n+2^k)≤N+2^(k+t) := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le pos
  unfold Balance at bal
  rw [pow_add] at bal ⊢
  have grow:=Nat.pow_le_pow_left (by decide : 2≤3) t
  constructor
  · nlinarith only [Nat.mul_le_mul_left (n+(1+r)*2^k) grow,bal]
  · nlinarith only [Nat.mul_le_mul_left (r*2^k) grow,bal]

private theorem premature {k n : ℕ} (high : 3^k<n+2^k) : clearTail k n=true := by
  cases k with
  | zero => simp only [pow_zero] at high;exact decide_eq_true (by omega : 0<n)
  | succ k => rw [clearTail,ite_eq_left high]

private theorem child_parity {k n p : ℕ} (three : 3∣n+p*(2*2^k)) (phase : n%3=2^k%3) : p%3=1 := by
  have same : 2^k+p*(2*2^k) ≡ 0 [MOD 3] := ((show n ≡ 2^k [MOD 3] from phase).add_right _).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr three)
  rw [show 2^k+p*(2*2^k)=(1+2*p)*2^k by ring] at same
  have pc : 3∣1+2*p := ((by decide : Nat.Coprime 3 2).pow_right k).dvd_of_dvd_mul_right
    (Nat.modEq_zero_iff_dvd.mp same)
  omega

private theorem propagate {k t p n N : ℕ} (bal : Balance k t p n N) (pos : 1≤p)
    (lim : 3^k<n+2^k) : clearTail (k+t) N=true := premature (by
  rw [pow_add];exact (Nat.mul_lt_mul_of_pos_right lim (by positivity : 0<3^t)).trans_le
    (by rw [Nat.mul_comm (n+2^k)];exact (grows bal pos).2))

private theorem stable {k n p : ℕ} (yes : tree k n p=true) (pos : 1≤p) {t N : ℕ}
    (bal : Balance k t p n N) : clearTail (k+t) N=true := by
  induction k generalizing p n N with
  | zero =>
    apply propagate bal pos
    have plain : 0<n := of_decide_eq_true yes
    simp only [pow_zero];omega
  | succ k ih =>
    by_cases high : 3^(k+1)<n+2^(k+1)
    · exact propagate bal pos high
    rw [tree,ite_eq_right high,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨⟨three,even⟩,odd⟩:=yes
    have clock : k+1+t=k+t+1 := by omega
    rw [clock,clearTail]
    split
    · rfl
    · rw [Bool.and_eq_true]
      have bigEq:=bal
      unfold Balance at bigEq
      rw [clock,pow_succ' 2 (k+t),pow_succ' 2 k] at bigEq
      refine ⟨ih even (by omega) (N:=N) (by
        unfold Balance;simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bigEq),?_⟩
      split
      · rename_i phase
        have div : 3∣N+p*(2*2^(k+t)) := by
          rw [bigEq,←pow_succ' 2 k];exact three.mul_left _
        have pc:=child_parity div phase
        rw [ite_eq_left pc,Bool.and_eq_true,decide_eq_true_eq] at odd
        have nlow:=odd.1.1
        have Nlow : 2^(k+t)≤N := by
          rw [pow_add,Nat.mul_comm];exact (Nat.mul_le_mul_left _ nlow).trans (grows bal pos).1
        have ndiv : 3*((n-2^k)/3)+2^k=n := by have :=odd.1.2;omega
        have Ndiv : 3*((N-2^(k+t))/3)+2^(k+t)=N := by omega
        have pdiv : 3*((2*p+1)/3)=2*p+1 := by omega
        rw [Bool.and_eq_true]
        refine ⟨decide_eq_true Nlow,ih odd.2 (by omega) (N:=(N-2^(k+t))/3) ?_⟩
        unfold Balance
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
        linear_combination bigEq + Ndiv - (3^t)*ndiv + (2^(k+t))*pdiv - (3^t*2^k)*pdiv
      · rfl

abbrev mass : ℕ := 19*3^56+1341647*2^53
def numerator (h : ℕ) := 3^h*mass-2^(73+h)

theorem plus (h : ℕ) : numerator h+2^(73+h)=3^h*mass := by
  unfold numerator
  apply Nat.sub_add_cancel
  rw [pow_add,Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) h) (by decide +kernel)

theorem advance (h : ℕ) : numerator (h+1)=3*numerator h+2^(73+h) := by
  have hi:=plus (h+1)
  have lo:=plus h
  rw [←Nat.add_assoc,pow_succ' 2,pow_succ' 3,Nat.mul_assoc,←lo] at hi
  omega

private theorem finite : ∀ h : Fin 21,clearTail (73+h.val) (numerator h.val)=true := by
  intro h;fin_cases h <;> decide +kernel

private theorem branch : tree 93 (numerator 21) 2=true := by decide +kernel

/-- Every finite height has a positive reference source for every
compatible word of the full dyadic denominator length. -/
theorem positive (h : ℕ) : PositiveTail (73+h) (numerator h) := by
  apply OriginalDyadicWordClearance.sound
  induction h with
  | zero => exact finite ⟨0,by decide⟩
  | succ h ih =>
    by_cases early : h<20
    · exact finite ⟨h+1,by omega⟩
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 20≤h by omega)
    have coord : Balance 93 t 2 (numerator 21) (numerator (20+t+1)) := by
      unfold Balance
      have now:=plus (20+t+1)
      have base:=plus 21
      calc
        _ = 3^(20+t+1)*mass := by
          simpa only [show 73+(20+t+1)=(93+t)+1 by omega,pow_succ' 2] using now
        _ = _ := by rw [show 20+t+1=t+21 by omega,pow_add,Nat.mul_assoc,←base];rfl
    have other:=stable branch (by decide) coord
    rw [show 73+(20+t+1)=73+(20+t)+1 by omega,clearTail]
    split
    · rfl
    · rw [Bool.and_eq_true]
      refine ⟨by simpa only [show 73+(20+t)=93+t by omega] using other,?_⟩
      split
      · rw [Bool.and_eq_true]
        rw [advance,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<3)]
        exact ⟨decide_eq_true (by omega),ih⟩
      · rfl

#print axioms positive
end CollatzConjecture.OriginalDyadicOddTailStability
