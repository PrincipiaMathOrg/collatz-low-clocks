import Collatz.Community.Ledger.WalletPumpedLetters
namespace CollatzConjecture.WalletPumpedWords
open WalletPumpedLetters (length mult excess total Linked Move)
def odds : List Bool→ℕ | []=>0 | b::bs=>(if b then 7 else 1)+odds bs
def bias : List Bool→ℕ | []=>0 | b::bs=>3^(odds bs)*excess b+2^(length b)*bias bs
theorem word_eq {x y:ℕ} (bs:List Bool) (eq:2^(total bs)*y=3^(odds bs)*x+bias bs):Linked bs x y:=by
  induction bs generalizing x with
  | nil=>simpa [total,odds,bias,Linked] using eq.symm
  | cons b bs ih=>
    have mb:3^(if b then 7 else 1)=mult b:=by cases b <;> decide
    have sum:2^(length b)*(2^(total bs)*y)=3^(odds bs)*(mult b*x+excess b)+2^(length b)*bias bs:=by
      rw [total,odds,bias,pow_add,pow_add,mb] at eq
      simpa only [Nat.mul_assoc,Nat.mul_add,Nat.add_assoc,Nat.mul_comm (mult b) (3^(odds bs))] using eq
    have cp:Nat.Coprime (2^(length b)) (3^(odds bs)):=((by decide:Nat.Coprime 2 3).pow_left _).pow_right _
    have div:2^(length b) ∣ 3^(odds bs)*(mult b*x+excess b):=by
      have d:2^(length b) ∣ 3^(odds bs)*(mult b*x+excess b)+2^(length b)*bias bs:=⟨_,sum.symm⟩
      exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr d
    obtain ⟨z,hz⟩:=cp.dvd_of_dvd_mul_left div
    refine ⟨z,hz.symm,ih ?_⟩
    rw [hz,show 3^(odds bs)*(2^(length b)*z)+2^(length b)*bias bs=
      2^(length b)*(3^(odds bs)*z+bias bs) by ring] at sum
    exact Nat.eq_of_mul_eq_mul_left (by positivity) sum
theorem progressions (a b A B:ℕ) (ap:0<a) (bp:0<b) (cp:Nat.Coprime a b):
    ∃u v:ℕ,∀t:ℕ,A+a*(u+b*t)=B+b*(v+a*t):=by
  let w:=Nat.chineseRemainder cp A B
  let K:=A+B+1
  let z:=w.val+a*b*K
  have ia:a∣a*b*K:=⟨b*K,by ring⟩
  have ib:b∣a*b*K:=⟨a*K,by ring⟩
  have za:z≡A [MOD a]:=by
    have e:z≡w.val [MOD a]:=by show (w.val+a*b*K)%a=w.val%a;rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd ia,Nat.add_zero,Nat.mod_mod]
    exact e.trans w.property.1
  have zb:z≡B [MOD b]:=by
    have e:z≡w.val [MOD b]:=by show (w.val+a*b*K)%b=w.val%b;rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd ib,Nat.add_zero,Nat.mod_mod]
    exact e.trans w.property.2
  have step:K≤a*b*K:=Nat.le_mul_of_pos_left _ (Nat.mul_pos ap bp)
  have left:A≤z:=by dsimp [z,K] at *;omega
  have right:B≤z:=by dsimp [z,K] at *;omega
  obtain ⟨u,hu⟩:a∣z-A:=(Nat.modEq_iff_dvd' left).mp za.symm
  obtain ⟨v,hv⟩:b∣z-B:=(Nat.modEq_iff_dvd' right).mp zb.symm
  have equal:A+a*u=B+b*v:=by omega
  refine ⟨u,v,fun t=>?_⟩
  rw [Nat.mul_add,Nat.mul_add,←Nat.add_assoc,←Nat.add_assoc,equal]
  ring
open WalletPumpedContacts (w suffix gain)
def shift (z:WalletCriticalSampleCheck.Row):ℕ:=gain z-2
def first (z:WalletCriticalSampleCheck.Row):ℕ:=(w z true+1)/3^(shift z)
theorem base (z:WalletCriticalSampleCheck.Row):3^(shift z)*first z=w z true+1:=by cases z <;> decide +kernel
theorem chart (z:WalletCriticalSampleCheck.Row) (bs:List Bool):
    ∃u r:ℕ,∀t:ℕ,
      let Z:=4616115714183+3^27*(u+2^(total bs+shift z+suffix z)*t)
      let R:=r+3^(odds bs+27)*t
      Linked bs Z (2^(shift z)*(first z+2^(suffix z)*R)):=by
  obtain ⟨u,r,eq⟩:=progressions (3^(odds bs+27)) (2^(total bs+shift z+suffix z))
    (3^(odds bs)*4616115714183+bias bs) (2^(total bs+shift z)*first z)
    (by positivity) (by positivity) (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _)
  refine ⟨u,r,fun t=>?_⟩
  dsimp only
  apply word_eq
  have h:=eq t
  simp only [pow_add] at h ⊢
  linear_combination -h
#print axioms chart
#print axioms word_eq
end CollatzConjecture.WalletPumpedWords
