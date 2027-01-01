import Collatz.Community.Ledger.WalletGrade3816Purchase
import Collatz.Community.Ledger.WalletMixedPhaseRealization
import Collatz.Community.Ledger.WalletUnitExponentLift
namespace CollatzConjecture.WalletGrade3816Cofinal
open WalletWholeCalledExit (Y O)
open WalletGrade3816Words (seed)
set_option exponentiation.threshold 12000
set_option maxHeartbeats 1000000

theorem classes (start : ℕ) :
    ∃ t≥start, ∀ trits centre bound, ∃ v≥bound, v≡centre [MOD 3^trits] ∧ ∃ U V p,
      Y v+112=2^199*U ∧ 3^130*U=5+2^(3824+2*t)*V ∧
      (3^(2+t)*V)%2^3474=seed ∧
      3^(3823+2*t)*V=1+2^7679*(4+8*p) :=by
  have sm:seed%8=1 ∨ seed%8=3:=by decide +kernel
  obtain ⟨a,large,unit⟩:=WalletUnitExponentLift.arbitrarily_large (n:=3471) sm (3821+start)
  let t:=a-3821
  have ka:3821+t=a:=by dsimp only [t];omega
  refine ⟨t,by dsimp only [t];omega,?_⟩
  intro trits centre bound
  let target:=1+2^7681
  have cop (p q : ℕ) : Nat.Coprime (3^p) (2^q):=((by decide : Nat.Coprime 3 2).pow_left p).pow_right q
  obtain ⟨base,wb⟩:=WalletMixedPhaseRealization.affine (cop (3823+2*t) 7682) 0 target (by positivity)
  simp only [Nat.zero_add] at wb
  obtain ⟨v,vb,three,U,V,head,shell,modV⟩:=WalletMixedPhaseRealization.physical (3824+2*t) 7682 base trits centre bound
  have whole : 3^(3823+2*t)*V≡target [MOD 2^7682]:=(modV.mul_left _).trans wb
  have small : target<2^7682:=by dsimp only [target];decide +kernel
  have m0: (3^(3823+2*t)*V)%2^7682=target:=Eq.trans whole (Nat.mod_eq_of_lt small)
  have targetle:target≤3^(3823+2*t)*V:=m0 ▸ Nat.mod_le _ _
  obtain ⟨p,ep⟩:=(Nat.modEq_iff_exists_eq_add targetle).mp whole.symm
  have hit : 3^(3823+2*t)*V=1+2^7679*(4+8*p):=by rw [ep];dsimp only [target];ring
  have targetOne : target ≡ 1 [MOD 2^3474]:=by decide +kernel
  have one := (whole.of_dvd (show 2^3474∣2^7682 from Nat.pow_dvd_pow _ (by decide))).trans targetOne
  change 3^a*seed ≡ 1 [MOD 2^3474] at unit
  have undo : 3^(3821+t)*(3^(2+t)*V) ≡ 3^(3821+t)*seed [MOD 2^3474] :=by
    rw [←Nat.mul_assoc,←pow_add,show 3821+t+(2+t)=3823+2*t by ring,ka]
    exact one.trans unit.symm
  have level:=Nat.ModEq.cancel_left_of_coprime (cop (3821+t) 3474).symm undo
  have boundSeed : seed<2^3474:=by decide +kernel
  exact ⟨v,vb,three,U,V,p,head,shell,Eq.trans level (Nat.mod_eq_of_lt boundSeed),hit⟩

theorem buys (W : ℕ→ℕ) (cap : ∀ c,c%419904=396370 → W c≤2^128*c)
    (floor : ∀ v,O v≤W (O v)) (start : ℕ) :
    ∃ t≥start, ∀ trits centre bound, ∃ v≥bound, v≡centre [MOD 3^trits] ∧
      WalletBoundedPaid.Bounded W (O v/288) (11731+2*t) :=by
  obtain ⟨t,ts,row⟩:=classes start
  refine ⟨t,ts,?_⟩
  intro trits centre B
  obtain ⟨v,vb,three,U,V,p,head,shell,lo,hi⟩:=row trits centre B
  exact ⟨v,vb,three,WalletGrade3816Purchase.bounded W cap (floor _) head shell lo hi⟩
#print axioms classes
#print axioms buys
end CollatzConjecture.WalletGrade3816Cofinal
