import Collatz.Community.Ledger.TriplingLowerFirstShortFrontier

/-! A light gate at 6Y−14 connects the original height-one parent to the
interval at Y/128−1 whenever 2^54 divides Y. -/

namespace CollatzConjecture.TriplingLowerFirstShortFiftyFour
open TriplingAffineRoute
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private link buy terminal upper from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

/-- Every height-one gap with 2^54 dividing its quarter coordinate pays the
original comparison, uniformly in its odd part. -/
theorem paid {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c q Y : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (gap : 81*c=32*q+4) (axis : 3*q+1=4*Y)
    (deep : 2^54∣Y) (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  obtain ⟨z,zz⟩:=deep
  have row : 58149737003040059690390169*k+35115900835240415623320427=295147905179352825856*z := by linarith only [physical,cv,gap,axis,zz]
  have kr : k%295147905179352825856=76869085199317623645 := residue (r:=76869085199317623645) (by decide) row (by decide)
  let n:=k/295147905179352825856
  have kk : k=76869085199317623645+295147905179352825856*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  let bound : Form := (3311608959747781406120504918451343349938195,12715312595542766575413698302604038832652288)
  let gate : Form := (1636932527345434204763840450349656375820274,6285195213566005335561053533150026217291776)
  let donor : Form := (2131422561647700787452917253059448406015,8183847934330736114011788454622429970432)
  let cofactor : Form := (119122634307609184876391283223,457385383007642017986653454336)
  have bb : B=value bound n := by dsimp only [bound,value];linarith only [physical,parent,kk]
  have ub : 9*B-1=value (upper bound) n := by
    dsimp only [bound,value,upper] at bb ⊢;clear * -bb;omega
  rw [ub,bb]
  rw [bb] at below
  have left := (link hp bound gate 121 55 (by decide +kernel) n).trans
    ((buy hw bound gate (by decide) n below).trans
    ((link hp (upper gate) donor 18 10 (by decide +kernel) n).trans
    (terminal hp hw bound donor (by decide) n below)))
  have right := (link hp (upper bound) cofactor 51 0 (by decide +kernel) n).trans
    (terminal hp hw bound cofactor (by decide) n below)
  exact left.trans right.symm

/-- The undivided cofactor comparison leaves only heights forty through
fifty-three in its height-one obligation. -/
theorem reduced {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {k v B c : ℕ} (physical : v=935833603+1549681956*k)
    (parent : 2048*(2^40*v)=81*B+509) (cv : 512*c=3^31*v+35)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B) :
    (P B↔P (9*B-1)) ↔
      (∀ d : ℕ, (8*d=3*c+1 ∨ 16*d=9*c+2 ∨ 32*d=27*c+4) → (P (32*d-5)↔P 1)) ∧
      (∀ q Y J u : ℕ, 81*c=32*q+4 → Odd q → 3*q+1=4*Y → Y=2^J*u → Odd u →
        40≤J → J<54 → (3^J*u)%4=3 → (P (27*Y-1)↔P 1)) := by
  have main:=TriplingLowerFirstShortFrontier.reduced hp physical parent cv below
  constructor
  · intro answer
    obtain ⟨first,last⟩:=main.mp answer
    refine ⟨first,?_⟩
    intro q Y J u gap odd axis yy ou lo _ s
    exact last q Y J u gap odd axis yy ou (yy ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 lo) u) s
  · rintro ⟨first,last⟩
    apply main.mpr
    refine ⟨first,?_⟩
    intro q Y J u gap odd axis yy ou dv sign
    have lo : 40≤J := by
      rw [yy] at dv
      by_contra! h
      obtain ⟨a,aa⟩:=dv
      have add : J+(40-J)=40 := Nat.add_sub_of_le (Nat.le_of_lt h)
      have poweq : (2:ℕ)^40=2^J*2^(40-J) := (congrArg (fun i : ℕ => 2^i) add.symm).trans (pow_add 2 J (40-J))
      rw [poweq,Nat.mul_assoc] at aa
      have cancel := Nat.eq_of_mul_eq_mul_left (show 0<2^J by positivity) aa
      have even : 2∣2^(40-J) := by
        exact (show (2:ℕ)^1∣2^(40-J) from Nat.pow_dvd_pow 2 (by clear * -h; omega))
      have uf : 2∣u := cancel ▸ dvd_mul_of_dvd_left even a
      have o:=Nat.odd_iff.mp ou
      clear * -uf o
      omega
    by_cases small : J<54
    · exact last q Y J u gap odd axis yy ou lo small sign
    · have large : 2^54∣Y := yy ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (Nat.le_of_not_gt small)) u
      have answer:=paid hp shallowAdaptiveTriplingWeight_compatible physical parent cv gap axis large below
      exact (main.mp answer).2 q Y J u gap odd axis yy ou dv sign

#print axioms paid
#print axioms reduced
end CollatzConjecture.TriplingLowerFirstShortFiftyFour
