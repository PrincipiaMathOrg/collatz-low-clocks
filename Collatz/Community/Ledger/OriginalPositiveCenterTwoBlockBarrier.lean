import Collatz.Community.Ledger.OriginalPositiveCenterTwoBlock

/-! # A size obstruction for an odd block followed by halvings

At either positive ternary center, the size of an admitted smaller donor
limits its halving tail. Every sufficiently high ternary precision has a
grade-two representative in the previous exit's binary class for which both
arms miss all such donors. The representatives are constructed by arithmetic
congruences; no earlier sparse trajectory is assumed.
-/
namespace CollatzConjecture.OriginalPositiveCenterTwoBlockBarrier

open OriginalPositiveCenterTwoBlock (word word_counts lower_route)
open OriginalSinglePairReduction (upper)
open OriginalSignedWallExitIteration (grade)
open TriplingPhysicalBitHorizonWords (Route route_iff)
open private route_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase
open private even_route from Collatz.Community.Ledger.TriplingOriginalSymmetricSelection
open private upper_phase grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement

private theorem odd_balance {n C Z : ℕ} (path : Route (List.replicate n true) C Z) :
    2^n*(Z+1)=3^n*(C+1) := by
  induction n generalizing C with
  | zero => change C=Z at path;simp [path]
  | succ n ih =>
    rw [List.replicate_succ] at path
    obtain ⟨x,step,tail⟩:=path
    have eqn : 2*(x+1)=3*(C+1) := by omega
    calc
      _=2*(2^n*(Z+1)) := by rw [pow_succ'];ring
      _=2*(3^n*(x+1)) := by rw [ih tail]
      _=3^n*(2*(x+1)) := by ring
      _=_ := by rw [eqn,pow_succ];ring

/-- The divided cofactor exists for every literal word of this form. -/
theorem block_iff {n m C X : ℕ} : Route (word n m) C X ↔
    ∃ v>0, C+1=2^n*v ∧ 3^n*v=2^m*X+1 := by
  constructor
  · intro path
    obtain ⟨mid,odd,even⟩:=(route_append ..).mp path
    have unique:=((route_iff _ _ _).mp even).symm.trans ((route_iff _ _ _).mp (even_route m X))
    have midEq : mid=2^m*X := Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel unique)
    have eqn:=odd_balance odd
    rw [midEq] at eqn
    obtain ⟨v,ev⟩:=((by decide : Nat.Coprime 2 3).pow n n).dvd_of_dvd_mul_left
      (show 2^n∣3^n*(C+1) from ⟨_,eqn.symm⟩)
    have positive : 0<v := by by_contra! zero;rw [show v=0 by omega,Nat.mul_zero] at ev;omega
    rw [ev,show 3^n*(2^n*v)=2^n*(3^n*v) by ring] at eqn
    exact ⟨v,positive,ev,(Nat.eq_of_mul_eq_mul_left (by positivity) eqn).symm⟩
  · rintro ⟨v,vp,ec,ex⟩
    have cEq : C=2^n*v-1 := by omega
    rw [cEq]
    exact lower_route vp ex

/-- A numerically smaller source has 3m<2n, even before imposing ternary
admission or any fixed multiplier on its price. -/
theorem clock_bound {n m C X : ℕ} (small : C<X) (path : Route (word n m) C X) : 3*m<2*n := by
  obtain ⟨v,_,ec,ex⟩:=block_iff.mp path
  have mass : (2^n*2^m)*X+2^n=3^n*(C+1) := calc
    _=2^n*(2^m*X+1) := by ring
    _=_ := by rw [←ex,ec];ring
  have order:=Nat.mul_le_mul_left (3^n) (by omega : C+1≤X)
  have positive : 0<(2:ℕ)^n := by positivity
  have rate : 2^(n+m)<3^n := Nat.lt_of_mul_lt_mul_right
    (show 2^(n+m)*X<3^n*X by rw [pow_add];omega)
  have power : 2^(3*(n+m))<2^(5*n) := calc
    _=(2^(n+m))^3 := by rw [←pow_mul,Nat.mul_comm 3]
    _<(3^n)^3 := Nat.pow_lt_pow_left rate (by decide)
    _=(3^3)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm n]
    _≤(2^5)^n := Nat.pow_le_pow_left (by decide) _
    _=_ := (pow_mul ..).symm
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp power
  omega

/-- The center a is the corresponding original endpoint, while the numerical
bound on C is always the smaller original parent Y. -/
theorem cubic {H b Y C X a n m : ℕ} (sector : b=1 ∨ b=19) (scope : b≤Y)
    (near : Y ≡ b [MOD 3^(H+2)]) (positive : 0<C) (admitted : C%9=1) (smaller : C<Y)
    (side : (X=Y ∧ a=b) ∨ (X=upper Y ∧ a=upper b)) (path : Route (word n m) C X) :
    (3^(H+1)-1)^3<a^3*Y^2 := by
  have bp : 0<b := by omega
  have xp : Y≤X := by rcases side with ⟨rfl,_⟩|⟨rfl,_⟩;omega;unfold upper;omega
  have ap : 0<a := by rcases side with ⟨_,rfl⟩|⟨_,rfl⟩;omega;unfold upper;omega
  have arm : X=Y ∨ X=upper Y := side.imp And.left And.left
  have cost:=OriginalGradeTwoInverseBarrier.odd_cost sector scope near positive admitted smaller arm path
  rw [(word_counts n m).2] at cost
  have target : X ≡ a [MOD 3^(H+1)] := by
    have short:=near.of_dvd (pow_dvd_pow 3 (by omega : H+1≤H+2))
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact short
    · exact upper_phase bp scope short
  obtain ⟨v,vp,ec,ex⟩:=block_iff.mp path
  have div : 3^(H+1)∣2^m*X+1 := ex ▸ (pow_dvd_pow 3 (by omega : H+1≤n)).trans (dvd_mul_right _ _)
  have red := ((target.mul_left (2^m)).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr div)
  have size := Nat.le_of_dvd (by positivity : 0<2^m*a+1) (Nat.modEq_zero_iff_dvd.mp red)
  have halving:=clock_bound (smaller.trans_le xp) path
  have cp : 2^n≤C+1 := ec ▸ Nat.le_mul_of_pos_right _ vp
  have bound : (2^m)^3<Y^2 := calc
    _=2^(3*m) := by rw [←pow_mul,Nat.mul_comm m]
    _<2^(2*n) := Nat.pow_lt_pow_right (by decide) halving
    _=(2^n)^2 := by rw [←pow_mul,Nat.mul_comm 2]
    _≤Y^2 := Nat.pow_le_pow_left (by omega) _
  calc
    _≤(2^m*a)^3 := Nat.pow_le_pow_left (by omega) _
    _=a^3*(2^m)^3 := by rw [mul_pow,Nat.mul_comm]
    _<_ := Nat.mul_lt_mul_of_pos_left bound (by positivity)

/-- The shared upper bound uses 170, the larger of the four fixed endpoints. -/
theorem no_donor {H b Y : ℕ} (sector : b=1 ∨ b=19) (scope : b≤Y) (near : Y ≡ b [MOD 3^(H+2)])
    (space : 170^3*Y^2≤(3^(H+1)-1)^3) :
    ∀ {C X n m : ℕ}, 0<C → C%9=1 → C<Y → (X=Y ∨ X=upper Y) → ¬Route (word n m) C X := by
  intro C X n m pos ad less arm path
  have block {a : ℕ} (bd : a≤170) (side : (X=Y ∧ a=b) ∨ (X=upper Y ∧ a=upper b)) : False :=
    (cubic sector scope near pos ad less side path).not_ge
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bd _)).trans space)
  rcases arm with h|h
  · exact block (by omega : b≤170) (.inl ⟨h,rfl⟩)
  · exact block (by unfold upper;omega : upper b≤170) (.inr ⟨h,rfl⟩)

private abbrev factor : ℕ := 9*2^30+19

/-- For every H≥56 there is a grade-two representative in the exit's exact
binary class and the selected H+2 ternary places. Neither original arm has
a positive smaller admitted donor of these two-block words at any clock. -/
theorem profile (H b : ℕ) (deep : 56≤H) (sector : b=1 ∨ b=19) :
    ∃ Y, 3^H<Y ∧ Y≤(9*2^30+19)*3^H ∧ Y ≡ 328092159 [MOD 2^30] ∧
      Y ≡ b [MOD 3^(H+2)] ∧ Y%144=127 ∧ grade Y=2 ∧
      ∀ {C X n m : ℕ}, 0<C → C%9=1 → C<Y → (X=Y ∨ X=upper Y) → ¬Route (word n m) C X := by
  let q:=3^(H+2)
  obtain ⟨t,small,choose⟩:=linear_class (p:=2^30) (a:=q) (b:=b+q) (t:=328092159)
    (by decide) ((by decide : Nat.Coprime 2 3).pow 30 (H+2))
  let Y:=b+q*(t+1)
  have eqn : Y=b+q+q*t := by dsimp only [Y];ring
  have binary : Y ≡ 328092159 [MOD 2^30] := by rw [eqn];exact (choose t).mpr (Nat.ModEq.refl t)
  have near : Y ≡ b [MOD 3^(H+2)] := by dsimp only [Y,q];simp [Nat.ModEq]
  have base : q=9*3^H := by dsimp only [q];rw [pow_add];ring
  have powerpos : 0<(3:ℕ)^H := by positivity
  have pos : 0<b := by omega
  have scope : b≤Y := Nat.le_add_right ..
  have big : 3^H<Y := by rw [eqn,base];omega
  have upperBound : Y≤factor*3^H := calc
    _≤b+q*2^30 := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : t+1≤2^30)) _
    _≤19*3^H+q*2^30 := Nat.add_le_add_right (by nlinarith only [powerpos,show b≤19 by omega]) _
    _=_ := by rw [base];dsimp only [factor];ring
  have place := grade_of_class (by omega : 2+1≤H+2) (grade_centers sector) near
  have nine : Y%9=1 := by
    have part : Y ≡ b [MOD 9] := near.of_dvd (show 3^2∣3^(H+2) from pow_dvd_pow 3 (by omega))
    change Y%9=b%9 at part
    omega
  have bin : Y%16=15 := binary.of_dvd (by decide : 16∣2^30)
  have limit : 170^3*factor^2≤3^H := (by decide +kernel : 170^3*factor^2≤3^56).trans
    (Nat.pow_le_pow_right (by decide) deep)
  have room : 170^3*Y^2≤(3^(H+1)-1)^3 := calc
    _≤170^3*(factor*3^H)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upperBound _)
    _=(170^3*factor^2)*(3^H)^2 := by ring
    _≤3^H*(3^H)^2 := Nat.mul_le_mul_right _ limit
    _=(3^H)^3 := by ring
    _≤_ := Nat.pow_le_pow_left (by rw [pow_succ];omega) _
  exact ⟨Y,big,upperBound,binary,near,by omega,place,no_donor sector scope near room⟩

#print axioms block_iff
#print axioms clock_bound
#print axioms cubic
#print axioms profile
end CollatzConjecture.OriginalPositiveCenterTwoBlockBarrier
