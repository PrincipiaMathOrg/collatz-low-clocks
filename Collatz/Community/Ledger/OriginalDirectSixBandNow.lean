import Collatz.Community.Ledger.OriginalDirectSixRowsNow

namespace CollatzConjecture.OriginalDirectSixBandNow
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B parent_fee)
open UniversalIntegerRelay (W)
open OriginalDirectSixRowsNow (C X row six_prefix)
open OriginalInverseOddStretchNow (contact)
open CofactorTerminalPaymentNow (cost_value)
open private sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
set_option maxHeartbeats 4000000

def odds (sameRow : Bool) : ℕ := if sameRow then 2 else 4
def debt (sameRow : Bool) : ℕ := if sameRow then 172 else 213

theorem geometry (sameRow : Bool) (z : ℕ) :
    3^odds sameRow*C sameRow z+debt sameRow=64*(X sameRow z+2) := by
  cases sameRow <;> norm_num [odds,debt,C,X] <;> ring

/-- Sharp open dyadic band from a positive affine carry and a slope
between the target tariff and 3/2 times that tariff. -/
theorem cash_band (B C y P U L Z R : ℕ) (hp : 0 < P) (hu : 0 < U)
    (hl : 0 < L) (hz : 0 < Z) (hr : 0 < R)
    (hb : 16 < B) (source : L*(B-1) ≤ y) (target : y ≤ L*B)
    (head : 8*P*U ≤ B) (cash : P*U*L ≤ Z) (prev : 2*Z < 3*(P*U*L))
    (carry : R ≤ U*Z) (bal : Z*C+R=U*y) :
    B < 2*P*C ∧ P*C < B := by
  constructor
  · by_contra! bad
    have h1 : 2*P*(Z*C) ≤ Z*B := by
      calc
        _ = Z*(2*P*C) := by ring
        _ ≤ _ := Nat.mul_le_mul_left Z bad
    have h2 : 8*P*R ≤ Z*B := calc
      _ ≤ (8*P)*(U*Z) := Nat.mul_le_mul_left _ carry
      _ = Z*(8*P*U) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ head
    have h3 : 8*P*(U*y) ≤ 5*Z*B := by
      rw [←bal]
      nlinarith only [h1,h2]
    have h4 : 8*(P*U*L)*(B-1) ≤ 5*Z*B := calc
      _ = (8*P*U)*(L*(B-1)) := by ring
      _ ≤ (8*P*U)*y := Nat.mul_le_mul_left _ source
      _ = 8*P*(U*y) := by ring
      _ ≤ _ := h3
    have h5 : 10*Z*B < 15*(P*U*L)*B := calc
      _ = (2*Z)*(5*B) := by ring
      _ < (3*(P*U*L))*(5*B) :=
        Nat.mul_lt_mul_of_pos_right prev (by positivity)
      _ = _ := by ring
    have h6 : 16*(P*U*L)*(B-1) ≤ 10*Z*B := by nlinarith only [h4]
    have bsmall : 15*B ≤ 16*(B-1) := by omega
    have h7 : 15*(P*U*L)*B ≤ 16*(P*U*L)*(B-1) := calc
      _ = (P*U*L)*(15*B) := by ring
      _ ≤ (P*U*L)*(16*(B-1)) := Nat.mul_le_mul_left _ bsmall
      _ = _ := by ring
    omega
  · by_contra! bad
    have h1 : Z*B ≤ P*(Z*C) := calc
      _ ≤ Z*(P*C) := Nat.mul_le_mul_left _ bad
      _ = _ := by ring
    have hf : Z*C < U*y := by omega
    have h2 : P*(Z*C) < P*(U*y) := Nat.mul_lt_mul_of_pos_left hf hp
    have h3 : P*(U*y) ≤ Z*B := calc
      _ ≤ P*(U*(L*B)) := Nat.mul_le_mul_left P (Nat.mul_le_mul_left U target)
      _ = (P*U*L)*B := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ cash
    omega

/-- The actual six-prefix geometry and the entire inverse preword
give a single cleared balance with a positive, controlled carry. -/
theorem balance (sameRow : Bool) (z x y n m p K S : ℕ)
    (hn : 2 ≤ n) (hS : S ≤ 2^K*3^p)
    (pre : 3^p*x+S=2^K*y)
    (shape : 3^n*(X sameRow z+2)=2^(n+1)*(2^m*x+1)) :
    ∃ R : ℕ, 0 < R ∧ R ≤ 2^(7+n+m+K)*3^(n+p+odds sameRow) ∧
      3^(n+p+odds sameRow)*C sameRow z+R=2^(7+n+m+K)*y := by
  let I := 7+n+m+K
  let Z := 3^(n+p+odds sameRow)
  let L := debt sameRow*3^(n+p)+2^(n+7+m)*S
  let E := 2^(n+7)*3^p
  have eq : Z*C sameRow z+L=2^I*y+E := by
    dsimp [Z,L,I,E]
    calc
      _ = 3^(n+p)*(3^odds sameRow*C sameRow z+debt sameRow)+2^(n+7+m)*S := by
        simp only [pow_add];ring
      _ = 3^(n+p)*(64*(X sameRow z+2))+2^(n+7+m)*S := by rw [geometry]
      _ = 64*3^p*(3^n*(X sameRow z+2))+2^(n+7+m)*S := by rw [pow_add (3:ℕ) n p];ring
      _ = 64*3^p*(2^(n+1)*(2^m*x+1))+2^(n+7+m)*S := by rw [shape]
      _ = 2^(n+7)*(2^m*(3^p*x+S)+3^p) := by simp only [pow_add];norm_num;ring
      _ = _ := by rw [pre];simp only [pow_add];ring
  have bpos : 128 < debt sameRow := by cases sameRow <;> decide
  have bnd : debt sameRow ≤ 24*3^odds sameRow := by cases sameRow <;> decide
  have hp2 : (2:ℕ)^n ≤ 3^n := Nat.pow_le_pow_left (by decide) _
  have hlt : E < debt sameRow*3^(n+p) := by
    dsimp [E]
    calc
      _ = (128*2^n)*3^p := by rw [pow_add];norm_num;ring
      _ < (debt sameRow*2^n)*3^p :=
        Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right bpos (Nat.two_pow_pos _)) (by positivity)
      _ ≤ (debt sameRow*3^n)*3^p :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp2)
      _ = _ := by rw [pow_add];ring
  have hpL : E < L := by dsimp [L];omega
  let R := L-E
  have hr : 0 < R := by dsimp [R];omega
  have hR : R+E=L := by dsimp [R];omega
  have eq' : Z*C sameRow z+R=2^I*y := by omega
  have oo : 2 ≤ odds sameRow := by cases sameRow <;> decide
  have hZ : Z=3^p*3^(n+odds sameRow) := by dsimp [Z];simp only [pow_add];ring
  have hbase : 2 ≤ (3:ℕ)^(n+odds sameRow) := by
    have h : (3:ℕ)^1 ≤ 3^(n+odds sameRow) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h
    omega
  have hI : 1 ≤ I := by dsimp [I];omega
  have Ihalf : (2:ℕ)^I=2^(I-1)*2 := by
    rw [←pow_succ,show I-1+1=I by omega]
  have h24 : 24 ≤ (2:ℕ)^(I-1) := by
    have h : (2:ℕ)^5 ≤ 2^(I-1) :=
      Nat.pow_le_pow_right (by decide) (by dsimp [I];omega)
    norm_num at h
    omega
  have hfirst : debt sameRow*3^(n+p) ≤ 2^(I-1)*Z := calc
    _ ≤ (24*3^odds sameRow)*3^(n+p) := Nat.mul_le_mul_right _ bnd
    _ = 24*Z := by dsimp [Z];simp only [pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_right _ h24
  have hsecond : 2^(n+7+m)*S ≤ 2^(I-1)*Z := calc
    _ ≤ 2^(n+7+m)*(2^K*3^p) := Nat.mul_le_mul_left _ hS
    _ = 2^I*3^p := by dsimp [I];simp only [pow_add];ring
    _ = (2^(I-1)*3^p)*2 := by rw [Ihalf];ring
    _ ≤ (2^(I-1)*3^p)*3^(n+odds sameRow) := Nat.mul_le_mul_left _ hbase
    _ = _ := by rw [hZ];ring
  have hL : L ≤ 2^I*Z := calc
    _ ≤ 2^(I-1)*Z+2^(I-1)*Z := Nat.add_le_add hfirst hsecond
    _ = _ := by rw [Ihalf];ring
  refine ⟨R,hr,?_,eq'⟩
  change R ≤ 2^I*Z
  exact (Nat.sub_le L E).trans hL

/-- Actual same-row contact and exact affine carry before applying
any price inequalities. This kernel is shared by dyadic and rational
price intervals. -/
theorem physical_contact (sameRow : Bool) (x y z n m p K S : ℕ)
    (hn : 2 ≤ n) (hS : S ≤ 2^K*3^p)
    (pre : 3^p*x+S=2^K*y) (hit : shortcutStep^[K] x=y)
    (shape : 3^n*(X sameRow z+2)=2^(n+1)*(2^m*x+1)) :
    0 < C sameRow z ∧ C sameRow z%576=row sameRow ∧
      C sameRow z%9=1 ∧ W (C sameRow z)=81000*C sameRow z ∧
      shortcutStep^[7+n+m+K] (C sameRow z)=y ∧
      ∃ R : ℕ, 0 < R ∧ R ≤ 2^(7+n+m+K)*3^(n+p+odds sameRow) ∧
        3^(n+p+odds sameRow)*C sameRow z+R=2^(7+n+m+K)*y := by
  obtain ⟨pos,res,unit,fee,pre6⟩ := six_prefix sameRow z
  obtain ⟨R,hr,hR,bal⟩ := balance sameRow z x y n m p K S hn hS pre shape
  have eq : 3^n*((X sameRow z+1)*3^0+1)=2^(n+1)*(2^m*x+1) := by simpa using shape
  have rest := contact x (X sameRow z+1) 0 n m (by omega) eq
  have rest' : shortcutStep^[n+1+m] (X sameRow z)=x := by simpa using rest
  have first : shortcutStep^[7+n+m] (C sameRow z)=x := by
    rw [show 7+n+m=(n+1+m)+6 by omega,iterate_add_apply,pre6,rest']
  have full : shortcutStep^[7+n+m+K] (C sameRow z)=y := by
    rw [show 7+n+m+K=K+(7+n+m) by omega,iterate_add_apply,first,hit]
  exact ⟨pos,res,unit,fee,full,R,hr,hR,bal⟩

/-- Original clock zero physical donor in the prescribed price band.
The label theorem is conditional on the unchanged small-label budget;
no convergence claim for small d is hidden in the physical result. -/
theorem physical_band (sameRow : Bool) (t x y z n m p K S d g : ℕ)
    (hn : 2 ≤ n) (hS : S ≤ 2^K*3^p)
    (pre : 3^p*x+S=2^K*y) (hit : shortcutStep^[K] x=y)
    (shape : 3^n*(X sameRow z+2)=2^(n+1)*(2^m*x+1))
    (hb : 16 < B t) (source : 3^g*(B t-1) ≤ y) (target : y ≤ 3^g*B t)
    (head : 8*2^d*2^(7+n+m+K) ≤ B t)
    (cash : 2^d*2^(7+n+m+K)*3^g ≤ 3^(n+p+odds sameRow))
    (prev : 2*3^(n+p+odds sameRow) < 3*(2^d*2^(7+n+m+K)*3^g)) :
    0 < C sameRow z ∧ C sameRow z%576=row sameRow ∧
      C sameRow z%9=1 ∧ W (C sameRow z)=81000*C sameRow z ∧
      B t < 2*2^d*C sameRow z ∧ 2^d*C sameRow z < B t ∧
      shortcutStep^[7+n+m+K] (C sameRow z)=y ∧
      (101 ≤ d → ∀ P : ℕ → Prop, (∀ j,P j ↔ P (shortcutStep j)) →
        TriplingAgreementBelowWith W P (B t) → (P y ↔ P 1)) := by
  obtain ⟨pos,res,unit,fee,full,R,hr,hR,bal⟩ :=
    physical_contact sameRow x y z n m p K S hn hS pre hit shape
  obtain ⟨floor,shr⟩ := cash_band (B t) (C sameRow z) y (2^d)
    (2^(7+n+m+K)) (3^g) (3^(n+p+odds sameRow)) R
    (by positivity) (by positivity) (by positivity) (by positivity)
    hr hb source target head cash prev hR bal
  refine ⟨pos,res,unit,fee,floor,shr,full,?_⟩
  intro hd P inv below
  have co : EvenCoverActualParent.cost ≤ 81000*2^d := by
    calc
      _ ≤ 81000*2^101 := by rw [cost_value];decide +kernel
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)
  have fc : EvenCoverActualParent.cost*C sameRow z ≤ EvenCoverActualParent.W (B t) := calc
    _ ≤ (81000*2^d)*C sameRow z := Nat.mul_le_mul_right _ co
    _ = 81000*(2^d*C sameRow z) := by ring
    _ ≤ 81000*B t := Nat.mul_le_mul_left _ shr.le
    _ = _ := (parent_fee t).symm
  exact (sameLabel inv (j:=0) full).symm.trans
    (EvenCoverActualParent.small_label inv below pos fc)

#print axioms geometry
#print axioms cash_band
#print axioms balance
#print axioms physical_contact
#print axioms physical_band
end CollatzConjecture.OriginalDirectSixBandNow
