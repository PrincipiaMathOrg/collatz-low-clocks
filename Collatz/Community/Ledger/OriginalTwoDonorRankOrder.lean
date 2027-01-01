import Collatz.Community.Ledger.OriginalTwoDonorResidualClocks

/-! # The two smaller comparisons themselves have strictly ordered ranks

The larger odd-block height puts its entire comparison, including its
upper partner, below the smaller starting value of the other comparison.
The bound retains an exponential factor in the smaller height.
-/
namespace CollatzConjecture.OriginalTwoDonorRankOrder

open OriginalPositiveCenterTwoBlock (Return)
open OriginalPositiveCenterTwoDonors (Donors)
open OriginalTwoDonorResidualClocks (height_separation)
open OriginalSinglePairReduction (upper)
open OriginalSignedWallIterationTariff (tariff)
open OneFamilyChainEndToEnd (V)
open private order from Collatz.Community.Ledger.OriginalPositiveCenterTwoDonors
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff

private theorem spare {k v : ℕ} (le : k≤v) : 2^(k/2)*2^v≤3^v := by
  let t := k/2
  let r := v-2*t
  have split : v=2*t+r := by dsimp only [r,t]; omega
  calc
    _ = 8^t*2^r := by
      change 2^t*2^v=_
      conv_lhs => rw [split,pow_add,pow_mul,←Nat.mul_assoc,←Nat.mul_pow]
      norm_num
    _ ≤ 9^t*3^r := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by
      conv_rhs => rw [split,pow_add,pow_mul]
      rfl

private theorem factor {k l n : ℕ} (separated : 4*k≤l) (room : n+21≤l) :
    2^(17+k/2)*3^(3*k)*(9*2^n) < 3^l*2^(3*k) := by
  let v := l-3*k
  have decomp : l=3*k+v := by dsimp only [v];omega
  have sparePow := spare (k:=k) (v:=v) (by dsimp only [v];omega)
  calc
    _ < 2^(n+21)*2^(k/2)*3^(3*k) := by
      rw [pow_add (2:ℕ) 17, pow_add (2:ℕ) n]
      have h : 9*(2:ℕ)^17<2^21 := by decide
      calc
        _ = (9*2^17)*(2^n*2^(k/2)*3^(3*k)) := by ring
        _ < 2^21*(2^n*2^(k/2)*3^(3*k)) :=
          Nat.mul_lt_mul_of_pos_right h (by positivity)
        _ = _ := by ring
    _ ≤ 2^l*2^(k/2)*3^(3*k) := by gcongr
    _ = (2^(k/2)*2^v)*(3^(3*k)*2^(3*k)) := by
      conv_lhs => rw [decomp,pow_add]
      ring
    _ ≤ 3^v*(3^(3*k)*2^(3*k)) := Nat.mul_le_mul_right _ sparePow
    _ = _ := by
      conv_rhs => rw [decomp,pow_add]
      ring

private theorem masses {k m X A D : ℕ} (donor : Return k m X A D) :
    3^k*(D+1)=2^m*X+1 ∧ 3^(3*k)*(A+1)=2^(3*k)*(2^m*X+1) := by
  obtain ⟨v,vp,eqn,rfl,rfl⟩ := donor.cofactor
  rw [Nat.sub_add_cancel (by positivity : 0<3^(2*k)*v),
    Nat.sub_add_cancel (by positivity : 0<2^(3*k)*v), ←eqn]
  constructor
  · rw [←Nat.mul_assoc,←pow_add, show k+2*k=3*k by omega]
  · ring

/-- This estimate is symmetric in the targets up to the factor nine.
The deeper auxiliary value dominates its own donor and is already
exponentially below the other donor. -/
theorem ordered {k m X A D l n Y C E : ℕ}
    (first : Return k m X A D) (second : Return l n Y C E)
    (near : Y≤9*X) (separated : 4*k≤l) (room : n+21≤l) :
    2^(17+k/2)*(E+1)<A+1 := by
  have bridge : 2^n*Y+1≤(9*2^n)*(2^m*X+1) := by
    have small := Nat.mul_le_mul_left (2^n) near
    have floor := Nat.le_mul_of_pos_left X (by positivity : 0<2^m)
    calc
      _ ≤ 2^n*(9*X)+1 := Nat.add_le_add_right small 1
      _ ≤ 2^n*(9*(2^m*X))+1 := by gcongr
      _ ≤ _ := by
        have h : 0<(2:ℕ)^n := by positivity
        nlinarith only [h]
  obtain ⟨_,src⟩ := masses first
  obtain ⟨aux,_⟩ := masses second
  apply Nat.lt_of_mul_lt_mul_left (a:=3^l*3^(3*k))
  calc
    _ = (2^(17+k/2)*3^(3*k))*(3^l*(E+1)) := by ring
    _ ≤ (2^(17+k/2)*3^(3*k))*((9*2^n)*(2^m*X+1)) := by
      rw [aux]
      exact Nat.mul_le_mul_left _ bridge
    _ = (2^(17+k/2)*3^(3*k)*(9*2^n))*(2^m*X+1) := by ring
    _ < (3^l*2^(3*k))*(2^m*X+1) :=
      Nat.mul_lt_mul_of_pos_right (factor separated room) (by positivity)
    _ = _ := by rw [Nat.mul_assoc (3^l),←src];ring

private theorem ranked {k A C E : ℕ} (deep : 21≤k) (le : C≤E)
    (gap : 2^(17+k/2)*(E+1)<A+1) :
    V C<V A ∧ V E<V A ∧ V (upper C)<V A ∧ V (upper E)<V A := by
  have threshold : 9*tariff≤2^(17+k/2) :=
    (by decide : 9*tariff≤2^27).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have paid : 9*tariff*E<A := by
    have cheap := Nat.mul_le_mul_right (E+1) threshold
    have pos : 0<9*tariff := by decide
    rw [Nat.mul_add,Nat.mul_one] at cheap
    omega
  have rank {x : ℕ} (small : x≤9*E) : V x<V A :=
    (rank_bounds x).2.trans_lt <| ((Nat.mul_le_mul_left tariff small).trans_lt
      (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using paid)).trans_le (rank_bounds A).1
  exact ⟨rank (by omega),rank (by omega),rank (by unfold upper;omega),rank (by unfold upper;omega)⟩

/-- Either orientation gives a second tier of genuinely smaller original
comparisons. Even the individual *upper values* of the deeper donor and its
auxiliary fit below the rank of the shallower admitted donor. -/
theorem pairs {k m l n Y A D C E : ℕ} (h : Donors k m l n Y A D C E)
    (left : m+21≤k) (right : n+21≤l) :
    (4*k<l ∧ 2^(17+k/2)*(E+1)<A+1 ∧
      V C<V A ∧ V E<V A ∧ V (upper C)<V A ∧ V (upper E)<V A) ∨
    (4*l<k ∧ 2^(17+l/2)*(D+1)<C+1 ∧
      V A<V C ∧ V D<V C ∧ V (upper A)<V C ∧ V (upper D)<V C) := by
  have sep := height_separation h.lower h.upper_donor left right
  by_cases kl : k≤l
  · rw [Nat.min_eq_left kl,Nat.max_eq_right kl] at sep
    have gap := ordered h.lower h.upper_donor (Nat.sub_le ..) sep.le right
    exact Or.inl ⟨sep,gap,ranked (by omega) (order h.upper_donor) gap⟩
  · have lk : l≤k := by omega
    rw [Nat.min_eq_right lk,Nat.max_eq_left lk] at sep
    have yp := h.lower.lower_price
    have near : Y≤9*upper Y := by unfold upper;omega
    have gap := ordered h.upper_donor h.lower near sep.le left
    exact Or.inr ⟨sep,gap,ranked (by omega) (order h.lower) gap⟩

#print axioms ordered
#print axioms pairs
end CollatzConjecture.OriginalTwoDonorRankOrder
