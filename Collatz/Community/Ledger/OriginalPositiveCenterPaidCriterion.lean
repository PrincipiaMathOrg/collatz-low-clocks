import Collatz.Community.Ledger.WidePaidShortPaths
import Collatz.Community.Ledger.OriginalSinglePairReduction

/-! # Which fixed ordinary clocks force an affordable upper ancestor?

On a sufficiently deep ternary progression through a positive parent a,
the answer for a bounded clock is decided by a forward path to 9a−1
whose multiplicative slope exceeds the wallet price. The progression
and the lower bound on its index are explicit.
-/
namespace CollatzConjecture.OriginalPositiveCenterPaidCriterion

open Function
open OriginalSinglePairReduction (upper)
local notation "T" => shortcutStep
private abbrev fee : ℕ := 196609

def Favorable (a j : ℕ) : Prop := ∃ z>0, T^[j] z=upper a ∧
    9*196609*2^j < 3^(shortcutOddCount j z)

private theorem rates_ne (o j : ℕ) : 3^o ≠ 9*fee*2^j := by
  intro eqn
  have div : fee ∣ 3^o := by rw [eqn]; exact ⟨9*2^j,by ring⟩
  have cop := (by decide +kernel : Nat.Coprime fee 3).pow_right o
  have one:=Nat.eq_one_of_dvd_coprimes cop (dvd_refl _) div
  norm_num at one

private theorem center {a H o : ℕ} (ap : 0<a) (fits : o ≤ H) (t : ℕ) :
    let v:=3^(H-o)*t
    a+3^H*t=a+3^o*v ∧ upper (a+3^H*t)=upper a+3^o*(9*v) := by
  dsimp only
  have split : 3^H = 3^o*3^(H-o) := by rw [←pow_add,show o+(H-o)=H by omega]
  have eqn : 9*(a+3^H*t)=9*a+3^o*(9*(3^(H-o)*t)) := by rw [split];ring
  unfold upper
  exact ⟨by rw [split];ring,by omega⟩

/-- An actual paid path with at most the available ternary precision
in odd steps must pull back to a strictly favorable path at the center. -/
theorem of_visit {a H j y t : ℕ} (ap : 0<a) (beyond : a<t)
    (yp : 0<y) (cost : 196609*y ≤ a+3^H*t) (fits : shortcutOddCount j y ≤ H)
    (hit : T^[j] y=upper (a+3^H*t)) : Favorable a j := by
  let o:=shortcutOddCount j y
  let v:=3^(H-o)*t
  obtain ⟨par,up⟩:=center ap fits t
  have pos : 0<upper a := by unfold upper;omega
  obtain ⟨z,zp,ref,src,odds,_⟩:=WidePaidShortPaths.lift_from_center pos rfl (hit.trans up)
  change y=z+2^j*(9*v) at src
  change a+3^H*t=a+3^o*v at par
  have budget : fee*z+(9*fee*2^j)*v ≤ a+3^o*v := calc
    _ = fee*y := by rw [src];ring
    _ ≤ _ := cost.trans_eq par
  have room : a<v := beyond.trans_le (Nat.le_mul_of_pos_left t (by positivity : 0<(3:ℕ)^(H-o)))
  have gain : 9*fee*2^j < 3^o := by
    by_contra! small
    have strict := lt_of_le_of_ne small (rates_ne o j)
    have cmp := Nat.mul_le_mul_right v (Nat.succ_le_of_lt strict)
    rw [Nat.succ_mul] at cmp
    omega
  exact ⟨z,zp,ref,by rw [odds];exact gain⟩

/-- Conversely, a favorable path pays at every sufficiently large shift.
The necessary precision is its odd count, independent of shift size. -/
theorem visit_of_rate {a j z H t : ℕ} (ap : 0<a) (zp : 0<z) (hit : T^[j] z=upper a)
    (rate : 9*196609*2^j < 3^(shortcutOddCount j z)) (fits : shortcutOddCount j z ≤ H)
    (money : 196609*z ≤ t) : ∃ y>0, 196609*y ≤ a+3^H*t ∧ T^[j] y=upper (a+3^H*t) := by
  let o:=shortcutOddCount j z
  let v:=3^(H-o)*t
  obtain ⟨par,up⟩:=center ap fits t
  change a+3^H*t=a+3^o*v at par
  change upper (a+3^H*t)=upper a+3^o*(9*v) at up
  have room : fee*z ≤ v := money.trans (Nat.le_mul_of_pos_left t (by positivity : 0<(3:ℕ)^(H-o)))
  have gain:=Nat.mul_le_mul_right v (Nat.succ_le_of_lt rate)
  change (9*fee*2^j+1)*v ≤ 3^o*v at gain
  rw [Nat.add_mul,one_mul] at gain
  refine ⟨z+2^j*(9*v),by omega,?_,?_⟩
  · rw [par,show 196609*(z+2^j*(9*v))=fee*z+(9*fee*2^j)*v by ring]
    omega
  · rw [shortcutIterate_add_pow,hit,shortcutSlope_eq_three_pow,up]

/-- Exact decision for a fixed clock throughout the stated progression. -/
theorem clock_iff {a H j t : ℕ} (ap : 0<a) (clock : j ≤ H) (beyond : a<t)
    (large : 196609*(2^j*upper a) ≤ t) :
    (∃ y>0, 196609*y ≤ a+3^H*t ∧ T^[j] y=upper (a+3^H*t)) ↔ Favorable a j := by
  constructor
  · rintro ⟨y,yp,fee,hit⟩
    exact of_visit ap beyond yp fee ((shortcutOddCount_le j y).trans clock) hit
  · rintro ⟨z,zp,ref,rate⟩
    have b:=shortcutSlope_mul_le_shortcutIterate j z
    rw [ref] at b
    have size := (Nat.le_mul_of_pos_left z (shortcutSlope_pos j z)).trans b
    exact visit_of_rate ap zp ref rate ((shortcutOddCount_le j z).trans clock)
      ((Nat.mul_le_mul_left _ size).trans large)

/-- One finite set of center-path tests decides all clocks up to J. -/
theorem window_iff {a H J t : ℕ} (ap : 0<a) (clock : J ≤ H) (beyond : a<t)
    (large : 196609*(2^J*upper a) ≤ t) :
    (∃ j ≤ J, ∃ y>0, 196609*y ≤ a+3^H*t ∧ T^[j] y=upper (a+3^H*t)) ↔
      ∃ j ≤ J, Favorable a j := by
  have atClock (j : ℕ) (time : j ≤ J) := clock_iff ap (time.trans clock) beyond
    ((Nat.mul_le_mul_left 196609 (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) time))).trans large)
  exact ⟨fun ⟨j,h,hit⟩=>⟨j,h,(atClock j h).mp hit⟩,fun ⟨j,h,rate⟩=>⟨j,h,(atClock j h).mpr rate⟩⟩

#print axioms of_visit
#print axioms clock_iff
#print axioms window_iff
end CollatzConjecture.OriginalPositiveCenterPaidCriterion
