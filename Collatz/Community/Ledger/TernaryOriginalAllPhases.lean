import Collatz.Community.Ledger.TernaryOriginalSmallPhase
import Collatz.Community.Ledger.ExactGateMeetWord314

/-!
# The surviving original 81st exponent family is paid for every `u`

For `B = parent u = K*2^(786+4374u) - 101` (fee `W B = 81000*B`) three cheaper original
donors, valid for EVERY `u`, give the whole comparison `Q P B`:

* `c1 = 2^26 X - 85`            (row 303),  `T^23 c1 = T^24 B`,  `T^36 (9 c1 - 1) = T^36 (9 c2 - 1)`;
* `c2 = 3*2^26 X - 149`         (row 303),  `T^14 c2 = T^23 (9 c3 - 1)`;
* `c3 = (2^35 X - 24484)/243`   (row 224),  `T^35 c3 = T^27 (9 B - 1)`,

with `X = (K/3)*2^(759+4374u)`.  Part think-529f2dfddafb (Fable 5.2).
-/

namespace CollatzConjecture.TernaryOriginalAllPhases
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open TernaryOriginalSmallPhase (K primitive a X parent parent_shape parent_contacts)
open private transfer parent_money x_phase from Collatz.Community.Ledger.TernaryOriginalSmallPhase

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2500

theorem x_mod (u : ℕ) : X u%2187=1232 := by
  have h := x_phase (M:=2187) (u₀:=0) (stride:=1) (j:=u) (residue:=1232)
    (by decide +kernel) (by decide +kernel)
  rwa [Nat.zero_add,Nat.one_mul] at h

theorem x_even (u : ℕ) : ∃ Y : ℕ,0<Y ∧ X u=1024*Y := by
  refine ⟨primitive*2^(a u-37),by unfold primitive;positivity,?_⟩
  have time : a u-27=10+(a u-37) := by unfold a;omega
  unfold X
  rw [time,pow_add]
  ring

theorem x_big (u : ℕ) : 1000000000≤X u := by
  have small : 1000000000≤primitive := by unfold primitive;omega
  have grow : primitive≤primitive*2^(a u-27) := Nat.le_mul_of_pos_right _ (by positivity)
  unfold X
  omega

def c1 (u : ℕ) : ℕ := 67108864*X u-85
def c2 (u : ℕ) : ℕ := 201326592*X u-149
def c3 (u : ℕ) : ℕ := 174202459444+2^35*(9*(X u/2187))

theorem contact1 (u : ℕ) : shortcutStep^[23] (c1 u)=shortcutStep^[24] (parent u) := by
  obtain ⟨first,_⟩:=parent_contacts u
  obtain ⟨Y,pos,even⟩:=x_even u
  have shape : c1 u=8388523+2^23*(8*X u-1) := by unfold c1;omega
  rw [first,shape,shortcutIterate_add_pow,
    show shortcutStep^[23] 8388523=531440 by decide +kernel,
    show shortcutSlope 23 8388523=531441 by decide +kernel]
  omega

theorem contact2 (u : ℕ) : shortcutStep^[36] (9*c1 u-1)=shortcutStep^[36] (9*c2 u-1) := by
  obtain ⟨Y,pos,even⟩:=x_even u
  have left : 9*c1 u-1=68719475970+2^36*(9*Y-1) := by unfold c1;omega
  have right : 9*c2 u-1=68719475394+2^36*(27*Y-1) := by unfold c2;omega
  rw [left,right,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[36] 68719475970=1162261460 by decide +kernel,
    show shortcutSlope 36 68719475970=1162261467 by decide +kernel,
    show shortcutStep^[36] 68719475394=387420482 by decide +kernel,
    show shortcutSlope 36 68719475394=387420489 by decide +kernel]
  omega

theorem contact3 (u : ℕ) : shortcutStep^[14] (c2 u)=shortcutStep^[23] (9*c3 u-1) := by
  obtain ⟨Y,pos,even⟩:=x_even u
  have phase:=x_mod u
  have left : c2 u=16235+2^14*(12288*X u-1) := by unfold c2;omega
  have right : 9*c3 u-1=1567822134995+2^23*(331776*(X u/2187)) := by unfold c3;omega
  rw [left,right,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[14] 16235=2168 by decide +kernel,
    show shortcutSlope 14 16235=2187 by decide +kernel,
    show shortcutStep^[23] 1567822134995=33108590573 by decide +kernel,
    show shortcutSlope 23 1567822134995=177147 by decide +kernel]
  omega

theorem contact4 (u : ℕ) : shortcutStep^[35] (c3 u)=shortcutStep^[27] (9*parent u-1) := by
  obtain ⟨_,last⟩:=parent_contacts u
  have phase:=x_mod u
  unfold c3
  rw [last,shortcutIterate_add_pow,
    show shortcutStep^[35] 174202459444=53033560262 by decide +kernel,
    show shortcutSlope 35 174202459444=10460353203 by decide +kernel]
  omega

theorem donor1 (u : ℕ) : 0<c1 u ∧ c1 u%9=1 ∧ W (c1 u)<W (parent u) := by
  obtain ⟨Y,pos,even⟩:=x_even u
  have phase:=x_mod u
  have row : c1 u%144=91 := by unfold c1;omega
  have low : ¬(2:ℕ)^23∣3*c1 u-1 := by
    have addr : (3*c1 u-1)%512=256 := by unfold c1;omega
    intro bad
    have miss := Nat.mod_eq_zero_of_dvd ((by decide +kernel : 512∣(2:ℕ)^23).trans bad)
    omega
  have price := ExactGateMeetWord314.price303 row low
  have cap : W (c1 u)≤122000*c1 u := by
    rw [price]
    split <;> omega
  have cash : 122000*c1 u<W (parent u) := by
    rw [parent_money u]
    unfold c1
    omega
  exact ⟨by unfold c1;omega,by omega,cap.trans_lt cash⟩

theorem donor2 (u : ℕ) : 0<c2 u ∧ c2 u%9=1 ∧ W (c2 u)<W (parent u) := by
  obtain ⟨Y,pos,even⟩:=x_even u
  have phase:=x_mod u
  have row : c2 u%144=91 := by unfold c2;omega
  have low : ¬(2:ℕ)^23∣3*c2 u-1 := by
    have addr : (3*c2 u-1)%512=64 := by unfold c2;omega
    intro bad
    have miss := Nat.mod_eq_zero_of_dvd ((by decide +kernel : 512∣(2:ℕ)^23).trans bad)
    omega
  have price := ExactGateMeetWord314.price303 row low
  have cap : W (c2 u)≤122000*c2 u := by
    rw [price]
    split <;> omega
  have cash : 122000*c2 u<W (parent u) := by
    rw [parent_money u]
    unfold c2
    omega
  exact ⟨by unfold c2;omega,by omega,cap.trans_lt cash⟩

theorem donor3 (u : ℕ) : 0<c3 u ∧ c3 u%9=1 ∧ W (c3 u)<W (parent u) := by
  have phase:=x_mod u
  have big:=x_big u
  have row : c3 u%288=244 := by unfold c3;omega
  have low : ¬(2:ℕ)^21∣c3 u-20 := by
    have addr : (c3 u-20)%64=32 := by unfold c3;omega
    intro bad
    have miss := Nat.mod_eq_zero_of_dvd ((by decide +kernel : 64∣(2:ℕ)^21).trans bad)
    omega
  have price := ExactGateMeetWord314.price224 row low
  have cap : W (c3 u)≤128000*c3 u := by
    rw [price]
    split <;> omega
  have cash : 128000*c3 u<W (parent u) := by
    rw [parent_money u]
    unfold c3
    omega
  exact ⟨by unfold c3;omega,by omega,cap.trans_lt cash⟩

/-- The whole original comparison at `parent u`, for every `u`, from three cheaper
original comparisons. -/
theorem pay_all {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (u : ℕ)
    (below : TriplingAgreementBelowWith W P (parent u)) : Q P (parent u) := by
  obtain ⟨p1,m1,f1⟩:=donor1 u
  obtain ⟨p2,m2,f2⟩:=donor2 u
  obtain ⟨p3,m3,f3⟩:=donor3 u
  have q1 : P (c1 u)↔P (9*c1 u-1) := below (c1 u) p1 m1 f1
  have q2 : P (c2 u)↔P (9*c2 u-1) := below (c2 u) p2 m2 f2
  have q3 : P (c3 u)↔P (9*c3 u-1) := below (c3 u) p3 m3 f3
  have e1 : P (parent u)↔P (c1 u) := (transfer inv (contact1 u)).symm
  have e2 : P (9*c1 u-1)↔P (9*c2 u-1) := transfer inv (contact2 u)
  have e3 : P (c2 u)↔P (9*c3 u-1) := transfer inv (contact3 u)
  have e4 : P (c3 u)↔P (9*parent u-1) := transfer inv (contact4 u)
  exact e1.trans (q1.trans (e2.trans (q2.symm.trans (e3.trans (q3.symm.trans e4)))))

#print axioms contact1
#print axioms contact2
#print axioms contact3
#print axioms contact4
#print axioms donor1
#print axioms donor2
#print axioms donor3
#print axioms pay_all
end CollatzConjecture.TernaryOriginalAllPhases
