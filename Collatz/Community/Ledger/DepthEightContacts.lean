import Collatz.Community.Ledger.MersenneFiveWords
namespace CollatzConjecture.DepthEightContacts
open Function MersenneFiveWords
open private ok follow from Collatz.Community.Ledger.MersenneFiveWords
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

private theorem liftPhase {d e f b : ℕ} (h0 : 2^e ≡ b [MOD d])
    (h1 : b*2^f ≡ b [MOD d]) (u : ℕ) : 2^(e+f*u) ≡ b [MOD d] := by
  induction u with
  | zero => simpa using h0
  | succ u ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,pow_add]
    exact (ih.mul_right _).trans h1

namespace FamilyA
def buyer (q : ℕ) := 2100340+3779136*q
def v (q : ℕ) := 655609+1179648*q
def gate (q : ℕ) := 1311220+2359296*q

theorem arithmetic (q : ℕ) :
    buyer q=244+288*(7292+13122*q) ∧
    2048*(buyer q+12)=6561*v q+70247 ∧
    (56+72*(7292+13122*q))%16=8 ∧
    gate q=2*v q+2 ∧
    0<v q-1 ∧ 0<gate q ∧ gate q%9=1 ∧ gate q<buyer q := by
  unfold buyer gate v
  omega

theorem tariff (q : ℕ) : normal (buyer q) ∧ normal (gate q) := by
  constructor
  · left
    unfold buyer
    refine ⟨by omega,?_,by omega⟩
    rintro ⟨n,hn⟩
    omega
  · left
    unfold gate
    refine ⟨by omega,?_,by omega⟩
    rintro ⟨n,hn⟩
    omega

theorem contacts {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (q : ℕ) :
    (P (gate q) ↔ P (v q-1)) ∧ (P (9*gate q-1) ↔ P (81*v q-1)) := by
  have lo:=follow inv q (1311220,2359296) (655608,1179648) 5 4 (by decide +kernel)
  have hi:=follow inv q (11800979,21233664) (53104328,95551488) 18 17 (by decide +kernel)
  rw [show v q-1=655608+1179648*q by unfold v;omega,
    show 9*gate q-1=11800979+21233664*q by unfold gate;omega,
    show 81*v q-1=53104328+95551488*q by unfold v;omega]
  exact ⟨lo,hi⟩

theorem exponent (u : ℕ) : ∃ q,2^(770+54*(523+729*u))=buyer q+12 := by
  have h0 : (2:ℕ)^29012 ≡ 2100352 [MOD 3779136] := by
    change 2^29012%3779136=_;rw [←Nat.powMod_def];decide +kernel
  have h1 : 2100352*(2:ℕ)^39366 ≡ 2100352 [MOD 3779136] := by
    change (_*2^39366)%3779136=_;rw [Nat.mul_mod,←Nat.powMod_def];decide +kernel
  have h:=liftPhase h0 h1 u
  rw [show 29012+39366*u=770+54*(523+729*u) by omega] at h
  change _%3779136=2100352%3779136 at h
  norm_num at h
  refine ⟨2^(770+54*(523+729*u))/3779136,?_⟩
  have e:=Nat.mod_add_div (2^(770+54*(523+729*u))) 3779136
  rw [h] at e
  unfold buyer
  omega
#print axioms contacts
#print axioms tariff
#print axioms exponent
end FamilyA

namespace FamilyB
def buyer (q : ℕ) := 59627188+102036672*q
def v (q : ℕ) := 18612473+31850496*q
def gate (q : ℕ) := 2757403+4718592*q

theorem arithmetic (q : ℕ) :
    buyer q=244+288*(207038+354294*q) ∧
    2048*(buyer q+12)=6561*v q+70247 ∧
    (56+72*(207038+354294*q))%16=8 ∧
    27*gate q+11=4*v q ∧
    0<v q-1 ∧ 0<gate q ∧ gate q%9=1 ∧ gate q<buyer q := by
  unfold buyer gate v
  omega

theorem tariff (q : ℕ) : normal (buyer q) ∧ normal (gate q) := by
  constructor
  · left
    unfold buyer
    refine ⟨by omega,?_,by omega⟩
    rintro ⟨n,hn⟩
    omega
  · right
    unfold gate
    refine ⟨by omega,?_,by omega⟩
    rintro ⟨n,hn⟩
    omega

theorem contacts {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (q : ℕ) :
    (P (gate q) ↔ P (v q-1)) ∧ (P (9*gate q-1) ↔ P (81*v q-1)) := by
  have lo:=follow inv q (2757403,4718592) (18612472,31850496) 12 10 (by decide +kernel)
  have hi:=follow inv q (24816626,42467328) (1507610312,2579890176) 19 17 (by decide +kernel)
  rw [show v q-1=18612472+31850496*q by unfold v;omega,
    show 9*gate q-1=24816626+42467328*q by unfold gate;omega,
    show 81*v q-1=1507610312+2579890176*q by unfold v;omega]
  exact ⟨lo,hi⟩

theorem exponent (u : ℕ) : ∃ q,2^(770+54*(7246+19683*u))=buyer q+12 := by
  have h0 : (2:ℕ)^392054 ≡ 59627200 [MOD 102036672] := by
    change 2^392054%102036672=_;rw [←Nat.powMod_def];decide +kernel
  have h1 : 59627200*(2:ℕ)^1062882 ≡ 59627200 [MOD 102036672] := by
    change (_*2^1062882)%102036672=_;rw [Nat.mul_mod,←Nat.powMod_def];decide +kernel
  have h:=liftPhase h0 h1 u
  rw [show 392054+1062882*u=770+54*(7246+19683*u) by omega] at h
  change _%102036672=59627200%102036672 at h
  norm_num at h
  refine ⟨2^(770+54*(7246+19683*u))/102036672,?_⟩
  have e:=Nat.mod_add_div (2^(770+54*(7246+19683*u))) 102036672
  rw [h] at e
  unfold buyer
  omega
#print axioms contacts
#print axioms tariff
#print axioms exponent
end FamilyB
end CollatzConjecture.DepthEightContacts
