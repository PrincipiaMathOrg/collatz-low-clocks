import Collatz.Community.Ledger.CofactorTerminalPaymentNow
import Collatz.Community.Ledger.ShortcutBasics

namespace CollatzConjecture.PureOriginalInversePhysicalNow
open Function TriplingNineStackedThree
open UniversalIntegerRelay (K D A F W)
open CofactorIntegerRelayNow (M C tower)
open CofactorTerminalPaymentNow (paid_high)
open PureIntegerRelayTail (a B parent_fee)
open private C0 atom0 mod6 power_split sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem phase0_shape (c h : ℕ) (ph : h%6=0) :
    C c 0 h=8192*(c*2^h)-325 := by
  unfold C
  simp only [Nat.add_zero,K,D,ph]

/-- The actual phase-zero lower contact has the fixed donor-side cost
21 and target-side cost 8, at any unit cofactor. -/
theorem phase0_contact (c h : ℕ) (hh : 64≤h) (ph : h%6=0) (unit : c%9=1) :
    0<C c 0 h ∧ C c 0 h%9=1 ∧ W (C c 0 h)=81000*C c 0 h ∧
    shortcutStep^[21] (C c 0 h)=shortcutStep^[8] (M c h) := by
  let w := c*(2:ℕ)^(h-64)
  have hp : c*2^h=2^64*w := by
    rw [power_split hh]
    dsimp [w]; ring
  have hr : w%9=4 := by
    dsimp [w]
    rw [Nat.mul_mod,unit,mod6,show (h-64)%6=2 by omega]
    decide
  let v := w/9
  have hw : w=4+9*v := by dsimp [v];omega
  have eq : C c 0 h=C0 v := by
    rw [phase0_shape c h ph,hp,hw]
    unfold C0
    omega
  obtain ⟨pos,un,fee,lo,_⟩ := atom0 v
  rw [eq]
  refine ⟨pos,un,fee,?_⟩
  unfold M
  rw [hp,hw]
  exact lo

/-- Conversion of any inverse-even target at the actual W1 budget:
the ORIGINAL caller takes zero steps, not a prepared clock. -/
theorem inverse_physical (t y m h c d : ℕ)
    (hh : 117≤h) (ph : h%6=0) (hc : 0<c) (unit : c%9=1) (hd : 2≤d)
    (shape : 2^m*y+1=c*3^h)
    (budget : 2^d*(8192*(c*2^h))≤2^a t) :
    0<C c 0 h ∧ C c 0 h%9=1 ∧ W (C c 0 h)=81000*C c 0 h ∧
    2^d*C c 0 h<B t ∧ shortcutStep^[h+13+m] (C c 0 h)=y ∧
    ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
      TriplingAgreementBelowWith W P (B t) → (P y ↔ P 1) := by
  obtain ⟨pos,un,fee,lo⟩ := phase0_contact c h (by omega) ph unit
  have z : C c 0 h=8192*(c*2^h)-325 := phase0_shape c h ph
  have lp : 0<c*2^h := Nat.mul_pos hc (Nat.two_pow_pos h)
  have lb : 325≤8192*(c*2^h) := by omega
  have bal : 2^d*C c 0 h+2^d*325=2^d*(8192*(c*2^h)) := by
    rw [z,←Nat.mul_add,Nat.sub_add_cancel lb]
  have pp : 0<(2:ℕ)^d := Nat.two_pow_pos d
  have shrink : 2^d*C c 0 h<B t := by unfold B;omega
  have paid : W (C c 0 h)<W (B t) := by
    have p1 : C c 0 h≤2^d*C c 0 h := by
      have q := Nat.mul_le_mul_right (C c 0 h) (show 1≤(2:ℕ)^d by omega)
      simpa only [one_mul] using q
    rw [fee]
    change 81000*C c 0 h<EvenCoverActualParent.W (B t)
    rw [parent_fee]
    omega
  have contact : shortcutStep^[h+13] (C c 0 h)=c*3^h-1 := calc
    _ = shortcutStep^[h-8] (shortcutStep^[21] (C c 0 h)) := by
      rw [←iterate_add_apply,show h-8+21=h+13 by omega]
    _ = shortcutStep^[h-8] (shortcutStep^[8] (M c h)) :=
      congrArg (shortcutStep^[h-8]) lo
    _ = shortcutStep^[h] (M c h) := by rw [←iterate_add_apply,show h-8+8=h by omega]
    _ = _ := tower c h hc
  have shape' : c*3^h-1=2^m*y := by omega
  have halve : shortcutStep^[m] (c*3^h-1)=y := by
    rw [shape']; exact shortcutIterate_two_pow_mul m y
  have full : shortcutStep^[h+13+m] (C c 0 h)=y := by
    rw [show h+13+m=m+(h+13) by omega,iterate_add_apply,contact,halve]
  refine ⟨pos,un,fee,shrink,full,?_⟩
  intro P inv below
  have p : c%9=(2:ℕ)^0%9 := by simpa using unit
  exact (sameLabel inv (j:=0) halve).symm.trans
    (paid_high inv below c 0 h hc p (Or.inl hh) paid)

/-- All-integer comparison for the leading part of the donor price.
No logarithms nor enormous target integer computation are required. -/
theorem budget_of_lead (t c h m d L : ℕ)
    (lead : c*3^h≤(L*2^m)*2^a t)
    (ratio : (2^d*8192*2^h)*(L*2^m)≤3^h) :
    2^d*(8192*(c*2^h))≤2^a t := by
  have hle : (2^d*(8192*(c*2^h)))*3^h≤2^a t*3^h := calc
    _ = (2^d*8192*2^h)*(c*3^h) := by ring
    _ ≤ (2^d*8192*2^h)*((L*2^m)*2^a t) := Nat.mul_le_mul_left _ lead
    _ = ((2^d*8192*2^h)*(L*2^m))*2^a t := by ring
    _ ≤ 3^h*2^a t := Nat.mul_le_mul_right _ ratio
    _ = _ := by ring
  by_contra! bad
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right bad (by positivity))) hle

#print axioms phase0_shape
#print axioms phase0_contact
#print axioms inverse_physical
#print axioms budget_of_lead
end CollatzConjecture.PureOriginalInversePhysicalNow
