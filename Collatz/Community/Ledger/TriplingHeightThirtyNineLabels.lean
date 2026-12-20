import Collatz.Community.Ledger.OneFamilyBoundedRank
import Collatz.Community.Ledger.OneFamilyReduction
import Collatz.Community.Ledger.TriplingOriginalParentTernaryTail

namespace CollatzConjecture.TriplingHeightThirtyNineLabels
open OneFamilyBoundedRank TriplingProfile214
set_option maxHeartbeats 1500000

private theorem scale (h : ℕ) (hh : 39 ≤ h) :
    32*196609*2^h ≤ 3^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h _ ih => rw [pow_succ,pow_succ,←mul_assoc]; omega

theorem affordable (a q B : ℕ) (hh : 39 ≤ a+2)
    (shape : 32*B=3^(a+2)*q+5) : 196609*(4*(2^a*q)-1) ≤ B := by
  have cmp := Nat.mul_le_mul_right q (scale (a+2) hh)
  rw [pow_add (2:ℕ)] at cmp
  have left : 32*196609*(2^a*2^2)*q=32*196609*4*(2^a*q) := by ring
  rw [left] at cmp
  omega

private theorem below_scale (h : ℕ) (upper : h ≤ 38) : 3^h < (27*196609)*2^h := by
  have prop (n : ℕ) (le : h ≤ n) : 3^n < (27*196609)*2^n → 3^h < (27*196609)*2^h := by
    induction n, le using Nat.le_induction with
    | base => exact id
    | succ n _ ih =>
      intro e; apply ih
      rw [pow_succ,pow_succ,←mul_assoc] at e; omega
  exact prop 38 upper (by decide)

theorem price_iff (a q B : ℕ) (pos : 0 < q) (shape : 32*B=3^(a+2)*q+5) :
    196609*(4*(2^a*q)-1) ≤ B ↔ 39 ≤ a+2 := by
  refine ⟨?_,fun h => affordable a q B h shape⟩
  intro paid
  by_contra! h
  have cmp := Nat.mul_lt_mul_of_pos_right (below_scale (a+2) (by omega)) pos
  rw [pow_add (2:ℕ)] at cmp
  have rr : 27*196609*(2^a*2^2)*q=27*196609*4*(2^a*q) := by ring
  rw [rr] at cmp
  cases a with
  | zero => norm_num at shape paid; omega
  | succ a =>
    have pp : 0 < 2^a*q := by positivity
    rw [pow_succ (2:ℕ),show 2^a*2*q=2*(2^a*q) by ring] at cmp paid
    omega

private theorem two_labels {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {a q B : ℕ} (res : B%144=10) (pos : 0 < q)
    (shape : 32*B=3^(a+2)*q+5)
    (low : ∀ n, 0 < n → n ≤ 4*(2^a*q)-1 → (P n ↔ P 1)) :
    P B ↔ P (9*B-1) := by
  have pn : 1 < 2^a*q := by
    cases a with
    | zero => simp only [pow_zero,one_mul] at *; norm_num at shape; omega
    | succ a =>
      have powpos : 0 < 2^a*q := by positivity
      rw [pow_succ,show 2^a*2*q=2*(2^a*q) by ring]; omega
  obtain ⟨hl,hu⟩ := TriplingOriginalParentTernaryTail.common_ternary hp (by omega) pos shape
  exact (hl.trans (low _ (by omega) (by omega))).trans (hu.trans (low _ (by omega) le_rfl)).symm

theorem bounded_return (hc : BoundedFamilyCover) {P : ℕ → Prop}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) {B a q : ℕ} (res : B%144=10) (pos : 0 < q)
    (shape : 32*B=3^(a+2)*q+5) (paid : 196609*(4*(2^a*q)-1) ≤ B)
    (small : ∀ j, 10+144*j < B → Q P (10+144*j)) : P B ↔ P (9*B-1) :=
  two_labels hp res pos shape
    (label_of_bounded_family hc hp _ (fun j hj => small j (lt_of_lt_of_le hj paid)))

private theorem factor39 (k : ℕ) (tail : 3^39 ∣ 32*(10+144*k)-5) :
    ∃ q : ℕ, 0 < q ∧ 32*(10+144*k)=3^(37+2)*q+5 := by
  obtain ⟨q,hq⟩ := tail
  have shape := (Nat.sub_add_cancel (by omega : 5 ≤ 32*(10+144*k))).symm.trans (congrArg (·+5) hq)
  refine ⟨q,?_,shape⟩
  by_contra! h
  rw [show q=0 by omega,mul_zero,zero_add] at shape
  omega

theorem height39_step {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (k : ℕ)
    (tail : 3^39 ∣ 32*(10+144*k)-5) : Step P k := by
  obtain ⟨q,pos,shape⟩ := factor39 k tail
  have paid := affordable 37 q _ (by decide) shape
  intro _ low
  exact two_labels hp (by clear * - k; omega) pos shape
    (fun n pn hn => low n pn ((Nat.mul_le_mul_left 196609 hn).trans paid))

theorem height39_return {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (k : ℕ) (tail : 3^39 ∣ 32*(10+144*k)-5)
    (small : ∀ j, 10+144*j < 10+144*k → Q P (10+144*j)) : Q P (10+144*k) := by
  obtain ⟨q,pos,shape⟩ := factor39 k tail
  have hc : BoundedFamilyCover := fun _ hp n hn h => OneFamilyReduction.bounded_cover hp n hn h
  exact bounded_return hc hp (by clear * - k; omega) pos shape (affordable 37 q _ (by decide) shape) small

end CollatzConjecture.TriplingHeightThirtyNineLabels
