import Collatz.Community.Ledger.ThreeLowPairRank
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.DirectRayWalletContact
open Function
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open ThreeLowPairRank (Q)
open private endpoint_value upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

def Meets (x y : ℕ) : Prop := ∃ i j : ℕ, shortcutStep^[i] x=shortcutStep^[j] y

structure Entry where
  buyer : Form
  helper : Form
  crossed : Bool
  bLeft : ℕ
  eLeft : ℕ
  bRight : ℕ
  eRight : ℕ

def nearArm (f : Form) (reverse : Bool) := if reverse then upper f else f
def farArm (f : Form) (reverse : Bool) := if reverse then f else upper f

def checked (r : Entry) : Bool := decide (
  0 < r.buyer.constant ∧ 0 < r.helper.constant ∧ r.helper.constant%9=1 ∧ r.helper.slope%9=0 ∧
  2^r.bLeft ∣ (nearArm r.buyer r.crossed).slope ∧ 2^r.eLeft ∣ r.helper.slope ∧
  2^r.bRight ∣ (farArm r.buyer r.crossed).slope ∧ 2^r.eRight ∣ (upper r.helper).slope ∧
  endpoint (nearArm r.buyer r.crossed) r.bLeft=endpoint r.helper r.eLeft ∧
  endpoint (farArm r.buyer r.crossed) r.bRight=endpoint (upper r.helper) r.eRight)

private theorem hit {f g : Form} {i j : ℕ} (p : 2^i ∣ f.slope) (q : 2^j ∣ g.slope)
    (eq : endpoint f i=endpoint g j) (t : ℕ) : Meets (value f t) (value g t) := by
  exact ⟨i,j,(endpoint_value f i t p).trans ((congrArg (fun e => value e t) eq).trans
    (endpoint_value g j t q).symm)⟩

theorem witnesses {r : Entry} (ok : checked r=true) (t : ℕ) :
    let b := value r.buyer t
    let e := value r.helper t
    0<e ∧ e%9=1 ∧ (if r.crossed then
      Meets (9*b-1) e ∧ Meets b (9*e-1) else Meets b e ∧ Meets (9*b-1) (9*e-1)) := by
  obtain ⟨bp,ep,unit,flat,p,q,s,k,left,right⟩ := of_decide_eq_true ok
  refine ⟨Nat.add_pos_left ep _,?_,?_⟩
  · exact mod_val r.helper t 9 1 unit flat
  have lo := hit p q left t
  have hi := hit s k right t
  cases h : r.crossed <;> simp only [h, nearArm, farArm, Bool.false_eq_true, ite_false, ite_true,
    upper_value _ _ bp, upper_value _ _ ep] at lo hi ⊢ <;> exact ⟨lo,hi⟩

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (m : Meets x y) : P x ↔ P y := by
  obtain ⟨i,j,eq⟩ := m
  have step (i n : ℕ) : P n ↔ P (shortcutStep^[i] n) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  exact (step i x).trans (eq ▸ (step j y).symm)

theorem comparison {r : Entry} (ok : checked r=true) (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Q P (value r.buyer t) ↔ Q P (value r.helper t) := by
  obtain ⟨_,_,arms⟩ := witnesses ok t
  cases h : r.crossed <;> simp only [h, Bool.false_eq_true, ite_false, ite_true] at arms
  · exact iff_congr (label inv arms.1) (label inv arms.2)
  · exact (iff_congr (label inv arms.2) (label inv arms.1)).trans Iff.comm

theorem pay {r : Entry} (ok : checked r=true) (t : ℕ) {P : ℕ → Prop} {W : ℕ → ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (price : W (value r.helper t)<W (value r.buyer t))
    (below : TriplingAgreementBelowWith W P (value r.buyer t)) : Q P (value r.buyer t) := by
  obtain ⟨hp,hu,_⟩ := witnesses ok t
  exact (comparison ok t inv).mpr (below _ hp hu price)

#print axioms witnesses
#print axioms comparison
#print axioms pay
end CollatzConjecture.DirectRayWalletContact
