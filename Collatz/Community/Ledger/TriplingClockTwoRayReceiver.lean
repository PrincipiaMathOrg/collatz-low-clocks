import Collatz.Community.Ledger.TriplingChargedClassRank
import Collatz.Ledger.TriplingFiniteUpperComplement

/-! Ordinary receivers for physical purchases in clock two, depth one, phase four. -/
namespace CollatzConjecture.TriplingClockTwoRayReceiver
open TriplingAffineRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)
open private follow walk_label test_mod from Collatz.Community.Ledger.TriplingTowerForkRoute

structure Row where
  A : ℕ
  S : ℕ
  merge : Bool
  left : List ℕ
  right : List ℕ

def parent (r : Row) (k : ℕ) : ℕ := r.A+r.S*k
def lower (r : Row) : Form := (r.A/2,r.S/2)
def upper (r : Row) : Form := ((81*r.A-2)/8,81*r.S/8)

def affordable (r : Row) (x : Form) : Bool :=
  decide (0<x.1 ∧ 38*x.1<r.A ∧ 38*x.2≤r.S)

def check (r : Row) : Bool :=
  decide (r.A%144=10 ∧ r.S%144=0) &&
  match follow (fun _ => false) (lower r) r.left,
        follow (fun _ => false) (upper r) r.right with
  | some x,some y => if r.merge then decide (x=y) else affordable r x && affordable r y
  | _,_ => false

def Interval (P : ℕ→Prop) (b : ℕ) : Prop :=
  ∀ n, 0<n → 38*n<b → (P n ↔ P 1)

private theorem shape {r : Row} (ok : check r=true) : r.A%144=10 ∧ r.S%144=0 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

private theorem physical {r : Row} (ok : check r=true) (k : ℕ) :
    value (lower r) k=(parent r k)/2 ∧ value (upper r) k=(81*parent r k-2)/8 ∧
    TriplingFiniteUpperParameters (parent r k) 1 (value (lower r) k) 2 (value (upper r) k) := by
  obtain ⟨ha,hs⟩ := shape ok
  have ea : r.A=10+144*(r.A/144) := by omega
  have es : r.S=144*(r.S/144) := by omega
  let t:=r.A/144+r.S/144*k
  have bp : parent r k=10+144*t := by
    dsimp [parent,t]
    conv_lhs => rw [ea,es]
    ring
  have lp : value (lower r) k=5+72*t := by
    have e1 : r.A/2=5+72*(r.A/144) := by omega
    have e2 : r.S/2=72*(r.S/144) := by omega
    dsimp [value,lower,t]
    rw [e1,e2]; ring
  have up : value (upper r) k=101+1458*t := by
    have e1 : (81*r.A-2)/8=101+1458*(r.A/144) := by omega
    have e2 : 81*r.S/8=1458*(r.S/144) := by omega
    dsimp [value,upper,t]
    rw [e1,e2]; ring
  rw [lp,up,bp]
  refine ⟨by omega,by omega,by decide,by norm_num; omega,by rw [Nat.odd_iff];omega,
    by decide,by rw [Nat.odd_iff];omega,?_⟩
  have phase : triplingFiniteUpperPhase 1 (5+72*t)=4 := by
    unfold triplingFiniteUpperPhase
    norm_num
    omega
  rw [phase]
  norm_num
  omega

private theorem afford_sound {r : Row} {x : Form} (h : affordable r x=true) (k : ℕ) :
    0<value x k ∧ 38*value x k<parent r k := by
  obtain ⟨p,a,s⟩ := of_decide_eq_true h
  have kbound : 38*x.2*k≤r.S*k := Nat.mul_le_mul_right k s
  dsimp [value,parent]
  constructor
  · omega
  · rw [Nat.mul_add, ← Nat.mul_assoc]
    omega

theorem arms {r : Row} (ok : check r=true) {P : ℕ→Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (fund : r.merge=false → Interval P (parent r k)) :
    P (value (lower r) k) ↔ P (value (upper r) k) := by
  have hw := (Bool.and_eq_true_iff.mp ok).2
  cases hl : follow (fun _=>false) (lower r) r.left with
  | none => simp [hl] at hw
  | some x =>
    cases hr : follow (fun _=>false) (upper r) r.right with
    | none => simp [hl,hr] at hw
    | some y =>
      have a := walk_label (k:=k) hp (fun _ _ _ no=>by contradiction) _ _ _ hl
      have b := walk_label (k:=k) hp (fun _ _ _ no=>by contradiction) _ _ _ hr
      cases eq : r.merge with
      | true =>
        have e : x=y := by simpa [hl,hr,eq] using hw
        exact a.trans (e ▸ b.symm)
      | false =>
        have hs : affordable r x=true ∧ affordable r y=true := by simpa [hl,hr,eq] using hw
        obtain ⟨px,fx⟩ := afford_sound hs.1 k
        obtain ⟨py,fy⟩ := afford_sound hs.2 k
        exact a.trans ((fund eq _ px fx).trans ((fund eq _ py fy).symm.trans b.symm))

theorem comparison {r : Row} (ok : check r=true) {P : ℕ→Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (fund : r.merge=false → Interval P (parent r k)) :
    P (parent r k) ↔ P (9*parent r k-1) :=
  (triplingFiniteUpper_comparison hp (physical ok k).2.2).mpr (arms ok hp k fund)

theorem cofactor {r : Row} (ok : check r=true) {P : ℕ→Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (fund : r.merge=false → Interval P (parent r k)) :
    P ((parent r k)/2) ↔ P ((81*parent r k-2)/8) := by
  rw [←(physical ok k).1,←(physical ok k).2.1]
  exact arms ok hp k fund

/-- A checked merge uses ordinary orbit equivalence alone, for every physical input. -/
theorem ordinary {r : Row} (ok : check r=true) (merged : r.merge=true)
    {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    P (parent r k) ↔ P (9*parent r k-1) :=
  comparison ok hp k (fun h => False.elim (by simp [merged] at h))

/-- A receiver paid by an existing 38-interval spends the original parent budget. -/
theorem priced {r : Row} (ok : check r=true) {P : ℕ→Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    {bl : List (ℕ×ℕ)} {tree : NCover} (global : gSafe bl 38 38 tree 2 1=true)
    (below : TriplingAgreementBelowWith (rank bl) P (parent r k)) :
    P (parent r k) ↔ P (9*parent r k-1) := by
  apply comparison ok hp k
  intro _ n pos fee
  have floor : parent r k≤rank bl (parent r k) := by unfold rank; split <;> omega
  exact interval_of global hp (prices bl) below pos (fee.trans_le floor)

#print axioms cofactor
#print axioms ordinary
#print axioms priced
end CollatzConjecture.TriplingClockTwoRayReceiver

namespace CollatzConjecture.TriplingClockTwoRayReceiver.Data
/-- Little-endian two-bit encoding of ordinary steps, including leading doubles. -/
def digits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j+1, n => n%4 :: digits j (n/4)
end CollatzConjecture.TriplingClockTwoRayReceiver.Data
