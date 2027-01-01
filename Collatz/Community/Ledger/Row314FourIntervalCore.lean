import Collatz.Community.Ledger.Row314SparseForward
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row314FourIntervalCore
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314SparseForward (Four Pivot value_at)
open Row314CriticalTransfer (Inv)
open OneFamilyChainEndToEnd (label_iterate)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

structure Gate where
  atIndex : Form
  clock : ℕ
  reverse : Bool

def tower (f : Form) : Form := ⟨729*f.constant-1,729*f.slope⟩

def Gate.enter (g : Gate) := endpoint (if g.reverse then tower g.atIndex else upper g.atIndex) g.clock
def Gate.exit (g : Gate) := endpoint (if g.reverse then upper g.atIndex else tower g.atIndex) g.clock

def Gate.fits (g : Gate) (cash : Form) : Prop :=
  0<g.atIndex.constant ∧ 2^g.clock ∣ g.atIndex.slope ∧
  g.atIndex.constant≤cash.constant ∧ g.atIndex.slope≤cash.slope

instance (g : Gate) (cash : Form) : Decidable (g.fits cash) := by unfold Gate.fits; infer_instance

def Credit (P : ℕ → Prop) (amount : ℕ) : Prop := ∀ v, 0<v → v≤amount → Four P v

variable {P : ℕ → Prop} {cash x y : Form} {t : ℕ}

theorem clock_label (inv : Inv P) (f : Form) (j t : ℕ) (exactClock : 2^j ∣ f.slope) :
    P (value f t) ↔ P (value (endpoint f j) t) := by
  rw [← endpoint_value f j t exactClock]
  exact label_iterate inv j _

theorem Gate.labels (inv : Inv P) (haveF : Credit P (value cash t)) {g : Gate}
    (ok : g.fits cash) : P (value g.enter t) ↔ P (value g.exit t) := by
  obtain ⟨pos,dv,b,s⟩ := ok
  have gp : 0<value g.atIndex t := by unfold value; omega
  have le : value g.atIndex t≤value cash t := Nat.add_le_add b (Nat.mul_le_mul_right t s)
  obtain ⟨low,high⟩ := value_at inv gp
  have pair := low.symm.trans ((haveF _ gp le).trans high)
  have l := clock_label inv (upper g.atIndex) g.clock t (dvd_mul_of_dvd_right dv 9)
  have r := clock_label inv (tower g.atIndex) g.clock t (dvd_mul_of_dvd_right dv 729)
  rw [upper_value g.atIndex t pos] at l
  have tv : value (tower g.atIndex) t=729*value g.atIndex t-1 := by
    unfold value tower
    dsimp only
    rw [Nat.mul_add 729,← Nat.mul_assoc 729]
    omega
  rw [tv] at r
  have both := l.symm.trans (pair.trans r)
  unfold enter exit
  cases g.reverse
  · exact both
  · exact both.symm

def run (cash : Form) (dest : Form) : Form → List Gate → Bool
  | current, [] => decide (current=dest)
  | current, g::gs =>
    decide (g.fits cash ∧ current=g.enter) && run cash dest g.exit gs

theorem run_sound (inv : Inv P) (haveF : Credit P (value cash t)) {gs}
    (ok : run cash y x gs=true) : P (value x t) ↔ P (value y t) := by
  induction gs generalizing x with
  | nil =>
    have eq : x=y := of_decide_eq_true ok
    rw [eq]
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨fit,rfl⟩ := of_decide_eq_true head
    exact (Gate.labels inv haveF fit).trans (ih tail)

def route (cash x y : Form) (i j : ℕ) (gs : List Gate) : Bool :=
  decide (2^i ∣ x.slope ∧ 2^j ∣ y.slope) &&
    run cash (endpoint y j) (endpoint x i) gs

theorem route_sound (inv : Inv P) (haveF : Credit P (value cash t)) {i j gs}
    (ok : route cash x y i j gs=true) : P (value x t) ↔ P (value y t) := by
  obtain ⟨dvd,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := of_decide_eq_true dvd
  exact (clock_label inv x i t a).trans
    ((run_sound inv haveF ok).trans (clock_label inv y j t b).symm)

inductive Tree where
  | leaf (i : ℕ) (finish : Form) (j : ℕ) (gates : List Gate)
  | fork (low high : Tree)
  | thirds (zero one two : Tree)

def sub (f : Form) (r d : ℕ) : Form := ⟨f.constant+f.slope*r,f.slope*d⟩
def money (C : ℕ) (f : Form) : Form := ⟨C*f.constant,C*f.slope⟩
def Tree.check (C : ℕ) : Tree → Form → Bool
  | .leaf i dest j gs, f =>
    decide (0<dest.constant ∧ dest.constant<f.constant ∧ dest.slope≤f.slope) &&
      route (money C f) f dest i j gs
  | .fork l r, f => l.check C (sub f 0 2) && r.check C (sub f 1 2)
  | .thirds z o t, f =>
    z.check C (sub f 0 3) && o.check C (sub f 1 3) && t.check C (sub f 2 3)

def Descent (P : ℕ → Prop) (C n : ℕ) : Prop :=
  Credit P (C*n) → ∃ z, 0<z ∧ z<n ∧ (P n ↔ P z)

theorem sub_value (f : Form) (r d t : ℕ) : value (sub f r d) t=value f (r+d*t) := by
  unfold value sub
  dsimp only
  ring

theorem Tree.descend (inv : Inv P) {C : ℕ} {tr : Tree}
    (ok : tr.check C x=true) (u : ℕ) : Descent P C (value x u) := by
  induction tr generalizing x u with
  | leaf i y j gs =>
    obtain ⟨small,legal⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pos,lt,le⟩ := of_decide_eq_true small
    intro credit
    have moneyOK : Credit P (value (money C x) u) := by
      rw [show value (money C x) u=C*value x u by unfold money value; dsimp only; ring]
      exact credit
    exact ⟨value y u,by unfold value; omega,
      Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right u le),route_sound inv moneyOK legal⟩
  | fork l r ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    have left := ih a (u/2)
    have right := jh b (u/2)
    rw [sub_value] at left right
    rcases (show u=0+2*(u/2) ∨ u=1+2*(u/2) by omega) with e|e
    · rw [e]; exact left
    · rw [e]; exact right
  | thirds z o t ih jh kh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp a
    have z0 := ih a (u/3)
    have z1 := jh c (u/3)
    have z2 := kh b (u/3)
    rw [sub_value] at z0 z1 z2
    rcases (show u=0+3*(u/3) ∨ u=1+3*(u/3) ∨ u=2+3*(u/3) by omega) with e|e|e
    · rw [e]; exact z0
    · rw [e]; exact z1
    · rw [e]; exact z2

#print axioms Gate.labels
#print axioms route_sound
#print axioms Tree.descend
end CollatzConjecture.Row314FourIntervalCore
