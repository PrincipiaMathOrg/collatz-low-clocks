import Collatz.Ledger.PowerHeightNineTable
import Collatz.Ledger.PowerNineGuard
import Collatz.Ledger.PowerPairDirected

/-!
# Directed transfers avoiding high valuations on both sides

All calls are in the forward direction on the normalized pair. Each
entire affine call is checked to avoid both long initial halving runs.
-/
namespace CollatzConjecture.PowerNineFlow
open PowerPairTransfer
open PowerPairTrace (Uses)
open PowerPairDirected (Run verify)
open PowerNineGuard (Low avoid)
open PowerHeightNineTable (second unit Nine)
open ThreeHeightSixGateCertificates (Form value)
set_option maxRecDepth 105000
set_option maxHeartbeats 130000000
set_option exponentiation.threshold 8192

def certify (k : ℕ) (S : Plan) (f : Form) (t : Tree) : Bool :=
  verify S f t && avoid k t

variable {k n t : ℕ} {x y z : Tree} {f : Form} {S : Plan} {P : ℕ → Prop}

theorem branch (a : certify k S (child f 0) x=true) (b : certify k S (child f 1) y=true)
    (d : certify k S (child f 2) z=true) : certify k S f (.node x y z)=true := by
  simp only [certify,verify,avoid,Bool.and_eq_true_iff] at *
  exact ⟨⟨⟨a.1,b.1⟩,d.1⟩,⟨⟨a.2,b.2⟩,d.2⟩⟩

theorem failure (inv : Inv P) (a : certify k S f x=true) (n : ℕ)
    (m : ¬Run S.source P (value f n)) :
    ∃ d, Uses f (value f n) d x ∧ 0<d ∧ d<value S.bound (value f n) ∧
      Low k d ∧ ¬Run S.target P d := by
  obtain ⟨yes,safe⟩:=Bool.and_eq_true_iff.mp a
  obtain ⟨d,u,p,b,miss⟩:=PowerPairDirected.failure inv yes n m
  exact ⟨d,u,p,b,PowerNineGuard.restrict safe u,miss⟩

abbrev Up (P : ℕ → Prop) (j : ℕ) := P (unit j) → P (9*unit j)
abbrev Down (P : ℕ → Prop) (j : ℕ) := P (9*unit j) → P (unit j)

theorem lift (inv : Inv P) (t : ℕ) : Up P t ↔ Run second P t := by
  have l:=inv (unit t)
  have r:=inv (9*unit t)
  have e : ¬Even (unit t) := by rintro ⟨d,p⟩;unfold unit at p;omega
  have g : ¬Even (9*unit t) := by rintro ⟨d,p⟩;unfold unit at p;omega
  rw [shortcutStep,ite_eq_right e,
    show (3*unit t+1)/2=1487+2187*t by unfold unit;omega] at l
  rw [shortcutStep,ite_eq_right g,
    show (3*(9*unit t)+1)/2=13379+19683*t by unfold unit;omega] at r
  exact ⟨fun a b => r.mp (a (l.mpr b)),fun a b => r.mpr (a (l.mp b))⟩

def start (f : Form) (k : ℕ) : Pair :=
  ⟨atEnd second.left f k, atEnd second.right f k⟩

theorem move (inv : Inv P) (h : 2^k ∣ f.slope) (n : ℕ)
    (a : Run (start f k) P n) : Up P (value f n) := by
  apply (lift inv _).mpr
  exact fun b => (orbit inv h second.right n).mpr (a ((orbit inv h second.left n).mp b))

#print axioms branch
#print axioms failure
#print axioms lift
#print axioms move
end CollatzConjecture.PowerNineFlow
