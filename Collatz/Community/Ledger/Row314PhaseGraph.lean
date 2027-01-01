import Collatz.Community.Ledger.Row314TowerZero
import Collatz.Community.Ledger.AffineHelperChain

namespace CollatzConjecture.Row314PhaseGraph
open ThreeHeightSixGateCertificates (Form value Safe safe_at)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314CostedPointed (K)
open Row314PositiveFloor (Pool)
open ThreeRow224Closed (scale)
open ThreeRow224Price (Live)
open Row314SharperInterval (multiplier)
open ThreeLowPairRank (Q)
open AffineHelperChain (Hop chainOK chain_sound)
set_option maxRecDepth 95000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {c R w : ℕ} {x y : Form}

theorem cap (live : Live c) : old c ≤ K*(2^1119*c) := by
  apply (Row314SharperInterval.old c).trans
  rw [Row224FourHeights.weight, ThreeRow224Price.at_live live, ←Nat.mul_assoc multiplier]
  apply Nat.mul_le_mul_left K
  apply Nat.mul_le_mul_right c
  exact (Nat.mul_le_mul_left multiplier (Nat.pow_le_pow_right
    (by decide : 0 < scale) (Row224FourHeights.grade_le c))).trans (by decide +kernel)

/-- The second clause also admits a progression starting exactly at 82. -/
def Admission (f : Form) : Prop :=
  (Safe f ∧ f.slope%288=0 ∧ (f.constant%288=244 ∨ f.constant%288=82)) ∨
  (f.constant%576=82 ∧ f.slope%576=0)

instance (f : Form) : Decidable (Admission f) := by
  unfold Admission
  infer_instance

theorem live_at {f : Form} (ok : Admission f) (n : ℕ) : Live (value f n) := by
  rcases ok with ⟨s,a,b⟩ | ⟨a,b⟩
  · apply ThreeRow224Price.live_of_cheap (safe_at s n).1
    exact b.imp (fun h => mod_val f n _ _ h a) (fun h => mod_val f n _ _ h a)
  have h := mod_val f n _ _ a b
  have eq : value f n=Row314CommonRank.parent (value f n/288) := by
    unfold Row314CommonRank.parent
    omega
  have ev : (value f n/288)%2=0 := by omega
  exact eq.symm ▸ Row314OwnOneTwinVariableClock.own1_live ev

def Fits (d : ℕ) (f : Form) : Prop :=
  Admission f ∧ f.constant < 2^d ∧ f.slope ≤ 2^d

instance (d : ℕ) (f : Form) : Decidable (Fits d f) := by
  unfold Fits
  infer_instance

theorem ticket {d : ℕ} {f : Form} (pool : Pool P R) (t : ℕ)
    (fit : Fits d f) (cash : K*(2^(1119+d)*(t+1)) ≤ R) : Q P (value f t) := by
  obtain ⟨ok,a,b⟩ := fit
  have live := live_at ok t
  have row := live.2
  apply pool _ (by omega) (by omega)
  refine (cap live).trans_lt (lt_of_lt_of_le ?_ cash)
  apply Nat.mul_lt_mul_of_pos_left _ (show 0 < K from Nat.succ_pos _)
  rw [pow_add,Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (2^d*t)]
  exact Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right _ b)

def Valid (d : ℕ) (x y : Form) (hs : List Hop) : Prop :=
  (hs.all fun h => decide h.Valid) = true ∧
  (hs.all fun h => decide (Fits d h.form)) = true ∧
  chainOK x hs y = true

instance (d : ℕ) (x y : Form) (hs : List Hop) : Decidable (Valid d x y hs) := by
  unfold Valid
  infer_instance

theorem walk {d : ℕ} {hs : List Hop} (inv : Inv P) (pool : Pool P R) (t : ℕ)
    (valid : Valid d x y hs) (cash : K*(2^(1119+d)*(t+1)) ≤ R) :
    P (value x t) ↔ P (value y t) := by
  obtain ⟨a,b,c⟩ := valid
  refine chain_sound inv t hs x y a c ?_
  intro h mem
  exact ticket pool t (of_decide_eq_true (List.all_eq_true.mp b h mem)) cash

#print axioms cap
#print axioms live_at
#print axioms ticket
#print axioms walk
end CollatzConjecture.Row314PhaseGraph
