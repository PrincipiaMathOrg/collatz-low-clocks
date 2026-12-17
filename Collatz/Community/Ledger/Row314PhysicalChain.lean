import Collatz.Community.Ledger.AffineHelperChain
import Collatz.Community.Ledger.ThreeRow224Price

namespace CollatzConjecture.Row314PhysicalChain
open ThreeHeightSixGateCertificates (Form value Safe safe_at)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open ThreeRow224Price (Live live_of_cheap)
open ThreeLowPairRank (Q)
open AffineHelperChain (Chain)
set_option maxRecDepth 60000
set_option maxHeartbeats 29000000

variable {P : ℕ → Prop} {d k : ℕ} {x f : Form}

abbrev Inv (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)

def Bill (c k : ℕ) : Prop :=
  (k=0 ∧ Live c) ∨ (k=34 ∧ c%576=523) ∨ (k=68 ∧ c%288=91) ∨
  (k=102 ∧ c%1152=235) ∨ (k=116 ∧ c%4608=3250)

def Pass (P : ℕ → Prop) (d b : ℕ) : Prop :=
  (∀ c k, k < d → Bill c k → 2^k*c ≤ 2^d*b → Q P c) → Q P b

def Bound (d k : ℕ) (x f : Form) : Prop :=
  k < d ∧ 2^k*f.constant ≤ 2^d*x.constant ∧ 2^k*f.slope ≤ 2^d*x.slope

instance (d k : ℕ) (x f : Form) : Decidable (Bound d k x f) := by
  unfold Bound
  infer_instance

def Receipt (d : ℕ) (x f : Form) : Prop :=
  (f.constant%576=523 ∧ f.slope%576=0 ∧ Bound d 34 x f) ∨
  (f.constant%288=91 ∧ f.slope%288=0 ∧ Bound d 68 x f) ∨
  (f.constant%1152=235 ∧ f.slope%1152=0 ∧ Bound d 102 x f) ∨
  (f.constant%4608=3250 ∧ f.slope%4608=0 ∧ Bound d 116 x f) ∨
  ((f.constant%288=244 ∨ f.constant%288=82) ∧ f.slope%288=0 ∧ Safe f ∧ Bound d 0 x f)

instance (d : ℕ) (x f : Form) : Decidable (Receipt d x f) := by
  unfold Receipt
  infer_instance

theorem total (b : Bound d k x f) (t : ℕ) :
    2^k*value f t ≤ 2^d*value x t := by
  unfold value
  rw [Nat.mul_add,Nat.mul_add (2^d),←Nat.mul_assoc (2^k),←Nat.mul_assoc (2^d)]
  exact Nat.add_le_add b.2.1 (Nat.mul_le_mul_right _ b.2.2)

theorem charge (ok : Receipt d x f) (t : ℕ) :
    ∃ k < d, Bill (value f t) k ∧ 2^k*value f t ≤ 2^d*value x t := by
  rcases ok with ⟨a,b,h⟩|⟨a,b,h⟩|⟨a,b,h⟩|⟨a,b,h⟩|⟨a,b,s,h⟩
  · exact ⟨34,h.1,Or.inr (Or.inl ⟨rfl,mod_val f t _ _ a b⟩),total h t⟩
  · exact ⟨68,h.1,Or.inr (Or.inr (Or.inl ⟨rfl,mod_val f t _ _ a b⟩)),total h t⟩
  · exact ⟨102,h.1,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,mod_val f t _ _ a b⟩))),total h t⟩
  · exact ⟨116,h.1,Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,mod_val f t _ _ a b⟩))),total h t⟩
  · have live := live_of_cheap (safe_at s t).1
      (a.imp (fun h => mod_val f t _ _ h b) (fun h => mod_val f t _ _ h b))
    exact ⟨0,h.1,Or.inl ⟨rfl,live⟩,total h t⟩

def Checks (d : ℕ) (C : Chain) : Prop :=
  C.Valid ∧ (C.hops.all fun h => decide (Receipt d C.caller h.form)) = true

instance (d : ℕ) (C : Chain) : Decidable (Checks d C) := by
  unfold Checks
  infer_instance

theorem pass {C : Chain} (inv : Inv P) (t : ℕ) (checked : Checks d C) :
    Pass P d (value C.caller t) := by
  intro pay
  apply Chain.sound inv checked.1 t
  intro h mem
  have ok : Receipt d C.caller h.form :=
    of_decide_eq_true (List.all_eq_true.mp checked.2 h mem)
  obtain ⟨k,lt,src,le⟩ := charge ok t
  exact pay _ k lt src le

#print axioms total
#print axioms charge
#print axioms pass
end CollatzConjecture.Row314PhysicalChain
