import Collatz.Community.Ledger.OneFamilySparse15063Direct
import Collatz.Community.Ledger.OneFamilySparseCofinal243Ports

namespace CollatzConjecture.OneFamilySparseEarlierReturn
open OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open private coeff from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private row from Collatz.Community.Ledger.OneFamilySparse15063Direct
open private funded from Collatz.Community.Ledger.OneFamilySparseCofinal243Ports
open OneFamilySparseCofinal243Ports (Arm armOK)

def b (v : ℕ) := 10+144*v
structure Header where
  depth : ℕ
  residue : ℕ
  start : ℕ
  stride : ℕ
  crossed : Bool

def valid (c : Header) : Bool :=
  let x:=b c.start
  let d:=144*c.stride
  let B:=b c.residue
  let D:=144*2^c.depth
  let l:=coeff B D c.depth
  let u:=coeff (9*B-1) (9*D) c.depth
  decide (x<B ∧ d≤D ∧
    l=(if c.crossed then (9*x-1,9*d) else (x,d)) ∧
    u=(if c.crossed then (x,d) else (9*x-1,9*d)))

/-- Original Below is fixed at the paying buyer throughout the return sequence. -/
def Funded (x : ℕ) : Prop :=
  ∀ B : ℕ, x≤B → ∀ P : ℕ → Prop, (∀ a,P a ↔ P (shortcutStep a)) →
    TriplingAgreementBelowWith V P B → Q P x

theorem interval_pair {x a z : ℕ} (pa : 0<a) (pz : 0<z)
    (lo : 196609*a≤x) (up : 196609*z≤x)
    (l k m n : ℕ) (left : shortcutStep^[l] x=shortcutStep^[k] a)
    (right : shortcutStep^[m] (9*x-1)=shortcutStep^[n] z) : Funded x := by
  intro B earlier P inv below
  have bound : B≤V B := by unfold V rank;split <;> omega
  have A := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pa ((lo.trans earlier).trans bound)
  have Z := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pz ((up.trans earlier).trans bound)
  have L:=label_iterate inv l x
  have U:=label_iterate inv m (9*x-1)
  rw [left] at L;rw [right] at U
  exact ((L.trans (label_iterate inv k a).symm).trans A).trans
    (((U.trans (label_iterate inv n z).symm).trans Z).symm)

theorem smaller (c : Header) (ok : valid c=true) (j : ℕ) :
    b (c.start+c.stride*j)<b (c.residue+2^c.depth*j) := by
  simp only [valid,decide_eq_true_eq] at ok
  have h:=Nat.mul_le_mul_right j ok.2.1
  dsimp [b] at *
  simp only [Nat.mul_add,Nat.mul_assoc] at *
  omega

theorem physical (c : Header) (ok : valid c=true) (j : ℕ)
    {P : ℕ → Prop} (inv : ∀ a,P a ↔ P (shortcutStep a)) :
    Q P (b (c.residue+2^c.depth*j)) ↔ Q P (b (c.start+c.stride*j)) := by
  simp only [valid,decide_eq_true_eq] at ok
  have p1 : 2^c.depth ∣ 144*2^c.depth := dvd_mul_left _ _
  have p2 : 2^c.depth ∣ 9*(144*2^c.depth) := p1.trans (dvd_mul_left _ _)
  have Bform : b (c.residue+2^c.depth*j)=b c.residue+(144*2^c.depth)*j := by dsimp [b];ring
  have Dform : b (c.start+c.stride*j)=b c.start+(144*c.stride)*j := by dsimp [b];ring
  have off (a d : ℕ) (pos : 0<a) : 9*(a+d*j)-1=(9*a-1)+(9*d)*j := by
    rw [Nat.mul_add,Nat.mul_assoc];omega
  have lb:=label_iterate inv c.depth (b c.residue+(144*2^c.depth)*j)
  have hb:=label_iterate inv c.depth ((9*b c.residue-1)+(9*(144*2^c.depth))*j)
  change (P _ ↔ P _) ↔ (P _ ↔ P _)
  rw [Bform,Dform,off _ _ (by dsimp [b];omega),off _ _ (by dsimp [b];omega)]
  cases cross : c.crossed
  · simp only [cross,Bool.false_eq_true,if_false] at ok
    rw [row _ _ _ _ _ j p1 ok.2.2.1] at lb
    rw [row _ _ _ _ _ j p2 ok.2.2.2] at hb
    exact iff_congr lb hb
  · simp only [cross,if_true] at ok
    rw [row _ _ _ _ _ j p1 ok.2.2.1] at lb
    rw [row _ _ _ _ _ j p2 ok.2.2.2] at hb
    exact (iff_congr lb hb).trans Iff.comm

theorem transfer (c : Header) (ok : valid c=true) (j : ℕ)
    (paid : Funded (b (c.start+c.stride*j))) : Funded (b (c.residue+2^c.depth*j)) := by
  intro B budget P inv below
  exact (physical c ok j inv).mpr (paid B ((smaller c ok j).le.trans budget) P inv below)

/-- A genuine retained returned buyer is available at its strict original rank. -/
theorem retained (c : Header) (ok : valid c=true) (j : ℕ)
    (live : TriplingMersenneSupport.S (b (c.start+c.stride*j)))
    {P : ℕ → Prop} (inv : ∀ a,P a ↔ P (shortcutStep a))
    (below : TriplingAgreementBelowWith V P (b (c.residue+2^c.depth*j))) :
    Q P (b (c.residue+2^c.depth*j)) := by
  have low := smaller c ok j
  have rankChild : V (b (c.start+c.stride*j))=b (c.start+c.stride*j) :=
    rank_at_sparse live
  have rankParent : b (c.residue+2^c.depth*j)≤V (b (c.residue+2^c.depth*j)) := by
    unfold V rank;split <;> omega
  apply (physical c ok j inv).mpr
  apply below _ (by dsimp [b];omega) (by dsimp [b];omega)
  omega

theorem coarsest (j : ℕ) (paid : Funded (b (45+81*j))) : Funded (b (18232+32768*j)) :=
  transfer ⟨15,18232,45,81,false⟩ (by decide +kernel) j paid

#print axioms interval_pair
#print axioms transfer
#print axioms retained
#print axioms coarsest
end CollatzConjecture.OneFamilySparseEarlierReturn
