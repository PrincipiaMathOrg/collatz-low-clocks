import Collatz.Ledger.PowerBidGuards

/-!
# Short affine paths at the prices of their selected owners

There are two separate payments. Every owner on a path is cheaper than
the buyer at the price used in that path. Its downstream calls, if
discounted, are checked independently by PowerOwnerBids.owner.
-/
namespace CollatzConjecture.PowerBidPaths
open PowerOwnerBids (weight key)
open PowerBidGuards (Safe Allowed residues)
open PowerDepth12Separation (Clear charts)
open Row314CostedPointed (K)
open Row314CriticalOriginal (L)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open PowerOwnerRelease (Eligible price)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Chain Hop)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private oneLower from Collatz.Ledger.Row314BatchSiblingCircuits
set_option maxRecDepth 65000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 8192

variable {cs : List Chain} {c : Chain} {h : Hop} {m x v : ℕ} {P : ℕ → Prop}

def call (m : ℕ) (c : Chain) (h : Hop) : Prop :=
  h.form.constant%2304=2098 ∧ h.form.slope%147456=0 ∧
  h.form.constant%147456∈residues ∧
  h.form.constant<2^30*c.caller.constant ∧ h.form.slope≤2^30*c.caller.slope ∧
  m*c.caller.constant≤h.form.constant ∧ m*c.caller.slope≤h.form.slope

instance (m : ℕ) (c : Chain) (h : Hop) : Decidable (call m c h) := by
  unfold call
  infer_instance

def target (c : Chain) :=
  c.caller.constant%576=82 ∧ c.caller.slope%576=0 ∧
    charts.any (fun t => decide (c.caller.constant%t.1=t.2 ∧ c.caller.slope%t.1=0))=true

instance (c : Chain) : Decidable (target c) := by unfold target;infer_instance

def valid (m : ℕ) (c : Chain) :=
  c.Valid ∧ target c ∧ c.hops.all (fun h => decide (call m c h))=true

instance (m : ℕ) (c : Chain) : Decidable (valid m c) := by unfold valid;infer_instance

def Owners (cs : List Chain) (x : ℕ) :=
  ∃ c∈cs, ∃ h∈c.hops, ∃ n, x=value h.form n

def Checks (m : ℕ) (cs : List Chain) :=
  cs.all (fun c => decide (valid m c))=true

theorem data (ok : Checks m cs) (member : c∈cs) : valid m c :=
  of_decide_eq_true (List.all_eq_true.mp ok c member)

theorem numbered (ok : valid m c) (member : h∈c.hops) : call m c h :=
  of_decide_eq_true (List.all_eq_true.mp ok.2.2 h member)

theorem safe (ok : Checks m cs) : Safe (Owners cs) := by
  rintro _ ⟨c,p,h,q,n,rfl⟩
  obtain ⟨_,period,allowed,_⟩:=numbered (data ok p) q
  unfold Allowed value
  rw [Nat.add_mod,Nat.mul_mod,period,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  exact allowed

theorem band (p : call m c h) (n : ℕ) :
    m*value c.caller n ≤ value h.form n ∧ value h.form n < 2^30*value c.caller n := by
  obtain ⟨_,_,_,lt,le,lo,more⟩:=p
  unfold value
  constructor
  · rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add lo (Nat.mul_le_mul_right n more)
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right n le)

theorem buyer (t : target c) (n : ℕ) : value c.caller n%576=82 ∧ Clear (value c.caller n) := by
  obtain ⟨a,b,j⟩:=t
  obtain ⟨z,mem,yes⟩:=List.any_eq_true.mp j
  obtain ⟨f,g⟩:=of_decide_eq_true yes
  exact ⟨mod_val _ n _ _ a b,z,mem,mod_val _ n _ _ f g⟩

theorem budget (ok : Checks m cs) (member : c∈cs) (n : ℕ) :
    L*value c.caller n ≤ key (Owners cs) (value c.caller n) := by
  obtain ⟨one,clear⟩:=buyer (data ok member).2.1 n
  rw [PowerBidGuards.fixed_clear (safe ok) one clear]
  unfold price
  rw [PowerOwnerTariff.unchanged (PowerDepth12Separation.unmarked clear),L,Nat.mul_assoc]
  exact Nat.mul_le_mul_left K (oneLower _ one)

theorem pay (ok : Checks m cs) (member : c∈cs) (n : ℕ) (inv : Inv P) :
    Below (weight (Owners cs)) P (value c.caller n) → Q P (value c.caller n) := by
  have check:=data ok member
  apply Chain.pay inv check.1 n
  intro h hm
  have hp:=numbered check hm
  have flat : h.form.slope%2304=0 :=
    Nat.dvd_iff_mod_eq_zero.mp ((show 2304 ∣ 147456 by decide).trans
      (Nat.dvd_iff_mod_eq_zero.mpr hp.2.1))
  have five:=mod_val _ n _ _ hp.1 flat
  refine ⟨by omega,by omega,PowerOwnerBids.strict ?_⟩
  refine (PowerOwnerBids.offer (U:=Owners cs) ⟨c,member,h,hm,n,rfl⟩ five).trans_lt ?_
  apply lt_of_lt_of_le _ (budget ok member n)
  rw [L,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (band hp n).2 (Nat.succ_pos _)

#print axioms data
#print axioms numbered
#print axioms safe
#print axioms band
#print axioms buyer
#print axioms budget
#print axioms pay
end CollatzConjecture.PowerBidPaths
