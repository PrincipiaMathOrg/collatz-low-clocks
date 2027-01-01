import Collatz.Ledger.PowerGate504Price

/-!
# Four comparisons for the H exception and its wider congruence class

A certificate gives both a list of comparison obligations and an exact
bound for their stock prices. The caller may pay them directly or
supply a separate argument at precisely those physical inputs.
-/
namespace CollatzConjecture.PowerGate504Four
open ThreeHeightSixGateCertificates (Form value Avoids endpoint upper)
open Row314CommonRank (Below parent)
open PowerGate504Price (Inv)
open PowerThreadTernary (Token joint)
open Row314BatchRetainedShield (stock K)
open Row314PrepaidFrontier (old)
open Row314OwnerFloorDiscount (Floor)
open ThreeLowPairRank (Q)
open AffineHelperChain (chainOK chain_sound)
open private mod_val avoids_at endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private H from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 70000000
set_option exponentiation.threshold 4096

def Limit (p q : ℕ) (f : Form) (r : Token) : Prop :=
  r.hop.form.constant%2304=2098 ∧ r.hop.form.slope%2304=0 ∧
  Avoids r.hop.form.constant r.hop.form.slope 9437184 6010930 ∧
  q*r.hop.form.constant<p*f.constant ∧ q*r.hop.form.slope≤p*f.slope

instance (p q : ℕ) (f : Form) (r : Token) : Decidable (Limit p q f r) := by
  unfold Limit;infer_instance

def Route (p q : ℕ) (f : Form) (k : ℕ) (rs : List Token) :=
  0<f.constant ∧ 2^k∣f.slope ∧
  ((rs.map Token.hop).all fun h => decide h.Valid)=true ∧
  chainOK (endpoint f k) (rs.map Token.hop) (endpoint (upper f) k)=true ∧
  (rs.all fun r => decide (Limit p q f r))=true

instance (p q : ℕ) (f : Form) (k : ℕ) (rs : List Token) :
    Decidable (Route p q f k rs) := by
  unfold Route;infer_instance

variable {P : ℕ → Prop} {p q n b c k h : ℕ} {rs : List Token} {f : Form}

def Calls (rs : List Token) (n c : ℕ) :=
  ∃ r∈rs, c=value r.hop.form n

theorem payment (inv : Inv P) (check : Route p q f k rs)
    (buy : ∀ c, Calls rs n c → Q P c) : Q P (value f n) := by
  obtain ⟨pos,dvd,valid,chain,_⟩:=check
  obtain ⟨first,last⟩:=endpoints_labels inv (k:=n) pos dvd
  refine first.trans (Iff.trans ?_ last.symm)
  apply chain_sound inv n _ _ _ valid chain
  intro e he
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp he
  exact buy _ ⟨r,hr,rfl⟩

theorem details (check : Route p q f k rs) (call : Calls rs n c) :
    0<c ∧ c%9=1 ∧ c%2304=2098 ∧ Floor c ∧ stock c=c ∧ old c=K*c ∧ q*c<p*value f n := by
  classical
  obtain ⟨r,hr,rfl⟩:=call
  have bound : Limit p q f r :=
    of_decide_eq_true (List.all_eq_true.mp check.2.2.2.2 r hr)
  obtain ⟨a,m,safe,l,s⟩:=bound
  have five:=mod_val _ n _ _ a m
  have fee:=PowerThreadTernary.floor five (r.duty n) (avoids_at safe n)
  have outside : ¬PowerThreadPair.Marked (value r.hop.form n) :=
    fun witness => by have := witness.1.1;omega
  have price : old (value r.hop.form n)=K*stock (value r.hop.form n) :=
    Row314CostlyTerminalLift.at_retained outside
  refine ⟨by omega,by omega,five,r.duty n,fee,by rw [price,fee],?_⟩
  unfold value
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc q,←Nat.mul_assoc p]
  exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right n s)

theorem cash (inv : Inv P) (below : Below old P b) (check : Route p q f k rs)
    (size : p*(K*value f n)≤q*old b) : Q P (value f n) := by
  apply payment inv check
  intro z call
  obtain ⟨pos,addr,_,_,_,price,lt⟩:=details check call
  apply below _ pos addr
  rw [price]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le q)
  rw [Nat.mul_left_comm q K]
  rw [Nat.mul_left_comm p K] at size
  exact (Nat.mul_lt_mul_of_pos_left lt (show 0<K from Nat.succ_pos _)).trans_le size


def F : Form := ⟨2402080703696398979890,12764786611036820078592⟩

def four : List Token := [
  joint .b41472_6834Path 9 (by decide) ⟨1647517629421398322,8754997675608244224⟩ true 55 (by decide +kernel),
  joint .b41472_6834Path 10 (by decide) ⟨244076685840207154,1297036692682702848⟩ false 57 (by decide +kernel),
  joint .b41472_6834Path 1 (by decide) ⟨57920541659345458,307792887033102336⟩ true 47 (by decide +kernel),
  joint .b41472_6834Path 7 (by decide) ⟨6590070517685593906,35019990702432976896⟩ false 57 (by decide +kernel)]

theorem checked : Route 2 729 F 56 four := by decide +kernel

theorem peak (n : ℕ) :
    729*(6590070517685593906+35019990702432976896*n)+2306=2*value F n := by
  unfold F value
  dsimp
  ring

theorem pay (inv : Inv P) (below : Below old P b) (size : 2*(K*value F n)≤729*old b) :
    Q P (value F n) := cash inv below checked size

theorem wider (mem : H h) : ∃ j, parent h=value F (937+4096*j) := by
  obtain ⟨j,e⟩:=mem
  refine ⟨j,?_⟩
  rw [e]
  unfold F value
  dsimp
  ring

theorem anchor (inv : Inv P) (below : Below old P b) (mem : H h)
    (size : 2*(K*parent h)≤729*old b) : Q P (parent h) := by
  obtain ⟨j,e⟩:=wider mem
  rw [e] at size ⊢
  exact pay inv below size

theorem anchor_fail (inv : Inv P) (mem : H h) (bad : ¬Q P (parent h)) :
    ∃ j c, parent h=value F (937+4096*j) ∧ Calls four (937+4096*j) c ∧ ¬Q P c := by
  obtain ⟨j,e⟩:=wider mem
  rw [e] at bad
  by_contra fail
  exact bad (payment inv checked fun c call => by
    by_contra no
    exact fail ⟨j,c,e,call,no⟩)

#print axioms payment
#print axioms details
#print axioms cash
#print axioms checked
#print axioms peak
#print axioms pay
#print axioms wider
#print axioms anchor
#print axioms anchor_fail
end CollatzConjecture.PowerGate504Four
