import Collatz.Community.Ledger.Row314SignedTailOriginModel

namespace CollatzConjecture.Row314SignedTailOrigins
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314AffineTerminals (Terminal)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

theorem ticketsOK : tickets.all (fun x =>
    decide (Valid x) && (byIndex x.index).any (fun r => decide (stateOf x r)))=true := by decide +kernel

def Good (i u : ℕ) : Prop := ∃ r∈states, r.index=i ∧ ∃ k : ℕ, u=r.start+r.step*k

def Fits (i a b c d : ℕ) (x : Ticket) : Prop :=
  x.index=i ∧ x.a=a ∧ x.b=b ∧ x.c=c ∧ x.d=d
instance (i a b c d : ℕ) (x : Ticket) : Decidable (Fits i a b c d x) := by unfold Fits; infer_instance

def supported (i a b c d : ℕ) : Bool :=
  tickets.any (fun x => decide (Fits i a b c d x))

theorem support_valid {i a b c d u t : ℕ} (ok : supported i a b c d=true)
    (h : a+b*u=c+d*t) : Good i u := by
  obtain ⟨x,mem,m⟩ := List.any_eq_true.mp ok
  obtain ⟨hi,ha,hb,hc,hd⟩ := of_decide_eq_true m
  obtain ⟨valid,row⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ticketsOK x mem)
  obtain ⟨r,hr,rel⟩ := List.any_eq_true.mp row
  obtain ⟨ri,ra,rd⟩ := of_decide_eq_true rel
  obtain ⟨k,hk⟩ := solve (of_decide_eq_true valid)
    (u:=u) (t:=t) (by simpa only [ha,hb,hc,hd] using h)
  exact ⟨r,of_bucket x.index hr,ri.trans hi,k,by simpa only [ra,rd] using hk⟩

def apart (a b c d : ℕ) : Prop := a % Nat.gcd b d ≠ c % Nat.gcd b d
instance (a b c d : ℕ) : Decidable (apart a b c d) := by
  unfold apart
  infer_instance

theorem apart_ne {a b c d : ℕ} (h : apart a b c d) (u l : ℕ) :
    a+b*u ≠ c+d*l := by
  intro e
  have hb := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left b d)
  have hd := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right b d)
  apply h
  have hm := congrArg (fun x => x % Nat.gcd b d) e
  simpa [Nat.add_mod,Nat.mul_mod,hb,hd] using hm

def Matches (header : Header) (i : ℕ) (n : Claim) : Prop :=
  match header i with
  | none => False
  | some d => d.form=n.form ∧ d.fee=n.fee
instance (header : Header) (i : ℕ) (n : Claim) : Decidable (Matches header i n) := by
  unfold Matches
  split <;> infer_instance

theorem matched {header : Header} {i : ℕ} {n : Claim} (h : Matches header i n) :
    header i=some n := by
  cases eq : header i with
  | none => simp [Matches,eq] at h
  | some d =>
    have pair : d.form=n.form ∧ d.fee=n.fee := by simpa [Matches,eq] using h
    have dn : d=n := by
      cases d
      cases n
      obtain ⟨rfl,rfl⟩ := pair
      rfl
    exact congrArg some dn



def refTest (i : ℕ) (header : Header) (n : Node) (d : Claim) (a b : ℕ) (r : Ray) : Bool :=
  if r.index ∈ n.deps then
    if Matches header r.index d then
      decide (apart a b r.start r.step) || supported i a b r.start r.step
    else true
  else true

def edgeOK (header : Header) (i : ℕ) (n : Node) (e : Edge) : Prop :=
  match e.prior with
  | none => buyerRays.all (fun ray => decide (apart e.gate.form.constant e.gate.form.slope ray.1 ray.2) ||
      supported i e.gate.form.constant e.gate.form.slope ray.1 ray.2)=true
  | some k => match (n.claims header)[k]? with
    | none => True
    | some d => n.deps.all (fun j => (byIndex j).all (refTest i header n d (offset d.form e.gate.form) (stride d.form e.gate.form)))=true

instance (header : Header) (i : ℕ) (n : Node) (e : Edge) : Decidable (edgeOK header i n e) := by
  unfold edgeOK
  split
  · infer_instance
  · split <;> infer_instance

def ck (header : Header) : ℕ → List Node → Bool
  | _,[] => true
  | i,n::ns => decide (Matches header i n.claim) &&
      n.edges.all (fun e => decide (edgeOK header i n e)) && ck header (i+1) ns

def G (header : Header) (start : ℕ) (get : ℕ → Option Node) : Prop :=
  ∀ k n, get k=some n → Matches header (start+k) n.claim ∧
    n.edges.all (fun e => decide (edgeOK header (start+k) n e))=true

theorem cg {header : Header} {start : ℕ} {nodes : List Node}
    (ok : ck header start nodes=true) : G header start (fun k => nodes[k]?) := by
  intro k n hit
  induction nodes generalizing start k with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨same,edges⟩ := Bool.and_eq_true_iff.mp head
    cases k with
    | zero =>
      have nx : x=n := by simpa using hit
      subst n
      exact ⟨by simpa using of_decide_eq_true same, edges⟩
    | succ k =>
      have rest : xs[k]?=some n := by simpa using hit
      have result := ih tail k rest
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using result

theorem ag {header : Header} {start a : ℕ} {f g : ℕ → Option Node}
    (hf : G header start f) (hg : G header (start+a) g) :
    G header start (fun k => if k<a then f k else g (k-a)) := by
  intro k n hit
  by_cases lt : k<a
  · exact hf k n (by simpa [lt] using hit)
  · have eq : start+a+(k-a)=start+k := by omega
    have result := hg (k-a) n (by simpa [lt] using hit)
    simpa only [eq] using result



theorem walk {header : Header} {get : ℕ → Option Node} (ok : G header 0 get)
    {i u c : ℕ} (t : Terminal get header i u c) : ∀ ray ∈ buyerRays, ∀ s, c=ray.1+ray.2*s → Good i u := by
  induction t with
  | @primitive i u n e hit mem bare =>
    intro ray hray s E
    obtain ⟨_,edges⟩ := ok i n hit
    have H : edgeOK header i n e := by
      simpa only [Nat.zero_add] using of_decide_eq_true (List.all_eq_true.mp edges e mem)
    simp only [edgeOK,bare] at H
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp H ray hray) with apart | valid
    · exact False.elim (apart_ne (of_decide_eq_true apart) u s E)
    · exact support_valid valid E
  | @via i u n e k d j c hit mem ref dep member index below ih =>
    intro ray hray s E
    obtain ⟨r,rmem,ri,z,addr⟩ := ih ray hray s E
    obtain ⟨_,edges⟩ := ok i n hit
    have H : edgeOK header i n e := by
      simpa only [Nat.zero_add] using of_decide_eq_true (List.all_eq_true.mp edges e mem)
    simp only [edgeOK,ref,dep] at H
    have memberR : r.index ∈ n.deps := ri.symm ▸ member
    have group := List.all_eq_true.mp H r.index memberR
    have RS := List.all_eq_true.mp group r (in_bucket r rmem)
    have indexR : header r.index=some d := ri.symm ▸ index
    have matchR : Matches header r.index d := by simp [Matches,indexR]
    simp only [refTest,if_pos memberR,if_pos matchR] at RS
    rcases Bool.or_eq_true_iff.mp RS with apart | found
    · exact False.elim (apart_ne (of_decide_eq_true apart) u z addr)
    · exact support_valid found addr


end CollatzConjecture.Row314SignedTailOrigins
