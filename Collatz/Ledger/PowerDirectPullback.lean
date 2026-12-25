import Collatz.Ledger.PowerThreadPair

/-!
# A backward congruence check on selected companion-five paths

A primitive edge that intersects a target forces a parameter class
at its node. Each use of such a node pulls that class back along the
actual rebase. It suffices to verify the implications on the finite
graph and to exclude the resulting classes at the original caller.
-/
namespace CollatzConjecture.PowerDirectPullback
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopePaths (Claim Edge)
open Row314CheckedSegments (Segment)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header)
open Row314CompFiveLocate (pick_spec)
open ThreeHeightSixGateCertificates (Form value Avoids)
open PowerThreadPair (Marked)
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 64000
set_option maxHeartbeats 60000000

structure Flag where
  form : Form
  period : ℕ
  residue : ℕ

abbrev Chart := ℕ × ℕ

def At (rows : List Flag) (f : Form) (u : ℕ) :=
  ∃ h ∈ rows, f=h.form ∧ u ≡ h.residue [MOD h.period]

def accounts (p f : Form) (m a : ℕ) (h : Flag) :=
  p=h.form ∧ 0 < m ∧ value f h.residue % m = a ∧ h.period ∣ m / Nat.gcd m f.slope

instance (p f : Form) (m a : ℕ) (h : Flag) : Decidable (accounts p f m a h) := by
  unfold accounts
  infer_instance

def check (rows : List Flag) (p f : Form) (m a : ℕ) : Bool :=
  decide (Avoids f.constant f.slope m a) || rows.any (fun h => decide (accounts p f m a h))

theorem pull {rows : List Flag} {p f : Form} {m a u : ℕ}
    (pass : check rows p f m a=true) (hit : value f u % m = a) :
    At rows p u := by
  obtain l|r := Bool.or_eq_true_iff.mp pass
  · exact (avoids_at (of_decide_eq_true l) u hit).elim
  obtain ⟨h,mem,ok⟩ := List.any_eq_true.mp r
  obtain ⟨tag,pos,whereAt,dvd⟩ := of_decide_eq_true ok
  refine ⟨h,mem,tag,?_⟩
  have eq : value f u ≡ value f h.residue [MOD m] := hit.trans whereAt.symm
  have prod : f.slope*u ≡ f.slope*h.residue [MOD m] :=
    Nat.ModEq.add_left_cancel' f.constant eq
  exact (prod.cancel_left_div_gcd pos).of_dvd dvd

def changeArg (d : Claim) (e : Edge) : Form :=
  ⟨offset d.form e.gate.form, stride d.form e.gate.form⟩

def edge (ts : List Chart) (rows : List Flag) (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => ts.all (fun t => check rows n.claim.form e.gate.form t.1 t.2)
  | some k =>
    match (n.claims header)[k]? with
    | none => false
    | some d => rows.all (fun h => if d.form=h.form then
          check rows n.claim.form (changeArg d e) h.period (h.residue%h.period)
        else true)

def node (ts : List Chart) (rows : List Flag) (n : Node) : Bool :=
  n.edges.all (edge ts rows n)

def Safe (ts : List Chart) (rows : List Flag)
    {hdr : Header} {start count : ℕ} (b : Segment hdr start count) : Prop :=
  ∀ i n, b.get i = some n → node ts rows n = true

variable {ts : List Chart} {rows : List Flag}

theorem leaf {hdr : Header} {start : ℕ} {nodes : List Node}
    (ok : Row314EnvelopeFootprintBatch.check hdr start nodes = true)
    (data : nodes.all (node ts rows) = true) : Safe ts rows (Row314CheckedSegments.ofList ok) := by
  intro i n found
  exact List.all_eq_true.mp data n (List.mem_of_getElem? found)

theorem join {hdr : Header} {start a b : ℕ} {l : Segment hdr start a} {r : Segment hdr (start+a) b}
    (ls : Safe ts rows l) (rs : Safe ts rows r) :
    Safe ts rows (Row314CheckedSegments.append l r) := by
  intro i n found
  change (if i<a then l.get i else r.get (i-a)) = some n at found
  split at found
  · exact ls _ _ found
  · exact rs _ _ found

theorem trace {i u b m r : ℕ} {d : Claim} (ok : Safe ts rows book)
    (target : (m,r) ∈ ts) (address : b%m=r) (path : Used i u b)
    (idx : header i=some d) : At rows d.form u := by
  induction path generalizing d with
  | @primitive i u n e found mem bare =>
    have same:=matches_eq (book.valid i n found).1 (by simpa using idx :
      header (0+i)=some d)
    have pass:=List.all_eq_true.mp (ok i n found) e mem
    simp only [edge,bare] at pass
    rw [same]
    exact pull (List.all_eq_true.mp pass (m,r) target) address
  | @via i u n e k child j c found mem ref dep member index below ih =>
    have same:=matches_eq (book.valid i n found).1 (by simpa using idx :
      header (0+i)=some d)
    have pass:=List.all_eq_true.mp (ok i n found) e mem
    simp only [edge,ref,dep] at pass
    obtain ⟨h,seen,agree,res⟩:=ih address index
    have test:=List.all_eq_true.mp pass h seen
    simp only [agree,ite_true] at test
    rw [same]
    exact pull (u:=u) test res

def exempt (h : Flag) : Prop :=
  Avoids (value h.form h.residue) (h.form.slope*h.period) 2304 2098
instance (h : Flag) : Decidable (exempt h) := by unfold exempt;infer_instance

theorem root {d : Claim} {u : ℕ} (tags : rows.all (fun h => decide (exempt h)) = true)
    (atNode : At rows d.form u) : value d.form u % 2304 ≠ 2098 := by
  obtain ⟨h,mem,tag,modulo⟩:=atNode
  rw [tag]
  have safe:=of_decide_eq_true (List.all_eq_true.mp tags h mem)
  unfold exempt Avoids at safe
  have eq : value h.form u ≡ value h.form h.residue [MOD h.form.slope*h.period] :=
    (modulo.mul_left' h.form.slope).add_left h.form.constant
  intro hit
  have q:=Nat.gcd_dvd_left (h.form.slope*h.period) 2304
  have r:=Nat.gcd_dvd_right (h.form.slope*h.period) 2304
  have a:=eq.of_dvd q
  have b:=(Nat.mod_mod_of_dvd (value h.form u) r)
  rw [hit] at b
  exact safe (a.symm.trans b.symm)

theorem unmarked {b m r : ℕ} (ok : Safe ts rows book)
    (tags : rows.all (fun h => decide (exempt h)) = true)
    (target : (m,r) ∈ ts) (address : b%m=r) : ¬Marked b := by
  rintro ⟨_,h,_,_,_,⟨z,sel,used,_⟩,_⟩
  obtain ⟨w,picked,idx,physical,_⟩:=pick_spec (h/8)
  have same : z=w := Option.some.inj (sel.symm.trans picked)
  subst z
  apply root tags (trace ok target address used idx)
  rw [physical]
  omega

#print axioms pull
#print axioms leaf
#print axioms join
#print axioms trace
#print axioms root
#print axioms unmarked
end CollatzConjecture.PowerDirectPullback
