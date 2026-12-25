import Collatz.Community.Ledger.Row314CompFiveGraph
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.Row314B15PrimitiveCut
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314CompFiveGraph (book Used)

/-- The single common modulus works on all raw b729_629[20] parameters. -/
def clear (e : Edge) : Bool :=
  match e.prior with
  | some _ => true
  | none =>
    let d := Nat.gcd e.gate.form.slope 2038431744
    decide (e.gate.form.constant % d ≠ 874802962 % d)

def sample (i : ℕ) : Bool :=
  match book.get i with
  | none => true
  | some node => node.edges.all clear

def Good (start count : ℕ) := ∀ i, start ≤ i → i < start+count → sample i=true

theorem page {a n : ℕ} (ok : (List.range n).all (fun t => sample (a+t))=true) : Good a n := by
  intro i ge lt
  have hit := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega : i-a<n))
  simpa only [show a+(i-a)=i by omega] using hit

theorem join {a n m : ℕ} (l : Good a n) (r : Good (a+n) m) : Good a (n+m) := by
  intro i ge lt
  by_cases test : i<a+n
  · exact l i ge test
  · exact r i (by omega) (by omega)

private theorem primitive_cut {e : Edge} (bare : e.prior=none) (passed : clear e=true)
    (i j : ℕ) : value e.gate.form i ≠ 874802962+2038431744*j := by
  unfold clear at passed
  rw [bare] at passed
  let d := Nat.gcd e.gate.form.slope 2038431744
  have fail : e.gate.form.constant%d ≠ 874802962%d := of_decide_eq_true passed
  have f : e.gate.form.slope%d=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have g : 2038431744%d=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  intro eq
  have same := congrArg (fun x => x%d) eq
  apply fail
  change (e.gate.form.constant+e.gate.form.slope*i)%d=(874802962+2038431744*j)%d at same
  simpa [Nat.add_mod,Nat.mul_mod,f,g] using same

private theorem forbidden {G : ℕ → Option Row314EnvelopeFootprintBatch.Node}
    {hdr : Row314EnvelopeFootprintBatch.Header}
    (limit : ∀ i n, G i=some n → i<4865)
    (checked : ∀ i n, i<4865 → G i=some n → n.edges.all clear=true)
    {i t c : ℕ} (used : Row314AffineTerminals.Terminal G hdr i t c)
    (j : ℕ) : c ≠ 874802962+2038431744*j := by
  induction used with
  | @primitive i t n e found mem bare =>
    exact primitive_cut bare (List.all_eq_true.mp (checked i n (limit i n found) found) e mem) t j
  | via _ _ _ _ _ _ _ ih => exact ih

set_option maxRecDepth 64000 in
set_option maxHeartbeats 5000000 in
private theorem after_end (k : ℕ) : book.get (k+4865) = none := by rfl

theorem no_used (complete : Good 0 4865) {i t c : ℕ} (path : Used i t c) (j : ℕ) :
    c ≠ 874802962+2038431744*j := by
  apply forbidden (G:=book.get) (hdr:=Row314CompFiveData.header) _ _ path j
  · intro a n found
    by_contra bad
    have eq : a-4865+4865=a := by omega
    have h := after_end (a-4865)
    rw [eq,found] at h
    contradiction
  · intro k n small found
    have h := complete k (Nat.zero_le _) small
    unfold sample at h
    rw [found] at h
    exact h

#print axioms no_used
end CollatzConjecture.Row314B15PrimitiveCut
