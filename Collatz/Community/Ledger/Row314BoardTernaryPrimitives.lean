import Collatz.Community.Ledger.Row314CompFiveGraph
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.Row314BoardTernaryPrimitives
open ThreeHeightSixGateCertificates (Form value)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header headerCore)
open Row314EnvelopePaths (Claim Edge)

/-- T2.2, T4.1, T4.2 and T5.1 as forms in the actual original buyer. -/
def buyers : List Form := [
  ⟨33121660690,86973087744⟩, ⟨670924304146,782757789696⟩,
  ⟨149085777682,782757789696⟩, ⟨1975520620306,2348273369088⟩]

private def apart (f g : Form) : Bool :=
  let d := Nat.gcd f.slope g.slope
  decide (f.constant % d ≠ g.constant % d)

private theorem apart_ne {f g : Form} (ok : apart f g = true) (i j : ℕ) :
    value f i ≠ value g j := by
  intro same
  have h := congrArg (fun n => n % Nat.gcd f.slope g.slope) same
  have hf := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left f.slope g.slope)
  have hg := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right f.slope g.slope)
  apply (of_decide_eq_true ok)
  change (f.constant + f.slope*i) % _ = (g.constant + g.slope*j) % _ at h
  simpa [Nat.add_mod,Nat.mul_mod,hf,hg] using h

private def common : Form := ⟨683794,1769472⟩

private def clear (e : Edge) : Bool :=
  match e.prior with
  | some _ => true
  | none => apart e.gate.form common || buyers.all (apart e.gate.form)

private theorem excludes {e : Edge} (bare : e.prior = none) (ok : clear e = true)
    {f : Form} (mem : f ∈ buyers) (i j : ℕ) : value e.gate.form i ≠ value f j := by
  unfold clear at ok
  rw [bare] at ok
  rcases Bool.or_eq_true_iff.mp ok with base | all
  · have data : buyers.all (fun f => decide
        (f.constant % 1769472 = 683794 ∧ f.slope % 1769472 = 0)) = true := by decide +kernel
    obtain ⟨r,s⟩ := of_decide_eq_true (List.all_eq_true.mp data f mem)
    have addr : value f j % 1769472 = 683794 := by
      change (f.constant + f.slope*j) % 1769472 = 683794
      simp [Nat.add_mod,Nat.mul_mod,r,s]
    have eqn : value f j = value common (value f j / 1769472) := by
      change value f j = 683794+1769472*(value f j / 1769472)
      rw [←addr]
      exact (Nat.mod_add_div _ _).symm
    exact fun eq => apart_ne base i _ (eq.trans eqn)
  · exact apart_ne (List.all_eq_true.mp all f mem) i j

def sample (i : ℕ) : Bool :=
  match book.get i with
  | none => true
  | some n => n.edges.all clear

def Good (start count : ℕ) := ∀ i, start ≤ i → i < start + count → sample i = true

theorem page {a n : ℕ} (ok : (List.range n).all (fun t => sample (a+t)) = true) : Good a n := by
  intro i ge lt
  have h := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega : i-a<n))
  simpa only [show a+(i-a)=i by omega] using h

theorem join {a n m : ℕ} (left : Good a n) (right : Good (a+n) m) : Good a (n+m) := by
  intro i ge lt
  by_cases h : i<a+n
  · exact left i ge h
  · exact right i (by omega) (by omega)

theorem bounded {i : ℕ} {c : Claim} (found : header i=some c) : i<4865 := by
  by_contra outside
  change (if i<4865 then headerCore i else none)=some c at found
  rw [if_neg outside] at found
  contradiction

private theorem raw_no_used {G : ℕ → Option Row314EnvelopeFootprintBatch.Node}
    {hdr : Row314EnvelopeFootprintBatch.Header}
    (lim : ∀ k d, hdr k=some d → k<4865)
    (checked : ∀ k n, k<4865 → G k=some n → n.edges.all clear=true)
    {i v c : ℕ} (used : Row314AffineTerminals.Terminal G hdr i v c)
    {f : Form} (mem : f ∈ buyers) (j : ℕ) : i<4865 → c ≠ value f j := by
  induction used with
  | @primitive i v n e found member bare =>
    exact fun small => excludes bare (List.all_eq_true.mp (checked i n small found) e member) mem v j
  | via _ _ _ _ _ seen _ ih => exact fun _ => ih (lim _ _ seen)

/-- References preserve the same literal terminal. Only the terminal edge needs a congruence test. -/
theorem no_used (good : Good 0 4865) {i v c : ℕ} (used : Used i v c)
    {f : Form} (mem : f ∈ buyers) (j : ℕ) : i<4865 → c ≠ value f j := by
  apply raw_no_used (G:=book.get) (hdr:=header) (fun _ _ => bounded) _ used mem j
  intro k n small found
  have h := good k (Nat.zero_le _) small
  unfold sample at h
  rw [found] at h
  exact h

#print axioms no_used
end CollatzConjecture.Row314BoardTernaryPrimitives
