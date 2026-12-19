import Collatz.Community.Ledger.Row314CheckedSegments
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.Row314GraphModularAvoid

open Row314CheckedSegments (Segment ofList append)
open Row314EnvelopeFootprintBatch (Header Node)
open Row314EnvelopePaths (Edge)
open Row314AffineTerminals (Terminal)
open ThreeHeightSixGateCertificates (value)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

abbrev Ray := ℕ × ℕ

def In (r : Ray) (u : ℕ) : Prop := u % r.2 = r.1 % r.2

instance (r : Ray) (u : ℕ) : Decidable (In r u) := by
  unfold In
  infer_instance

def Safe (bad : ℕ → List Ray) (i u : ℕ) : Prop := ∀ r ∈ bad i, ¬ In r u

def disjoint (a d : ℕ) (r : Ray) : Bool :=
  decide (a % Nat.gcd r.2 d ≠ r.1 % Nat.gcd r.2 d)

theorem disjoint_sound {a d : ℕ} {r : Ray} (ok : disjoint a d r = true)
    (u : ℕ) : ¬ In r (a+d*u) := by
  intro hit
  have hh : Nat.ModEq r.2 (a+d*u) r.1 := hit
  have hz : Nat.ModEq (Nat.gcd r.2 d) (d*u) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have ha : Nat.ModEq (Nat.gcd r.2 d) (a+d*u) a := by
    simpa only [Nat.add_zero] using hz.add_left a
  exact (of_decide_eq_true ok) (ha.symm.trans (hh.of_dvd (Nat.gcd_dvd_left _ _)))

/-- A disjoint pullback is empty. Otherwise a checked seed records the entire
pullback, at the modulus obtained by cancelling the common divisor. -/
def pull (a d : ℕ) (target : Ray) (cover : List Ray) : Bool :=
  disjoint a d target || (decide (0 < target.2) &&
    cover.any (fun r => decide (r.2 = target.2 / Nat.gcd target.2 d ∧
      In target (a+d*r.1))))

theorem pull_sound {a d : ℕ} {target : Ray} {cover : List Ray}
    (ok : pull a d target cover = true) {u : ℕ} (hit : In target (a+d*u)) :
    ∃ r ∈ cover, In r u := by
  rcases Bool.or_eq_true_iff.mp ok with empty | nonempty
  · exact (disjoint_sound empty u hit).elim
  obtain ⟨pos, any⟩ := Bool.and_eq_true_iff.mp nonempty
  obtain ⟨r, mem, okR⟩ := List.any_eq_true.mp any
  obtain ⟨eq, seed⟩ : r.2 = target.2 / Nat.gcd target.2 d ∧ In target (a+d*r.1) :=
    of_decide_eq_true okR
  have same : Nat.ModEq target.2 (a+d*u) (a+d*r.1) :=
    (show Nat.ModEq target.2 (a+d*u) target.1 from hit).trans
      (show Nat.ModEq target.2 (a+d*r.1) target.1 from seed).symm
  have cancel := (same.add_left_cancel' a).cancel_left_div_gcd (of_decide_eq_true pos)
  exact ⟨r, mem, by unfold In; rw [eq]; exact cancel⟩

def edge (header : Header) (target : Ray) (bad : ℕ → List Ray) (i : ℕ)
    (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => pull e.gate.form.constant e.gate.form.slope target (bad i)
  | some k =>
    if n.deps.all (fun j => (bad j).isEmpty) then true else
      match (n.claims header)[k]? with
      | none => false
      | some d => n.deps.all (fun j =>
        match header j with
        | none => true
        | some q =>
          if q.form = d.form ∧ q.fee = d.fee then
            (bad j).all (fun r => pull (offset d.form e.gate.form)
              (stride d.form e.gate.form) r (bad i))
          else true)

def node (header : Header) (target : Ray) (bad : ℕ → List Ray) (i : ℕ) (n : Node) : Bool :=
  n.edges.all (edge header target bad i n)

theorem safe {graph : ℕ → Option Node} {header : Header} {target : Ray}
    {bad : ℕ → List Ray}
    (checks : ∀ i n, graph i = some n → node header target bad i n = true)
    {i u c : ℕ} (terminal : Terminal graph header i u c) (good : Safe bad i u) : ¬ In target c := by
  suffices bad_of : In target c → ∃ r ∈ bad i, In r u by
    intro hit
    obtain ⟨r, mem, hr⟩ := bad_of hit
    exact good r mem hr
  clear good
  induction terminal with
  | primitive hit mem bare =>
    intro targetHit
    have eok := List.all_eq_true.mp (checks _ _ hit) _ mem
    simp only [edge,bare] at eok
    exact pull_sound eok targetHit
  | via hit mem ref dep member index _ ih =>
    intro targetHit
    obtain ⟨r, hr, pulled⟩ := ih targetHit
    have eok := List.all_eq_true.mp (checks _ _ hit) _ mem
    simp only [edge,ref] at eok
    split at eok
    · rename_i empty
      have zero := List.isEmpty_iff.mp (List.all_eq_true.mp empty _ member)
      rw [zero] at hr
      contradiction
    · simp only [dep] at eok
      have atChild := List.all_eq_true.mp eok _ member
      simp only [index,eq_self,true_and,ite_true] at atChild
      exact pull_sound (List.all_eq_true.mp atChild _ hr) pulled

def checkList (header : Header) (target : Ray) (bad : ℕ → List Ray) :
    ℕ → List Node → Bool
  | _, [] => true
  | start, n::ns => node header target bad start n && checkList header target bad (start+1) ns

def Checks {header : Header} {start count : ℕ} (segment : Segment header start count)
    (target : Ray) (bad : ℕ → List Ray) : Prop :=
  ∀ k n, segment.get k = some n → node header target bad (start+k) n = true

private theorem get_checked {header : Header} {start : ℕ} {ns : List Node}
    {target : Ray} {bad : ℕ → List Ray}
    (audit : checkList header target bad start ns = true)
    {k : ℕ} {n : Node} (h : ns[k]? = some n) :
    node header target bad (start+k) n = true := by
  induction ns generalizing start k with
  | nil => simp at h
  | cons a rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp audit
    cases k with
    | zero =>
      have eq : a = n := Option.some.inj h
      simpa only [Nat.add_zero,eq] using head
    | succ k =>
      have later := ih tail (show rest[k]? = some n from h)
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using later

theorem ofList_checks {header : Header} {start : ℕ} {ns : List Node}
    {target : Ray} {bad : ℕ → List Ray}
    {ok : Row314EnvelopeFootprintBatch.check header start ns = true}
    (audit : checkList header target bad start ns = true) :
    Checks (ofList ok) target bad := by
  intro k n h
  exact get_checked audit (show ns[k]? = some n from h)

theorem append_checks {header : Header} {start a b : ℕ} {target : Ray} {bad : ℕ → List Ray}
    {left : Segment header start a} {right : Segment header (start+a) b}
    (lo : Checks left target bad) (hi : Checks right target bad) :
    Checks (append left right) target bad := by
  intro k n hit
  change (if k < a then left.get k else right.get (k-a)) = some n at hit
  split at hit
  · exact lo _ _ hit
  · have eq : start+a+(k-a) = start+k := by omega
    exact eq ▸ hi _ _ hit

#print axioms safe

end CollatzConjecture.Row314GraphModularAvoid
