import Collatz.Community.Ledger.Row314GraphModularAvoid

namespace CollatzConjecture.Row314ReceiverModularTree
open Row314GraphModularAvoid (Ray In Safe pull pull_sound disjoint disjoint_sound)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314AffineTerminals (Terminal)

inductive Tree where
  | tip (r : Ray)
  | fork (r : Ray) (left right : Tree)

def Reads : Tree → ℕ → Prop
  | .tip r, x => In r x
  | .fork r lo hi, x => In r x ∧ (Reads lo x ∨ Reads hi x)

def inside (r : Ray) (a d : ℕ) : Bool := decide (In r a ∧ r.2 ∣ d)

theorem inside_sound {r : Ray} {a d : ℕ} (h : inside r a d = true) (t : ℕ) :
    In r (a+d*t) := by
  obtain ⟨start,multiple⟩ := of_decide_eq_true h
  have zero : Nat.ModEq r.2 (d*t) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left multiple t)
  have translated : Nat.ModEq r.2 (a+d*t) a := by simpa only [Nat.add_zero] using zero.add_left a
  exact translated.trans start

def fits (a d : ℕ) : Tree → Bool
  | .tip r => inside r a d
  | .fork r lo hi => inside r a d && (fits a d lo || fits a d hi)

theorem fits_sound {a d : ℕ} (tree : Tree) (ok : fits a d tree = true) (t : ℕ) :
    Reads tree (a+d*t) := by
  induction tree with
  | tip r => exact inside_sound ok t
  | fork r lo hi ihl ihr =>
    obtain ⟨root,kids⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨inside_sound root t,(Bool.or_eq_true_iff.mp kids).imp ihl ihr⟩

def approve (a d : ℕ) (cover : List Ray) : Tree → Bool
  | .tip r => pull a d r cover
  | .fork r lo hi => disjoint a d r || (approve a d cover lo && approve a d cover hi)

theorem approved {a d t : ℕ} {cover : List Ray} (tree : Tree)
    (ok : approve a d cover tree = true) (read : Reads tree (a+d*t)) :
    ∃ r ∈ cover, In r t := by
  induction tree with
  | tip r => exact pull_sound ok read
  | fork r lo hi ihl ihr =>
    rcases Bool.or_eq_true_iff.mp ok with apart | kids
    · exact (disjoint_sound apart t read.1).elim
    · obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp kids
      exact read.2.elim (ihl l) (ihr h)

def node (header : Header) (tree : Tree) (bad : ℕ → List Ray) (i : ℕ) (n : Node) : Bool :=
  n.edges.all fun e =>
    match e.prior with
    | none => approve e.gate.form.constant e.gate.form.slope (bad i) tree
    | some _ => Row314GraphModularAvoid.edge header (0,1) bad i n e

theorem excluded {graph : ℕ → Option Node} {header : Header} {tree : Tree}
    {bad : ℕ → List Ray} (checks : ∀ i n, graph i=some n → node header tree bad i n=true)
    {i u c : ℕ} (path : Terminal graph header i u c) (safe : Safe bad i u) : ¬ Reads tree c := by
  suffices bad_of : Reads tree c → ∃ r∈bad i, In r u by
    intro read
    obtain ⟨r,mem,yes⟩ := bad_of read
    exact safe r mem yes
  clear safe
  induction path with
  | primitive found member bare =>
    intro read
    have ok := List.all_eq_true.mp (checks _ _ found) _ member
    simp only [bare] at ok
    exact approved tree ok read
  | via found member ref dep idx lookup _ ih =>
    intro read
    obtain ⟨r,mem,hit⟩ := ih read
    have ok := List.all_eq_true.mp (checks _ _ found) _ member
    simp only [ref,Row314GraphModularAvoid.edge] at ok
    split at ok
    · rename_i empty
      have no := List.isEmpty_iff.mp (List.all_eq_true.mp empty _ idx)
      rw [no] at mem
      contradiction
    · simp only [dep] at ok
      have child := List.all_eq_true.mp ok _ idx
      simp only [lookup,eq_self,true_and,ite_true] at child
      exact pull_sound (List.all_eq_true.mp child _ mem) hit

#print axioms excluded
#print axioms fits_sound
end CollatzConjecture.Row314ReceiverModularTree
