import Collatz.Community.Ledger.Row314BoardTernaryGraphClosed
import Mathlib.Tactic.Ring

namespace CollatzConjecture.Row314BoardT12IssuerTest
open ThreeHeightSixGateCertificates (Form value)
open Row314CompFiveGraph (Used book)
open Row314CompFiveData (header)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

structure Port where
  index : ℕ
  gate : Form
  source : Form
  phase : Form

def ports : List Port := [
  ⟨837,⟨70127117074,132239526912⟩,⟨2375218,4478976⟩,⟨33,64⟩⟩,
  ⟨1050,⟨268721938,1088391168⟩,⟨3317554,13436928⟩,⟨34,128⟩⟩,
  ⟨4041,⟨325902856978,892616806656⟩,⟨29435698,80621568⟩,⟨60,64⟩⟩,
  ⟨4575,⟨9181027090,99179645184⟩,⟨829234,8957952⟩,⟨52,64⟩⟩]

def buyers : List Form := [⟨23457984274,28991029248⟩]

def comp (f g : Form) : Form := ⟨value f g.constant,f.slope*g.slope⟩
theorem comp_value (f g : Form) (j : ℕ) : value (comp f g) j = value f (value g j) := by
  change f.constant+f.slope*g.constant+f.slope*g.slope*j = f.constant+f.slope*(g.constant+g.slope*j)
  ring

def apart (f g : Form) : Bool :=
  let d := Nat.gcd f.slope g.slope
  decide (f.constant % d ≠ g.constant % d)

theorem miss {f g : Form} (yes : apart f g = true) (u j : ℕ) : value f u ≠ value g j := by
  intro eq
  have h := congrArg (fun x => x%Nat.gcd f.slope g.slope) eq
  change (f.constant+f.slope*u)%_ = (g.constant+g.slope*j)%_ at h
  have a := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left f.slope g.slope)
  have b := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right f.slope g.slope)
  exact (of_decide_eq_true yes) (by simpa [Nat.add_mod,Nat.mul_mod,a,b] using h)

private def primitive (i : ℕ) (g : Form) : Bool :=
  buyers.all (apart g) ||
  ports.any (fun p => decide (i=p.index ∧ g=p.gate))

private def safeRef (n : Node) (p : Port) : Bool :=
  if p.index ∈ n.deps then n.edges.all (fun e =>
    match e.prior with
    | none => true
    | some k =>
      match (n.claims header)[k]? with
      | none => true
      | some d => if d.form = p.source then
          apart ⟨offset d.form e.gate.form,stride d.form e.gate.form⟩ p.phase
        else true)
  else true

def sample (i : ℕ) : Bool :=
  match book.get i with
  | none => true
  | some n => (n.edges.all (fun e => e.prior.isSome || primitive i e.gate.form)) &&
      ports.all (safeRef n)

def Good (a n : ℕ) := ∀ i, a ≤ i → i<a+n → sample i=true

theorem page {a n : ℕ} (ok : (List.range n).all (fun t=>sample (a+t))=true) : Good a n := by
  intro i h l
  have e := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega))
  simpa only [show a+(i-a)=i by omega] using e

theorem join {a n m : ℕ} (x : Good a n) (y : Good (a+n) m) : Good a (n+m) := by
  intro i h l
  by_cases b : i<a+n
  · exact x i h b
  · exact y i (by omega) (by omega)

set_option maxHeartbeats 10000000 in
private theorem phases : ports.all (fun p => decide (0<p.phase.slope) &&
    (List.range p.phase.slope).all (fun t=> decide (t=p.phase.constant) ||
      buyers.all (apart (comp p.gate ⟨t,p.phase.slope⟩)))) = true := by decide +kernel

private theorem phase {p : Port} (mp : p∈ports) {f : Form} (mf : f∈buyers) {v j : ℕ}
    (hit : value p.gate v = value f j) : v=value p.phase (v/p.phase.slope) := by
  obtain ⟨pos,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp phases p mp)
  let r := v%p.phase.slope
  have eqv : v=r+p.phase.slope*(v/p.phase.slope) := (Nat.mod_add_div ..).symm
  have test := List.all_eq_true.mp all r (List.mem_range.mpr (Nat.mod_lt _ (of_decide_eq_true pos)))
  rcases Bool.or_eq_true_iff.mp test with is | cut
  · change v=p.phase.constant+p.phase.slope*(v/p.phase.slope)
    rw [←of_decide_eq_true is]
    exact eqv
  · apply False.elim
    apply miss (List.all_eq_true.mp cut f mf) (v/p.phase.slope) j
    rw [comp_value]
    exact (congrArg (value p.gate) eqv.symm).trans hit

private theorem from_bare {i v j : ℕ} {g f : Form} (t : primitive i g=true) (mf : f∈buyers)
    (hit : value g v=value f j) :
    ∃ p∈ports, i=p.index ∧ ∃ w, v=value p.phase w := by
  rcases Bool.or_eq_true_iff.mp t with cut | accept
  · exact (miss (List.all_eq_true.mp cut f mf) v j hit).elim
  · obtain ⟨p,mp,ok⟩ := List.any_eq_true.mp accept
    obtain ⟨iok,rfl⟩ := of_decide_eq_true ok
    exact ⟨p,mp,iok,_,phase mp mf hit⟩

private theorem source_ok {p : Port} (mp : p∈ports) :
    (header p.index).map Claim.form=some p.source := by
  have x : ports.all (fun p => decide ((header p.index).map Claim.form=some p.source))=true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp x p mp)

private theorem within {i : ℕ} {n : Node} (has : book.get i=some n) : i<4865 := by
  by_contra h
  have eqn : i-4865+4865=i := by omega
  have e := Row314BoardTernaryGraphClosed.after_end (i-4865)
  rw [eqn,has] at e
  contradiction

theorem classify (ok : Good 0 4865) {i v c : ℕ} (path : Used i v c)
    {f : Form} (mf : f∈buyers) {j : ℕ} (eqn : c=value f j) :
    ∃ p∈ports, i=p.index ∧ ∃ w, v=value p.phase w := by
  induction path with
  | primitive found member bare =>
    have bits := ok _ (Nat.zero_le _) (within found)
    rw [sample,found] at bits
    have e := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bits).1 _ member
    rw [bare] at e
    exact from_bare e mf eqn
  | @via i v n e k d h c found member ref dep indexIn lookup prev ih =>
    obtain ⟨p,mp,rfl,w,phaseHit⟩ := ih eqn
    have bits := ok _ (Nat.zero_le _) (within found)
    rw [sample,found] at bits
    have r := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bits).2 p mp
    unfold safeRef at r
    rw [if_pos indexIn] at r
    have edge := List.all_eq_true.mp r e member
    have form := source_ok mp
    rw [lookup] at form
    have same : d.form=p.source := Option.some.inj form
    simp only [ref,dep,if_pos same] at edge
    exact (miss edge v w phaseHit).elim

theorem source {p : Port} (mp : p∈ports) {d : Claim} (lookup : header p.index=some d) :
    d.form=p.source := by
  have e := source_ok mp
  rw [lookup] at e
  exact Option.some.inj e
end CollatzConjecture.Row314BoardT12IssuerTest
