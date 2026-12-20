import Collatz.Community.Ledger.Row314BoardB16IssuerTest
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CollatzConjecture.Row314Exact64IssuerTest
open ThreeHeightSixGateCertificates (Form value)
open Row314CompFiveGraph (Used book)
open Row314CompFiveData (header)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

open Row314BoardB16IssuerTest (Port comp comp_value apart miss)

def ports : List Port := [
  ⟨3207,⟨20797714,136048896⟩,⟨24649138,161243136⟩,⟨11696266519035130576,18446744073709551616⟩⟩,
  ⟨4041,⟨325902856978,892616806656⟩,⟨29435698,80621568⟩,⟨11972106887001789910,18446744073709551616⟩⟩,
  ⟨4575,⟨9181027090,99179645184⟩,⟨829234,8957952⟩,⟨3976537502518343518,18446744073709551616⟩⟩,
  ⟨4788,⟨199836946,4897760256⟩,⟨1096498,26873856⟩,⟨336133914798613249,4611686018427387904⟩⟩]

def buyers : List Form := [⟨15537168736848894437650,42501298345826806923264⟩]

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

def Good (a n : ℕ) := ∀ i, a ≤ i → i < a+n → sample i=true

theorem page {a n : ℕ} (ok : (List.range n).all (fun t=>sample (a+t))=true) : Good a n := by
  intro i h l
  have e := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega))
  simpa only [show a+(i-a)=i by omega] using e

theorem join {a n m : ℕ} (x : Good a n) (y : Good (a+n) m) : Good a (n+m) := by
  intro i h l
  by_cases b : i < a+n
  · exact x i h b
  · exact y i (by omega) (by omega)

private theorem phase3207 {u j : ℕ} (hit : 20797714+136048896*u = 15537168736848894437650+42501298345826806923264*j) :
    u = 11696266519035130576+18446744073709551616*(u/18446744073709551616) := by
  have eqn : (20797714 : ℤ)+136048896*(u : ℤ) = 15537168736848894437650+42501298345826806923264*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-11696266519035130576 = 18446744073709551616*(7848668023300627865*(j : ℤ)+(-25124)*(u : ℤ)+(2869231863113325824)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 18446744073709551616 = 11696266519035130576 := by
    calc
      (u : ℤ) % 18446744073709551616 = ((u : ℤ)-11696266519035130576+11696266519035130576) % 18446744073709551616 := by rw [sub_add_cancel]
      _ = 11696266519035130576 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 18446744073709551616 = 11696266519035130576 := by exact_mod_cast small
  have division := Nat.mod_add_div u 18446744073709551616
  rw [natSmall] at division
  exact division.symm

private theorem phase4041 {u j : ℕ} (hit : 325902856978+892616806656*u = 15537168736848894437650+42501298345826806923264*j) :
    u = 11972106887001789910+18446744073709551616*(u/18446744073709551616) := by
  have eqn : (325902856978 : ℤ)+892616806656*(u : ℤ) = 15537168736848894437650+42501298345826806923264*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-11972106887001789910 = 18446744073709551616*(13195918092659994873*(j : ℤ)+(-277142081)*(u : ℤ)+(4824022183292350019)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 18446744073709551616 = 11972106887001789910 := by
    calc
      (u : ℤ) % 18446744073709551616 = ((u : ℤ)-11972106887001789910+11972106887001789910) % 18446744073709551616 := by rw [sub_add_cancel]
      _ = 11972106887001789910 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 18446744073709551616 = 11972106887001789910 := by exact_mod_cast small
  have division := Nat.mod_add_div u 18446744073709551616
  rw [natSmall] at division
  exact division.symm

private theorem phase4575 {u j : ℕ} (hit : 9181027090+99179645184*u = 15537168736848894437650+42501298345826806923264*j) :
    u = 3976537502518343518+18446744073709551616*(u/18446744073709551616) := by
  have eqn : (9181027090 : ℤ)+99179645184*(u : ℤ) = 15537168736848894437650+42501298345826806923264*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-3976537502518343518 = 18446744073709551616*(8082798391682644161*(j : ℤ)+(-18861755)*(u : ℤ)+(2954822731662759692)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 18446744073709551616 = 3976537502518343518 := by
    calc
      (u : ℤ) % 18446744073709551616 = ((u : ℤ)-3976537502518343518+3976537502518343518) % 18446744073709551616 := by rw [sub_add_cancel]
      _ = 3976537502518343518 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 18446744073709551616 = 3976537502518343518 := by exact_mod_cast small
  have division := Nat.mod_add_div u 18446744073709551616
  rw [natSmall] at division
  exact division.symm

private theorem phase4788 {u j : ℕ} (hit : 199836946+4897760256*u = 15537168736848894437650+42501298345826806923264*j) :
    u = 336133914798613249+4611686018427387904*(u/4611686018427387904) := by
  have eqn : (199836946 : ℤ)+4897760256*(u : ℤ) = 15537168736848894437650+42501298345826806923264*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-336133914798613249 = 4611686018427387904*(4458941128032482577*(j : ℤ)+(-513839)*(u : ℤ)+(1630051866420632816)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 4611686018427387904 = 336133914798613249 := by
    calc
      (u : ℤ) % 4611686018427387904 = ((u : ℤ)-336133914798613249+336133914798613249) % 4611686018427387904 := by rw [sub_add_cancel]
      _ = 336133914798613249 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 4611686018427387904 = 336133914798613249 := by exact_mod_cast small
  have division := Nat.mod_add_div u 4611686018427387904
  rw [natSmall] at division
  exact division.symm

private theorem phase {p : Port} (mp : p∈ports) {f : Form} (mf : f∈buyers) {v j : ℕ}
    (hit : value p.gate v = value f j) : v=value p.phase (v/p.phase.slope) := by
  simp only [buyers,List.mem_singleton] at mf
  subst f
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at mp
  rcases mp with rfl | rfl | rfl | rfl
  · exact phase3207 hit
  · exact phase4041 hit
  · exact phase4575 hit
  · exact phase4788 hit

private theorem from_bare {i v j : ℕ} {g f : Form} (t : primitive i g=true) (mf : f∈buyers)
    (hit : value g v=value f j) :
    ∃ p∈ports, i=p.index ∧ value g v=value p.gate v ∧ ∃ w, v=value p.phase w := by
  rcases Bool.or_eq_true_iff.mp t with cut | accept
  · exact (miss (List.all_eq_true.mp cut f mf) v j hit).elim
  · obtain ⟨p,mp,ok⟩ := List.any_eq_true.mp accept
    obtain ⟨iok,rfl⟩ := of_decide_eq_true ok
    exact ⟨p,mp,iok,rfl,_,phase mp mf hit⟩

private theorem source_ok {p : Port} (mp : p∈ports) :
    (header p.index).map Claim.form=some p.source := by
  have x : ports.all (fun p => decide ((header p.index).map Claim.form=some p.source))=true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp x p mp)

private theorem within {i : ℕ} {n : Node} (has : book.get i=some n) : i < 4865 := by
  by_contra h
  have eqn : i-4865+4865=i := by omega
  have e := Row314BoardTernaryGraphClosed.after_end (i-4865)
  rw [eqn,has] at e
  contradiction

theorem classify (ok : Good 0 4865) {i v c : ℕ} (path : Used i v c)
    {f : Form} (mf : f∈buyers) {j : ℕ} (eqn : c=value f j) :
    ∃ p∈ports, i=p.index ∧ c=value p.gate v ∧ ∃ w, v=value p.phase w := by
  induction path with
  | primitive found member bare =>
    have bits := ok _ (Nat.zero_le _) (within found)
    rw [sample,found] at bits
    have e := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bits).1 _ member
    rw [bare] at e
    exact from_bare e mf eqn
  | @via i v n e k d h c found member ref dep indexIn lookup prev ih =>
    obtain ⟨p,mp,rfl,_,w,phaseHit⟩ := ih eqn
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
end CollatzConjecture.Row314Exact64IssuerTest
