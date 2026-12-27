import Collatz.Community.Ledger.Row314BoardB16IssuerTest
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CollatzConjecture.Row314BoardB18IssuerTest
open ThreeHeightSixGateCertificates (Form value)
open Row314CompFiveGraph (Used book)
open Row314CompFiveData (header)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

open Row314BoardB16IssuerTest (Port comp comp_value apart miss)

def ports : List Port := [
  ⟨143,⟨4262383378,4353564672⟩,⟨548146,559872⟩,⟨253,2048⟩⟩,
  ⟨837,⟨70127117074,132239526912⟩,⟨2375218,4478976⟩,⟨8673,16384⟩⟩,
  ⟨1050,⟨268721938,1088391168⟩,⟨3317554,13436928⟩,⟨34,8192⟩⟩,
  ⟨1495,⟨732802834,967458816⟩,⟨20355634,26873856⟩,⟨803,1024⟩⟩,
  ⟨2143,⟨189174935314,391378894848⟩,⟨541234,1119744⟩,⟨0,1⟩⟩,
  ⟨2526,⟨305365544722,743008370688⟩,⟨3681586,8957952⟩,⟨2,4⟩⟩,
  ⟨3207,⟨20797714,136048896⟩,⟨24649138,161243136⟩,⟨63094,65536⟩⟩,
  ⟨4041,⟨325902856978,892616806656⟩,⟨29435698,80621568⟩,⟨29628,65536⟩⟩,
  ⟨4244,⟨304148242,322486272⟩,⟨8448562,8957952⟩,⟨986,1024⟩⟩,
  ⟨4319,⟨163475218,214990848⟩,⟨4540978,5971968⟩,⟨108,512⟩⟩,
  ⟨4575,⟨9181027090,99179645184⟩,⟨829234,8957952⟩,⟨33908,65536⟩⟩,
  ⟨4683,⟨103334899474,705277476864⟩,⟨11812402,80621568⟩,⟨732,1024⟩⟩]

def buyers : List Form := [⟨129265426,150994944⟩]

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

private theorem phase143 {u j : ℕ} (hit : 4262383378+4353564672*u = 129265426+150994944*j) :
    u = 253+2048*(u/2048) := by
  have eqn : (4262383378 : ℤ)+4353564672*(u : ℤ) = 129265426+150994944*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-253 = 2048*(1433*(j : ℤ)-41317*(u : ℤ)+(-39225)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 2048 = 253 := by
    calc
      (u : ℤ) % 2048 = ((u : ℤ)-253+253) % 2048 := by rw [sub_add_cancel]
      _ = 253 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 2048 = 253 := by exact_mod_cast small
  have division := Nat.mod_add_div u 2048
  rw [natSmall] at division
  exact division.symm

private theorem phase837 {u j : ℕ} (hit : 70127117074+132239526912*u = 129265426+150994944*j) :
    u = 8673+16384*(u/16384) := by
  have eqn : (70127117074 : ℤ)+132239526912*(u : ℤ) = 129265426+150994944*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-8673 = 16384*(10819*(j : ℤ)-9475148*(u : ℤ)+(-5015445)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 16384 = 8673 := by
    calc
      (u : ℤ) % 16384 = ((u : ℤ)-8673+8673) % 16384 := by rw [sub_add_cancel]
      _ = 8673 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 16384 = 8673 := by exact_mod_cast small
  have division := Nat.mod_add_div u 16384
  rw [natSmall] at division
  exact division.symm

private theorem phase1050 {u j : ℕ} (hit : 268721938+1088391168*u = 129265426+150994944*j) :
    u = 34+8192*(u/8192) := by
  have eqn : (268721938 : ℤ)+1088391168*(u : ℤ) = 129265426+150994944*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-34 = 8192*(7577*(j : ℤ)-54616*(u : ℤ)+(-6998)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 8192 = 34 := by
    calc
      (u : ℤ) % 8192 = ((u : ℤ)-34+34) % 8192 := by rw [sub_add_cancel]
      _ = 34 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 8192 = 34 := by exact_mod_cast small
  have division := Nat.mod_add_div u 8192
  rw [natSmall] at division
  exact division.symm

private theorem phase1495 {u j : ℕ} (hit : 732802834+967458816*u = 129265426+150994944*j) :
    u = 803+1024*(u/1024) := by
  have eqn : (732802834 : ℤ)+967458816*(u : ℤ) = 129265426+150994944*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-803 = 1024*(609*(j : ℤ)-3902*(u : ℤ)+(-2435)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 1024 = 803 := by
    calc
      (u : ℤ) % 1024 = ((u : ℤ)-803+803) % 1024 := by rw [sub_add_cancel]
      _ = 803 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 1024 = 803 := by exact_mod_cast small
  have division := Nat.mod_add_div u 1024
  rw [natSmall] at division
  exact division.symm

private theorem phase2143 {u j : ℕ} (_hit : 189174935314+391378894848*u = 129265426+150994944*j) :
    u = 0+1*(u/1) := by simp

private theorem phase2526 {u j : ℕ} (hit : 305365544722+743008370688*u = 129265426+150994944*j) :
    u = 2+4*(u/4) := by
  have eqn : (305365544722 : ℤ)+743008370688*(u : ℤ) = 129265426+150994944*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-2 = 4*(3*(j : ℤ)-14762*(u : ℤ)+(-6065)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 4 = 2 := by
    calc
      (u : ℤ) % 4 = ((u : ℤ)-2+2) % 4 := by rw [sub_add_cancel]
      _ = 2 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 4 = 2 := by exact_mod_cast small
  have division := Nat.mod_add_div u 4
  rw [natSmall] at division
  exact division.symm

private theorem phase3207 {u j : ℕ} (hit : 20797714+136048896*u = 129265426+150994944*j) :
    u = 63094+65536*(u/65536) := by
  have eqn : (20797714 : ℤ)+136048896*(u : ℤ) = 129265426+150994944*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-63094 = 65536*(7577*(j : ℤ)-6827*(u : ℤ)+(5442)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 65536 = 63094 := by
    calc
      (u : ℤ) % 65536 = ((u : ℤ)-63094+63094) % 65536 := by rw [sub_add_cancel]
      _ = 63094 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 65536 = 63094 := by exact_mod_cast small
  have division := Nat.mod_add_div u 65536
  rw [natSmall] at division
  exact division.symm

private theorem phase4041 {u j : ℕ} (hit : 325902856978+892616806656*u = 129265426+150994944*j) :
    u = 29628+65536*(u/65536) := by
  have eqn : (325902856978 : ℤ)+892616806656*(u : ℤ) = 129265426+150994944*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-29628 = 65536*(12537*(j : ℤ)-74113322*(u : ℤ)+(-27048744)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 65536 = 29628 := by
    calc
      (u : ℤ) % 65536 = ((u : ℤ)-29628+29628) % 65536 := by rw [sub_add_cancel]
      _ = 29628 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 65536 = 29628 := by exact_mod_cast small
  have division := Nat.mod_add_div u 65536
  rw [natSmall] at division
  exact division.symm

private theorem phase4244 {u j : ℕ} (hit : 304148242+322486272*u = 129265426+150994944*j) :
    u = 986+1024*(u/1024) := by
  have eqn : (304148242 : ℤ)+322486272*(u : ℤ) = 129265426+150994944*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-986 = 1024*(803*(j : ℤ)-1715*(u : ℤ)+(-931)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 1024 = 986 := by
    calc
      (u : ℤ) % 1024 = ((u : ℤ)-986+986) % 1024 := by rw [sub_add_cancel]
      _ = 986 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 1024 = 986 := by exact_mod_cast small
  have division := Nat.mod_add_div u 1024
  rw [natSmall] at division
  exact division.symm

private theorem phase4319 {u j : ℕ} (hit : 163475218+214990848*u = 129265426+150994944*j) :
    u = 108+512*(u/512) := by
  have eqn : (163475218 : ℤ)+214990848*(u : ℤ) = 129265426+150994944*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-108 = 512*(361*(j : ℤ)-514*(u : ℤ)+(-82)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 512 = 108 := by
    calc
      (u : ℤ) % 512 = ((u : ℤ)-108+108) % 512 := by rw [sub_add_cancel]
      _ = 108 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 512 = 108 := by exact_mod_cast small
  have division := Nat.mod_add_div u 512
  rw [natSmall] at division
  exact division.symm

private theorem phase4575 {u j : ℕ} (hit : 9181027090+99179645184*u = 129265426+150994944*j) :
    u = 33908+65536*(u/65536) := by
  have eqn : (9181027090 : ℤ)+99179645184*(u : ℤ) = 129265426+150994944*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-33908 = 65536*(47297*(j : ℤ)-31066601*(u : ℤ)+(-2835335)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 65536 = 33908 := by
    calc
      (u : ℤ) % 65536 = ((u : ℤ)-33908+33908) % 65536 := by rw [sub_add_cancel]
      _ = 33908 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 65536 = 33908 := by exact_mod_cast small
  have division := Nat.mod_add_div u 65536
  rw [natSmall] at division
  exact division.symm

private theorem phase4683 {u j : ℕ} (hit : 103334899474+705277476864*u = 129265426+150994944*j) :
    u = 732+1024*(u/1024) := by
  have eqn : (103334899474 : ℤ)+705277476864*(u : ℤ) = 129265426+150994944*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-732 = 1024*(713*(j : ℤ)-3330329*(u : ℤ)+(-487339)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 1024 = 732 := by
    calc
      (u : ℤ) % 1024 = ((u : ℤ)-732+732) % 1024 := by rw [sub_add_cancel]
      _ = 732 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 1024 = 732 := by exact_mod_cast small
  have division := Nat.mod_add_div u 1024
  rw [natSmall] at division
  exact division.symm

private theorem phase {p : Port} (mp : p∈ports) {f : Form} (mf : f∈buyers) {v j : ℕ}
    (hit : value p.gate v = value f j) : v=value p.phase (v/p.phase.slope) := by
  simp only [buyers,List.mem_singleton] at mf
  subst f
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at mp
  rcases mp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact phase143 hit
  · exact phase837 hit
  · exact phase1050 hit
  · exact phase1495 hit
  · exact phase2143 hit
  · exact phase2526 hit
  · exact phase3207 hit
  · exact phase4041 hit
  · exact phase4244 hit
  · exact phase4319 hit
  · exact phase4575 hit
  · exact phase4683 hit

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
end CollatzConjecture.Row314BoardB18IssuerTest
