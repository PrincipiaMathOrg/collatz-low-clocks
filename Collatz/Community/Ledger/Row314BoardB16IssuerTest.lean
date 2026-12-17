import Collatz.Community.Ledger.Row314BoardTernaryGraphClosed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CollatzConjecture.Row314BoardB16IssuerTest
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
  ⟨143,⟨4262383378,4353564672⟩,⟨548146,559872⟩,⟨509,512⟩⟩,
  ⟨837,⟨70127117074,132239526912⟩,⟨2375218,4478976⟩,⟨2529,4096⟩⟩,
  ⟨1050,⟨268721938,1088391168⟩,⟨3317554,13436928⟩,⟨1058,2048⟩⟩,
  ⟨1495,⟨732802834,967458816⟩,⟨20355634,26873856⟩,⟨163,256⟩⟩,
  ⟨3207,⟨20797714,136048896⟩,⟨24649138,161243136⟩,⟨5750,16384⟩⟩,
  ⟨4041,⟨325902856978,892616806656⟩,⟨29435698,80621568⟩,⟨5052,16384⟩⟩,
  ⟨4244,⟨304148242,322486272⟩,⟨8448562,8957952⟩,⟨90,256⟩⟩,
  ⟨4319,⟨163475218,214990848⟩,⟨4540978,5971968⟩,⟨44,128⟩⟩,
  ⟨4575,⟨9181027090,99179645184⟩,⟨829234,8957952⟩,⟨9332,16384⟩⟩,
  ⟨4683,⟨103334899474,705277476864⟩,⟨11812402,80621568⟩,⟨92,256⟩⟩]

def buyers : List Form := [⟨34893586,37748736⟩]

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

private theorem phase143 {u j : ℕ} (hit : 4262383378+4353564672*u = 34893586+37748736*j) :
    u = 509+512*(u/512) := by
  have eqn : (4262383378 : ℤ)+4353564672*(u : ℤ) = 34893586+37748736*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-509 = 512*(409*(j : ℤ)-47170*(u : ℤ)+(-45805)) := by
    linarith only [eqn]
  omega

private theorem phase837 {u j : ℕ} (hit : 70127117074+132239526912*u = 34893586+37748736*j) :
    u = 2529+4096*(u/4096) := by
  have eqn : (70127117074 : ℤ)+132239526912*(u : ℤ) = 34893586+37748736*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-2529 = 4096*(2627*(j : ℤ)-9202778*(u : ℤ)+(-4877840)) := by
    linarith only [eqn]
  omega

private theorem phase1050 {u j : ℕ} (hit : 268721938+1088391168*u = 34893586+37748736*j) :
    u = 1058+2048*(u/2048) := by
  have eqn : (268721938 : ℤ)+1088391168*(u : ℤ) = 34893586+37748736*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-1058 = 2048*(1433*(j : ℤ)-41317*(u : ℤ)+(-8877)) := by
    linarith only [eqn]
  omega

private theorem phase1495 {u j : ℕ} (hit : 732802834+967458816*u = 34893586+37748736*j) :
    u = 163+256*(u/256) := by
  have eqn : (732802834 : ℤ)+967458816*(u : ℤ) = 34893586+37748736*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-163 = 256*(97*(j : ℤ)-2486*(u : ℤ)+(-1794)) := by
    linarith only [eqn]
  omega

private theorem phase3207 {u j : ℕ} (hit : 20797714+136048896*u = 34893586+37748736*j) :
    u = 5750+16384*(u/16384) := by
  have eqn : (20797714 : ℤ)+136048896*(u : ℤ) = 34893586+37748736*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-5750 = 16384*(7577*(j : ℤ)-27308*(u : ℤ)+(2829)) := by
    linarith only [eqn]
  omega

private theorem phase4041 {u j : ℕ} (hit : 325902856978+892616806656*u = 34893586+37748736*j) :
    u = 5052+16384*(u/16384) := by
  have eqn : (325902856978 : ℤ)+892616806656*(u : ℤ) = 34893586+37748736*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-5052 = 16384*(12537*(j : ℤ)-296453288*(u : ℤ)+(-108226317)) := by
    linarith only [eqn]
  omega

private theorem phase4244 {u j : ℕ} (hit : 304148242+322486272*u = 34893586+37748736*j) :
    u = 90+256*(u/256) := by
  have eqn : (304148242 : ℤ)+322486272*(u : ℤ) = 34893586+37748736*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-90 = 256*(35*(j : ℤ)-299*(u : ℤ)+(-250)) := by
    linarith only [eqn]
  omega

private theorem phase4319 {u j : ℕ} (hit : 163475218+214990848*u = 34893586+37748736*j) :
    u = 44+128*(u/128) := by
  have eqn : (163475218 : ℤ)+214990848*(u : ℤ) = 34893586+37748736*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-44 = 128*(105*(j : ℤ)-598*(u : ℤ)+(-358)) := by
    linarith only [eqn]
  omega

private theorem phase4575 {u j : ℕ} (hit : 9181027090+99179645184*u = 34893586+37748736*j) :
    u = 9332+16384*(u/16384) := by
  have eqn : (9181027090 : ℤ)+99179645184*(u : ℤ) = 34893586+37748736*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-9332 = 16384*(14529*(j : ℤ)-38172962*(u : ℤ)+(-3520229)) := by
    linarith only [eqn]
  omega

private theorem phase4683 {u j : ℕ} (hit : 103334899474+705277476864*u = 34893586+37748736*j) :
    u = 92+256*(u/256) := by
  have eqn : (103334899474 : ℤ)+705277476864*(u : ℤ) = 34893586+37748736*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-92 = 256*(201*(j : ℤ)-3755378*(u : ℤ)+(-550040)) := by
    linarith only [eqn]
  omega

private theorem phase {p : Port} (mp : p∈ports) {f : Form} (mf : f∈buyers) {v j : ℕ}
    (hit : value p.gate v = value f j) : v=value p.phase (v/p.phase.slope) := by
  simp only [buyers,List.mem_singleton] at mf
  subst f
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at mp
  rcases mp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact phase143 hit
  · exact phase837 hit
  · exact phase1050 hit
  · exact phase1495 hit
  · exact phase3207 hit
  · exact phase4041 hit
  · exact phase4244 hit
  · exact phase4319 hit
  · exact phase4575 hit
  · exact phase4683 hit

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

private theorem within {i : ℕ} {n : Node} (has : book.get i=some n) : i < 4865 := by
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
end CollatzConjecture.Row314BoardB16IssuerTest
