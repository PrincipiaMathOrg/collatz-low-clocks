import Collatz.Community.Ledger.Row314ShieldOriginalLookup
import Collatz.Community.Ledger.Row314BoardB16IssuerTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CollatzConjecture.Row314UnshieldedThree
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314BoardB16IssuerTest (apart miss)
open Row314ShieldTrees (mem select onRay onRay_iff)
open Row314ShieldOriginalLookup (cheapSix incoming used)
open private directTable sixTable from Collatz.Community.Ledger.Row314ShieldNamedInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
def requests : List Form := [⟨5645458,9437184⟩, ⟨7668370,9437184⟩, ⟨8004754,9437184⟩]
def sources : List Form := [⟨81053859250,371504185344⟩, ⟨72240031666,82556485632⟩, ⟨2527078834,18345885696⟩, ⟨86500819378,247669456896⟩, ⟨126947686834,371504185344⟩, ⟨81471201202,82556485632⟩, ⟨4578449842,18345885696⟩, ⟨169581345202,247669456896⟩, ⟨359681998258,371504185344⟩, ⟨51600910258,82556485632⟩, ⟨16286493106,18345885696⟩, ⟨148418183602,247669456896⟩]
def pairs : List (Form × Form) := [(⟨150115762,90699264⟩,⟨492454744210,297538935552⟩), (⟨13184434,10077696⟩,⟨21625767442,16529940864⟩), (⟨2056114,1119744⟩,⟨15176431954,8264970432⟩), (⟨34187698,30233088⟩,⟨6230707858,5509980288⟩)]

def entire {α : Type} (f : α → Bool) (t : Row314ShieldTrees.Tree α) : Bool :=
  !(Row314ShieldTrees.any (fun x => !(f x)) t)

theorem entire_at {α : Type} {A : α → Bool} {t : Row314ShieldTrees.Tree α} {x : α}
    (h : entire A t=true) (m : mem x t) : A x=true := by
  cases z : A x with
  | true => rfl
  | false =>
    have bad := (select (fun y => !(A y)) t).mpr ⟨x,m,by simp [z]⟩
    simp only [entire,bad] at h
    contradiction

def cheapMiss (f : Form) : Bool :=
  (entire (fun g => apart g f) sixTable) &&
  ((entire (fun rs => rs.all (fun r => apart r.gate.form f)) Row314ShieldUsedBooks.charts) &&
   (entire (fun q => q.2.all (fun g => apart g.form f)) Row314ShieldCarryBooks.charts))

theorem cheap_miss (f : Form) (p : cheapMiss f=true) (j : ℕ) : cheapSix (value f j)≠true := by
  have ⟨sixP,tw⟩ := Bool.and_eq_true_iff.mp p
  obtain ⟨usedP,carryP⟩ := Bool.and_eq_true_iff.mp tw
  intro hit
  obtain h|h := Bool.or_eq_true_iff.mp hit
  · obtain hu|hc := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    · obtain ⟨rs,irs,rest⟩ := (select _ _).mp hu
      obtain ⟨r,hr,app⟩ := List.any_eq_true.mp rest
      obtain ⟨t,eq⟩ := (onRay_iff _ _).mp app
      exact miss (List.all_eq_true.mp (entire_at (A:=fun rs : List Row314FootOne.Ticket => rs.all (fun r => apart r.gate.form f)) (t:=Row314ShieldUsedBooks.charts) (x:=rs) usedP irs) r hr) t j eq.symm
    · obtain ⟨_,_,f0,gs,book,g,mg,t,_,eq⟩ := (Row314ShieldOriginalLookup.incoming_iff _ _).mp hc
      exact miss (List.all_eq_true.mp (entire_at (A:=fun q : Form × List Gate => q.2.all (fun g => apart g.form f)) (t:=Row314ShieldCarryBooks.charts) (x:=(f0,gs)) carryP (Row314ShieldCarryBooks.listed book)) g mg) t j eq.symm
  · obtain ⟨g,hg,app⟩ := (select _ _).mp (Bool.and_eq_true_iff.mp h).2
    obtain ⟨t,eq⟩ := (onRay_iff _ _).mp app
    exact miss (f:=g) (g:=f) (entire_at (A:=fun a : Form => apart a f) (t:=sixTable) (x:=g) sixP hg) t j eq.symm

def jointTest : Bool :=
  entire (fun v => v.2.all (fun (g : Gate) =>
    requests.all (fun f => apart g.form f || decide ((v.1,g.form)∈pairs)))) Row314ShieldCarryBooks.charts

theorem joint_mem (cert : jointTest=true) {s f : Form} {gs : List Gate}
    (book : Row314CarrySix.Book s gs) {g : Gate} (mg : g∈gs) (req : f∈requests)
    (t j : ℕ) (eqn : value g.form t=value f j) : (s,g.form)∈pairs := by
  have pay := List.all_eq_true.mp (List.all_eq_true.mp
    (entire_at (A:=fun v : Form × List Gate => v.2.all (fun g => requests.all (fun f => apart g.form f || decide ((v.1,g.form)∈pairs)))) (t:=Row314ShieldCarryBooks.charts) (x:=(s,gs)) cert (Row314ShieldCarryBooks.listed book)) g mg) f req
  obtain drop|matched := Bool.or_eq_true_iff.mp pay
  · exact (miss drop t j eqn).elim
  · exact of_decide_eq_true matched

theorem direct_miss {f : Form} (req : f∈requests) (j : ℕ) :
    Row314ShieldNamedInputs.direct (value f j)≠true := by
  have tab : entire (fun g => requests.all (fun f => apart g f)) directTable=true :=
    by decide +kernel
  intro h
  obtain ⟨g,m,app⟩ := (select _ _).mp h
  obtain ⟨t,eq⟩ := (onRay_iff _ _).mp app
  exact miss (List.all_eq_true.mp (entire_at (A:=fun a : Form => requests.all (fun f => apart a f)) (t:=directTable) (x:=g) tab m) f req) t j eq.symm

theorem no_transition {f : Form} (req : f∈requests) (j b : ℕ) :
    ¬Row314ConditionalInterior.Transition b (value f j) := by
  intro h
  have x := (Row314InteriorNoTwo.classify h).2.2
  simp only [requests,List.mem_cons,List.not_mem_nil,or_false] at req
  rcases req with rfl|rfl|rfl <;> simp only [value] at x <;> omega

#print axioms cheap_miss
#print axioms joint_mem
#print axioms no_transition
end CollatzConjecture.Row314UnshieldedThree
