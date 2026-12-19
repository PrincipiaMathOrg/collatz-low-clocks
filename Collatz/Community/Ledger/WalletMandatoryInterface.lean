import Collatz.Community.Ledger.WalletMandatoryCore
import Collatz.Community.Ledger.WalletAffineGraphDemand
import Collatz.Community.Ledger.WalletGraphPhysicalClocks
import Collatz.Community.Ledger.RayPackedTarget
namespace CollatzConjecture.WalletMandatoryInterface
open WalletMandatoryCore (z allowed audit)
open NativeUpperPathAPI (Form value)
open WalletAffineClockGrade (Sync)
open RayPackedForms (forms buyer)
open AffineMergeChecker (Cert checkRoot)
open RayComponentCore (verify link)
local notation "T" => shortcutStep

def asAff (f : Form) : AffineMergeChecker.Aff :=⟨f.a,f.s⟩

def All :=(RayPacked.batch0++RayPacked.batch1++RayPacked.batch2).all audit=true
private theorem frozen (j : ℕ) : T^[j] 1≠T^[j] 2 :=by
  induction j with
  | zero=>decide
  | succ j ih=>
    simp only [Function.iterate_succ_apply,show T 1=2 by decide,show T 2=1 by decide]
    exact Ne.symm ih

theorem opposite : ¬Sync (value buyer z) (9*value buyer z-1) :=by
  rintro ⟨j,e⟩
  have x : T^[285] (value buyer z)=2 :=by decide +kernel
  have y : T^[285] (9*value buyer z-1)=1 :=by decide +kernel
  have h:=congrArg (T^[285]) e
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm,
    Function.iterate_add_apply,Function.iterate_add_apply,x,y] at h
  exact frozen j h.symm

private theorem classified (all : All) {f : Form} (inside : f∈forms) (no : allowed f=false) :
    Sync (value f z) (9*value f z-1) :=by
  obtain ⟨e,mem,rfl⟩:=List.mem_map.mp inside
  have h:=List.all_eq_true.mp all e mem
  change (allowed e.form == !(WalletPhaseJump.hit (value e.form z)))=true at h
  rw [no] at h
  exact WalletPhaseJump.hit_sound (by cases k:WalletPhaseJump.hit (value e.form z) <;> simp_all)

private theorem positive {f : Form} (inside : f∈forms) : 0<f.a :=by
  have one:=((RayPackedForms.eligible inside) 0).2.1
  simp only [Nat.mul_zero,Nat.add_zero] at one
  omega

theorem tree (all : All) {fs : List Form} (subset : ∀ f∈fs,f∈forms) (cert : Cert)
    (ok : checkRoot (fs.map asAff) (asAff buyer) cert=true) : ∃ f∈fs,allowed f=true :=by
  by_contra! no
  apply opposite
  apply WalletAffineGraphDemand.necessity (by decide +kernel) (by decide +kernel) cert ok z
  intro g hg
  obtain ⟨f,mem,rfl⟩:=List.mem_map.mp hg
  exact classified all (subset _ mem) (by simpa using no _ mem)

theorem component (all : All) {fs : List Form} (subset : ∀ f∈fs,f∈forms) (depth : ℕ)
    (ok : verify depth (link buyer) (fs.map link)=true) : ∃ f∈fs,allowed f=true :=by
  obtain ⟨f,mem,wall⟩:=WalletGraphPhysicalClocks.persistent_donor (z:=z) (by decide +kernel)
    (fun g hg=>positive (subset g hg)) ok (fun j h=>opposite ⟨j,h⟩)
  refine ⟨f,mem,?_⟩
  cases eq: allowed f with
  | true=>rfl
  | false=>
    obtain ⟨n,seen⟩:=classified all (subset f mem) eq
    exact (wall n seen).elim

#print axioms opposite
#print axioms tree
#print axioms component
end CollatzConjecture.WalletMandatoryInterface
