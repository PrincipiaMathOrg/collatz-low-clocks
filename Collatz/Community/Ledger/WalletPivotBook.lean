import Collatz.Community.Ledger.WalletZeroPivot
import Collatz.Community.Ledger.RayPackedTarget
namespace CollatzConjecture.WalletPivotBook
open NativeUpperPathAPI (Form)
open WalletZeroPivot (scan val)
open WalletTernaryBasin (Zero)
open RayPackedForms (buyer forms)
open RayComponentCore (verify link)
set_option maxRecDepth 14000

def mark (pts : List (ℕ×ℕ)) (f : Form) :=pts.contains (f.a,f.s)
def grade (d z : ℤ) (f : Form) : Option Bool :=do
  let l←scan d 80 (val d z f)
  let h←scan d 80 (9*val d z f-d)
  return l != h

theorem read {d z : ℤ} (dp : 0<d) (odd : d%2=1) {f : Form} {flag : Bool} (ok : grade d z f=some flag) :
    (¬(Zero d (val d z f) ↔ Zero d (9*val d z f-d))) ↔ flag=true :=by
  unfold grade at ok
  cases a:scan d 80 (val d z f) with
  | none=>simp [a] at ok
  | some x=>
    cases b:scan d 80 (9*val d z f-d) with
    | none=>simp [a,b] at ok
    | some y=>
      rw [WalletZeroPivot.sound dp odd a,WalletZeroPivot.sound dp odd b]
      cases x <;> cases y <;> cases flag <;> simp_all

def lower : List (ℕ×ℕ) :=[(77740676366934322,60798594969501696),(3821109724810095708466,2988372539940947361792),(6793083955217968542514,5312662293228350865408),(106141936806009803314,83010348331692982272),(13586167911237611300146,10625324586456701730816),(22389314795355653938,17509995351216488448),(6793083955701519973426,5312662293228350865408),(131187391379313202,102597629011034112),(59704839454407436594,46693320936577302528),(9950806567048057138,7782220156096217088)]
def lowerD : ℤ:=31381059609
def lowerZ : ℤ:=-40125677255
def upper : List (ℕ×ℕ) :=[(26535484200700007218,20752587082923245568),(14926209862985355826,11673330234144325632),(4298748440556888034354,3361919107433565782016),(119409678904271754034,93386641873154605056),(51827117579979058,40532396646334464),(27172335821880255282226,21250649172913403461632),(2865832293714143968306,2241279404955710521344),(5094812965254284231218,3984496719921263149056),(155481352050610738,121597189939003392),(5094812962898489696050,3984496719921263149056)]
def upperD : ℤ:=94143178827
def upperZ : ℤ:=-120377031761
def audit (e : RayPacked.Entry) :=
  grade lowerD lowerZ e.form == some (mark lower e.form) &&
  grade upperD upperZ e.form == some (mark upper e.form)
def All :=(RayPacked.batch0++RayPacked.batch1++RayPacked.batch2).all audit=true
theorem disjoint {f : Form} (lo : mark lower f=true) (hi : mark upper f=true) : False :=by
  have m1 : (f.a,f.s)∈lower :=by simpa [mark] using lo
  have m2 : (f.a,f.s)∈upper :=by simpa [mark] using hi
  have no : lower.all (fun a=> !upper.contains a)=true :=by decide +kernel
  have e:=List.all_eq_true.mp no _ m1;simp [m2] at e

private theorem known {f : Form} (all : All) (mem : f∈forms) :
    grade lowerD lowerZ f = some (mark lower f) ∧ grade upperD upperZ f = some (mark upper f) :=by
  obtain ⟨e,h,rfl⟩:=List.mem_map.mp mem
  have a:=List.all_eq_true.mp all e h
  simpa [audit] using a

private theorem pos {f : Form} (mem : f∈forms) : 0<f.a :=by
  have q:=(RayPackedForms.eligible mem 0).2.1
  simp only [Nat.mul_zero,Nat.add_zero] at q;omega
theorem both {H : List Form} (all : All) (sub : ∀ f∈H,f∈forms) (n : ℕ)
    (ok : verify n (link buyer) (H.map link)=true) :
    (∃ f∈H,mark lower f=true) ∧ (∃ f∈H,mark upper f=true) :=by
  constructor
  · have dp : 0<lowerD :=by decide +kernel
    have odd : lowerD%2=1 :=by decide +kernel
    have hit : grade lowerD lowerZ buyer=some true :=by decide +kernel
    obtain ⟨f,hf,used⟩:=WalletZeroPivot.needed odd lowerZ buyer (by decide +kernel) ((read dp odd hit).mpr rfl) (fun f h=>pos (sub f h)) n ok
    exact ⟨f,hf,(read dp odd (known all (sub f hf)).1).mp used⟩
  · have dp : 0<upperD :=by decide +kernel
    have odd : upperD%2=1 :=by decide +kernel
    have hit : grade upperD upperZ buyer=some true :=by decide +kernel
    obtain ⟨f,hf,used⟩:=WalletZeroPivot.needed odd upperZ buyer (by decide +kernel) ((read dp odd hit).mpr rfl) (fun f h=>pos (sub f h)) n ok
    exact ⟨f,hf,(read dp odd (known all (sub f hf)).2).mp used⟩
theorem both_exact {H : List Form} (all : All) (sub : ∀ f∈H,f∈forms) (n : ℕ)
    (ok : WalletPersistentCut.All WalletCutBuyer.step (WalletPersistentCut.Joined (WalletCutBuyer.Edges (H.map link)) id (link buyer).1 (link buyer).2) n id) :
    (∃ f∈H,mark lower f=true) ∧ (∃ f∈H,mark upper f=true) :=by
  constructor
  · have dp : 0<lowerD :=by decide +kernel
    have odd : lowerD%2=1 :=by decide +kernel
    have hit : grade lowerD lowerZ buyer=some true :=by decide +kernel
    obtain ⟨f,hf,used⟩:=WalletZeroPivot.needed_exact odd lowerZ buyer (by decide +kernel) ((read dp odd hit).mpr rfl) (fun f h=>pos (sub f h)) n ok
    exact ⟨f,hf,(read dp odd (known all (sub f hf)).1).mp used⟩
  · have dp : 0<upperD :=by decide +kernel
    have odd : upperD%2=1 :=by decide +kernel
    have hit : grade upperD upperZ buyer=some true :=by decide +kernel
    obtain ⟨f,hf,used⟩:=WalletZeroPivot.needed_exact odd upperZ buyer (by decide +kernel) ((read dp odd hit).mpr rfl) (fun f h=>pos (sub f h)) n ok
    exact ⟨f,hf,(read dp odd (known all (sub f hf)).2).mp used⟩
#print axioms both_exact
#print axioms both
#print axioms disjoint
end CollatzConjecture.WalletPivotBook
