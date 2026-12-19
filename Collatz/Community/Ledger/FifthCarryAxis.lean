import Collatz.Community.Ledger.FifthRowBook
import Collatz.Community.Ledger.RebookedCrossedCuts
import Collatz.Community.Ledger.OriginalGate54Contacts
namespace CollatzConjecture.FifthCarryAxis
open Function
open TriplingAffineRoute (Form value)
open FifthRowBook (select)
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
def b (t : ℕ) := 2468080437824737657782053074+17846465180606059534306246656*t
def d (t : ℕ) := 217411281963312367150738+1572081206902992767287296*t
def q (t : ℕ) := 18388632221704256965+132966527198300209152*t
def h (t : ℕ) := 8569723742447005756187684+61966892988215484494118912*t
def ib (t : ℕ) := 163270152081371089699+1180591620717411303424*t
def pb (t : ℕ) := 182820773172202789465337266+1321960383748597002541203456*t
def kb (t : ℕ) := 45919730272885618977+332041393326771929088*t

theorem edge_b (t : ℕ) : b t=19172818+15116544*ib t ∧
    pb t=1420210+1119744*ib t ∧ pb t=4779442+3981312*kb t ∧
    pb t%4608=946 ∧ b t%576=82 := by unfold b ib pb kb;omega
def id (t : ℕ) := 327647692966508075+2369190669160808448*t
def pd (t : ℕ) := 122293846104363206522290+884295678882933431599104*t
def kd (t : ℕ) := 3163750544819+22876792454961*t

theorem edge_d (t : ℕ) : d t=968338+663552*id t ∧
    pd t=544690+373248*id t ∧ pd t=65121367474+38654705664*kd t ∧
    pd t%4608=946 ∧ d t%576=82 := by unfold d id pd kd;omega

theorem lower (t : ℕ) : shortcutStep^[42] (b t)=9*d t-1 := by
  have eq : b t=2468080437824737657782053074+2^42*(4057816381784064*t) := by unfold b;omega
  rw [eq,shortcutIterate_add_pow,
    show shortcutStep^[42] 2468080437824737657782053074=1956701537669811304356641 by decide +kernel,
    show shortcutSlope 42 2468080437824737657782053074=3486784401 by decide +kernel]
  unfold d;omega

theorem upper (t : ℕ) : shortcutStep^[42] (9*b t-1)=d t := by
  have eq : 9*b t-1=22212723940422638920038477665+2^42*(36520347436056576*t) := by unfold b;omega
  rw [eq,shortcutIterate_add_pow,
    show shortcutStep^[42] 22212723940422638920038477665=217411281963312367150738 by decide +kernel,
    show shortcutSlope 42 22212723940422638920038477665=43046721 by decide +kernel]
  unfold d;omega

theorem purchase {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (helper : P (d t) ↔ P (9*d t-1)) : P (b t) ↔ P (9*b t-1) := by
  have a:=OriginalGate54Contacts.labels inv 42 (b t)
  have c:=OriginalGate54Contacts.labels inv 42 (9*b t-1)
  rw [lower] at a;rw [upper] at c
  exact a.trans (helper.symm.trans c.symm)

theorem source (t : ℕ) : b t=82+288*h t ∧ h t%2=0 ∧ h t%32768≠20871 ∧
    b t%576=82 ∧ d t%576=82 ∧ 0<d t ∧ d t%9=1 ∧ 11352*d t<b t ∧ b t<11353*d t := by
  unfold b h d;omega

private theorem cut : RebookedCrossedCuts.oldOne.all (fun p=>decide (RebookedCrossedCuts.separated
  8569723742447005756187684 61966892988215484494118912 p.1 p.2))=true := by decide +kernel

theorem old_clear {a m : ℕ} (t : ℕ) (mem : (a,m)∈RebookedCrossedCuts.oldOne) : h t%m≠a%m :=
  RebookedCrossedCuts.excludes (of_decide_eq_true (List.all_eq_true.mp cut (a,m) mem)) t

theorem selected (t : ℕ) : select (q t)=FifthRowSheetA.row7 := by
  have c : q t%486=25 := by unfold q;omega
  unfold select;rw [c];rfl

def gate : Form := (951101650,2415919104)

theorem endpoint (t : ℕ) : gate∈(select (q t)).endpoints ∧
    value gate (q t/(select (q t)).old.step)=b t ∧ (select (q t)).endpoints.length=24 := by
  rw [selected]
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  change 951101650+2415919104*(q t/18)=b t
  unfold b q;omega

#print axioms lower
#print axioms upper
#print axioms edge_b
#print axioms edge_d
#print axioms old_clear
#print axioms endpoint
end CollatzConjecture.FifthCarryAxis
