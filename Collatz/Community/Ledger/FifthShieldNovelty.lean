import Collatz.Community.Ledger.FifthShieldContacts
import Collatz.Community.Ledger.RebookedCrossedCuts
namespace CollatzConjecture.FifthShieldNovelty
open FifthShieldContacts (b d h)
open RebookedCrossedCuts (separated excludes)
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

theorem ratio (t : ℕ) : 598*d t<b t ∧ b t<599*d t := by unfold b d;omega

private theorem a : ∀ i : Fin 36,
    separated 577049537164434757714 1514571848868138319872
      (Original54Crossed.cell i).b (Original54Crossed.cell i).bs := by decide +kernel
private theorem c : ∀ i : Fin 37,
    separated 577049537164434757714 1514571848868138319872
      (Original54HeightOneBook.cell i).b (Original54HeightOneBook.cell i).bs := by decide +kernel

private theorem never {base step A S : ℕ} (sep : separated base step A S) (t v : ℕ) :
    base+step*t≠A+S*v := by
  intro eq
  apply excludes sep t
  rw [eq]
  simp

theorem crossed (t : ℕ) (i : Fin 36) (v : ℕ) : b t≠Original54Crossed.B i v :=
  never (a i) t v

theorem direct (t : ℕ) (i : Fin 37) (v : ℕ) : b t≠Original54HeightOneBook.B i v :=
  never (c i) t v

private theorem clear : RebookedCrossedCuts.oldOne.all
    (fun p=>decide (separated 2003644226265398464 5258930030792146944 p.1 p.2))=true := by decide +kernel

theorem old_clear {A S : ℕ} (mem : (A,S)∈RebookedCrossedCuts.oldOne) (t : ℕ) : h t%S≠A%S :=
  excludes (of_decide_eq_true (List.all_eq_true.mp clear (A,S) mem)) t

#print axioms ratio
#print axioms crossed
#print axioms direct
#print axioms old_clear
end CollatzConjecture.FifthShieldNovelty
