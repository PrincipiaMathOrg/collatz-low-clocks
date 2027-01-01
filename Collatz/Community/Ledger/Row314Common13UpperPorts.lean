import Collatz.Community.Ledger.Row314Common13PricedTable
import Collatz.Community.Ledger.Row314BoardCrestTriple
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314Common13UpperPorts
open Row314SmallerTransfers (Meets)
open Row314Common13PricedTable (Contacts)

inductive Move where | direct | contract | expand deriving DecidableEq

/-- Only two choices are needed on each of the three signed odd portfolios. -/
noncomputable def sign (u : ℕ) : Fin 2 := by
  classical
  exact if Meets u ((u+1)/3-1) then 0 else 1

def permits : Move → Fin 2 → Prop
  | .direct, _ => True
  | .contract, s => s=0
  | .expand, s => s=1

def agreement : Move → ℕ → ℕ → Prop
  | .direct, u, w => u=w
  | .contract, u, w => u=3*w+2
  | .expand, u, w => w=3*u+2

private theorem symm {x y : ℕ} (m : Meets x y) : Meets y x := by
  obtain ⟨a,b,h⟩ := m
  exact ⟨b,a,h.symm⟩

theorem crest {u w : ℕ} (mode : Move) (unit : u%3=2)
    (allowed : permits mode (sign u)) (eqn : agreement mode u w) : Meets u w := by
  classical
  let c := (u+1)/3-1
  have hc : u=3*c+2 := by dsimp [c]; omega
  have choices : Meets u c ∨ Meets u (3*u+2) := by
    rcases Row314BoardCrestTriple.meets c with first | second
    · exact Or.inl (by rw [hc]; exact symm first)
    · have endEq : 3*u+2=9*c+8 := by omega
      exact Or.inr (by rw [endEq,hc];exact second)
  cases mode with
  | direct =>
    change u=w at eqn
    exact ⟨0,0,eqn⟩
  | contract =>
    change sign u=0 at allowed
    change u=3*w+2 at eqn
    have ew : w=c := by omega
    rw [ew]
    by_contra h
    have no : ¬ Meets u ((u+1)/3-1) := h
    simp [sign,no] at allowed
  | expand =>
    change sign u=1 at allowed
    change w=3*u+2 at eqn
    rw [eqn]
    rcases choices with low | up
    · have yes : Meets u ((u+1)/3-1) := low
      simp [sign,yes] at allowed
    · exact up

private theorem pull {x y i j : ℕ}
    (m : Meets ((shortcutStep^[i]) x) ((shortcutStep^[j]) y)) : Meets x y := by
  obtain ⟨a,b,h⟩ := m
  exact ⟨a+i,b+j,by simpa only [Function.iterate_add_apply] using h⟩

theorem at_clocks {s d hs hd : ℕ} (crossed : Bool) (mode : Move)
    (unit : (shortcutStep^[hs] (9*s-1))%3=2)
    (fits : permits mode (sign (shortcutStep^[hs] (9*s-1))))
    (lower : shortcutStep^[hs] s = shortcutStep^[hd] (if crossed then 9*d-1 else d))
    (upper : agreement mode (shortcutStep^[hs] (9*s-1))
      (shortcutStep^[hd] (if crossed then d else 9*d-1))) : Contacts crossed s d := by
  have m := pull (crest mode unit fits upper)
  cases crossed
  · exact ⟨⟨hs,hd,lower⟩,m⟩
  · exact ⟨⟨hs,hd,lower⟩,m⟩

/-- Direct receipts can be used at their original earlier clock without any
divisibility condition or crest reading. -/
theorem direct {s d hs hd : ℕ} (crossed : Bool)
    (low : shortcutStep^[hs] s = shortcutStep^[hd] (if crossed then 9*d-1 else d))
    (up : shortcutStep^[hs] (9*s-1) = shortcutStep^[hd] (if crossed then d else 9*d-1)) :
    Contacts crossed s d := by
  cases crossed
  · exact ⟨⟨hs,hd,low⟩,⟨hs,hd,up⟩⟩
  · exact ⟨⟨hs,hd,low⟩,⟨hs,hd,up⟩⟩

theorem source30 (t : ℕ) : shortcutStep^[42] (9*(234695813803886386+259700248434180096*t)-1) =
    45214412630227379+50031545098999707*t := by
  rw [show 9*(234695813803886386+259700248434180096*t)-1=2112262324234977473+2337302235907620864*t by omega]
  exact Row314AffineWordReplay.sound 42 _ _ _ _ (by decide +kernel) t

theorem source31 (t : ℕ) : shortcutStep^[43] (9*(364545938020976434+519400496868360192*t)-1) =
    11705030863287872+16677181699666569*t := by
  rw [show 9*(364545938020976434+519400496868360192*t)-1=3280913442188787905+4674604471815241728*t by omega]
  exact Row314AffineWordReplay.sound 43 _ _ _ _ (by decide +kernel) t

theorem source32 (t : ℕ) : shortcutStep^[44] (9*(104845689586796338+1038800993736720384*t)-1) =
    15148980060545645+150094635296999121*t := by
  rw [show 9*(104845689586796338+1038800993736720384*t)-1=943611206281167041+9349208943630483456*t by omega]
  exact Row314AffineWordReplay.sound 44 _ _ _ _ (by decide +kernel) t

theorem upper_units (t : ℕ) :
    (shortcutStep^[42] (9*(234695813803886386+259700248434180096*t)-1))%3=2 ∧
    (shortcutStep^[43] (9*(364545938020976434+519400496868360192*t)-1))%3=2 ∧
    (shortcutStep^[44] (9*(104845689586796338+1038800993736720384*t)-1))%3=2 := by
  rw [source30,source31,source32]
  omega

#print axioms crest
#print axioms at_clocks
#print axioms upper_units
end CollatzConjecture.Row314Common13UpperPorts
