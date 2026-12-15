import Collatz.Community.Ledger.Row314RelayElevate

/-!
Only a thin class of inputs needs a long column. Once the downward
rule is known there, every other column can stop after a bounded
number of steps regardless of the unit at its base.
-/
namespace CollatzConjecture.Row314RelayTiers
open Row314CriticalTransfer (Inv)
open Row314RelayElevate (Falling Raise lifted terminal)
open Row314RelayLattice (F)
open Row314RelayInterval (contact)
set_option maxHeartbeats 18000000
set_option maxRecDepth 54000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {x : ℕ}

theorem gain0 (i : Inv P) (d : Falling P 0) : Raise P 10 2 := by
  intro v
  have low : P (1117+105553116266496*v) ↔ P (1+10460353203*v) :=
    contact (x:=⟨1117,105553116266496⟩) (y:=⟨1,10460353203⟩)
      (i:=45) (j:=0) i (by decide +kernel) v
  have high : P (197873200+18698417887260966912*v) ↔ P (1+94143178827*v) :=
    contact (x:=⟨197873200,18698417887260966912⟩) (y:=⟨1,94143178827⟩)
      (i:=45) (j:=0) i (by decide +kernel) v
  have z:=lifted i d (show (1117+105553116266496*v)%3≠0 by omega)
  unfold F at z ⊢
  rw [show 1+177147*(3^0*(1117+105553116266496*v))=197873200+18698417887260966912*v by ring] at z
  rw [show 177147*(3^10*v)=10460353203*v by ring,
      show 177147*(3^2*(3^10*v))=94143178827*v by ring]
  exact fun t => high.mp (z (low.mpr t))

theorem stop0 (i : Inv P) (d : Falling P 0) (u : x%3≠0) :
    P x ↔ F P (9^5*x) :=
  terminal (q:=5) i d (by decide) (gain0 i d) (by decide) u

theorem gain13 (i : Inv P) (d : Falling P 13) : Raise P 26 9 := by
  intro v
  have low : P (1+10625324586456701730816*v) ↔ P (1+450283905890997363*v) :=
    contact (x:=⟨1,10625324586456701730816⟩) (y:=⟨1,450283905890997363⟩)
      (i:=70) (j:=0) i (by decide +kernel) v
  have high : P (282429536482+3000905497913139280010433313898496*v) ↔ P (1+8862938119652501095929*v) :=
    contact (x:=⟨282429536482,3000905497913139280010433313898496⟩) (y:=⟨1,8862938119652501095929⟩)
      (i:=70) (j:=0) i (by decide +kernel) v
  have z:=lifted i d (show (1+10625324586456701730816*v)%3≠0 by omega)
  unfold F at z ⊢
  rw [show 1+177147*(3^13*(1+10625324586456701730816*v))=282429536482+3000905497913139280010433313898496*v by ring] at z
  rw [show 177147*(3^26*v)=450283905890997363*v by ring,
      show 177147*(3^9*(3^26*v))=8862938119652501095929*v by ring]
  exact fun t => high.mp (z (low.mpr t))

theorem stop13 (i : Inv P) (d : Falling P 13) (u : x%3≠0) :
    P x ↔ F P (9^13*x) :=
  terminal (q:=13) i d (by decide) (gain13 i d) (by decide) u

theorem gain18 (i : Inv P) (d : Falling P 18) : Raise P 42 11 := by
  intro v
  have low : P (9017+31153781151208965771182977975320576*v) ↔ P (1+19383245667680019896796723*v) :=
    contact (x:=⟨9017,31153781151208965771182977975320576⟩) (y:=⟨1,19383245667680019896796723⟩)
      (i:=113) (j:=0) i (by decide +kernel) v
  have high : P (618840112699150012+2138095756750450454452964571915506379306049732608*v) ↔ P (1+3433683820292512484657849089281*v) :=
    contact (x:=⟨618840112699150012,2138095756750450454452964571915506379306049732608⟩) (y:=⟨1,3433683820292512484657849089281⟩)
      (i:=113) (j:=0) i (by decide +kernel) v
  have z:=lifted i d (show (9017+31153781151208965771182977975320576*v)%3≠0 by omega)
  unfold F at z ⊢
  rw [show 1+177147*(3^18*(9017+31153781151208965771182977975320576*v))=618840112699150012+2138095756750450454452964571915506379306049732608*v by ring] at z
  rw [show 177147*(3^42*v)=19383245667680019896796723*v by ring,
      show 177147*(3^11*(3^42*v))=3433683820292512484657849089281*v by ring]
  exact fun t => high.mp (z (low.mpr t))

theorem stop18 (i : Inv P) (d : Falling P 18) (u : x%3≠0) :
    P x ↔ F P (9^21*x) :=
  terminal (q:=21) i d (by decide) (gain18 i d) (by decide) u

#print axioms gain0
#print axioms stop0
#print axioms gain13
#print axioms stop13
#print axioms gain18
#print axioms stop18
end CollatzConjecture.Row314RelayTiers
