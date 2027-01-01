import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314BoardCrestTriple

namespace CollatzConjecture.Row314Shared33Dispatch
open Row314SmallerTransfers (Meets)
open Row314RunOneSourceOriginal (stock)
open Row314RunOneSourceOriginalClient (Witness)
set_option maxRecDepth 16000

inductive Mode where | direct | contracted | expanded deriving DecidableEq, Repr
open Mode

def receiver : Mode → ℕ → ℕ
  | .direct, z => z
  | .contracted, z => (z-2)/3
  | .expanded, z => 3*z+2

def choice (b : Bool) : Mode := if b then .expanded else .contracted

abbrev S (t : ℕ) := 624246186455156530+1038800993736720384*t
abbrev O (v : ℕ) := 1663047180191876914+2077601987473440768*v
abbrev L (t : ℕ) := 123726059957540+205891132094649*t
abbrev U (t : ℕ) := 30065432569681735+50031545098999707*t
abbrev X (v : ℕ) := 494425788078284+617673396283947*v
abbrev Y (v : ℕ) := 40048488834340721+50031545098999707*v

def parameter (exactClock : Bool) (v : ℕ) := if exactClock then v else 1+2*v
def owner (exactClock : Bool) (p : ℕ) := if exactClock then O p else S p
def lo (exactClock : Bool) (p : ℕ) := if exactClock then X p else L p
def hi (exactClock : Bool) (p : ℕ) := if exactClock then Y p else U p

/-- One registered donor has the original strict price and both orbit contacts. -/
def Grant (exactClock : Bool) (r m : ℕ) (a b : Mode) : Prop :=
  ∀ k : ℕ, let p := r+m*k
    ∃ d : ℕ, 0<d ∧ d%9=1 ∧ stock d < 2^65*owner exactClock p ∧
      ((Meets (receiver a (lo exactClock p)) d ∧ Meets (receiver b (hi exactClock p)) (9*d-1)) ∨
       (Meets (receiver a (lo exactClock p)) (9*d-1) ∧ Meets (receiver b (hi exactClock p)) d))

/-- The checked tree supplies this choice at each of two parities and four port phases. -/
def At (v : ℕ) (el eu : Bool) : Prop :=
  ∃ knd r m k a b, parameter knd v=r+m*k ∧
    (a=.direct ∨ a=choice el) ∧
    (b=.direct ∨ if knd then b=choice eu else b=.expanded ∧ v%2=0) ∧
    Grant knd r m a b

private theorem refl (z : ℕ) : Meets z z := ⟨0,0,rfl⟩
private theorem rev {z w : ℕ} (m : Meets z w) : Meets w z := by
  obtain ⟨i,j,eqn⟩ := m
  exact ⟨j,i,eqn.symm⟩
private theorem join {u v w : ℕ} (p : Meets u v) (q : Meets v w) : Meets u w := by
  obtain ⟨a,b,h⟩ := p
  obtain ⟨c,d,j⟩ := q
  refine ⟨c+a,b+d,?_⟩
  calc
    shortcutStep^[c+a] u = shortcutStep^[c+b] v := by
      rw [Function.iterate_add_apply,Function.iterate_add_apply,h]
    _ = shortcutStep^[b+c] v := by rw [Nat.add_comm c b]
    _ = shortcutStep^[b+d] w := by
      rw [Function.iterate_add_apply,Function.iterate_add_apply,j]

private theorem trueChoice (z : ℕ) (residue : z%3=2) :
    ∃ b : Bool, Meets z (receiver (choice b) z) := by
  let y := (z-2)/3
  have eqn : z=3*y+2 := by dsimp [y]; omega
  rcases Row314BoardCrestTriple.meets y with left | right
  · exact ⟨false,by change Meets z y; rw [eqn]; exact rev left⟩
  · exact ⟨true,by change Meets z (3*z+2); rw [eqn]; convert right using 1 <;> omega⟩

private theorem physical (kind : Bool) (v : ℕ) :
    Meets (O v) (lo kind (parameter kind v)) ∧
    Meets (9*O v-1) (hi kind (parameter kind v)) := by
  cases kind
  · constructor
    · refine ⟨44,0,?_⟩
      have eqn : O v = S (1+2*v) := by unfold O S; omega
      rw [eqn]
      exact Row314AffineWordReplay.sound 44 _ _ _ _ (by decide +kernel) (1+2*v)
    · refine ⟨44,0,?_⟩
      have eqn : 9*O v-1 = 5618215678096408769+9349208943630483456*(1+2*v) := by unfold O; omega
      rw [eqn]
      exact Row314AffineWordReplay.sound 44 _ _ _ _ (by decide +kernel) (1+2*v)
  · constructor
    · exact ⟨45,0,Row314AffineWordReplay.sound 45 _ _ _ _ (by decide +kernel) v⟩
    · refine ⟨45,0,?_⟩
      have eqn : 9*O v-1 = 14967424621726892225+18698417887260966912*v := by unfold O; omega
      rw [eqn]
      exact Row314AffineWordReplay.sound 45 _ _ _ _ (by decide +kernel) v

private theorem stepLift {u v : ℕ} (eqn : shortcutStep u = v) : Meets u v := ⟨1,0,eqn⟩
private theorem lowerStep (a : Mode) (v : ℕ) :
    shortcutStep (receiver a (L (1+2*v))) = receiver a (X v) := by
  cases a
  case direct =>
    have src : receiver .direct (L (1+2*v))=329617192052189+411782264189298*v := by simp only [receiver,L] <;> omega
    have dst : receiver .direct (X v)=494425788078284+617673396283947*v := by simp only [receiver,X] <;> omega
    rw [src,dst]
    exact Row314AffineWordReplay.sound 1 329617192052189 411782264189298 494425788078284 617673396283947 (by decide +kernel) v
  case contracted =>
    have src : receiver .contracted (L (1+2*v))=109872397350729+137260754729766*v := by simp only [receiver,L] <;> omega
    have dst : receiver .contracted (X v)=164808596026094+205891132094649*v := by simp only [receiver,X] <;> omega
    rw [src,dst]
    exact Row314AffineWordReplay.sound 1 109872397350729 137260754729766 164808596026094 205891132094649 (by decide +kernel) v
  case expanded =>
    have src : receiver .expanded (L (1+2*v))=988851576156569+1235346792567894*v := by simp only [receiver,L] <;> omega
    have dst : receiver .expanded (X v)=1483277364234854+1853020188851841*v := by simp only [receiver,X] <;> omega
    rw [src,dst]
    exact Row314AffineWordReplay.sound 1 988851576156569 1235346792567894 1483277364234854 1853020188851841 (by decide +kernel) v

private theorem rawUpper (v : ℕ) (even : v%2=0) :
    Meets (U (1+2*v)) (receiver .expanded (U (1+2*v))) := by
  obtain ⟨k,rfl⟩ : ∃ k, v=2*k := ⟨v/2,by omega⟩
  have a : U (1+2*(2*k))=80096977668681442+200126180395998828*k := by unfold U; omega
  have b : receiver .expanded (U (1+2*(2*k)))=240290933006044328+600378541187996484*k := by simp only [receiver,U] <;> omega
  refine ⟨2,2,?_⟩
  rw [b,a]
  have lhs := Row314AffineWordReplay.sound 2 80096977668681442 200126180395998828 60072733251511082 150094635296999121 (by decide +kernel) k
  have rhs := Row314AffineWordReplay.sound 2 240290933006044328 600378541187996484 60072733251511082 150094635296999121 (by decide +kernel) k
  exact lhs.trans rhs.symm

private theorem align (v : ℕ) (el eu : Bool) (hl : Meets (X v) (receiver (choice el) (X v)))
    (hu : Meets (Y v) (receiver (choice eu) (Y v))) (atV : At v el eu) : Witness (O v) := by
  obtain ⟨knd,r,m,k,a,b,eqn,goodA,goodB,ticket⟩ := atV
  have grant := ticket k
  dsimp only at grant
  rw [←eqn] at grant
  obtain ⟨d,pos,unit,cheap,contacts⟩ := grant
  have canonical : owner knd (parameter knd v)=O v := by
    cases knd <;> simp [owner,parameter,S,O] <;> omega
  rw [canonical] at cheap
  refine ⟨d,pos,unit,cheap,?_⟩
  have ports := physical knd v
  have lower : Meets (O v) (receiver a (lo knd (parameter knd v))) := by
    rcases goodA with rfl | rfl
    · exact ports.1
    · cases knd
      · exact join (join (physical true v).1 hl) (rev (stepLift (lowerStep _ v)))
      · exact join ports.1 hl
  have upper : Meets (9*O v-1) (receiver b (hi knd (parameter knd v))) := by
    rcases goodB with rfl | sign
    · exact ports.2
    · cases knd
      · change b=.expanded ∧ v%2=0 at sign
        obtain ⟨rfl,e⟩ := sign
        exact join ports.2 (rawUpper v e)
      · change b=choice eu at sign
        subst b
        exact join ports.2 hu
  rcases contacts with pair | pair
  · exact Or.inl ⟨join lower pair.1,join upper pair.2⟩
  · exact Or.inr ⟨join lower pair.1,join upper pair.2⟩

theorem witness (total : ∀ v el eu, At v el eu) (v : ℕ) : Witness (O v) := by
  obtain ⟨el,hl⟩ := trueChoice (X v) (by unfold X; omega)
  obtain ⟨eu,hu⟩ := trueChoice (Y v) (by unfold Y; omega)
  exact align v el eu hl hu (total v el eu)

/-- All 269,675 archived rows use this direct case. -/
def DirectAt (v : ℕ) : Prop :=
  ∃ knd r m k, parameter knd v = r+m*k ∧ Grant knd r m .direct .direct

theorem direct_witness (total : ∀ v, DirectAt v) (v : ℕ) : Witness (O v) := by
  apply witness _ v
  intro w el eu
  obtain ⟨knd,r,m,k,eqn,ticket⟩ := total w
  exact ⟨knd,r,m,k,.direct,.direct,eqn,Or.inl rfl,Or.inl rfl,ticket⟩

/-- A complete ternary certificate. Each leaf supplies a literal original grant.
    At a raw leaf the natural index is transported by 1+2v. -/
inductive Covered : ℕ → ℕ → Prop
  | at45 {r m} : Grant true r m .direct .direct → Covered r m
  | at44 {r m s w} : 1+2*r=s+m*w → Grant false s m .direct .direct → Covered r m
  | fork {r m} : Covered r (3*m) → Covered (r+m) (3*m) → Covered (r+2*m) (3*m) → Covered r m

theorem read_tree {r m : ℕ} (checked : Covered r m) (n : ℕ) : DirectAt (r+m*n) := by
  induction checked generalizing n with
  | @at45 r m grant => exact ⟨true,r,m,n,rfl,grant⟩
  | @at44 r m s w base grant =>
    refine ⟨false,s,m,w+2*n,?_,grant⟩
    change 1+2*(r+m*n)=s+m*(w+2*n)
    calc
      _ = (1+2*r) + 2*m*n := by ring
      _ = s+m*(w+2*n) := by rw [base]; ring
  | @fork r m _ _ _ zero one two =>
    have trit : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases trit with z | z | z
    · have eqn : n=3*(n/3) := by omega
      have scale : r+m*n=r+3*m*(n/3) := by
        calc r+m*n = r+m*(3*(n/3)) := by conv_lhs => rw [eqn]
             _ = _ := by ring
      rw [scale]
      exact zero _
    · have eqn : n=1+3*(n/3) := by omega
      have scale : r+m*n=(r+m)+3*m*(n/3) := by
        calc r+m*n = r+m*(1+3*(n/3)) := by conv_lhs => rw [eqn]
             _ = _ := by ring
      rw [scale]
      exact one _
    · have eqn : n=2+3*(n/3) := by omega
      have scale : r+m*n=(r+2*m)+3*m*(n/3) := by
        calc r+m*n = r+m*(2+3*(n/3)) := by conv_lhs => rw [eqn]
             _ = _ := by ring
      rw [scale]
      exact two _

theorem witness_of_tree (checked : Covered 0 1) (v : ℕ) : Witness (O v) :=
  direct_witness (fun w => by simpa using read_tree checked w) v

#print axioms read_tree
#print axioms witness_of_tree
#print axioms witness
#print axioms direct_witness
end CollatzConjecture.Row314Shared33Dispatch
