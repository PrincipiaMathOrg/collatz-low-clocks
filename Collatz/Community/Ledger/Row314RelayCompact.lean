import Collatz.Community.Ledger.Row314RelaySplice
import Collatz.Community.Ledger.Row314RelayShorten

/-!
A finite list of arithmetic progressions inside the 20 gate.
Only one implication is requested on each. Two isolated progressions
give the top trit period. The reverse path now uses 37 bases and
the other path uses ten additional bases.
-/
namespace CollatzConjecture.Row314RelayCompact
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F AtE E right to_two)
open Row314RelaySwitch (down Move)
open Row314RelayTag (UnitBase Sites)
open Row314RelayBeam (One point price Law Adequate Before)
open Row314RelayArrows (Active Arrow Below)
open Row314RelayClose (Link Backward Forward Given)
open Row314RelaySplice (Kept)
open Row314RelayElevate (Stable Falling identify)
open Row314RelayStride (Period)
open Row314RelayShorten (start middle late last)
open Row314RelayInterval (contact)
open Row314RelayHinge (transport)
open Row314RelayPositive (twice)
open ThreeHeightSixGateCertificates (value)
set_option maxRecDepth 72000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {x j t n m b v : ℕ} {s : Bool}

def A (v : ℕ) := 1156987+927712935936*(2^155*v)
def Z (v : ℕ) := 454945800589+364791569817010176*(2^155*v)

def Seed (x : ℕ) := ∃ v, x=A v ∨ x=Z v
def Layer (e : Link) (t n : ℕ) :=
  (Backward e ∧ (n=18 ∨ (n=28 ∧ 3^13 ∣ t) ∨ (n=63 ∧ 3^18 ∣ t))) ∨
  (Forward e ∧ n=7)
def sites (x j : ℕ) :=
  (Seed x ∧ j=0) ∨
  ∃ e t n, Layer e t n ∧ x=value e.base t ∧ Kept e n j

abbrev plan := Row314RelayBeam.Ask sites down
noncomputable abbrev rank := Row314RelayArrows.rank plan

theorem height (g : sites x j) : j<63 := by
  rcases g with ⟨_,rfl⟩|⟨e,t,n,p,_,q⟩
  · decide
  have l:=q.1
  rcases p with ⟨_,a|⟨a,_⟩|⟨a,_⟩⟩|⟨_,a⟩ <;> omega

theorem seed (h : Law sites down P) (a : Seed x) (p : UnitBase x) (z : down x=s) :
    One P s x := by
  have v:=h x 0 p (.inl ⟨a,rfl⟩)
  rwa [Row314RelayBeam.initial,z] at v

theorem first_seed (h : Law sites down P) (v : ℕ) : One P false (A v) := by
  have q:=Row314RelaySwitch.mark (f:=⟨51067,55296⟩) (d:=false) (by decide +kernel) (2^155*v)
  rw [show value ⟨51067,55296⟩ (E (2^155*v))=A v by unfold value E A;ring] at q
  exact seed h ⟨v,.inl rfl⟩ ⟨q.1,q.2.1⟩ q.2.2

theorem last_seed (h : Law sites down P) (v : ℕ) : One P true (Z v) := by
  have q:=Row314RelaySwitch.mark (f:=⟨20080361869,21743271936⟩) (d:=true)
    (by decide +kernel) (2^155*v)
  rw [show value ⟨20080361869,21743271936⟩ (E (2^155*v))=Z v by unfold value E Z;ring] at q
  exact seed h ⟨v,.inr rfl⟩ ⟨q.1,q.2.1⟩ q.2.2

theorem up (i : Inv P) (l : Law sites down P) (v : ℕ) :
    Move false (F P (3^94*v)) (F P (3^94*(3^5*v))) := by
  have a : P (204956776090+7505795752550174276580725475432537257639666729463174672527917056*v) ↔ P (1+125236737537878753441860054533045969266612127846243*v) :=
    contact (x:=⟨204956776090,7505795752550174276580725475432537257639666729463174672527917056⟩) (y:=⟨1,125236737537878753441860054533045969266612127846243⟩)
      (i:=190) (j:=0) i (by decide +kernel) v
  have b : P (1844610984803+67552161772951568489226529278892835318757000565168572052751253504*v) ↔ P (1+30432527221704537086371993251530170531786747066637049*v) :=
    contact (x:=⟨1844610984803,67552161772951568489226529278892835318757000565168572052751253504⟩) (y:=⟨1,30432527221704537086371993251530170531786747066637049⟩)
      (i:=190) (j:=0) i (by decide +kernel) v
  let x:=1156987+927712935936*(2^155*v)
  have left : F P x ↔ F P (3^94*v) := by
    unfold F
    rw [show 1+177147*x=204956776090+7505795752550174276580725475432537257639666729463174672527917056*v by unfold x;ring,
        show 177147*(3^94*v)=125236737537878753441860054533045969266612127846243*v by ring]
    exact a
  have right : F P (6*x) ↔ F P (3^94*(3^5*v)) := by
    rw [show 6*x=2*(3*x) by omega]
    apply (to_two i (3*x)).trans
    unfold F
    rw [show 2+531441*(3*x)=1844610984803+67552161772951568489226529278892835318757000565168572052751253504*v by unfold x;ring,
        show 177147*(3^94*(3^5*v))=30432527221704537086371993251530170531786747066637049*v by ring]
    exact b
  exact transport (first_seed l v) left right

theorem downward (i : Inv P) (l : Law sites down P) (v : ℕ) :
    Move true (F P (3^94*v)) (F P (3^94*(3^5*v))) := by
  have a : P (80592283736939584+2951398982634769328339966548547680570300039192692591692032737433092096*v) ↔ P (1+125236737537878753441860054533045969266612127846243*v) :=
    contact (x:=⟨80592283736939584,2951398982634769328339966548547680570300039192692591692032737433092096⟩) (y:=⟨1,125236737537878753441860054533045969266612127846243⟩)
      (i:=207) (j:=0) i (by decide +kernel) v
  have b : P (725330553632456249+26562590843712923955059698936929125132700352734233325228294636897828864*v) ↔ P (1+30432527221704537086371993251530170531786747066637049*v) :=
    contact (x:=⟨725330553632456249,26562590843712923955059698936929125132700352734233325228294636897828864⟩) (y:=⟨1,30432527221704537086371993251530170531786747066637049⟩)
      (i:=207) (j:=0) i (by decide +kernel) v
  let x:=454945800589+364791569817010176*(2^155*v)
  have left : F P x ↔ F P (3^94*v) := by
    unfold F
    rw [show 1+177147*x=80592283736939584+2951398982634769328339966548547680570300039192692591692032737433092096*v by unfold x;ring,
        show 177147*(3^94*v)=125236737537878753441860054533045969266612127846243*v by ring]
    exact a
  have right : F P (6*x) ↔ F P (3^94*(3^5*v)) := by
    rw [show 6*x=2*(3*x) by omega]
    apply (to_two i (3*x)).trans
    unfold F
    rw [show 2+531441*(3*x)=725330553632456249+26562590843712923955059698936929125132700352734233325228294636897828864*v by unfold x;ring,
        show 177147*(3^94*(3^5*v))=30432527221704537086371993251530170531786747066637049*v by ring]
    exact b
  exact transport (last_seed l v) left right

theorem period (i : Inv P) (h : Law sites down P) : Period P 94 5 :=
  fun v => ⟨up i h v,downward i h v⟩

theorem even_label (i : Inv P) (a : Stable P (3*m)) (p : x%3≠0) :
    P x ↔ F P (point x (2*m)) := by
  have w:=identify i a p
  rw [pow_mul 3 3] at w
  rw [Row314RelayBeam.even]
  exact w

theorem odd_label (i : Inv P) (a : Stable P (3*m+1)) (p : x%3≠0) :
    P x ↔ F P (point x (2*m+1)) := by
  have w:=identify i a (x:=2*x) (by omega)
  rw [Row314RelayBeam.odd]
  rw [show 3^(3*m+1)*(2*x)=6*(27^m*x) by
        rw [pow_succ (3:ℕ) (3*m),pow_mul 3 3]
        ring] at w
  exact (twice i x).symm.trans w

theorem grant (i : Inv P) (h : Law sites down P) {e : Link} (l : Layer e t n)
    (endAt : ∀ x, x%3≠0 → (P x ↔ F P (point x n))) :
    Given P (value e.base t) := by
  intro o u
  apply Row314RelaySplice.send (e:=e) (n:=n) i t (endAt _ u)
  intro k g
  exact h _ k ⟨o,u⟩ (.inr ⟨e,t,n,l,rfl,g⟩)

theorem top (i : Inv P) (h : Law sites down P) : Falling P 18 := by
  have a:=start i (period i h)
  intro t m
  apply Row314RelayClose.drop i t
  intro e z
  apply grant (e:=e) (t:=t) (n:=63) i h (.inl ⟨z,.inr (.inr ⟨rfl,m⟩)⟩)
  exact fun _ p => odd_label (m:=31) i a p

theorem mid (i : Inv P) (h : Law sites down P) : Falling P 13 := by
  have a:=middle i (top i h)
  intro t m
  apply Row314RelayClose.drop i t
  intro e z
  apply grant (e:=e) (t:=t) (n:=28) i h (.inl ⟨z,.inr (.inl ⟨rfl,m⟩)⟩)
  exact fun _ p => even_label (m:=14) i a p

theorem fall (i : Inv P) (h : Law sites down P) : Falling P 0 := by
  have a:=late i (mid i h)
  intro t _
  apply Row314RelayClose.drop i t
  intro e z
  apply grant (e:=e) (t:=t) (n:=18) i h (.inl ⟨z,.inl rfl⟩)
  exact fun _ p => even_label (m:=9) i a p

theorem rise (i : Inv P) (h : Law sites down P) (t : ℕ) : F P t → F P (6*t) := by
  have d:=fall i h
  have a:=last i d
  apply Row314RelayClose.rise i t (fun _ p => Row314RelayShorten.jump i d p)
  intro e z
  apply grant (e:=e) (t:=t) (n:=7) i h (.inr ⟨z,rfl⟩)
  exact fun _ p => odd_label (m:=3) i a p

theorem both (i : Inv P) (h : Law sites down P) (u : ℕ) : AtE P u :=
  ⟨rise i h u,fall i h u (by simp)⟩

theorem adequate : Adequate sites down := by
  intro P i h b v
  apply Row314RelayCenters.cover.total b v P i
  rintro _ ⟨t,_,rfl⟩
  exact (right i t).mpr (both i h t)

theorem cover : Row314RelayArrows.Cover plan := Row314RelayBeam.cover adequate

theorem single {r : Bool} (h : plan b s) (g : plan b r) : s=r := cover.unique _ _ _ h g

theorem paid (i : Inv P) (v : Row314CriticalTransfer.Valid b) (g : ¬plan b s)
    (p : Below plan P b s) : Arrow P b s :=
  Row314RelayArrows.paid cover i v g p

theorem only (a : Active plan b s) :
    Row314RelayCenters.Ask b ∧
    ∃ x j : ℕ, UnitBase x ∧ sites x j ∧ j<63 ∧ b=price (point x j) ∧ s=down x := by
  have g:=Row314RelayArrows.selected cover a
  refine ⟨Row314RelayBeam.subset g,?_⟩
  obtain ⟨x,j,p,k,y,w⟩:=g
  exact ⟨x,j,p,k,height k,y,w⟩

theorem budget (i : Inv P) (u : UnitBase x) (g : sites x j) :
    Below plan P (price (point x j)) (down x) ↔ Before sites down P (point x j) :=
  Row314RelayBeam.budget adequate i u g

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Row314RelayBeam.Remaining sites down ReachesOne :=
  Row314RelayBeam.open_steps_iff adequate

#print axioms height
#print axioms seed
#print axioms first_seed
#print axioms last_seed
#print axioms up
#print axioms downward
#print axioms period
#print axioms even_label
#print axioms odd_label
#print axioms grant
#print axioms top
#print axioms mid
#print axioms fall
#print axioms rise
#print axioms both
#print axioms adequate
#print axioms cover
#print axioms single
#print axioms paid
#print axioms only
#print axioms budget
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayCompact
