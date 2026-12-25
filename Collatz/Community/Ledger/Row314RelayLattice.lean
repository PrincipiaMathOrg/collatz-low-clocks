import Collatz.Community.Ledger.Row314RelayTwin

/-!
Exact eliminations at the two buyer prices. All calls in this file are
made at the original parameter of the two-gate reduction, with no change
of rank.
-/
namespace CollatzConjecture.Row314RelayLattice
open Row314CriticalTransfer (Inv Active)
open Row314RelayLimit (Need All)
open Row314RelayPositive (B buy two_rounds)
open Row314RelayTwin (Ask Gate rank earlier)
open Row314RelayInterval (Contact contact)
open ThreeHeightSixGateCertificates (Form value upper)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open ThreeLowPairRank (Q)

set_option maxRecDepth 58000
set_option maxHeartbeats 38000000

variable {P : ℕ → Prop} {u v t d n : ℕ}

def A (u : ℕ) := 12+67108864*u
def E (u : ℕ) := 20+16777216*u

def F (P : ℕ → Prop) (u : ℕ) : Prop := P (1+177147*u)
def AtA (P : ℕ → Prop) (u : ℕ) := F P (18*u) ↔ F P (27*u)
def AtE (P : ℕ → Prop) (u : ℕ) := F P u ↔ F P (6*u)

theorem a_gate (u : ℕ) : Gate (A u) := by unfold Gate A;omega
theorem e_gate (u : ℕ) : Gate (E u) := by unfold Gate E;omega

theorem access (i : Inv P) (r m k : ℕ) (f g : Form)
    (l : Contact (buy r m) f k 0) (h : Contact (upper (buy r m)) g k 0)
    (z : ℕ) :
    Q P (B (r+m*z)) ↔ (P (value f z) ↔ P (value g z)) := by
  have a:=contact i l z
  have b:=contact i h z
  rw [upper_value (buy r m) z (by simp [buy])] at b
  have e : value (buy r m) z=B (r+m*z) := by
    simp only [value,buy,B,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [e] at a b
  exact iff_congr a b

theorem to_two (i : Inv P) (x : ℕ) :
    F P (2*x) ↔ P (2+531441*x) := by
  have w : P (1+2*(177147*x)) ↔ P (2+3*(177147*x)) :=
    contact (x:=⟨1,2⟩) (y:=⟨2,3⟩) (i:=1) (j:=0) i (by decide +kernel) (177147*x)
  unfold F
  rw [show 177147*(2*x)=2*(177147*x) by omega,show 531441*x=3*(177147*x) by omega]
  exact w

theorem left (i : Inv P) (u : ℕ) : Q P (B (A u)) ↔ AtA P u := by
  apply (access i 12 67108864 32 ⟨2,4782969⟩ ⟨1,4782969⟩
    (by decide +kernel) (by decide +kernel) u).trans
  change (P (2+4782969*u) ↔ P (1+4782969*u)) ↔ (F P (18*u) ↔ F P (27*u))
  have a : F P (18*u) ↔ P (2+4782969*u) := by
    rw [show 18*u=2*(9*u) by omega,show 4782969*u=531441*(9*u) by omega]
    exact to_two i _
  refine iff_congr a.symm ?_
  unfold F
  rw [show 177147*(27*u)=4782969*u by omega]

theorem right (i : Inv P) (u : ℕ) : Q P (B (E u)) ↔ AtE P u := by
  apply (access i 20 16777216 30 ⟨1,177147⟩ ⟨2,1594323⟩
    (by decide +kernel) (by decide +kernel) u).trans
  change (F P u ↔ P (2+1594323*u)) ↔ (F P u ↔ F P (6*u))
  refine iff_congr Iff.rfl ?_
  rw [show 6*u=2*(3*u) by omega,show 1594323*u=531441*(3*u) by omega]
  exact (to_two i _).symm

theorem exchange (i : Inv P) (v : ℕ) : F P (4*v) ↔ F P (3*v) := by
  unfold F
  rw [Nat.mul_left_comm 177147 4,Nat.mul_left_comm 177147 3]
  exact two_rounds i _

theorem four_a (i : Inv P) (v : ℕ) : AtA P (4*v) ↔ AtA P (3*v) := by
  unfold AtA
  rw [Nat.mul_left_comm 18 4,Nat.mul_left_comm 18 3,
    Nat.mul_left_comm 27 4,Nat.mul_left_comm 27 3]
  exact iff_congr (exchange i _) (exchange i _)

theorem four_e (i : Inv P) (v : ℕ) : AtE P (4*v) ↔ AtE P (3*v) := by
  unfold AtE
  rw [Nat.mul_left_comm 6 4,Nat.mul_left_comm 6 3]
  exact iff_congr (exchange i _) (exchange i _)

theorem eighteen (i : Inv P) (a : AtA P v) (b : AtA P (2*v))
    (c : AtA P (3*v)) : AtE P (18*v) := by
  unfold AtA at a b c
  unfold AtE
  simp only [←Nat.mul_assoc] at b c ⊢
  have x : F P (36*v) ↔ F P (27*v) := by
    simpa only [←Nat.mul_assoc] using exchange i (9*v)
  have y : F P (108*v) ↔ F P (81*v) := by
    simpa only [←Nat.mul_assoc] using exchange i (27*v)
  exact a.trans (x.symm.trans (b.trans (c.trans y.symm)))

theorem twenty_seven (i : Inv P) (b : AtA P (2*v)) (c : AtA P (3*v))
    (d : AtA P (6*v)) : AtE P (27*v) := by
  unfold AtA at b c d
  unfold AtE
  simp only [←Nat.mul_assoc] at b c d ⊢
  have x : F P (36*v) ↔ F P (27*v) := by
    simpa only [←Nat.mul_assoc] using exchange i (9*v)
  have y : F P (108*v) ↔ F P (81*v) := by
    simpa only [←Nat.mul_assoc] using exchange i (27*v)
  exact x.symm.trans (b.trans (c.trans (y.symm.trans d)))

def Before (P : ℕ → Prop) (t : ℕ) :=
  ∀ s, Gate s → s<t → Q P (B s)

def Rest (t : ℕ) :=
  (∃ u, t=A u ∧ u%4≠0) ∨
  (∃ u, t=E u ∧ u%4≠0 ∧ u%18≠0 ∧ u%27≠0)

theorem use_a (i : Inv P) (l : Before P t) (s : A u<t) : AtA P u :=
  (left i _).mp (l _ (a_gate _) s)

theorem use_e (i : Inv P) (l : Before P t) (s : E u<t) : AtE P u :=
  (right i _).mp (l _ (e_gate _) s)

theorem reduce_a (i : Inv P) (l : Before P (A u)) (no : ¬Q P (B (A u))) :
    u%4≠0 := by
  intro h
  apply no
  apply (left i _).mpr
  by_cases z : u=0
  · subst u
    exact Iff.rfl
  let v:=u/4
  have e : u=4*v := by unfold v;omega
  rw [e]
  exact (four_a i v).mpr (use_a i l (by unfold A;omega))

theorem reduce_e (i : Inv P) (l : Before P (E u)) (no : ¬Q P (B (E u))) :
    u%4≠0 ∧ u%18≠0 ∧ u%27≠0 := by
  have fail : ¬AtE P u := fun e => no ((right i _).mpr e)
  have z : u≠0 := by intro e;subst u;exact fail Iff.rfl
  refine ⟨?_,?_,?_⟩
  · intro h
    let v:=u/4
    have e : u=4*v := by unfold v;omega
    apply fail
    rw [e]
    exact (four_e i v).mpr (use_e i l (by unfold E;omega))
  · intro h
    let v:=u/18
    have e : u=18*v := by unfold v;omega
    apply fail
    rw [e]
    apply eighteen i <;> apply use_a i l <;> unfold A E <;> omega
  · intro h
    let v:=u/27
    have e : u=27*v := by unfold v;omega
    apply fail
    rw [e]
    apply twenty_seven i <;> apply use_a i l <;> unfold A E <;> omega

theorem rest (i : Inv P) (g : Gate t) (l : Before P t) (no : ¬Q P (B t)) :
    Rest t := by
  rcases g with g|g
  · obtain ⟨u,rfl⟩ : ∃ u, t=A u := ⟨t/67108864,by unfold A;omega⟩
    exact .inl ⟨u,rfl,reduce_a i l no⟩
  obtain ⟨u,rfl⟩ : ∃ u, t=E u := ⟨t/16777216,by unfold E;omega⟩
  exact .inr ⟨u,rfl,reduce_e i l no⟩

def Core (v : ℕ) : Prop := v%2=1 ∧ v%3≠0

theorem five (u : ℕ) :
    u%4≠0 ∧ u%18≠0 ∧ u%27≠0 ↔
      ∃ v, Core v ∧ (u=v ∨ u=2*v ∨ u=3*v ∨ u=6*v ∨ u=9*v) := by
  unfold Core
  constructor
  · rintro ⟨a,b,c⟩
    by_cases p : u%3=0
    · by_cases q : u%9=0
      · exact ⟨u/9,by omega,by omega⟩
      by_cases r : u%2=0
      · exact ⟨u/6,by omega,by omega⟩
      exact ⟨u/3,by omega,by omega⟩
    by_cases r : u%2=0
    · exact ⟨u/2,by omega,by omega⟩
    exact ⟨u,by omega,by omega⟩
  rintro ⟨v,r,h⟩
  rcases h with rfl|rfl|rfl|rfl|rfl <;> omega

theorem paid (i : Inv P) (g : Gate t) (off : ¬Rest t)
    (l : Row314CommonRank.Below rank P (B t)) : Q P (B t) :=
  Classical.byContradiction fun h => off (rest i g ((earlier i g).mp l) h)

theorem active (a : Active rank d) :
    Need Ask d ∧ ∃ t, Gate t ∧ d=B t ∧ Rest t := by
  have n:=Row314RelayTwin.active a
  obtain ⟨t,g,rfl⟩:=n.1
  obtain ⟨P,i,l,no⟩:=a.2
  exact ⟨n,t,g,rfl,rest i g ((earlier i g).mp l) no⟩

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ t, Gate t → Need Ask (B t) → Rest t →
        Before ReachesOne t → Q ReachesOne (B t) := by
  rw [Row314RelayTwin.on_parameter]
  constructor
  · exact fun h t g n _ => h t g n
  intro h t g n e
  by_contra no
  exact no (h t g n (rest reachesOne_shortcut_invariant g e no) e)

#print axioms a_gate
#print axioms e_gate
#print axioms access
#print axioms to_two
#print axioms left
#print axioms right
#print axioms exchange
#print axioms four_a
#print axioms four_e
#print axioms eighteen
#print axioms twenty_seven
#print axioms use_a
#print axioms use_e
#print axioms reduce_a
#print axioms reduce_e
#print axioms rest
#print axioms five
#print axioms paid
#print axioms active
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayLattice
