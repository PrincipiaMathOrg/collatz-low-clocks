import Collatz.Community.Ledger.ThirdTypedWords
namespace CollatzConjecture.FourthMixedWordCheck
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private fits sound from Collatz.Community.Ledger.DeepTypedWords
open private verify branch from Collatz.Community.Ledger.ThirdTypedWords
open DeepTypedWords (cheap)
open EightGateMixedRow (source)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
private theorem target118 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (118+288*k) ↔ P (9*(118+288*k)-1)) ↔ (P (59+144*k) ↔ P (199+486*k)) := by
  have e0 : Even (118+288*k) := ⟨59+144*k, by ring⟩
  have s0 : shortcutStep (118+288*k) = 59+144*k := by rw [shortcutStep, ite_eq_left e0]; omega
  have o1 : ¬Even (1061+2592*k) := by rw [Nat.not_even_iff_odd]; exact ⟨530+1296*k, by ring⟩
  have s1 : shortcutStep (1061+2592*k) = 1592+3888*k := by rw [shortcutStep, ite_eq_right o1]; omega
  have e2 : Even (1592+3888*k) := ⟨796+1944*k, by ring⟩
  have s2 : shortcutStep (1592+3888*k) = 796+1944*k := by rw [shortcutStep, ite_eq_left e2]; omega
  have e3 : Even (796+1944*k) := ⟨398+972*k, by ring⟩
  have s3 : shortcutStep (796+1944*k) = 398+972*k := by rw [shortcutStep, ite_eq_left e3]; omega
  have e4 : Even (398+972*k) := ⟨199+486*k, by ring⟩
  have s4 : shortcutStep (398+972*k) = 199+486*k := by rw [shortcutStep, ite_eq_left e4]; omega
  have hb : P (118+288*k) ↔ P (59+144*k) := s0 ▸ hp _
  have hv : P (9*(118+288*k)-1) ↔ P (199+486*k) := by
    rw [show 9*(118+288*k)-1 = 1061+2592*k by omega]
    exact (s1 ▸ hp _).trans ((s2 ▸ hp _).trans ((s3 ▸ hp _).trans (s4 ▸ hp _)))
  show (P (118+288*k) ↔ P (9*(118+288*k)-1)) ↔ _
  rw [hb, hv]


structure Leaf where
  index : ℕ
  step : ℕ
  left : ℕ
  right : ℕ

def gate (v : Leaf) : Form := (118+288*v.index,288*v.step)
def checkLeaf (aff : Form→Bool) (v : Leaf) : Bool :=
  match follow aff (59+144*v.index,144*v.step) (TriplingProfile214.unpack 1000 v.left),
        follow aff (199+486*v.index,486*v.step) (TriplingProfile214.unpack 1000 v.right) with
  | some a,some b=>decide (a=b)
  | _,_=>false

theorem leaf {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (aff : Form→Bool)
    (v : Leaf) (k : ℕ) (ok : checkLeaf aff v=true)
    (buy : ∀ f : Form,0<value f k → value f k%9=1 → aff f=true → (P (value f k) ↔ P (9*value f k-1))) :
    P (value (gate v) k) ↔ P (9*value (gate v) k-1) := by
  let lo : Form := (59+144*v.index,144*v.step)
  let hi : Form := (199+486*v.index,486*v.step)
  let lw:=TriplingProfile214.unpack 1000 v.left
  let rwrd:=TriplingProfile214.unpack 1000 v.right
  change (match follow aff lo lw,follow aff hi rwrd with
    | some a,some b=>decide (a=b) | _,_=>false)=true at ok
  cases one : follow aff lo lw with
  | none => simp [one] at ok
  | some x =>
    cases two : follow aff hi rwrd with
    | none=>simp [two] at ok
    | some y=>
      simp only [one,two,decide_eq_true_eq] at ok
      subst y
      have same:=(walk_label inv buy lw lo x one).trans (walk_label inv buy rwrd hi x two).symm
      have tgt:=target118 inv (v.index+v.step*k)
      rw [show value (gate v) k=118+288*(v.index+v.step*k) by unfold value gate;dsimp;ring]
      apply tgt.mpr
      convert same using 2 <;> unfold value <;> dsimp [lo,hi] <;> ring

structure Cell where
  first : ℕ
  step : ℕ
  mainL : ℕ
  mainR : ℕ
  extra : Bool
  innerL : ℕ
  innerR : ℕ
  leaves : List Leaf

def priced (v : Cell) (M : ℕ) := fits (source v.first) (3456*v.step) M
def menu (aff : Form→Bool) (leaves : List Leaf) (f : Form) :=
  aff f || leaves.any (fun w=>f==gate w)
def forest (aff : Form→Bool) : List Leaf→Bool
  | []=>true
  | v::vs=>checkLeaf (menu aff vs) v && forest aff vs
def funded (v : Cell) (M : ℕ) := menu (priced v M) v.leaves

theorem useMenu {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (aff : Form→Bool)
    (leaves : List Leaf) (passed : forest aff leaves=true) (k : ℕ)
    (direct : ∀ f,aff f=true → (P (value f k) ↔ P (9*value f k-1))) :
    ∀ f,menu aff leaves f=true → (P (value f k) ↔ P (9*value f k-1)) := by
  induction leaves with
  | nil => intro f h;apply direct f;simpa [menu] using h
  | cons w ws ih =>
    obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp passed
    intro f ok
    rcases Bool.or_eq_true_iff.mp ok with old|selected
    · exact direct f old
    obtain ⟨v,mem,eq⟩:=List.any_eq_true.mp selected
    rcases List.mem_cons.mp mem with same|later
    · subst v;rw [beq_iff_eq.mp eq]
      exact leaf inv _ w k head (fun g _ _ e=>ih tail g e)
    exact ih tail f (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨v,later,eq⟩)))

def nested (v : Cell) : Form := (12718+147456*v.first,147456*v.step)
def outer (v : Cell) (M : ℕ) (f : Form) :=
  funded v M f || (v.extra && decide (f=nested v))
def check (v : Cell) (M : ℕ) : Bool :=
  forest (priced v M) v.leaves &&
  (!v.extra || verify (funded v M) (88+1024*v.first) (1024*v.step) v.innerL v.innerR) &&
  verify (outer v M) (353+4096*v.first) (4096*v.step) v.mainL v.mainR

theorem cell {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (v : Cell) (M k : ℕ) (checked : check v M=true)
    (pay : ∀ n,cheap (source (v.first+v.step*k)) M n → (P n ↔ P (9*n-1))) :
    let q:=v.first+v.step*k
    P (50878+589824*q) ↔ P (9*(50878+589824*q)-1) := by
  obtain ⟨both,top⟩:=Bool.and_eq_true_iff.mp checked
  obtain ⟨list,mid⟩:=Bool.and_eq_true_iff.mp both
  have direct (f : Form) (pass : priced v M f=true) : P (value f k) ↔ P (9*value f k-1) := by
    apply pay;rw [show source (v.first+v.step*k)=source v.first+3456*v.step*k by unfold source;ring]
    exact sound pass k
  have fuel (f : Form) (_ : 0<value f k) (_ : value f k%9=1) (ok : funded v M f=true) :
      P (value f k) ↔ P (9*value f k-1) := by
    exact useMenu inv _ v.leaves list k direct f ok
  have main (f : Form) (pos : 0<value f k) (unit : value f k%9=1) (ok : outer v M f=true) :
      P (value f k) ↔ P (9*value f k-1) := by
    rcases Bool.or_eq_true_iff.mp ok with old|special
    · exact fuel f pos unit old
    obtain ⟨flag,e⟩:=Bool.and_eq_true_iff.mp special
    rw [of_decide_eq_true e]
    have inner : verify (funded v M) (88+1024*v.first) (1024*v.step) v.innerL v.innerR=true := by simpa [flag] using mid
    have atInner:=branch inv _ _ _ _ _ k inner fuel
    rw [show value (nested v) k=46+144*((88+1024*v.first)+(1024*v.step)*k) by unfold value nested;dsimp;ring]
    exact atInner
  have result:=branch inv _ _ _ _ _ k top main
  dsimp only
  rw [show 50878+589824*(v.first+v.step*k)=46+144*((353+4096*v.first)+(4096*v.step)*k) by ring]
  exact result
#print axioms cell
end CollatzConjecture.FourthMixedWordCheck
