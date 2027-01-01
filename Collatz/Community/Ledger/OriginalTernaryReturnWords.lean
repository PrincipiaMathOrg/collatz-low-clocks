import Collatz.Community.Ledger.OriginalSinglePairReduction
import Collatz.Community.Ledger.TowerDescentPlacement

/-! # Finite words of ternary returns to the original pair

A letter lifts any prescribed admitted ternary class of its child
to one class of parents. The class is fixed before imposing a size
bound. A word chooses these classes backwards and realizes its actual
edges forwards. The final child's two ordinary clocks are the sum
of the individual clocks; every crossed edge interchanges the arms.
-/
namespace CollatzConjecture.OriginalTernaryReturnWords

open Function
open OriginalSinglePairReduction (upper Coupled)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
local notation "T" => shortcutStep

/-- Both child arms reach the starting parent arms at a common clock. -/
def Trace (j : ℕ) (crossed : Bool) (B C : ℕ) : Prop :=
  T^[j] C=(if crossed then upper B else B) ∧
  T^[j] (upper C)=(if crossed then B else upper B)

theorem Trace.compose {i j B C Y : ℕ} {a b : Bool} (first : Trace i a B C)
    (last : Trace j b C Y) : Trace (i+j) (Bool.xor a b) B Y := by
  obtain ⟨fl,fu⟩:=first
  obtain ⟨ll,lu⟩:=last
  cases a <;> cases b <;> simp_all [Trace,Bool.xor,iterate_add_apply]

theorem Trace.coupled {j B C : ℕ} {b : Bool} (path : Trace j b B C) : Coupled B C := by
  obtain ⟨lo,hi⟩:=path
  cases b with
  | false => exact .inl ⟨⟨0,j,lo.symm⟩,⟨0,j,hi.symm⟩⟩
  | true => exact .inr ⟨⟨0,j,hi.symm⟩,⟨0,j,lo.symm⟩⟩

/-- A single source class works for every lower bound on the child. -/
def Lifts (edge : ℕ → ℕ → Prop) : Prop :=
  ∀ p c : ℕ, 2≤p → c%9=1 → ∃ s a : ℕ, 2 ≤ s ∧ a%9=1 ∧
    ∀ L : ℕ, ∃ M : ℕ, ∀ B : ℕ, M<B → B ≡ a [MOD 3^s] →
      ∃ C : ℕ, L<C ∧ C<B ∧ C ≡ c [MOD 3^p] ∧ edge B C

structure Letter where
  clock : ℕ
  crossed : Bool
  edge : ℕ → ℕ → Prop
  endpoints : ∀ {B C : ℕ}, edge B C → Trace clock crossed B C
  lift : Lifts edge

private theorem admitted {p x a : ℕ} (prec : 2≤p) (phase : a%9=1) (addr : x ≡ a [MOD 3^p]) :
    x%9=1 :=
  (show x%9=a%9 from addr.of_dvd (Nat.pow_dvd_pow 3 prec)).trans phase

private theorem add_period (b p t : ℕ) : b+p*t ≡ b [MOD p] := by
  change (b+p*t)%p=b%p
  rw [Nat.add_mul_mod_self_left]

/-- Any coupled progression with a ternary-unit child stride after
its fixed factor nine lifts every admitted ternary child class. -/
theorem lift_progression {edge : ℕ → ℕ → Prop} {b0 c0 q u : ℕ}
    (prec : 2≤q) (source : b0%9=1) (child : c0%9=1)
    (unit : Nat.Coprime 3 u) (positive : 0<u)
    (steps : ∀ t, edge (b0+3^q*t) (c0+9*u*t))
    (smaller : ∀ t, c0+9*u*t < b0+3^q*t) : Lifts edge := by
  intro p c dp dc
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le dp
  obtain ⟨r,_,select⟩:=linear_class (p:=3^n) (a:=u) (b:=c0/9) (t:=c/9) (by positivity) (unit.pow_left n)
  let a:=b0+3^q*r
  have initial : a%9=1 := admitted prec source (add_period b0 (3^q) r)
  refine ⟨q+n,a,by omega,initial,?_⟩
  intro L
  refine ⟨a+3^(q+n)*L,?_⟩
  intro B big addr
  have ab : a≤B := by omega
  obtain ⟨v,eqn⟩:=(Nat.modEq_iff_exists_eq_add ab).mp addr.symm
  have lv : L<v := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left (big.trans_eq eqn))
  let t:=r+3^n*v
  have larget : L<t := lv.trans_le ((Nat.le_mul_of_pos_left v (by positivity : 0<3^n)).trans (Nat.le_add_left _ _))
  have large : L<c0+9*u*t := larget.trans_le
    ((Nat.le_mul_of_pos_left t (by positivity : 0<9*u)).trans (Nat.le_add_left _ _))
  have parent : B=b0+3^q*t := by rw [eqn];dsimp only [a,t];rw [pow_add];ring
  have res := (select t).mpr (add_period r (3^n) v)
  have repr0:=Nat.mod_add_div c0 9
  have reprc:=Nat.mod_add_div c 9
  rw [child] at repr0
  rw [dc] at reprc
  have left : c0+9*u*t=1+9*(c0/9+u*t) := calc
    _=(1+9*(c0/9))+9*u*t := congrArg (fun x=>x+9*u*t) repr0.symm
    _=_ := by ring
  have final : c0+9*u*t ≡ c [MOD 3^(2+n)] := by
    rw [left,←reprc,pow_add,show (3:ℕ)^2=9 by decide]
    exact (res.mul_left' 9).add_left 1
  exact ⟨_,large,(smaller t).trans_eq parent.symm,final,parent ▸ steps t⟩

def clock : List Letter → ℕ
  | [] => 0
  | head::tail => head.clock+clock tail

def crossed : List Letter → Bool
  | [] => false
  | head::tail => Bool.xor head.crossed (crossed tail)

theorem clock_eq_sum (word : List Letter) : clock word=(word.map Letter.clock).sum := by
  induction word with
  | nil => rfl
  | cons h t ih => simp only [clock,List.map_cons,List.sum_cons,ih]

theorem crossed_iff (word : List Letter) : crossed word=true ↔ (word.countP Letter.crossed)%2=1 := by
  induction word with
  | nil => simp [crossed]
  | cons h t ih =>
    cases a : h.crossed <;> cases b : crossed t <;>
      simp [crossed,Bool.xor,a,b] at ih ⊢ <;> omega

/-- A witness retains each letter's own physical edge and each
intermediate parent's positivity, admission, and strict decrease. -/
inductive Path : List Letter → ℕ → ℕ → Prop where
  | nil (B : ℕ) : Path [] B B
  | cons {letter : Letter} {word : List Letter} {B C Y : ℕ}
      (positive : 0<C) (admitted : C%9=1) (smaller : C<B)
      (head : letter.edge B C) (tail : Path word C Y) : Path (letter::word) B Y

theorem Path.trace {word : List Letter} {B Y : ℕ} (path : Path word B Y) :
    Trace (clock word) (crossed word) B Y := by
  induction path with
  | nil => exact ⟨rfl,rfl⟩
  | @cons letter _ _ _ _ _ _ _ head _ ih => exact (letter.endpoints head).compose ih

theorem Path.coupled {word : List Letter} {B Y : ℕ} (path : Path word B Y) : Coupled B Y :=
  path.trace.coupled

theorem Path.length_bound {word : List Letter} {B Y : ℕ} (path : Path word B Y) :
    word.length+Y≤B := by
  induction path with
  | nil => simp
  | cons _ _ small _ _ ih => rw [List.length_cons];omega

/-- For fixed final digits, the whole word uses one ternary source
class. Every sufficiently large member realizes a genuine path for
every prescribed final size bound. -/
theorem realize (word : List Letter) (p c : ℕ) (prec : 2≤p) (phase : c%9=1) :
    ∃ s a : ℕ, 2 ≤ s ∧ a%9=1 ∧ ∀ L : ℕ, ∃ M : ℕ, ∀ B : ℕ, M<B → B ≡ a [MOD 3^s] →
      ∃ Y : ℕ, L<Y ∧ Y ≡ c [MOD 3^p] ∧ Path word B Y := by
  induction word with
  | nil =>
    exact ⟨p,c,prec,phase,fun L=>⟨L,fun B big mod=>⟨B,big,mod,.nil B⟩⟩⟩
  | cons letter rest ih =>
    obtain ⟨t,b,bt,ba,tail⟩:=ih
    obtain ⟨s,a,sa,ap,head⟩:=letter.lift t b bt ba
    refine ⟨s,a,sa,ap,?_⟩
    intro L
    obtain ⟨K,after⟩:=tail L
    obtain ⟨M,before⟩:=head K
    refine ⟨M,?_⟩
    intro B big phaseB
    obtain ⟨C,largeC,small,phaseC,e⟩:=before B big phaseB
    obtain ⟨Y,largeY,phaseY,path⟩:=after C largeC phaseC
    exact ⟨Y,largeY,phaseY,.cons (by omega) (admitted bt ba phaseC) small e path⟩

/-- Every word has arbitrarily large admitted inputs and terminal
children, with the two ordinary orbit equations at the summed clock. -/
theorem cofinal (word : List Letter) (p c : ℕ) (prec : 2≤p) (phase : c%9=1) (L : ℕ) :
    ∃ B Y, L<B ∧ B%9=1 ∧ L<Y ∧ Y ≡ c [MOD 3^p] ∧ Path word B Y ∧
      Trace (word.map Letter.clock).sum (crossed word) B Y := by
  obtain ⟨s,a,sa,ap,lift⟩:=realize word p c prec phase
  obtain ⟨M,all⟩:=lift L
  let t:=max M L+1
  let B:=a+3^s*t
  have addr : B ≡ a [MOD 3^s] := add_period a (3^s) t
  have bt : t≤B := (Nat.le_mul_of_pos_left t (by positivity : 0<3^s)).trans (Nat.le_add_left _ _)
  have biggest : M<B ∧ L<B := by dsimp only [t] at bt;omega
  obtain ⟨Y,large,final,path⟩:=all B biggest.1 addr
  exact ⟨B,Y,biggest.2,admitted sa ap addr,large,final,path,clock_eq_sum word ▸ path.trace⟩

#print axioms lift_progression
#print axioms realize
#print axioms cofinal
end CollatzConjecture.OriginalTernaryReturnWords
