import Collatz.Ledger.PowerPairedTariffCut

/-!
# A paired witness of the opposite colour

On a fixed progression start at a point known to have label P.
The leaves m and 2m+1 carry the opposite label. Each internal
paired call has a price given by one of the listed affine formulas.
A change of colour gives a reverse witness on that very list.
-/
namespace CollatzConjecture.PowerPairedReverse
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortTree (val same odd)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open PowerTritWalk (mul)
open PowerPairedMix (Tree)
open PowerPairedLists (Line pt)
set_option maxHeartbeats 5200000
set_option maxRecDepth 65000

structure Gap (P : ℕ → Prop) (v : ℕ) : Prop where
  odd : v%2=1
  start : ¬P v
  last : ¬P (3*v)
  middle : P (6*v+1)

abbrev Family := ℕ → ℕ → Prop
def menu (A B : ℕ) (L : List Line) : Family :=
  fun m v => ∃ j, m=val A B j ∧ ∃ c ∈ L, v=pt c j

def merge (F G : Family) : Family := fun m v => F m v ∨ G m v

def Solves (A B : ℕ) (F : Family) :=
  ∀ j (P : ℕ → Prop), Inv P → First P (val A B j) →
    ∃ v, F (val A B j) v ∧ 2*val A B j < v ∧ v≤144*val A B j ∧ Gap P v

def Root (A B a b : ℕ) :=
  decide ((a≤A ∧ 0<b ∧ b<B) ∨ (a=2*A ∧ b+1=2*B) ∨ (a=3*A ∧ b+1=3*B) ∨
    (a=3*A ∧ b=3*B) ∨ (a=3*A ∧ b=3*B+3))

def check (L : List Line) (A B : ℕ) : Tree → ℕ → ℕ → Bool
  | .L,a,b => decide ((a=A ∧ b=B) ∨ (a=2*A ∧ b=2*B+1))
  | .E p,a,b => check L A B p (2*a) (2*b)
  | .H p,a,b => decide (a%2=0 ∧ b%2=0) && check L A B p (a/2) (b/2)
  | .O p,a,b => decide (a%2=0 ∧ b%2=1) && check L A B p (3*a/2) ((3*b+1)/2)
  | .I p,a,b => decide (a%3=0 ∧ b%3=2) && check L A B p (2*a/3) ((2*b-1)/3)
  | .D _,_,_ | .F _ _,_,_ => false
  | .J p q,a,b =>
    decide (a%12=0 ∧ b%12=7 ∧ 2*A ≤ a/6 ∧ 2*B < b/6 ∧ a/6 ≤ 144*A ∧ b/6 ≤ 144*B ∧
      (a/6,b/6) ∈ L) && (check L A B p (a/6) (b/6) && check L A B q (3*(a/6)) (3*(b/6)))

variable {P : ℕ → Prop} {A B a b j m v r : ℕ} {L : List Line} {F G : Family}

theorem root (i : Inv P) (h : First P (val A B j)) (g : Root A B a b=true) :
    P (val a b j) := by
  have s:=PowerTriplingBand.at_first i h
  simp only [Root,decide_eq_true_eq] at g
  rcases g with ⟨l,p,q⟩|⟨rfl,q⟩|⟨rfl,q⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.earlier _ (by unfold val;omega)
      (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j l) q)
  · rw [show val (2*A) b j=2*val A B j-1 by unfold val;rw [mul_assoc,mul_add];omega]
    exact s.lower
  · rw [show val (3*A) b j=3*val A B j-1 by unfold val;rw [mul_assoc,mul_add];omega]
    exact s.prev
  · rw [mul]
    exact s.paid
  rw [show val (3*A) (3*B+3) j=3*val A B j+3 by unfold val;ring]
  exact s.last

theorem sound (p : Tree) (i : Inv P) (h : First P (val A B j))
    (pay : ∀ c ∈ L, pt c j%2=1 → 2*val A B j < pt c j → pt c j ≤ 144*val A B j →
      ¬P (pt c j) → ¬P (3*pt c j) → ¬P (6*pt c j+1))
    (g : check L A B p a b=true) : ¬P (val a b j) := by
  induction p generalizing a b with
  | L =>
    simp only [check,decide_eq_true_eq] at g
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.missing
    rw [show val (2*A) (2*B+1) j=2*val A B j+1 by unfold val;ring]
    exact (PowerTriplingBand.at_first i h).upper
  | E p ih =>
    rw [check] at g
    have f:=ih g
    rw [show val (2*a) (2*b) j=2*val a b j by unfold val;ring] at f
    exact fun v => f ((halves i _).mpr v)
  | H p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at g
    have e:=same a b (a/2) (b/2) 1 2 0 j (by omega) (by omega)
    simp only [one_mul,add_zero] at e
    rw [e]
    exact fun v => ih g.2 ((halves i _).mp v)
  | O p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at g
    have e:=same a b (3*a/2) ((3*b+1)/2) 3 2 1 j (by omega) (by omega)
    exact fun v => ih g.2 ((turn i (odd g.1.1 g.1.2 j) e).mp v)
  | I p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at g
    have e:=same (2*a/3) ((2*b-1)/3) a b 3 2 1 j (by omega) (by omega)
    exact fun v => ih g.2 ((turn i (odd (by omega) (by omega) j) e).mpr v)
  | D _ _ => simp [check] at g
  | F _ _ _ _ => simp [check] at g
  | J p q left right =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨u,v,c,d,t,e,z⟩,hp,hq⟩:=g
    have eq:=same (a/6) (b/6) a b 6 1 1 j (by omega) (by omega)
    rw [one_mul] at eq
    rw [← eq]
    have lo : 2*val A B j < val (a/6) (b/6) j := by
      rw [← mul]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j c) d
    have hi : val (a/6) (b/6) j ≤ 144*val A B j := PowerPairedMix.rate (e:=0) t (by omega) j
    apply pay _ z (odd (by omega) (by omega) j) lo hi (left hp)
    unfold pt
    rw [←mul]
    exact right hq

theorem leaf (a b : ℕ) (p : Tree) (g : Root A B a b=true) (t : check L A B p a b=true) :
    Solves A B (menu A B L) := by
  intro j P i h
  by_contra no
  refine sound p i h ?_ t (root i h g)
  intro c l o x y s r q
  exact no ⟨_,⟨j,rfl,c,l,rfl⟩,x,y,o,s,r,q⟩

theorem split2 (x : Solves (2*A) B F) (y : Solves (2*A) (A+B) G) :
    Solves A B (merge F G) := by
  intro j
  obtain ⟨k,e⟩:∃ k, j=2*k ∨ j=2*k+1 := ⟨j/2,by omega⟩
  rcases e with rfl|rfl
  · rw [show val A B (2*k)=val (2*A) B k by unfold val;ring]
    intro P i h
    obtain ⟨a,d,f⟩:=x k P i h
    exact ⟨a,.inl d,f⟩
  rw [show val A B (2*k+1)=val (2*A) (A+B) k by unfold val;ring]
  intro P i h
  obtain ⟨a,d,f⟩:=y k P i h
  exact ⟨a,.inr d,f⟩

#print axioms root
#print axioms sound
#print axioms leaf
#print axioms split2
end CollatzConjecture.PowerPairedReverse
