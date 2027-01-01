import Collatz.Ledger.PowerPairedDownWall

/-!
# A high Missing index outside the paired ray

No down or up step is needed. The affine certificate has one possible
price above 24m. At a paired low with m ≤ 3x the witness must be on a
different ray from u, so its upper price applies even to c.
-/
namespace CollatzConjecture.PowerPairedOffRay24
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortTree (val same odd)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open PowerTritWalk (mul)
open PowerPairedGaps (Data U)
open PowerPairedUnit (one_mod two_mod large_seed)
set_option maxHeartbeats 6500000
set_option maxRecDepth 64000

open PowerPairedDownWall (Tree)
open PowerShortWitness (Missing)

def Window (m r : ℕ) : Prop :=
  m≤r ∧ (r<24*m ∨ 81*r=2048*m+615) ∧ (3*r<64*m+63 ∨ r%64≠21)

def test (A B a b : ℕ) : Bool :=
  decide (A≤a ∧ B≤b ∧
    ((a≤24*A ∧ b<24*B) ∨ (81*a=2048*A ∧ 81*b=2048*B+615)) ∧
    ((3*a≤64*A ∧ 3*b<64*B+63) ∨ (a%64=0 ∧ b%64≠21)))

theorem usable {A B a b : ℕ} (h : test A B a b=true) (j : ℕ) :
    Window (val A B j) (val a b j) := by
  simp only [test,decide_eq_true_eq] at h
  obtain ⟨l,r,t,u⟩:=h
  refine ⟨Nat.add_le_add (Nat.mul_le_mul_right j l) r,?_,?_⟩
  · rcases t with ⟨p,q⟩|⟨p,q⟩
    · left
      have g:=Nat.mul_le_mul_right j p
      rw [mul_assoc] at g
      unfold val
      omega
    right
    exact (same A B a b 2048 81 615 j p.symm q.symm).symm
  rcases u with ⟨p,q⟩|⟨p,q⟩
  · left
    have g:=Nat.mul_le_mul_right j p
    rw [mul_assoc,mul_assoc] at g
    unfold val
    omega
  right
  unfold val
  rw [Nat.add_mod,Nat.mul_mod,p]
  simpa using q

structure Grant (P : ℕ → Prop) (m : ℕ) : Prop where
  one : ∀ n, n%3=1 → n ≤ 2*m → P n
  two : ∀ n, n%3=2 → 2*n ≤ 3*m → P n
  pair : ∀ r, r%2=1 → Window m r → P r → P (3*r) → P (6*r+1)

def check (A B : ℕ) : Tree → ℕ → ℕ → Bool
  | .L,a,b => decide (a ≤ A ∧ 0<b ∧ b<B)
  | .E p,a,b => check A B p (2*a) (2*b)
  | .H p,a,b => decide (a%2=0 ∧ b%2=0) && check A B p (a/2) (b/2)
  | .O p,a,b => decide (a%2=0 ∧ b%2=1) && check A B p (3*a/2) ((3*b+1)/2)
  | .I p,a,b => decide (a%3=0 ∧ b%3=2) && check A B p (2*a/3) ((2*b-1)/3)
  | .N,a,b => decide (a%3=0 ∧ b%3=1 ∧ a≤2*A ∧ b≤2*B)
  | .T,a,b => decide (a%3=0 ∧ b%3=2 ∧ 2*a≤3*A ∧ 2*b≤3*B)
  | .D _,_,_ => false
  | .F p q,a,b =>
    decide (a%2=0 ∧ b%2=1) &&
      (check A B p (a/2) (b/2) && check A B q (2*a) (2*b+1))
  | .J p q,a,b =>
    (decide (a%12=0 ∧ b%12=7) && test A B (a/6) (b/6)) &&
      (check A B p (a/6) (b/6) && check A B q (3*(a/6)) (3*(b/6)))

variable {P : ℕ → Prop} {A B a b j : ℕ}

theorem sound (p : Tree) (i : Inv P) (f : First P (val A B j))
    (l : Grant P (val A B j)) (h : check A B p a b=true) :
    P (val a b j) := by
  induction p generalizing a b with
  | L =>
    simp only [check,decide_eq_true_eq] at h
    exact f.earlier _ (by unfold val;omega)
      (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j h.1) h.2.2)
  | E p ih =>
    rw [check] at h
    have q:=ih h
    rw [show val (2*a) (2*b) j=2*val a b j by unfold val;ring] at q
    exact (halves i _).mp q
  | H p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have e:=same a b (a/2) (b/2) 1 2 0 j (by omega) (by omega)
    simp only [one_mul,add_zero] at e
    rw [e]
    exact (halves i _).mpr (ih h.2)
  | O p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have e:=same a b (3*a/2) ((3*b+1)/2) 3 2 1 j (by omega) (by omega)
    exact (turn i (odd h.1.1 h.1.2 j) e).mpr (ih h.2)
  | I p ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    have e:=same (2*a/3) ((2*b-1)/3) a b 3 2 1 j (by omega) (by omega)
    exact (turn i (odd (by omega) (by omega) j) e).mp (ih h.2)
  | N =>
    simp only [check,decide_eq_true_eq] at h
    apply l.one
    · unfold val
      rw [Nat.add_mod,Nat.mul_mod,h.1,h.2.1]
      simp
    exact PowerPairedMix.rate (e:=0) h.2.2.1 h.2.2.2 j
  | T =>
    simp only [check,decide_eq_true_eq] at h
    apply l.two
    · unfold val
      rw [Nat.add_mod,Nat.mul_mod,h.1,h.2.1]
      simp
    exact PowerPairedMix.pay (e:=0) h.2.2.1 h.2.2.2 j
  | D _ _ => simp [check] at h
  | F p q left right =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨s,t⟩,hp,hq⟩:=h
    rcases PowerSixTriple.triple i (odd s t j) with f|f
    · have e:=same (a/2) (b/2) a b 2 1 1 j (by omega) (by omega)
      rw [one_mul] at e
      apply f.mpr
      rw [show val a b j/2=val (a/2) (b/2) j by omega]
      exact left hp
    apply f.mpr
    rw [show 2*val a b j+1=val (2*a) (2*b+1) j by unfold val;ring]
    exact right hq
  | J p q left right =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨u,v⟩,t⟩,hp,hq⟩:=h
    have e:=same (a/6) (b/6) a b 6 1 1 j (by omega) (by omega)
    rw [one_mul] at e
    rw [← e]
    apply l.pair _ (odd (by omega) (by omega) j) (usable t j) (left hp)
    rw [←mul]
    exact right hq

def Solves (A B : ℕ) :=
  ∀ j (P : ℕ → Prop), PowerPairTransfer.Inv P → First P (val A B j) →
    Grant P (val A B j) → False

theorem leaf (p : Tree) (h : check A B p A B=true) : Solves A B :=
  fun _ _ i f l => f.missing (sound p i f l h)

theorem high (p : Tree) (h : check A B p (2*A) (2*B+1)=true) : Solves A B := by
  intro j P i f l
  apply PowerSixTriple.double_bad i f
  rw [show 2*val A B j+1=val (2*A) (2*B+1) j by unfold val;ring]
  exact sound p i f l h

theorem split2 (x : Solves (2*A) B) (y : Solves (2*A) (A+B)) : Solves A B := by
  intro j
  obtain ⟨k,h⟩:∃ k, j=2*k ∨ j=2*k+1 := ⟨j/2,by omega⟩
  rcases h with rfl|rfl
  · rw [show val A B (2*k)=val (2*A) B k by unfold val;ring]
    exact x k
  rw [show val A B (2*k+1)=val (2*A) (A+B) k by unfold val;ring]
  exact y k

theorem split3 (x : Solves (3*A) B) (y : Solves (3*A) (A+B))
    (z : Solves (3*A) (2*A+B)) : Solves A B := by
  intro j
  obtain ⟨k,h⟩:∃ k, j=3*k ∨ j=3*k+1 ∨ j=3*k+2 := ⟨j/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · rw [show val A B (3*k)=val (3*A) B k by unfold val;ring]
    exact x k
  · rw [show val A B (3*k+1)=val (3*A) (A+B) k by unfold val;ring]
    exact y k
  rw [show val A B (3*k+2)=val (3*A) (2*A+B) k by unfold val;ring]
  exact z k

variable {s : Data} {x : ℕ}

theorem force (root : Solves 48 15) (d : U s) (w : s.m≤3*s.w) :
    ∃ r, Window s.m r ∧ Missing s.P r := by
  by_contra no
  have i:=d.frame.inv
  have f:=d.frame.first
  have early : PowerPairedHeight.Early s.P s.w := PowerPairedThird.early
  have good : PowerShortWitness.Missing s.P s.w :=
    ⟨d.prices.odd, .start (.inl rfl),
     d.bad (.inr (.inr ⟨s.w,.inl rfl,rfl⟩)), .last (.inl rfl)⟩
  have seed:=large_seed i f early good w
  have g : Grant s.P s.m := by
    constructor
    · intro n u l
      exact one_mod i f early u (by unfold PowerPairedUnit.edge;omega)
    · intro n u l
      exact two_mod i f u (by unfold PowerPairedUnit.next;omega)
    intro r o e a b
    exact Classical.byContradiction fun z => no ⟨r,e,⟨o,a,z,b⟩⟩
  obtain ⟨j,e⟩ : ∃ j, val 48 15 j = s.m := ⟨s.m/48,by unfold val;omega⟩
  have h:=root j s.P
  rw [e] at h
  exact h i f g

theorem lower {r : ℕ} (_d : U s) (h : Window s.m r) (g : Missing s.P r) : s.u ≤ r :=
  le_of_not_gt fun l => g.middle (.join g.odd (.inr ⟨h.1,.inl l⟩) g.start g.last)

theorem alone {r : ℕ} (d : U s) (h : Window s.m r) (g : Missing s.P r)
    (u : s.u=64*x+21) (p : s.m≤3*x) : s.c≤r := by
  have l:=lower d h g
  obtain ⟨a,b,c⟩:=h
  have off : PowerPairedLists.Off s.u r := by
    intro k e
    cases k with
    | zero =>
      rw [pow_zero,one_mul] at e
      omega
    | succ k =>
      have j:=Nat.le_mul_of_pos_left s.u (by positivity : 0<3^k)
      rw [pow_succ',mul_assoc] at e
      omega
  exact le_of_not_gt fun q => g.middle
    (.join g.odd (.inr ⟨a,.inr ⟨off,q⟩⟩) g.start g.last)

theorem costs {r : ℕ} (d : U s) (h : Window s.m r) (g : Missing s.P r) :
    81*s.u ≤ 2048*s.m+615 ∧
    (24*s.m≤ s.u → 81*r=2048*s.m+615 ∧ s.m%81=12 ∧ r%64=55) := by
  have l:=lower d h g
  have e:=h.2.1
  refine ⟨by omega,fun a => ?_⟩
  have v : 81*r=2048*s.m+615 := by omega
  have q : s.m%81=12 := by
    have y : s.m=81*(74*r-1871*s.m-562)+12 := by omega
    omega
  have y : r=64*(1568*s.m+470-62*r)+55 := by omega
  exact ⟨v,q,by omega⟩

#print axioms usable
#print axioms sound
#print axioms force
#print axioms alone
#print axioms costs
end CollatzConjecture.PowerPairedOffRay24
