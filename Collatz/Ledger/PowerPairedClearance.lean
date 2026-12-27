import Collatz.Ledger.PowerPairedPanel

/-!
# Three strict payments from the price of an earlier paired call

At the four exceptional intercepts the ordinary minimum has neither
of the three residues that could give equality. The branch data come
from P056, restricted to 15 modulo 48 and checked in this module's
tree language. The extra congruence is checked on each full line.
-/
namespace CollatzConjecture.PowerPairedClearance
open PowerPairedHeight (Early)
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortTree (val same odd)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open PowerTritWalk (mul)
open PowerPairedMix (Tree)
set_option maxHeartbeats 4700000
set_option maxRecDepth 65000

def Bound (m w : ℕ) : Prop :=
  81*w+225 < 2048*m ∨
    (81*w ≤ 2048*m+1407 ∧ (m%81=30 ∨ m%81=48 ∨ m%81=63))

abbrev Guard (A B a b : ℕ) :=
  81*a ≤ 2048*A ∧
  (81*b+225 < 2048*B ∨
    (81*b ≤ 2048*B+1407 ∧ A%81=0 ∧ (B%81=30 ∨ B%81=48 ∨ B%81=63)))

variable {P : ℕ → Prop} {A B a b j m w n : ℕ}

theorem enough (t : Guard A B a b) (j : ℕ) :
    Bound (val A B j) (val a b j) := by
  obtain ⟨s,t⟩:=t
  have g:=Nat.mul_le_mul_right j s
  rw [mul_assoc,mul_assoc] at g
  unfold Bound val
  rcases t with t|⟨t,h,p⟩
  · exact .inl (by omega)
  have r : (A*j+B)%81=B%81 := by
    rw [Nat.add_mod,Nat.mul_mod,h]
    simp
  exact .inr ⟨by omega,by omega⟩

theorem strict (h : Bound m w)
    (c : 2048*n=81*w+81 ∨ 2048*n=81*w+225) : n < m := by
  unfold Bound at h
  rcases c with c|c
  · obtain ⟨u,eq⟩ : ∃ u, n=81*u := ⟨177*n-7*w-7,by omega⟩
    have : n%81=0 := by omega
    omega
  obtain ⟨u,eq⟩ : ∃ u, n=81*u+45 := ⟨177*n-7*w-20,by omega⟩
  have : n%81=45 := by omega
  omega

theorem earlier (h : Bound m w) (c : 2048*n+303=81*w) : n < m := by
  unfold Bound at h
  obtain ⟨u,eq⟩ : ∃ u, n=81*u+15 := ⟨177*n+26-7*w,by omega⟩
  have : n%81=15 := by omega
  omega

def check (A B : ℕ) : Tree → ℕ → ℕ → Bool
  | .L,a,b => decide (a ≤ A ∧ 0<b ∧ b<B)
  | .E p,a,b => check A B p (2*a) (2*b)
  | .H p,a,b => decide (a%2=0 ∧ b%2=0) && check A B p (a/2) (b/2)
  | .O p,a,b => decide (a%2=0 ∧ b%2=1) && check A B p (3*a/2) ((3*b+1)/2)
  | .I p,a,b => decide (a%3=0 ∧ b%3=2) && check A B p (2*a/3) ((2*b-1)/3)
  | .D _,_,_ => false
  | .F p q,a,b =>
    decide (a%2=0 ∧ b%2=1) &&
      (check A B p (a/2) (b/2) && check A B q (2*a) (2*b+1))
  | .J p q,a,b =>
    decide (a%12=0 ∧ b%12=7 ∧ Guard A B (a/6) (b/6)) &&
      (check A B p (a/6) (b/6) && check A B q (3*(a/6)) (3*(b/6)))


theorem sound (p : Tree) (i : Inv P) (f : First P (val A B j))
    (l : Early P w) (no : ¬Bound (val A B j) w) (h : check A B p a b=true) :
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
    obtain ⟨⟨u,v,g⟩,hp,hq⟩:=h
    have e:=same (a/6) (b/6) a b 6 1 1 j (by omega) (by omega)
    rw [one_mul] at e
    rw [← e]
    have lt : val (a/6) (b/6) j < w := by
      have bd:=enough g j
      unfold Bound at bd no
      omega
    apply l _ (odd (by omega) (by omega) j) lt (left hp)
    rw [←mul]
    exact right hq

def Solves (A B : ℕ) :=
  ∀ j (P : ℕ → Prop), Inv P → First P (val A B j) →
    ∀ w, Early P w → Bound (val A B j) w

theorem leaf (p : Tree) (h : check A B p A B=true) : Solves A B :=
  fun _ _ i f _ l => by
    by_contra no
    exact f.missing (sound p i f l no h)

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

#print axioms enough
#print axioms strict
#print axioms earlier
#print axioms sound
#print axioms leaf
#print axioms split2
#print axioms split3
end CollatzConjecture.PowerPairedClearance
