import Collatz.Ledger.PowerPairedBoth

/-!
# Disjoint lists for the two-premise rule

Every proof needs a violation in its own list of affine indices.
The lists can even be separated after arbitrary powers of three.
All guards are checked at the intercept as well as the slope.
-/
namespace CollatzConjecture.PowerPairedLists
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerBoundaryQuartet (halves)
open PowerSixShort (turn)
open PowerShortTree (val odd same)
open PowerTritWalk (mul)
open PowerPairedMix (Tree)
set_option maxHeartbeats 5400000
set_option maxRecDepth 65000

abbrev Line := ℕ × ℕ
def pt (c : Line) (j : ℕ) := val c.1 c.2 j

def Credit (P : ℕ → Prop) (m j : ℕ) (L : List Line) :=
  ∀ c ∈ L, pt c j%2=1 → m ≤ pt c j → pt c j ≤ 144*m →
    P (pt c j) → P (3*pt c j) → P (6*pt c j+1)

def check (L : List Line) (A B : ℕ) : Tree → ℕ → ℕ → Bool
  | .L,a,b => decide (a ≤ A ∧ 0<b ∧ b<B)
  | .E p,a,b => check L A B p (2*a) (2*b)
  | .H p,a,b => decide (a%2=0 ∧ b%2=0) && check L A B p (a/2) (b/2)
  | .O p,a,b => decide (a%2=0 ∧ b%2=1) && check L A B p (3*a/2) ((3*b+1)/2)
  | .I p,a,b => decide (a%3=0 ∧ b%3=2) && check L A B p (2*a/3) ((2*b-1)/3)
  | .D _,_,_ => false
  | .F p q,a,b =>
    decide (a%2=0 ∧ b%2=1) &&
      (check L A B p (a/2) (b/2) && check L A B q (2*a) (2*b+1))
  | .J p q,a,b =>
    decide (a%12=0 ∧ b%12=7 ∧ A ≤ a/6 ∧ B ≤ b/6 ∧ a/6 ≤ 144*A ∧ b/6 ≤ 144*B ∧ (a/6,b/6) ∈ L) &&
      (check L A B p (a/6) (b/6) && check L A B q (3*(a/6)) (3*(b/6)))

variable {P : ℕ → Prop} {A B a b j m n r s k : ℕ} {L R : List Line}

theorem sound (p : Tree) (i : Inv P) (f : First P (val A B j))
    (l : Credit P (val A B j) j L) (h : check L A B p a b=true) :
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
    obtain ⟨⟨u,v,c,d,s,t,y⟩,hp,hq⟩:=h
    have e:=same (a/6) (b/6) a b 6 1 1 j (by omega) (by omega)
    rw [one_mul] at e
    rw [← e]
    have a₀ : val A B j ≤ val (a/6) (b/6) j :=
      Nat.add_le_add (Nat.mul_le_mul_right j c) d
    have b₀ : val (a/6) (b/6) j ≤ 144*val A B j := PowerPairedMix.rate (e:=0) s t j
    apply l (a/6,b/6) y (odd (by omega) (by omega) j) a₀ b₀ (left hp)
    change P (3*val (a/6) (b/6) j)
    rw [←mul]
    exact right hq


def Apart (r s : ℕ) := ∀ k : ℕ, 3^k*r≠s ∧ 3^k*s≠r

def sep (k : ℕ) (a b : Line) :=
  decide (k*a.1 ≤ b.1 ∧ k*a.2 < b.2 ∨ b.1 ≤ k*a.1 ∧ b.2 < k*a.2)

def allsep (L R : List Line) :=
  L.all fun a => R.all fun b =>
    [1,3,9,27,81].all fun k => sep k a b && sep k b a

theorem sep_ne {c d : Line} (h : sep k c d=true) (j : ℕ) :
    k*pt c j≠pt d j := by
  unfold pt
  rw [← mul]
  simp only [sep,decide_eq_true_eq] at h
  rcases h with h|h
  · exact ne_of_lt (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j h.1) h.2)
  exact ne_of_gt (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j h.1) h.2)

theorem apart {c d : Line} (h : allsep L R=true) (l : c∈L) (r : d∈R)
    (a : m < pt c j) (b : pt c j ≤ 144*m)
    (x : m < pt d j) (y : pt d j ≤ 144*m) : Apart (pt c j) (pt d j) := by
  intro k
  by_cases t : k<5
  · have mem : (3:ℕ)^k∈[1,3,9,27,81] := by interval_cases k <;> decide
    unfold allsep at h
    have g:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ l) _ r) _ mem
    simp only [Bool.and_eq_true] at g
    exact ⟨sep_ne g.1 j,sep_ne g.2 j⟩
  have u : 243 ≤ (3:ℕ)^k :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (show 5 ≤ k by omega)
  have v:=Nat.mul_le_mul_right (pt c j) u
  have w:=Nat.mul_le_mul_right (pt d j) u
  constructor <;> omega

theorem hit (p : Tree) (i : Inv P) (f : First P (val A B j))
    (h : check L A B p A B=true) :
    ∃ c ∈ L, val A B j < pt c j ∧ pt c j ≤ 144*val A B j ∧ Missing P (pt c j) := by
  by_contra no
  apply f.missing (sound p i f _ h)
  intro c l oddity low high first last
  by_contra n
  have ne : val A B j ≠ pt c j := fun e => f.missing (e.symm ▸ first)
  exact no ⟨c,l,lt_of_le_of_ne low ne,high,oddity,first,n,last⟩

abbrev Family := ℕ → ℕ → ℕ → Prop

def menu (A B : ℕ) (L R : List Line) : Family := fun m x y =>
  ∃ j, m=val A B j ∧ (∃ c ∈ L, x=pt c j) ∧ (∃ d ∈ R, y=pt d j)

def merge (F G H : Family) : Family := fun m x y => F m x y ∨ G m x y ∨ H m x y

structure Good (P : ℕ → Prop) (m x y : ℕ) : Prop where
  low₁ : m < x
  high₁ : x ≤ 144*m
  miss₁ : Missing P x
  low₂ : m < y
  high₂ : y ≤ 144*m
  miss₂ : Missing P y
  separate : Apart x y

def Solves (A B : ℕ) (F : Family) :=
  ∀ j (P : ℕ → Prop), Inv P → First P (val A B j) →
    ∃ x y, F (val A B j) x y ∧ Good P (val A B j) x y

theorem leaf (p q : Tree) (h : check L A B p A B=true) (g : check R A B q A B=true)
    (s : allsep L R=true) : Solves A B (menu A B L R) := by
  intro j P i f
  obtain ⟨a,l,u,v,w⟩:=hit p i f h
  obtain ⟨b,r,e,t,z⟩:=hit q i f g
  exact ⟨_,_,⟨j,rfl,⟨a,l,rfl⟩,⟨b,r,rfl⟩⟩,u,v,w,e,t,z,apart s l r u v e t⟩

theorem split3 {F G H : Family} (x : Solves (3*A) B F) (y : Solves (3*A) (A+B) G)
    (z : Solves (3*A) (2*A+B) H) : Solves A B (merge F G H) := by
  intro j
  obtain ⟨k,h⟩:∃ k, j=3*k ∨ j=3*k+1 ∨ j=3*k+2 := ⟨j/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · rw [show val A B (3*k)=val (3*A) B k by unfold val;ring]
    intro P i f
    obtain ⟨a,b,u,v⟩:=x k P i f
    exact ⟨a,b,Or.inl u,v⟩
  · rw [show val A B (3*k+1)=val (3*A) (A+B) k by unfold val;ring]
    intro P i f
    obtain ⟨a,b,u,v⟩:=y k P i f
    exact ⟨a,b,Or.inr (Or.inl u),v⟩
  rw [show val A B (3*k+2)=val (3*A) (2*A+B) k by unfold val;ring]
  intro P i f
  obtain ⟨a,b,u,v⟩:=z k P i f
  exact ⟨a,b,Or.inr (Or.inr u),v⟩

#print axioms sound
#print axioms apart
#print axioms hit
#print axioms leaf
#print axioms split3
end CollatzConjecture.PowerPairedLists
