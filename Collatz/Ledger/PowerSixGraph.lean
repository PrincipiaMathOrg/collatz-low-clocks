import Collatz.Ledger.PowerSixOrder

/-!
# Physical contacts available at a sixfold comparison

Meetings have independently bounded clocks. An earlier comparison can
be used in either direction. The price below the outer buyer and the
induction interval on odd indices are kept separate.
-/
namespace CollatzConjecture.PowerSixGraph
open PowerPairTransfer (Inv)
open PowerSixOrder (Below interval fallback survives)
open PowerBoundaryQuartet (halves)
open PowerWindowCenter (moved)
open PowerSixBand (First)
open PowerHitMoment (Quick)
set_option maxRecDepth 65000
set_option maxHeartbeats 86000000

variable {P : ℕ → Prop} {x y z u b k m h d : ℕ}

def Cheap (u x : ℕ) : Prop :=
  0 < x ∧ (9*x+1 < 8*u ∨ (x < u ∧ x%48≠15))

def Meet (h x y : ℕ) := ∃ i ≤ h, ∃ j ≤ h, shortcutStep^[i] x=shortcutStep^[j] y

def Path (u h : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, x, y => Meet h x y
  | d+1, x, y => Meet h x y ∨ ∃ v < u, v%2=1 ∧
      ((Meet h x v ∧ Path u h d (6*v+1) y) ∨ (Meet h x (6*v+1) ∧ Path u h d v y))

def Exposed (b k h d u y z : ℕ) : Prop :=
  ¬Quick 7 z ∧
  (∀ i ≤ h, b < k*shortcutStep^[i] z ∧ 8*u ≤ 9*shortcutStep^[i] z+1) ∧
  ¬Path u h d z y ∧
  ∀ x, (Cheap u x ∨ (0 < x ∧ k*x ≤ b)) → ¬Path u h d z x

def Funds (P : ℕ → Prop) (b k : ℕ) : Prop := ∀ x, 0 < x → ¬P x → b < k*x

theorem funds (f : First P m) (p : b < k*m) : Funds P b k := by
  intro x pos no
  have r : m≤x := by
    by_contra! e
    exact no (f.earlier _ pos e)
  exact p.trans_le (Nat.mul_le_mul_left _ r)

theorem cheap (inv : Inv P) (one : P 1) (low : Below P u) (q : Cheap u x) : P x := by
  rcases q with ⟨p,a|⟨r,e⟩⟩
  · exact interval inv one low p a
  by_cases o : x%2=1
  · have l : Below P x := fun v j s => low v j (s.trans r)
    by_contra z
    exact e (fallback inv one l o z).1
  rw [show x=2*(x/2) by omega]
  exact (halves inv _).mpr (interval inv one low (by omega) (by omega))

theorem meet (inv : Inv P) (a : Meet h x y) : P x ↔ P y := by
  obtain ⟨i,_,j,_,e⟩:=a
  exact (moved inv x i).trans (e.symm ▸ (moved inv y j).symm : P (shortcutStep^[i] x) ↔ P y)

theorem walk (inv : Inv P) (low : Below P u) (a : Path u h d x y) : P x ↔ P y := by
  induction d generalizing x with
  | zero => exact meet inv a
  | succ d ih =>
    rw [Path] at a
    rcases a with j|⟨v,s,o,⟨p,q⟩|⟨p,q⟩⟩
    · exact meet inv j
    · exact (meet inv p).trans ((low v o s).trans (ih q))
    exact (meet inv p).trans ((low v o s).symm.trans (ih q))

theorem unavoidable (inv : Inv P) (one : P 1) (low : Below P u)
    (wallet : Funds P b k) (p : 0 < z) (no : ¬P z) (i : ℕ) :
    b < k*shortcutStep^[i] z ∧ 8*u ≤ 9*shortcutStep^[i] z+1 :=
  ⟨wallet _ (PowerHitMoment.pos p i) (fun a => no ((moved inv _ i).mpr a)),
    survives inv one low p no i⟩

theorem slow (inv : Inv P) (one : P 1) (low : Below P u)
    (odd : u%2=1) (p : 0 < z) (no : ¬P z) (bd : z≤6*u+1) : ¬Quick 7 z := by
  rintro ⟨i,a,e,pos,c,_⟩
  have q:=survives inv one low p no i
  rw [e] at q
  have r : 1 < a := by
    by_contra! l
    have f:=moved inv z i
    rw [e,show a=1 by omega] at f
    exact no (f.mpr one)
  have t : u≤8 := by omega
  interval_cases u <;> omega

theorem exposed (inv : Inv P) (one : P 1) (low : Below P u)
    (wallet : Funds P b k) (odd : u%2=1) (pos : 0 < z) (bd : z≤6*u+1)
    (yes : P y) (no : ¬P z) : Exposed b k h d u y z := by
  refine ⟨slow inv one low odd pos no bd,fun i _ => unavoidable inv one low wallet pos no i,
    fun w => no ((walk inv low w).mpr yes),?_⟩
  intro x a w
  apply no
  apply (walk inv low w).mpr
  rcases a with q|⟨p,l⟩
  · exact cheap inv one low q
  by_contra t
  exact (wallet _ p t).not_ge l

#print axioms funds
#print axioms cheap
#print axioms meet
#print axioms walk
#print axioms unavoidable
#print axioms slow
#print axioms exposed
end CollatzConjecture.PowerSixGraph
