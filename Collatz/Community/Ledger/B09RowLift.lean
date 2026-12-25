import Collatz.Community.Ledger.B09DescentCore

/-! Exact transport of a family of earlier comparisons under a binary split.
    The real line through (J+a,c) of slope s/d must already be positive
    and strictly below the B09 bound at J. This extra affine check is needed
    for the reverse implication. No claim that all possible rows have it. -/
namespace CollatzConjecture.B09RowLift
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 4200000

def Room (J a d c s : ℕ) : Prop :=
  0 < d ∧ 0 < s ∧ s ≤ 294912*d ∧ a*s < c*d ∧ c*d < a*s + b9 J*d

def ClassOK (c s : ℕ) : Prop :=
  (c%144=91 ∧ s%144=0) ∨ ((c%288=82 ∨ c%288=244) ∧ s%288=0)

def Row (J a d c s : ℕ) : Prop := Room J a d c s ∧ ClassOK c s

theorem usable {P : ℕ → Prop} {J a d c s : ℕ}
    (h : Row J a d c s) (t : ℕ) (paid : Paid P (b9 (J+a+d*t))) :
    P (c+s*t) ↔ P (9*(c+s*t)-1) := by
  rcases h with ⟨⟨hd,_,cap,lo,hi⟩,cl⟩
  have hc : 0 < c := by
    by_contra! f
    have : c=0 := by omega
    rw [this,zero_mul] at lo
    omega
  have bound : c < b9 J + 294912*a := by
    by_contra! f
    nlinarith only [hi,Nat.mul_le_mul_right d f,Nat.mul_le_mul_left a cap]
  apply paid _ (by omega)
  · rcases cl with ⟨h1,h2⟩|⟨h1|h1,h2⟩
    · exact Or.inl (test_mod _ _ _ _ _ h1 h2)
    · exact Or.inr (Or.inr (test_mod _ _ _ _ _ h1 h2))
    · exact Or.inr (Or.inl (test_mod _ _ _ _ _ h1 h2))
  · have e := Nat.mul_le_mul_right t cap
    unfold b9 at bound ⊢
    rw [Nat.mul_assoc] at e
    omega

theorem room_iff (J a d c s e : ℕ) :
    Room J (a+d*e) (2*d) (c+s*e) (2*s) ↔ Room J a d c s := by
  unfold Room
  have low : (a+d*e)*(2*s) < (c+s*e)*(2*d) ↔ a*s < c*d := by
    constructor <;> intro h <;> nlinarith only [h]
  have high : (c+s*e)*(2*d) < (a+d*e)*(2*s)+b9 J*(2*d) ↔ c*d < a*s+b9 J*d := by
    constructor <;> intro h <;> nlinarith only [h]
  rw [low,high]
  omega

theorem inherit_row {J a d c s : ℕ} (h : Row J a d c s) {e : ℕ} (bit : e<2) :
    Row J (a+d*e) (2*d) (c+s*e) (2*s) := by
  refine ⟨(room_iff _ _ _ _ _ _).mpr h.1,?_⟩
  have cl := h.2
  unfold ClassOK at cl ⊢
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;> simp only [mul_zero,mul_one] <;> omega

def Boundary (c s : ℕ) : Prop :=
  (c%144=91 ∧ s%288=144) ∨ ((c%288=82 ∨ c%288=244) ∧ s%576=288)

theorem origin {J a d z v e : ℕ} (bit : e<2)
    (h : Row J (a+d*e) (2*d) z v) :
    Boundary z v ∨ ∃ c s, z=c+s*e ∧ v=2*s ∧ Row J a d c s := by
  obtain ⟨s,rfl⟩ : ∃ s : ℕ, v=2*s := by
    have cl := h.2
    unfold ClassOK at cl
    exact ⟨v/2,by omega⟩
  have pos : s*e < z := by
    by_contra! w
    have lo := h.1.2.2.2.1
    nlinarith only [lo,Nat.mul_le_mul_right d w,Nat.zero_le (a*s)]
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le pos.le
  rw [Nat.add_comm] at hc
  subst z
  by_cases b : Boundary (c+s*e) (2*s)
  · exact Or.inl b
  refine Or.inr ⟨c,s,rfl,rfl,(room_iff _ _ _ _ _ _).mp h.1,?_⟩
  have cl := h.2
  unfold Boundary at b
  unfold ClassOK at cl ⊢
  rcases (show e=0 ∨ e=1 by omega) with rfl|rfl <;>
    simp only [mul_zero,mul_one] at b cl <;> omega

def push (b : ℕ) (x : Form) : Form :=
  let u := x.1+x.2*b
  if u%2=0 then (u/2,x.2) else ((3*u+1)/2,3*x.2)

theorem transport (x : Form) (b t : ℕ) :
    shortcutStep (value x (b+2*t)) = value (push b x) t := by
  rcases x with ⟨a,s⟩
  unfold value push
  dsimp only
  rw [show a+s*(b+2*t)=a+s*b+2*(s*t) by ring]
  split
  · rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    dsimp
    omega
  · rw [shortcutStep_of_mod_two_eq_one (by omega)]
    dsimp
    rw [Nat.mul_assoc]
    omega

theorem propagate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (x y : Form) (b t : ℕ) (h : P (value x (b+2*t)) ↔ P (value y (b+2*t))) :
    P (value (push b x) t) ↔ P (value (push b y) t) := by
  rw [← transport,← transport,← inv,← inv]
  exact h

#print axioms usable
#print axioms inherit_row
#print axioms origin
#print axioms propagate
end CollatzConjecture.B09RowLift
