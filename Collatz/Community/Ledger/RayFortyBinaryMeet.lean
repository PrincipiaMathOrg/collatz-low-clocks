import Collatz.Ledger.MixedResiduesMore
namespace CollatzConjecture.RayFortyBinaryMeet
open private shortcutStep_add_double from Collatz.Ledger.MixedResiduesMore

set_option maxRecDepth 50000
set_option maxHeartbeats 80000000

abbrev Pair := ℕ × ℕ
def val (f : Pair) (t : ℕ) := f.1+f.2*t
def advance (f : Pair) (d : ℕ) : Pair :=
  let a := val f d
  if a%2=0 then (a/2,f.2) else ((3*a+1)/2,3*f.2)

private theorem move (f : Pair) (d t : ℕ) :
    shortcutStep (val f (d+2*t))=val (advance f d) t := by
  have eq : val f (d+2*t)=val f d+2*(f.2*t) := by unfold val;ring
  rw [eq,shortcutStep_add_double]
  by_cases ev : val f d%2=0
  · have evenA : Even (val f d) := Nat.even_iff.mpr ev
    simp only [advance,ev,ite_true]
    change shortcutStep (val f d)+(if Even (val f d) then 1 else 3)*(f.2*t)=val f d/2+f.2*t
    rw [show shortcutStep (val f d)=val f d/2 from if_pos evenA,if_pos evenA,Nat.one_mul]
  · have oddA : ¬Even (val f d) := fun p=>ev (Nat.even_iff.mp p)
    simp only [advance,ev,ite_false]
    change shortcutStep (val f d)+(if Even (val f d) then 1 else 3)*(f.2*t)=(3*val f d+1)/2+(3*f.2)*t
    rw [show shortcutStep (val f d)=(3*val f d+1)/2 from if_neg oddA,if_neg oddA,Nat.mul_assoc]

structure State where
  l0 : Pair
  l1 : Pair
  r0 : Pair
  r1 : Pair

def step (s : State) (d : ℕ) : State :=
  ⟨advance s.l0 d,advance s.l1 d,advance s.r0 d,advance s.r1 d⟩

/-- 0, 1 and 2 allow respectively zero, one and both of the funded comparisons. -/
def hit (k : ℕ) (s : State) : Bool := decide (
    s.l0=s.r0 ∨ (1≤k ∧ (s.l0=s.r1 ∨ s.l1=s.r0)) ∨ (2≤k ∧ s.l1=s.r1))

def test (k : ℕ) : ℕ → State → ℕ → Bool
  | 0,s,_ => hit k s
  | h+1,s,r => hit k s || test k h (step s (r%2)) (r/2)

def initial : State := ⟨(40125677255,31381059609),(9750539572964,7625597484987),
  (120377031761,94143178827),(361131095294,282429536481)⟩

def covered (h t : ℕ) : Bool := test 2 h initial (t%2^h)

def Models (s : State) (P : ℕ → Prop) (t : ℕ) (L R : Prop) : Prop :=
  (L ↔ P (val s.l0 t)) ∧ (L ↔ P (val s.l1 t)) ∧
  (R ↔ P (val s.r0 t)) ∧ (R ↔ P (val s.r1 t))

private theorem found {P : ℕ → Prop} {L R} {k s t}
    (ok : hit k s=true) (m : Models s P t L R) : L ↔ R := by
  obtain ⟨la,lb,ra,rb⟩:=m
  rcases of_decide_eq_true ok with h | ⟨_,h|h⟩ | ⟨_,h⟩
  · exact la.trans (h ▸ ra.symm)
  · exact la.trans (h ▸ rb.symm)
  · exact lb.trans (h ▸ ra.symm)
  · exact lb.trans (h ▸ rb.symm)

private theorem push {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    {L R} {s : State} {d t : ℕ} (m : Models s P (d+2*t) L R) :
    Models (step s d) P t L R := by
  have same (f : Pair) : P (val f (d+2*t)) ↔ P (val (advance f d) t) := by
    rw [←move];exact inv _
  obtain ⟨a,b,c,e⟩ := m
  exact ⟨a.trans (same _),b.trans (same _),c.trans (same _),e.trans (same _)⟩

theorem sound {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    {L R} {k : ℕ} (h : ℕ) {s : State} (r u : ℕ) (ok : test k h s r=true)
    (m : Models s P (r+2^h*u) L R) : L ↔ R := by
  induction h generalizing s r u with
  | zero => exact found ok m
  | succ h ih =>
    change (hit k s || test k h (step s (r%2)) (r/2)) = true at ok
    rcases Bool.or_eq_true_iff.mp ok with now | later
    · exact found now m
    · have decomp : r+2^(h+1)*u=r%2+2*(r/2+2^h*u) := by
        have hu := Nat.mod_add_div r 2
        rw [Nat.mul_add, pow_succ, Nat.mul_right_comm (2^h) 2 u, Nat.mul_comm (2^h*u) 2]
        omega
      rw [decomp] at m
      exact ih (r/2) u later (push inv m)

private theorem twenty : test 2 8 initial 20=true := by decide +kernel

theorem family20 (u : ℕ) : covered 8 (20+256*u)=true := by
  unfold covered
  change test 2 8 initial ((20+256*u)%256)=true
  rw [show (20+256*u)%256=20 by omega]
  exact twenty

#print axioms sound
#print axioms family20
end CollatzConjecture.RayFortyBinaryMeet
