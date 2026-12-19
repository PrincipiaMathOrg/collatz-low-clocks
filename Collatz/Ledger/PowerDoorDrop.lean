import Collatz.Ledger.PowerDoorFocus

/-!
# Independent descents on the three signed arms

A drop meets the same arm after dividing its index by any positive
power of two. The two divisions in a left comparison need not be
the same. The right comparison needs only the C drop. The turn
comparison needs only the A drop from twice its own parameter.
-/
namespace CollatzConjecture.PowerDoorDrop
open PowerCofactorJoins (A B C left right turn first second third first_iff second_iff third_iff)
open PowerCofactorPaths (Door)
open PowerDoorTree (grade gradeL gradeR gradeT)
open PowerDoorFocus (rank lower)
open Row314SmallerTransfers (Meets)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

variable {P : ℕ → Prop} {u v w k d x y : ℕ}

def Drop (F : ℕ → ℕ) (u : ℕ) :=
  ∃ k w, 0 < w ∧ u=2*(2^k*w) ∧ Meets (F u) (F w)

theorem connect (f : ∀ P : ℕ → Prop, Inv P → (P x ↔ P y)) : Meets x y := by
  have i : Inv (Meets x) := by
    intro n
    constructor
    · rintro ⟨j,t,h⟩
      refine ⟨j+1,t,?_⟩
      rw [Function.iterate_succ_apply',h]
      rw [←Function.iterate_succ_apply' shortcutStep t n,Function.iterate_succ_apply]
    rintro ⟨j,t,h⟩
    exact ⟨j,t+1,by rw [Function.iterate_succ_apply,h]⟩
  exact (f _ i).mp ⟨0,0,rfl⟩

def Ladder (P : ℕ → Prop) (u : ℕ) :=
  (∀ v, 0 < v → v ≤ u → Q P (left v)) ∧ (∀ v, 0 < v → 2*v ≤ u → Q P (turn v))

theorem ladder_down (h : Ladder P u) (b : v ≤ u) : Ladder P v :=
  ⟨fun _ p a => h.1 _ p (a.trans b),fun _ p a => h.2 _ p (a.trans b)⟩

theorem ladder (i : Inv P) (h : Ladder P (2^k*w)) (p : 0 < w) :
    (P (A (2^k*w)) ↔ P (A w)) ∧ (P (B (2^k*w)) ↔ P (A w)) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul] at h ⊢
    exact ⟨Iff.rfl,first i p (h.1 w p le_rfl)⟩
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h ⊢
    have a : 0 < 2^k*w := by positivity
    have b:=ih (ladder_down h (by omega))
    have t:=(third i a (h.2 _ a le_rfl)).trans b.1
    exact ⟨(first i (by omega) (h.1 _ (by omega) le_rfl)).symm.trans t,t⟩

theorem stops (i : Inv P) (h : Ladder P u) (p : 0 < w) (e : u=2^k*w) :
    (P (A u) ↔ P (A w)) ∧ (P (B u) ↔ P (A w)) := by
  subst u
  exact ladder i h p

theorem doorL (p : 0 < v) : Door (left v) := ⟨v,p,.inl rfl⟩
theorem doorR (p : 0 < v) : Door (right v) := ⟨v,p,.inr (.inl rfl)⟩
theorem doorT (p : 0 < v) : Door (turn v) := ⟨v,p,.inr (.inr rfl)⟩

theorem before_left (p : 0 < v) (l : Below rank P (left (2*v))) : Ladder P v := by
  constructor
  · intro w a b
    apply lower (doorL (by omega)) l (doorL a)
    rw [gradeL a,gradeL (by omega)]
    unfold left
    omega
  intro w a b
  apply lower (doorL (by omega)) l (doorT a)
  rw [gradeT a,gradeL (by omega)]
  unfold left turn
  omega

theorem before_turn (p : 0 < u) (l : Below rank P (turn u)) :
    Ladder P u ∧ Q P (left (2*u)) := by
  have f (w : ℕ) (a : 0 < w) (b : w ≤ 2*u) : Q P (left w) := by
    apply lower (doorT p) l (doorL a)
    rw [gradeL a,gradeT p]
    unfold left turn
    omega
  refine ⟨⟨fun v a b => f v a (by omega),?_⟩,f _ (by omega) le_rfl⟩
  intro w a b
  apply lower (doorT p) l (doorT a)
  rw [gradeT a,gradeT p]
  unfold turn
  omega

theorem before_right (p : 0 < u) (l : Below rank P (right u)) :
    Ladder P u ∧ ∀ v, 0 < v → v < u → Q P (right v) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro w a b
    apply lower (doorR p) l (doorL a)
    rw [gradeL a,gradeR p]
    unfold left right
    omega
  · intro w a b
    apply lower (doorR p) l (doorT a)
    rw [gradeT a,gradeR p]
    unfold turn right
    omega
  intro w a b
  apply lower (doorR p) l (doorR a)
  rw [gradeR a,gradeR p]
  unfold right
  omega

theorem pay_left (f : Drop A u) (g : Drop B u) (i : Inv P)
    (l : Below rank P (left u)) : Q P (left u) := by
  obtain ⟨k,w,p,rfl,m⟩:=f
  obtain ⟨j,z,q,b,n⟩:=g
  have a : 0 < 2^k*w := by positivity
  have h:=before_left a l
  have c:=(ladder i h p).1
  have d:=(stops i h q (show 2^k*w=2^j*z by omega))
  apply (first_iff i (by omega)).mpr
  exact (meet_labels i n).trans ((first i q (h.1 _ q (by
    have:=Nat.le_mul_of_pos_left z (show 0 < 2^j by positivity)
    omega))).trans (d.1.symm.trans (c.trans (meet_labels i m).symm)))

theorem pay_turn (f : Drop A (2*u)) (i : Inv P)
    (l : Below rank P (turn u)) : Q P (turn u) := by
  obtain ⟨k,w,p,e,m⟩:=f
  have a : 0 < 2^k*w := by positivity
  have b : 0 < u := by omega
  obtain ⟨h,q⟩:=before_turn b l
  have c:=stops i h p (show u=2^k*w by omega)
  exact (third_iff i b).mpr ((first i (by omega) q).trans ((meet_labels i m).trans c.1.symm))

theorem pay_right (f : Drop C u) (i : Inv P)
    (l : Below rank P (right u)) : Q P (right u) := by
  obtain ⟨k,w,p,rfl,m⟩:=f
  have a:=Nat.le_mul_of_pos_left w (show 0 < 2^k by positivity)
  obtain ⟨h,q⟩:=before_right (by omega) l
  have c:=stops i h p (show 2*(2^k*w)=2^(k+1)*w by rw [pow_succ',mul_assoc])
  apply (second_iff i (by omega)).mpr
  exact (meet_labels i m).trans ((second i p (q _ p (by omega))).trans
    ((first i p (h.1 _ p (by omega))).trans c.2.symm))

def Unpaid (d : ℕ) :=
  (∀ u, d=left u → Drop A u → ¬Drop B u) ∧
  (∀ u, d=turn u → ¬Drop A (2*u)) ∧
  (∀ u, d=right u → ¬Drop C u)

theorem unpaid (a : Active rank d) : Unpaid d := by
  obtain ⟨_,P,i,l,no⟩:=a
  exact ⟨fun _ e f g => no (e.symm ▸ pay_left f g i (e ▸ l)),
    fun _ e f => no (e.symm ▸ pay_turn f i (e ▸ l)),
    fun _ e f => no (e.symm ▸ pay_right f i (e ▸ l))⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, PowerDoorFocus.Demand d → Unpaid d → Below rank ReachesOne d → Q ReachesOne d := by
  rw [PowerDoorFocus.open_steps_iff]
  exact ⟨fun f d h _ => f d h,fun f d h => f d h (unpaid (PowerDoorFocus.exact_demand.mpr h))⟩

#print axioms connect
#print axioms ladder
#print axioms before_right
#print axioms pay_left
#print axioms pay_turn
#print axioms pay_right
#print axioms open_steps_iff
end CollatzConjecture.PowerDoorDrop
