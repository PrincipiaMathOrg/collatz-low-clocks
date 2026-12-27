import Collatz.Ledger.PowerCofactorRank

/-!
# Recursing on the three families of cofactor comparisons

The T buyer of R(2187u) is larger than R(2187u). We charge each R
nine times its physical address and each other buyer eight times its
address. All steps then decrease, even for arbitrarily large u.
-/
namespace CollatzConjecture.PowerDoorTree
open PowerCofactorJoins (A B C left right turn first second third first_iff
  second_iff third_iff a_cycle b_cycle c_cycle)
open PowerCofactorPaths (Door)
open ThreeLowPairRank (Q)
open Row314CriticalTransfer (Inv)
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

variable {u v d w x y z : ℕ} {P : ℕ → Prop}

theorem turnCall (inv : Inv P) (p : 0<u) (l : Q P (left (6*u)))
    (t : Q P (turn (2*u))) (r : Q P (left (4*u))) : Q P (turn (3*u)) := by
  apply (third_iff inv (by omega : 0<3*u)).mpr
  have a:=a_cycle inv (by omega : 0<2*u)
  have b:=third inv (by omega) t
  norm_num [←Nat.mul_assoc] at a b ⊢
  exact (first inv (by omega) l).trans (a.trans
    ((first inv (by omega) r).symm.trans (b.trans (a_cycle inv p).symm)))

theorem rightCall (inv : Inv P) (p : 0<u) (r : Q P (right (2048*u)))
    (t : Q P (turn (1024*u))) (l : Q P (left (1536*u))) :
    Q P (right (2187*u)) := by
  apply (second_iff inv (by omega : 0<2187*u)).mpr
  have a:=a_cycle inv (by omega : 0<512*u)
  have b:=third inv (by omega) t
  have m:=b_cycle inv (by omega : 0<192*u)
  have n:=b_cycle inv (by omega : 0<216*u)
  have k:=b_cycle inv (by omega : 0<243*u)
  norm_num [←Nat.mul_assoc] at a b m n k
  exact (c_cycle inv p).trans ((second inv (by omega) r).trans
    (b.trans (a.symm.trans ((first inv (by omega) l).symm.trans
      (m.symm.trans (n.symm.trans k.symm))))))

inductive Children : ℕ → ℕ → ℕ → ℕ → Prop where
  | t (u : ℕ) (p : 0<u) : Children (turn (3*u)) (left (6*u)) (turn (2*u)) (left (4*u))
  | r (u : ℕ) (p : 0<u) : Children (right (2187*u)) (right (2048*u)) (turn (1024*u)) (left (1536*u))

def Cut (d : ℕ) := ∃ x y z, Children d x y z

def grade (d : ℕ) := if d % 2359296 = 1482130 then 9*d else 8*d

theorem gradeL (p : 0<u) : grade (left u)=8*left u := by
  unfold grade left
  rw [ite_eq_right (by omega)]

theorem gradeT (p : 0<u) : grade (turn u)=8*turn u := by
  unfold grade turn
  rw [ite_eq_right (by omega)]

theorem gradeR (p : 0<u) : grade (right u)=9*right u := by
  unfold grade right
  rw [ite_eq_left (by omega)]

theorem Children.smaller (c : Children v x y z) :
    grade x<grade v ∧ grade y<grade v ∧ grade z<grade v := by
  cases c with
  | t u p =>
    rw [gradeL (by omega), gradeT (by omega), gradeT (by omega), gradeL (by omega)]
    unfold left turn
    omega
  | r u p =>
    rw [gradeR (by omega), gradeR (by omega), gradeT (by omega), gradeL (by omega)]
    unfold left turn right
    omega

theorem Children.doors (c : Children v x y z) :
    Door v ∧ Door x ∧ Door y ∧ Door z := by
  cases c with
  | t u p =>
    exact ⟨⟨3*u,by omega,.inr (.inr rfl)⟩,⟨6*u,by omega,.inl rfl⟩,
      ⟨2*u,by omega,.inr (.inr rfl)⟩,⟨4*u,by omega,.inl rfl⟩⟩
  | r u p =>
    exact ⟨⟨2187*u,by omega,.inr (.inl rfl)⟩,⟨2048*u,by omega,.inr (.inl rfl)⟩,
      ⟨1024*u,by omega,.inr (.inr rfl)⟩,⟨1536*u,by omega,.inl rfl⟩⟩

theorem Children.pay (c : Children v x y z) (i : Inv P) :
    Q P x → Q P y → Q P z → Q P v := by
  cases c with
  | t _ p => exact turnCall i p
  | r _ p => exact rightCall i p

theorem door (c : Cut d) : Door d := by
  obtain ⟨_,_,_,h⟩:=c
  exact h.doors.1

inductive Ends : ℕ → ℕ → Prop where
  | done {v : ℕ} : Door v → ¬Cut v → Ends v v
  | more {v x y z w d : ℕ} : Children v x y z → (w=x ∨ w=y ∨ w=z) → Ends w d → Ends v d

theorem Ends.spec (h : Ends v d) : Door d ∧ ¬Cut d ∧ grade d≤grade v := by
  induction h with
  | done a b => exact ⟨a,b,le_rfl⟩
  | more c e _ ih =>
    refine ⟨ih.1,ih.2.1,ih.2.2.trans ?_⟩
    obtain ⟨l,m,r⟩:=c.smaller
    rcases e with rfl|rfl|rfl <;> omega

theorem Ends.bound (h : Ends v d) : 8*d≤9*v := by
  have b:=h.spec.2.2
  unfold grade at b
  split_ifs at b <;> omega

theorem solve {v : ℕ} (i : Inv P) (a : Door v) (all : ∀ d, Ends v d → Q P d) : Q P v := by
  by_cases cut : Cut v
  · obtain ⟨x,y,z,c⟩:=cut
    obtain ⟨_,a,b,e⟩:=c.doors
    have l:=c.smaller.1
    have m:=c.smaller.2.1
    have r:=c.smaller.2.2
    exact c.pay i
      (solve i a (fun _ h => all _ (.more c (.inl rfl) h)))
      (solve i b (fun _ h => all _ (.more c (.inr (.inl rfl)) h)))
      (solve i e (fun _ h => all _ (.more c (.inr (.inr rfl)) h)))
  exact all v (.done a cut)
termination_by grade v
decreasing_by all_goals assumption

/-- L(9u) is the same physical address as T(4u). -/
theorem duplicate (u : ℕ) : left (9*u)=turn (4*u) := by
  unfold left turn
  omega

def Primitive (d : ℕ) := ∃ u, 0<u ∧
  ((d=left u ∧ ¬9 ∣ u) ∨ (d=turn u ∧ ¬3 ∣ u) ∨ (d=right u ∧ ¬2187 ∣ u))

theorem primitive (a : Door d) (h : ¬Cut d) : Primitive d := by
  have t : ∀ u, 0<u → d=turn u → ¬3 ∣ u := by
    rintro _ p e ⟨u,rfl⟩
    apply h
    rw [e]
    exact ⟨_,_,_,.t u (by omega)⟩
  obtain ⟨u,p,b⟩:=a
  rcases b with e|e|e
  · by_cases k : 9 ∣ u
    · obtain ⟨w,rfl⟩:=k
      rw [duplicate] at e
      exact ⟨4*w,by omega,.inr (.inl ⟨e,t _ (by omega) e⟩)⟩
    exact ⟨u,p,.inl ⟨e,k⟩⟩
  · refine ⟨u,p,.inr (.inr ⟨e,?_⟩)⟩
    rintro ⟨w,rfl⟩
    apply h
    rw [e]
    exact ⟨_,_,_,.r w (by omega)⟩
  exact ⟨u,p,.inr (.inl ⟨e,t _ p e⟩)⟩

#print axioms turnCall
#print axioms rightCall
#print axioms Children.smaller
#print axioms Ends.bound
#print axioms solve
#print axioms primitive
end CollatzConjecture.PowerDoorTree
