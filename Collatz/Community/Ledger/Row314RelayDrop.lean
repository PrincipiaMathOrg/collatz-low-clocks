import Collatz.Community.Ledger.Row314RelayPhase
import Collatz.Community.Ledger.Row314RelayAim

/-!
The descending direction at 20 forces the direct jump on all units.
At 1117 a pair of contacts produces the other direction higher up.
-/
namespace CollatzConjecture.Row314RelayDrop
open Row314CriticalTransfer (Inv)
open Row314RelayLattice (F AtE exchange)
open Row314RelayPositive (double_pow pair_pow unit_pow)
open Row314RelayPhase (Two Line root_line Near clock2 clock6 clock13 offsets binary lift)
open Row314RelayInterval (contact)
set_option maxRecDepth 45000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 8192

def Down (P : ℕ → Prop) := ∀ v, F P (6*v) → F P v
def Steady (P : ℕ → Prop) (m : ℕ) := ∀ v, AtE P (m*v)

variable {P : ℕ → Prop} {v x y w n m : ℕ}

theorem lower (i : Inv P) (d : Down P) (v : ℕ) : F P (27*v) → F P (6*v) := by
  have a:=exchange i (9*v)
  rw [show 4*(9*v)=6*(6*v) by omega,show 3*(9*v)=27*v by omega] at a
  exact fun p => d _ (a.mpr p)

theorem reduce (i : Inv P) (d : Down P) (v : ℕ) : F P (27*v) → F P v :=
  fun p => d _ (lower i d _ p)

theorem descend (i : Inv P) (d : Down P) (r x : ℕ) :
    P (1+4194304*(8^r*x)) → F P x := by
  intro a
  have q : F P (8^r*x):=(pair_pow i 11 _).mp a
  clear a
  induction r with
  | zero => simpa using q
  | succ r ih =>
    rw [pow_succ',Nat.mul_assoc] at q
    have e:=exchange i (2*(8^r*x))
    rw [show 4*(2*(8^r*x))=8*(8^r*x) by omega,
        show 3*(2*(8^r*x))=6*(8^r*x) by omega] at e
    exact ih (d _ (e.mp q))

theorem jump (i : Inv P) (d : Down P) (u : x%3≠0) : P x → F P x := by
  obtain ⟨k,w,b,e,h⟩:=Row314RelayPhase.align u
  intro a
  have v : F P (729*w) := by
    unfold F
    rw [show 1+177147*(729*w)=2^k*x by rw [←e];ring]
    exact (double_pow i _ _).mpr a
  rw [show 729*w=27*(27*w) by omega] at v
  have w2 : F P (162*w) := by
    rw [show 162*w=6*(27*w) by omega]
    exact lower i d _ v
  have w6:=reduce i d _ v
  have w13:=reduce i d _ w6
  rcases offsets b with ⟨r,rfl⟩|⟨r,rfl⟩|⟨r,rfl⟩
  · rw [binary 2] at e
    exact descend i d r x ((clock2 i h.2 e).mp w2)
  · rw [binary 6] at e
    exact descend i d r x ((clock6 i h.2 e).mp w6)
  rw [binary 13] at e
  exact descend i d r x ((clock13 i h.2 e).mp w13)

theorem peak (i : Inv P) (d : Down P) (v : ℕ) :
    F P (59049*v) → F P (9*(59049*v)) := by
  have l : P (1117+105553116266496*v) ↔ P (1+10460353203*v) :=
    contact (x:=⟨1117,105553116266496⟩) (y:=⟨1,10460353203⟩)
      (i:=45) (j:=0) i (by decide +kernel) v
  have h : P (197873200+18698417887260966912*v) ↔ P (1+94143178827*v) :=
    contact (x:=⟨197873200,18698417887260966912⟩) (y:=⟨1,94143178827⟩)
      (i:=45) (j:=0) i (by decide +kernel) v
  have a:=jump i d (show (1117+105553116266496*v)%3≠0 by omega)
  unfold F at a ⊢
  rw [show 1+177147*(1117+105553116266496*v)=197873200+18698417887260966912*v
      by ring] at a
  rw [show 177147*(59049*v)=10460353203*v by ring,
      show 177147*(9*(59049*v))=94143178827*v by ring]
  exact fun p => h.mp (a (l.mpr p))

theorem steady (i : Inv P) (d : Down P) (a : ∀ v, F P (m*v) → F P (9*(m*v))) :
    Steady P m := by
  intro v
  constructor
  · intro p
    have z:=a v p
    have b:=a (9*v)
    have c:=a (9*(9*v))
    rw [Nat.mul_left_comm m 9 v] at b
    rw [Nat.mul_left_comm m 9 (9*v),Nat.mul_left_comm m 9 v] at c
    have t:=c (b z)
    rw [show 9*(9*(9*(m*v)))=27*(27*(m*v)) by ring] at t
    exact lower i d _ (reduce i d _ t)
  exact d _

theorem line (h : Steady P m) (v : ℕ) : Line P (m*v) := by
  intro j
  rw [Nat.mul_left_comm (27^j) m v]
  constructor
  · exact h _
  rw [Nat.mul_left_comm 6 m]
  exact h _

theorem tail (i : Inv P) (d : Down P) : Steady P 59049 :=
  steady i d (peak i d)

theorem small (i : Inv P) (h : Steady P 59049) (r x : ℕ) :
    P (1+4194304*(8^r*(2^20*x))) ↔ F P (59049*x) := by
  rw [show 4194304*(8^r*(2^20*x))=2^(2*21)*(8^r*x) by ring]
  apply (pair_pow i 21 _).trans
  have z:=lift i (line h x) r
  rw [Nat.mul_left_comm (8^r) 59049 x] at z
  unfold F at z ⊢
  rw [show 3^21*(8^r*x)=177147*(59049*(8^r*x)) by ring]
  exact z.symm

theorem identify (i : Inv P) (h : Steady P 59049) (u : x%3≠0) :
    P x ↔ F P (59049*x) := by
  obtain ⟨k,w,b,e⟩:=Row314RelayAim.turn_to (y:=1) (unit_pow u 20) (by decide) 35 26
  have r : 1+129140163*(59049*w)=2^k*(2^20*x) := by
    rw [e]
    ring
  have p : Near (59049*w) := by
    unfold Near
    rw [r]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) b) _
  have z : P x ↔ F P (729*(59049*w)) := by
    unfold F
    rw [show 1+177147*(729*(59049*w))=2^k*(2^20*x) by rw [←r];ring]
    exact ((double_pow i k _).trans (double_pow i 20 x)).symm
  have l:=line h w
  have a : Two P (59049*w) := by simpa using l 0
  have y : Two P (27*(59049*w)) := by simpa using l 1
  obtain ⟨t,f,c⟩:=root_line i a y
  apply z.trans
  rcases offsets b with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · rw [binary 2] at r
    exact c.trans ((clock2 i p r).trans (small i h j x))
  · rw [binary 6] at r
    exact f.trans ((clock6 i p r).trans (small i h j x))
  rw [binary 13] at r
  exact t.trans ((clock13 i p r).trans (small i h j x))

theorem terminal (i : Inv P) (d : Down P) (u : x%3≠0) :
    P x ↔ F P (9^5*x) :=
  identify i (tail i d) u

theorem five (i : Inv P) (d : Down P) (u : x%3≠0)
    (a : ∀ k : ℕ, k<5 → F P (9^k*x) → F P (9*(9^k*x))) : P x ↔ F P x := by
  refine ⟨jump i d u,fun p => (terminal i d u).mpr ?_⟩
  have z (k : ℕ) (m : k≤5) : F P (9^k*x) := by
    induction k with
    | zero => simpa using p
    | succ k ih =>
      rw [pow_succ',Nat.mul_assoc]
      exact a k (by omega) (ih (by omega))
  exact z 5 le_rfl

#print axioms lower
#print axioms reduce
#print axioms descend
#print axioms jump
#print axioms peak
#print axioms steady
#print axioms line
#print axioms tail
#print axioms small
#print axioms identify
#print axioms terminal
#print axioms five
end CollatzConjecture.Row314RelayDrop
