import Collatz.Ledger.PowerPositiveClasses
import Collatz.Ledger.PowerNearWindow

/-!
# Exact positive comparisons from the actual signed left ray

At shift zero, L(2804+2^281 w) is an ordinary comparison of
the two positive phases with the same displacement 3^170 w.
Only one earlier left grant is needed. No bound on w is used
in the kernel check of the affine identity.
-/
namespace CollatzConjecture.PowerLeftAdjacent
open PowerLeftFocus (Prior cost toll strict_iff)
open PowerCofactorJoins (left right turn)
open PowerLeftWalk (edge)
open PowerPositivePair (pair)
open PowerDoorFocus (lower rank)
open PowerDoorTree (gradeL gradeR gradeT)
open PowerCofactorPaths (Door)
open ThreeHeightSixGateCertificates (Form endpoint value)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private label endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 1800000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192

def ask (w : ℕ) := 2804+2^281*w
def Near (P : ℕ → Prop) (w : ℕ) := P (1+3^170*w) ↔ P (2+3^170*w)

private def lo : Form := ⟨3^40*2804-1,2^281*3^40⟩
private def hi : Form := ⟨3^42*2804-5,2^281*3^42⟩

private def evaluate : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,n,m => (n,m)
  | j+1,n,m => if n%2=0 then evaluate j (n/2) m
      else evaluate j ((3*n+1)/2) (3*m)

private theorem eval_eq (j n m : ℕ) :
    evaluate j n m=(shortcutStep^[j] n,shortcutSlope j n*m) := by
  induction j generalizing n m with
  | zero => simp [evaluate,shortcutSlope]
  | succ j ih =>
    rw [evaluate,Function.iterate_succ_apply,shortcutSlope]
    simp only [shortcutStep,Nat.even_iff]
    split
    · rw [ih,one_mul]
    rw [ih]
    congr 1
    ring

private theorem check {n m a b : ℕ} (j : ℕ) (e : evaluate j n m=(a,b)) :
    endpoint ⟨n,2^j*m⟩ j=⟨a,b⟩ := by
  rw [eval_eq] at e
  unfold endpoint
  dsimp only
  rw [Nat.mul_div_cancel_left _ (by positivity)]
  exact congrArg (fun z : ℕ × ℕ => (⟨z.1,z.2⟩ : Form)) e

private theorem lower_eq : endpoint lo 281=⟨1,3^170⟩ :=
  check 281 (by decide +kernel)

private theorem upper_eq : endpoint hi 281=⟨2,3^170⟩ :=
  check 281 (by decide +kernel)

variable {P : ℕ → Prop} {u d t w N : ℕ}

theorem identity (i : Inv P) (w : ℕ) : Q P (left (ask w)) ↔ Near P w := by
  have f:=label i 281 (value lo w)
  have g:=label i 281 (value hi w)
  rw [endpoint_value _ _ _ (by exact dvd_mul_right _ _),lower_eq] at f
  rw [endpoint_value _ _ _ (by exact dvd_mul_right _ _),upper_eq] at g
  have e : value lo w+1=3^40*ask w := by unfold value lo ask;dsimp;omega
  have h : 9*value lo w+4=value hi w := by unfold value lo hi;dsimp;omega
  rw [PowerLeftRay.pair i (by unfold ask;omega) e,h]
  exact iff_congr f g

theorem grant (i : Inv P) (l : Prior P 0 N) (b : ask w<N) : Near P w := by
  apply (identity i w).mp
  simpa only [edge,pow_zero,one_mul] using l _ (by unfold ask;omega) b

theorem at_door (e : d=left u ∨ d=turn u ∨ d=right u) (p : 0<u)
    (l : Below rank P d) : Prior P 0 u := by
  intro v y z
  rw [edge,pow_zero,one_mul]
  have c : Door (left v) := ⟨v,y,.inl rfl⟩
  rcases e with rfl|rfl|rfl
  · apply lower ⟨u,p,.inl rfl⟩ l c
    rw [gradeL p,gradeL y]
    unfold left
    omega
  · apply lower ⟨u,p,.inr (.inr rfl)⟩ l c
    rw [gradeT p,gradeL y]
    unfold left turn
    omega
  apply lower ⟨u,p,.inr (.inl rfl)⟩ l c
  rw [gradeR p,gradeL y]
  unfold left right
  omega

theorem fits (p : 0<w) (e : 3^42*u=21+16*(4^(180+t)*w)) :
    ask (3^(10+t)*w)<u := by
  have a : 3^t*w ≤ 4^t*w :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have g : 0 < 4^t*w := by positivity
  have b : 3^42*(2804+2^281*3^10)<16*4^180 := by decide +kernel
  apply (Nat.mul_lt_mul_left (by positivity : 0<3^42)).mp
  rw [e,pow_add 4]
  calc
    _ ≤ 3^42*((2804+2^281*3^10)*(4^t*w)) := by
      apply Nat.mul_le_mul_left
      unfold ask
      rw [pow_add 3,Nat.add_mul,mul_assoc (3^10),mul_assoc (2^281)]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ g)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a))
    _ = 3^42*(2804+2^281*3^10)*(4^t*w) := by rw [mul_assoc (3^42)]
    _ < 16*4^180*(4^t*w) := Nat.mul_lt_mul_of_pos_right b g
    _ ≤ _ := by rw [mul_assoc 16,←mul_assoc (4^180)];exact Nat.le_add_left _ _

theorem pos (e : 3^42*u=21+16*(4^(180+t)*w)) : 0<u := by
  apply Nat.pos_of_ne_zero
  intro z
  rw [z,mul_zero] at e
  exact (by positivity : 0<21+16*(4^(180+t)*w)).ne e

theorem return_pair (p : 0<w) (e : 3^42*u=21+16*(4^(180+t)*w))
    (i : Inv P) (l : Prior P 0 u) : Q P (left u) := by
  have f:=grant i l (fits p e)
  unfold Near at f
  rw [←mul_assoc,←pow_add,show 170+(10+t)=180+t by omega] at f
  have z:=pos e
  have g:=pair (k:=0) i z e
  rw [edge,pow_zero,one_mul] at g
  apply g.mpr
  rw [show 2+3^(180+t)*w-1=1+3^(180+t)*w by omega]
  exact f.symm

theorem strict (p : 0<w) (e : 3^42*u=21+16*(4^(180+t)*w)) :
    cost 0 u < toll 0 u := by
  apply (strict_iff 0 (pos e)).mpr
  intro P i l
  rw [edge,pow_zero,one_mul]
  exact return_pair p e i l

theorem all_offsets (p : 0<w) (e : 3^42*u=21+16*(4^(180+t)*w))
    (i : Inv P) (l : Below rank P (left u)) : Q P (left u) :=
  return_pair p e i (at_door (.inl rfl) (pos e) l)

#print axioms identity
#print axioms grant
#print axioms at_door
#print axioms fits
#print axioms strict
#print axioms all_offsets
end CollatzConjecture.PowerLeftAdjacent
