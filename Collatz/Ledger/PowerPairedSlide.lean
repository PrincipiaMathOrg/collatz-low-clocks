import Collatz.Ledger.PowerPairedPanel
import Collatz.Ledger.ShortcutBlockTransport

/-!
# Earlier paired calls along the inverse branch of the negative five cycle

Every step replaces a positive parameter 9d by 8d. A paid point
strictly inside such a chain can always use a join, since the fork
selects one of its two neighbours. The endpoint at the large end is
unchanged. This proof uses invariance only on the natural numbers.
-/
namespace CollatzConjecture.PowerPairedSlide
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
open PowerPairedHeight (Early Allowed Derive Win)
open PowerShortWitness (Missing)
open PowerAdjacentRules (Slot)
open PowerLeftRay (iterate)
set_option maxHeartbeats 5400000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {d w m j k t n r q b x z u v h : ℕ} {s : Slot → ℕ}

theorem half (i : Inv P) {a : ℕ} (e : a=2*n) : P a ↔ P n := e.symm ▸ halves i n

theorem move (i : Inv P) (p : 0<d) :
    P (6*(8*d-1)+1) ↔ P (6*(9*d-1)+1) := by
  apply (turn i (y:=72*d-7) (by omega) (by omega)).trans
  apply (turn i (y:=108*d-10) (by omega) (by omega)).trans
  exact half i (by omega)

theorem triple (i : Inv P) (p : 0<d) : P (3*(8*d-1)) ↔ P (9*d-1) := by
  apply (turn i (y:=36*d-4) (by omega) (by omega)).trans
  apply (half i (n:=18*d-2) (by omega)).trans
  exact half i (by omega)

theorem high (i : Inv P) (p : 0<d) : P (8*d-1) ↔ P (2*(9*d-1)+1) := by
  apply (turn i (y:=12*d-1) (by omega) (by omega)).trans
  exact turn i (by omega) (by omega)

theorem low (i : Inv P) (p : 0<d) : P ((8*d-1)/2) ↔ P (9*d-1) := by
  apply (turn i (y:=6*d-1) (by omega) (by omega)).trans
  exact turn i (by omega) (by omega)

theorem shift (i : Inv P) (e : Early P w) (p : 0<d) (c : 9*d-1 ≤ w)
    (a : P (9*d-1)) (b : P (2*(9*d-1)+1)) : P (6*(9*d-1)+1) :=
  (move i p).mp (e _ (by omega) (by omega) ((high i p).mpr b) ((triple i p).mpr a))

/-- The two alternatives spend different prices strictly below 81d−1. -/
theorem inside (i : Inv P) (e : Early P w) (p : 0<d) (c : 81*d-1 ≤ w)
    (a : P (72*d-1)) : P (6*(72*d-1)+1) := by
  rcases PowerSixTriple.triple i (m:=72*d-1) (by omega) with f|f
  · have g:=f.mp a
    rw [show 72*d-1=8*(9*d)-1 by omega] at g ⊢
    exact e _ (by omega) (by omega) (by rwa [show 8*(9*d)-1=72*d-1 by omega])
      ((triple i (d:=9*d) (by omega)).mpr ((low i (by omega)).mp g))
  have g:=f.mp a
  rw [show 72*d-1=9*(8*d)-1 by omega] at a g ⊢
  exact shift i e (by omega) (by omega) a g

theorem climb (i : Inv P) (p : 0<d) (k : ℕ) :
    P (6*(8^k*d-1)+1) ↔ P (6*(9^k*d-1)+1) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' (8:ℕ),Nat.mul_assoc]
    apply (move i (d:=8^k*d) (by positivity)).trans
    rw [mul_left_comm (9:ℕ) (8^k) d,pow_succ (9:ℕ),Nat.mul_assoc (9^k)]
    exact ih (by positivity)

theorem cost (d k : ℕ) : 81*(8^k*d)≤9^(k+1)*(9*d) := by
  have h:=Nat.mul_le_mul_right d (Nat.pow_le_pow_left (show 8≤9 by decide) k)
  rw [pow_succ']
  rw [show 9*9^k*(9*d)=81*(9^k*d) by ring]
  omega

/-- Any one label inside the chain suffices. There is no need to
    choose in advance which adjacent pair will be used. -/
theorem transfer (i : Inv P) (e : Early P w) (p : 0<d) (k : ℕ)
    (h : w+1=9^(k+1)*(9*d)) (a : P (2^(k+1)*(w+1)-1)) : P (6*w+1) := by
  have g:=cost d k
  have y : P (8^(k+1)*(9*d)-1) := by
    have z:=Row314TowerZero.minus_line i (2*(k+1)) (2^(k+1)*(9*d)) (by positivity)
    have y₁ : 2^(2*(k+1))*(2^(k+1)*(9*d))=8^(k+1)*(9*d) := by
      rw [pow_mul,← Nat.mul_assoc,← mul_pow]
      rfl
    have y₂ : 3^(2*(k+1))*(2^(k+1)*(9*d))=2^(k+1)*(w+1) := by
      rw [pow_mul,h,mul_left_comm]
      rfl
    rw [y₁,y₂] at z
    exact z.mpr a
  have v : P (6*(8^(k+1)*(9*d)-1)+1) := by
    rw [show 8^(k+1)*(9*d)=72*(8^k*d) by rw [pow_succ];ring] at y ⊢
    exact inside i e (by positivity) (by omega) y
  have out:=(climb i (d:=9*d) (by omega) (k+1)).mp v
  rwa [← h,Nat.add_sub_cancel] at out

/-- Interior points and the first shift, for which w itself is paid. -/
def Test (w n : ℕ) :=
  (∃ d, 0 < d ∧ w+1=9*d ∧ n=2*w+1) ∨
  ∃ d k, 0 < d ∧ w+1=9^(k+1)*(9*d) ∧ n=2^(k+1)*(w+1)-1

theorem pay (i : Inv P) (e : Early P w) (a : P w) (f : Test w n) (b : P n) :
    P (6*w+1) := by
  rcases f with ⟨d,p,h,rfl⟩|⟨d,k,p,h,rfl⟩
  · have t : 9*d-1=w := by omega
    have g:=shift i e p (by omega) (by rwa [t]) (by rwa [t])
    rwa [t] at g
  exact transfer i e p k h b

theorem avoid (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (t : Test w n) (k : ℕ) : m ≤ shortcutStep^[k] n := by
  have pos : 0<n := by
    rcases t with ⟨_,_,_,rfl⟩|⟨d,h,_,_,rfl⟩
    · omega
    have p : 0<2^h*(w+1) := by positivity
    rw [pow_succ',Nat.mul_assoc]
    omega
  have a : 0<shortcutStep^[k] n := by
    induction k with
    | zero => exact pos
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [shortcutStep,Nat.even_iff]
      split <;> omega
  exact le_of_not_gt fun r => g.middle (pay i e g.start t
    ((iterate i k _).mpr (f.earlier _ a r)))

theorem win (t : Test w n) (p : Derive d b x z m s w u)
    (e : shortcutStep^[j] n=shortcutStep^[k] u) : Win d b x z m s w := by
  have a : Derive d b x z m s w n := by
    apply (iterate Derive.inv j _).mpr
    rw [e]
    exact (iterate Derive.inv k _).mp p
  exact ⟨_,.inr rfl,pay Derive.inv Derive.early .single t a⟩

#print axioms move
#print axioms triple
#print axioms high
#print axioms low
#print axioms shift
#print axioms inside
#print axioms climb
#print axioms transfer
#print axioms pay
#print axioms avoid
#print axioms win
end CollatzConjecture.PowerPairedSlide
